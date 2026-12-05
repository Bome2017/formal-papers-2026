module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aurora Hiveley and Doron Zeilberger,
"The Combinatorics of Multi-Lane Merging", arXiv:2607.26334 (v1),
https://arxiv.org/abs/2607.26334.
Original paper copyright (c) 2026 Aurora Hiveley and Doron Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied.
See Papers/arxiv_2607_26334/README.md.
-/

public import Mathlib.Data.Multiset.Sort
public import Papers.arxiv_2607_26334.TableauEnumeration

/-!
# Majority Voting Sequences, Popularity Tableaux, and Tableau Equinumeracy

This module formalizes Section 3 (`\label{sec:voting}` and `\label{sub:voting_syt}`) of Aurora
Hiveley and Doron Zeilberger, *"The Combinatorics of Multi-Lane Merging"*, `arXiv:2607.26334v1`.

A `k`-candidate majority voting sequence `V : Fin n → Fin k` records `n` sequential votes among `k`
candidates. Sorting the cumulative vote-count vector into weakly decreasing order after each vote
produces a saturated chain of Young diagrams and hence a canonical standard Young tableau
`votingTableau V`. Peeling off the largest entry `n` at corner `c` of `T` satisfies the identical
bounce-factor recurrence `#V(T) = β(c) · #V(T')` as arrival sequences, proving the fiber-size
identity `#A(T) = #V(T) = ∏_{c ∈ T} β(c)` for every standard Young tableau `T`.

## Main declarations

- `Papers.arxiv_2607_26334.VotingSeq`: `k`-candidate majority voting sequences of length `n`.
- `Papers.arxiv_2607_26334.voteCountsAt`, `Papers.arxiv_2607_26334.voteCounts`: cumulative and
  final candidate vote tallies.
- `Papers.arxiv_2607_26334.sortCountsDesc`, `Papers.arxiv_2607_26334.votingStateAt`,
  `Papers.arxiv_2607_26334.votingEndState`: popularity-sorted voting state `(p_1, ..., p_k)`.
- `Papers.arxiv_2607_26334.votingDiagram`, `Papers.arxiv_2607_26334.votingChain`,
  `Papers.arxiv_2607_26334.votingTableau`: Young diagram, lattice chain, and standard Young
  tableau produced by resolving a voting sequence by popularity after each vote.
- `Papers.arxiv_2607_26334.VotingResolvesTo`, `Papers.arxiv_2607_26334.votingFiber`,
  `Papers.arxiv_2607_26334.votingCount`: voting resolution fiber and multiplicity `#V(T)`.
- `Papers.arxiv_2607_26334.votingCount_eq_bounceFactor_mul_restrict`,
  `Papers.arxiv_2607_26334.votingCount_div_restrict`,
  `Papers.arxiv_2607_26334.votingCount_eq_prod_bounceFactor`: corner recurrence and product
  formula for `#V(T)`.
- `Papers.arxiv_2607_26334.arrivalCount_eq_votingCount`,
  `Papers.arxiv_2607_26334.card_arrivalResolvesTo_eq_card_votingResolvesTo`: tableau-by-tableau
  equinumeracy between `k`-lane arrival sequences and `k`-candidate majority voting sequences.
- Concrete verifications of the 9-vote Example 3 (`111223333`, Figure 3) and the Remark 7 fiber
  inequality `arrivalFiber 3 exampleShape311Tableau ≠ votingFiber 3 exampleShape311Tableau`.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.26334v1`)

- `\label{def:vote_seq}` (`main.tex:339-341`): `Papers.arxiv_2607_26334.VotingSeq`,
  `Papers.arxiv_2607_26334.voteCountsAt`, `Papers.arxiv_2607_26334.votingStateAt`,
  `Papers.arxiv_2607_26334.votingEndState`.
- `\label{ex:}` & `\label{fig:voting_syt}` (`main.tex:346-433`):
  `Papers.arxiv_2607_26334.exampleVotingSeq`,
  `Papers.arxiv_2607_26334.not_antitone_voteCounts_exampleVotingSeq`,
  `Papers.arxiv_2607_26334.votingEndState_exampleVotingSeq`,
  `Papers.arxiv_2607_26334.votingTableau_exampleVotingSeq_entries`.
- `\label{lem:voting_bounce}` (`main.tex:436-439`):
  `Papers.arxiv_2607_26334.votingCount_eq_bounceFactor_mul_restrict`,
  `Papers.arxiv_2607_26334.votingCount_div_restrict`,
  `Papers.arxiv_2607_26334.votingCount_eq_prod_bounceFactor`.
- `\label{lem:equiv}` (`main.tex:445-447`):
  `Papers.arxiv_2607_26334.arrivalCount_eq_votingCount`,
  `Papers.arxiv_2607_26334.card_arrivalResolvesTo_eq_card_votingResolvesTo`.
- Unlabelled Remark (`main.tex:453-455`):
  `Papers.arxiv_2607_26334.arrivalFiber_ne_votingFiber_exampleShape311`.

## Formalization Notes

None beyond the 1-indexed `β(c)` convention documented in `TableauEnumeration.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2607_26334

open YoungDiagram TauCeti

/-! ### Majority Voting Sequences and Cumulative Tally Vectors -/

/-- A `k`-candidate **majority voting sequence** of length `n` assigns to each voter `t : Fin n`
the candidate `V t : Fin k` receiving that vote. -/
abbrev VotingSeq (n k : ℕ) : Type := Fin n → Fin k

/-- Single-vote update of a candidate tally vector `c : Fin k → ℕ` when candidate `v` receives one
additional vote. -/
def voteNextCounts {k : ℕ} (c : Fin k → ℕ) (v : Fin k) : Fin k → ℕ :=
  Function.update c v (c v + 1)

theorem voteNextCounts_def {k : ℕ} (c : Fin k → ℕ) (v : Fin k) :
    voteNextCounts c v = Function.update c v (c v + 1) :=
  rfl

@[simp]
theorem voteNextCounts_apply {k : ℕ} (c : Fin k → ℕ) (v d : Fin k) :
    voteNextCounts c v d = if d = v then c v + 1 else c d := by
  simp only [voteNextCounts, Function.update_apply]

/-- Cumulative vote counts for each candidate after the first `t` votes of `V` have been cast. -/
def voteCountsAt {n k : ℕ} (V : Fin n → Fin k) (t : Fin (n + 1)) : Fin k → ℕ :=
  Fin.induction (fun _ ↦ 0) (fun s cs ↦ voteNextCounts cs (V s)) t

@[simp]
theorem voteCountsAt_zero {n k : ℕ} (V : Fin n → Fin k) :
    voteCountsAt V 0 = fun _ ↦ 0 :=
  rfl

@[simp]
theorem voteCountsAt_succ {n k : ℕ} (V : Fin n → Fin k) (t : Fin n) :
    voteCountsAt V t.succ = voteNextCounts (voteCountsAt V t.castSucc) (V t) := by
  simp only [voteCountsAt, Fin.induction_succ]

/-- Final candidate tally vector after all `n` votes of `V` have been cast. -/
def voteCounts {n k : ℕ} (V : Fin n → Fin k) : Fin k → ℕ :=
  voteCountsAt V (Fin.last n)

theorem voteCounts_def {n k : ℕ} (V : Fin n → Fin k) :
    voteCounts V = voteCountsAt V (Fin.last n) :=
  rfl

@[simp]
theorem voteCountsAt_snoc_castSucc {n k : ℕ} (V : Fin n → Fin k) (v : Fin k) (t : Fin (n + 1)) :
    voteCountsAt (Fin.snoc V v) t.castSucc = voteCountsAt V t := by
  induction t using Fin.induction with
  | zero =>
    rfl
  | succ s ih =>
    rw [← Fin.succ_castSucc, voteCountsAt_succ, voteCountsAt_succ, ih, Fin.snoc_castSucc]

@[simp]
theorem voteCounts_snoc {n k : ℕ} (V : Fin n → Fin k) (v : Fin k) :
    voteCounts (Fin.snoc V v) = voteNextCounts (voteCounts V) v := by
  rw [voteCounts_def, ← Fin.succ_last, voteCountsAt_succ, voteCountsAt_snoc_castSucc,
    Fin.snoc_last, ← voteCounts_def]

/-- Candidate `d`'s vote count at step `t` equals the number of voters `s < t` with `V s = d`. -/
theorem voteCountsAt_eq_card_filter {n k : ℕ} (V : Fin n → Fin k) (t : Fin (n + 1)) (d : Fin k) :
    voteCountsAt V t d =
      (Finset.univ.filter fun s : Fin n ↦ s.val < t.val ∧ V s = d).card := by
  induction t using Fin.induction with
  | zero =>
    simp only [voteCountsAt_zero, Fin.val_zero, Nat.not_lt_zero, false_and, Finset.filter_false,
      Finset.card_empty]
  | succ r ih =>
    rw [voteCountsAt_succ, voteNextCounts_apply, ih]
    have hsplit :
        (Finset.univ.filter fun s : Fin n ↦ s.val < r.succ.val ∧ V s = d) =
          if d = V r then
            insert r (Finset.univ.filter fun s : Fin n ↦ s.val < r.castSucc.val ∧ V s = d)
          else Finset.univ.filter fun s : Fin n ↦ s.val < r.castSucc.val ∧ V s = d := by
      ext s
      simp only [Fin.val_succ, Fin.val_castSucc]
      by_cases hd : d = V r
      · rw [ite_eq_left hd]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        refine ⟨fun ⟨hlt, hs⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
          · exact Or.inr ⟨hlt', hs⟩
          · exact Or.inl (Fin.ext heq)
        · rcases h with rfl | ⟨hlt', hs⟩
          · exact ⟨Nat.lt_succ_self _, hd.symm⟩
          · exact ⟨Nat.lt_succ_of_lt hlt', hs⟩
      · rw [ite_eq_right hd]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hlt, hs⟩ ↦ ⟨?_, hs⟩, fun ⟨hlt', hs⟩ ↦ ⟨Nat.lt_succ_of_lt hlt', hs⟩⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
        · exact hlt'
        · exact absurd (Fin.ext heq ▸ hs.symm) hd
    rw [hsplit]
    by_cases hd : d = V r
    · rw [ite_eq_left hd, ite_eq_left hd, Finset.card_insert_of_notMem]
      · rw [← hd, ih]
      · intro hmem
        simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_castSucc, true_and] at hmem
        exact lt_irrefl _ hmem.1
    · rw [ite_eq_right hd, ite_eq_right hd]

/-- Candidate `d`'s final tally in `V` equals `(Finset.univ.filter fun s ↦ V s = d).card`. -/
theorem voteCounts_eq_card_filter {n k : ℕ} (V : Fin n → Fin k) (d : Fin k) :
    voteCounts V d = (Finset.univ.filter fun s : Fin n ↦ V s = d).card := by
  rw [voteCounts_def, voteCountsAt_eq_card_filter]
  refine congrArg Finset.card ?_
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, s.isLt]

/-- Sum of candidate vote tallies at step `t` equals `t` (for any `V : Fin n → Fin k`). -/
theorem sum_voteCountsAt_uncond {n k : ℕ} (V : Fin n → Fin k) (t : Fin (n + 1)) :
    ∑ d : Fin k, voteCountsAt V t d = t.val := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have ht : t = 0 := Fin.ext (Nat.lt_one_iff.mp t.isLt)
      subst ht
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.val_zero]
    · exact Fin.elim0 (V ⟨0, hn⟩)
  · induction t using Fin.induction with
    | zero =>
      simp only [voteCountsAt_zero, Finset.sum_const_zero, Fin.val_zero]
    | succ r ih =>
      rw [Fin.val_castSucc] at ih
      rw [voteCountsAt_succ, Fin.val_succ, ← ih]
      have hmem : V r ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hmem,
        ← Finset.add_sum_erase _ (voteCountsAt V r.castSucc) hmem]
      simp only [voteNextCounts_apply, ↓reduceIte]
      have hrest :
          ∑ d ∈ Finset.univ.erase (V r),
              (if d = V r then voteCountsAt V r.castSucc (V r) + 1 else
                voteCountsAt V r.castSucc d) =
            ∑ d ∈ Finset.univ.erase (V r), voteCountsAt V r.castSucc d := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hd)]
      rw [hrest]
      omega

/-- Fast concrete list tally evaluator for kernel computation on explicit voting sequences. -/
def voteCountsList {n k : ℕ} (V : Fin n → Fin k) (m : ℕ) : List ℕ :=
  ((List.ofFn V).take m).foldl
    (fun L v ↦ L.set v.val (L.getD v.val 0 + 1))
    (List.replicate k 0)

private theorem length_voteCountsList {n k : ℕ} (V : Fin n → Fin k) (m : ℕ) :
    (voteCountsList V m).length = k := by
  simp only [voteCountsList]
  generalize ((List.ofFn V).take m) = vs
  have hrep : (List.replicate k 0).length = k := List.length_replicate
  revert hrep
  generalize List.replicate k 0 = L₀
  induction vs generalizing L₀ with
  | nil =>
    intro hlen
    exact hlen
  | cons v tl ih =>
    intro hlen
    apply ih
    rw [List.length_set]
    exact hlen

/-- Agreement between `voteCountsList` and `voteCountsAt`. -/
theorem getD_voteCountsList {n k : ℕ} (V : Fin n → Fin k) (t : Fin (n + 1)) (d : Fin k) :
    (voteCountsList V t.val).getD d.val 0 = voteCountsAt V t d := by
  revert d
  induction t using Fin.induction with
  | zero =>
    intro d
    simp only [Fin.val_zero, voteCountsList, List.take_zero, List.foldl_nil, voteCountsAt_zero]
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left d.isLt]
    rfl
  | succ r ih =>
    intro d
    simp only [Fin.val_castSucc] at ih
    have htake : (List.ofFn V).take r.succ.val = (List.ofFn V).take r.val ++ [V r] := by
      rw [Fin.val_succ, List.take_add_one]
      have hlen : r.val < (List.ofFn V).length := by
        rw [List.length_ofFn]
        exact r.isLt
      rw [List.getElem?_eq_getElem hlen, List.getElem_ofFn, Option.toList_some]
    simp only [voteCountsList] at ih ⊢
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set Lr := ((List.ofFn V).take r.val).foldl
      (fun L v ↦ L.set v.val (L.getD v.val 0 + 1)) (List.replicate k 0)
    have hlenLr : Lr.length = k := length_voteCountsList V r.val
    simp only [voteCountsAt_succ, voteNextCounts_apply]
    rw [List.getD_eq_getElem?_getD]
    have hd_lt : d.val < (Lr.set (V r).val (Lr.getD (V r).val 0 + 1)).length := by
      rw [List.length_set, hlenLr]
      exact d.isLt
    rw [List.getElem?_eq_getElem hd_lt, Option.getD_some, List.getElem_set]
    by_cases hdv : (V r).val = d.val
    · have hdeq : d = V r := Fin.ext hdv.symm
      rw [ite_eq_left hdv, ite_eq_left hdeq, ih (V r)]
    · have hdne : d ≠ V r := fun h ↦ hdv (congrArg Fin.val h.symm)
      rw [ite_eq_right hdv, ite_eq_right hdne]
      have hdLr : d.val < Lr.length := by
        rw [hlenLr]
        exact d.isLt
      have hget : Lr[d.val] = Lr.getD d.val 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdLr, Option.getD_some]
      rw [hget, ih d]

/-! ### Popularity-Sorted Voting States and Single-Vote Promotion -/

private instance instIsTransGeNat : IsTrans ℕ (fun a b : ℕ ↦ b ≤ a) where
  trans _ _ _ hab hbc := hbc.trans hab

private instance instAntisymmGeNat : Std.Antisymm (fun a b : ℕ ↦ b ≤ a) where
  antisymm _ _ hab hba := le_antisymm hba hab

private instance instTotalGeNat : Std.Total (fun a b : ℕ ↦ b ≤ a) where
  total a b := le_total b a

/-- Insert `x : ℕ` into a weakly-decreasing list of natural numbers. -/
def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

/-- Insertion-sort a list of natural numbers into weakly decreasing (`≥`) order. -/
def sortListDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortListDesc xs)

private theorem perm_insertDesc (x : ℕ) :
    ∀ L : List ℕ, (insertDesc x L).Perm (x :: L)
  | [] => List.Perm.refl _
  | y :: ys => by
    simp only [insertDesc]
    by_cases hyx : y ≤ x
    · rw [ite_eq_left hyx]
    · rw [ite_eq_right hyx]
      exact (List.Perm.cons y (perm_insertDesc x ys)).trans (List.Perm.swap x y ys)

private theorem perm_sortListDesc :
    ∀ L : List ℕ, (sortListDesc L).Perm L
  | [] => List.Perm.refl _
  | x :: xs => (perm_insertDesc x (sortListDesc xs)).trans (List.Perm.cons x (perm_sortListDesc xs))

private theorem pairwise_insertDesc (x : ℕ) :
    ∀ {L : List ℕ}, L.Pairwise (fun a b : ℕ ↦ b ≤ a) →
      (insertDesc x L).Pairwise (fun a b : ℕ ↦ b ≤ a)
  | [], _ => List.pairwise_singleton _ x
  | y :: ys, h => by
    rcases List.pairwise_cons.mp h with ⟨hy, hys⟩
    simp only [insertDesc]
    by_cases hyx : y ≤ x
    · rw [ite_eq_left hyx]
      refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, h⟩
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hyx
      · exact (hy z hzy).trans hyx
    · rw [ite_eq_right hyx]
      refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, pairwise_insertDesc x hys⟩
      have hmem := (perm_insertDesc x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hmem with rfl | hzy
      · omega
      · exact hy z hzy

private theorem pairwise_sortListDesc :
    ∀ L : List ℕ, (sortListDesc L).Pairwise (fun a b : ℕ ↦ b ≤ a)
  | [] => List.Pairwise.nil
  | x :: xs => pairwise_insertDesc x (pairwise_sortListDesc xs)

/-- Sort a candidate tally vector `c : Fin k → ℕ` into weakly decreasing (`Antitone`) order
`(p_1, p_2, ..., p_k)` representing votes for the most popular, second most popular, ..., `k`-th
most popular candidates. -/
def sortCountsDesc {k : ℕ} (c : Fin k → ℕ) : Fin k → ℕ :=
  let L := sortListDesc (List.ofFn c)
  fun i ↦ L.getD i.val 0

private theorem list_ofFn_sortCountsDesc {k : ℕ} (c : Fin k → ℕ) :
    List.ofFn (sortCountsDesc c) = (List.ofFn c : Multiset ℕ).sort (fun a b : ℕ ↦ b ≤ a) := by
  set L := sortListDesc (List.ofFn c)
  have hperm_sort : L.Perm ((List.ofFn c : Multiset ℕ).sort (fun a b : ℕ ↦ b ≤ a)) := by
    refine (perm_sortListDesc (List.ofFn c)).trans ?_
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
  have hL_eq : L = (List.ofFn c : Multiset ℕ).sort (fun a b : ℕ ↦ b ≤ a) :=
    hperm_sort.eq_of_pairwise' (r := fun a b : ℕ ↦ b ≤ a)
      (pairwise_sortListDesc (List.ofFn c))
      (Multiset.pairwise_sort (List.ofFn c : Multiset ℕ) (fun a b : ℕ ↦ b ≤ a))
  have hlen : L.length = k := by
    rw [hL_eq, Multiset.length_sort, Multiset.coe_card, List.length_ofFn]
  rw [← hL_eq]
  refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i hi1 hi2 ↦ ?_
  rw [List.getElem_ofFn]
  change L.getD i 0 = L[i]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]

/-- `sortCountsDesc c` is weakly decreasing from left to right (`Antitone`). -/
theorem sortCountsDesc_antitone {k : ℕ} (c : Fin k → ℕ) :
    Antitone (sortCountsDesc c) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hpw : (List.ofFn (sortCountsDesc c)).Pairwise (fun a b : ℕ ↦ b ≤ a) := by
      rw [list_ofFn_sortCountsDesc]
      exact Multiset.pairwise_sort _ _
    have hij_lt : i.val < j.val := Fin.lt_def.mp hlt
    have hi_len : i.val < (List.ofFn (sortCountsDesc c)).length := by
      rw [List.length_ofFn]
      exact i.isLt
    have hj_len : j.val < (List.ofFn (sortCountsDesc c)).length := by
      rw [List.length_ofFn]
      exact j.isLt
    have hrel := (List.pairwise_iff_getElem.mp hpw) i.val j.val hi_len hj_len hij_lt
    simpa only [List.getElem_ofFn] using hrel

/-- `sortCountsDesc c` preserves the multiset of vote counts. -/
theorem coe_ofFn_sortCountsDesc {k : ℕ} (c : Fin k → ℕ) :
    (List.ofFn (sortCountsDesc c) : Multiset ℕ) = (List.ofFn c : Multiset ℕ) := by
  rw [list_ofFn_sortCountsDesc, Multiset.sort_eq]

/-- Sum of `sortCountsDesc c` equals sum of `c`. -/
@[simp]
theorem sum_sortCountsDesc {k : ℕ} (c : Fin k → ℕ) :
    ∑ i : Fin k, sortCountsDesc c i = ∑ d : Fin k, c d := by
  have hm := congrArg Multiset.sum (coe_ofFn_sortCountsDesc c)
  simpa only [Multiset.sum_coe, List.sum_ofFn] using hm

/-- Uniqueness of weakly decreasing rearrangements: two `Antitone` vectors with the same multiset
of entries are equal. -/
theorem eq_of_antitone_of_coe_ofFn_eq {k : ℕ} {u w : Fin k → ℕ}
    (hu : Antitone u) (hw : Antitone w)
    (hm : (List.ofFn u : Multiset ℕ) = (List.ofFn w : Multiset ℕ)) :
    u = w := by
  have hpw_u : (List.ofFn u).Pairwise (fun a b : ℕ ↦ b ≤ a) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_ofFn] at hi hj
    simpa only [List.getElem_ofFn] using hu (Fin.le_def.mpr hij.le)
  have hpw_w : (List.ofFn w).Pairwise (fun a b : ℕ ↦ b ≤ a) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_ofFn] at hi hj
    simpa only [List.getElem_ofFn] using hw (Fin.le_def.mpr hij.le)
  have hperm : List.Perm (List.ofFn u) (List.ofFn w) := Multiset.coe_eq_coe.mp hm
  have hlist_eq : List.ofFn u = List.ofFn w := hperm.eq_of_pairwise' hpw_u hpw_w
  exact List.ofFn_injective hlist_eq

/-- `sortCountsDesc c = w` (for `Antitone w`) iff `c` and `w` have the same multiset of entries. -/
theorem sortCountsDesc_eq_iff {k : ℕ} {c w : Fin k → ℕ} (hw : Antitone w) :
    sortCountsDesc c = w ↔ (List.ofFn c : Multiset ℕ) = (List.ofFn w : Multiset ℕ) := by
  constructor
  · rintro rfl
    exact (coe_ofFn_sortCountsDesc c).symm
  · intro hm
    refine eq_of_antitone_of_coe_ofFn_eq (sortCountsDesc_antitone c) hw ?_
    rw [coe_ofFn_sortCountsDesc, hm]

@[simp]
theorem sortCountsDesc_zero (k : ℕ) :
    sortCountsDesc (fun _ : Fin k ↦ 0) = fun _ ↦ 0 := by
  rw [sortCountsDesc_eq_iff (fun _ _ _ ↦ le_rfl)]

/-- For any vector `f : Fin k → ℕ`, the multiplicity of `m` in `(List.ofFn f : Multiset ℕ)` equals
the number of indices `i : Fin k` with `f i = m`. -/
theorem count_coe_ofFn_eq_card_filter {k : ℕ} (f : Fin k → ℕ) (m : ℕ) :
    Multiset.count m (List.ofFn f : Multiset ℕ) =
      (Finset.univ.filter fun i : Fin k ↦ f i = m).card := by
  have hmap : (List.ofFn f : Multiset ℕ) = Finset.univ.val.map f := by
    have h1 : List.ofFn f = (List.finRange k).map f := List.ofFn_eq_map
    rw [h1, ← Multiset.map_coe]
    rfl
  rw [hmap, Multiset.count_map, Finset.card_def, Finset.filter_val]
  refine congrArg Multiset.card (Multiset.filter_congr fun i _ ↦ ?_)
  exact eq_comm

private theorem countP_coe_ofFn_eq_card_filter {k : ℕ} (f : Fin k → ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    Multiset.countP P (List.ofFn f : Multiset ℕ) =
      (Finset.univ.filter fun i : Fin k ↦ P (f i)).card := by
  have hmap : (List.ofFn f : Multiset ℕ) = Finset.univ.val.map f := by
    rw [List.ofFn_eq_map, ← Multiset.map_coe]
    rfl
  rw [hmap, Multiset.countP_map, Finset.card_def, Finset.filter_val]

private theorem cons_coe_ofFn_update {k : ℕ} (f : Fin k → ℕ) (p : Fin k) (v : ℕ) :
    f p ::ₘ (List.ofFn (Function.update f p v) : Multiset ℕ) =
      v ::ₘ (List.ofFn f : Multiset ℕ) := by
  ext y
  rw [Multiset.count_cons, Multiset.count_cons, count_coe_ofFn_eq_card_filter,
    count_coe_ofFn_eq_card_filter]
  have hsplit_fn : ∀ g : Fin k → ℕ,
      (Finset.univ.filter fun i : Fin k ↦ g i = y).card =
        (Finset.univ.erase p |>.filter fun i : Fin k ↦ g i = y).card +
          if y = g p then 1 else 0 := fun g ↦ by
    rw [Finset.filter_erase]
    by_cases hy : y = g p
    · have hpm : p ∈ Finset.univ.filter fun i : Fin k ↦ g i = y := by
        simp only [Finset.mem_filter, Finset.mem_univ, hy, and_self]
      rw [ite_eq_left hy, Finset.card_erase_add_one hpm]
    · have hpnm : p ∉ Finset.univ.filter fun i : Fin k ↦ g i = y := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Ne.symm hy
      rw [ite_eq_right hy, add_zero, Finset.erase_eq_of_notMem hpnm]
  have herase :
      (Finset.univ.erase p |>.filter fun i : Fin k ↦ Function.update f p v i = y) =
        (Finset.univ.erase p |>.filter fun i : Fin k ↦ f i = y) := by
    refine Finset.filter_congr fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hsplit_fn (Function.update f p v), hsplit_fn f, herase, Function.update_self]
  omega

/-- Number of candidates strictly ahead of candidate `v` in tally vector `c`. -/
def rankAbove {k : ℕ} (c : Fin k → ℕ) (v : Fin k) : Fin k :=
  ⟨(Finset.univ.filter fun d : Fin k ↦ c v < c d).card, by
    have hsub :
        (Finset.univ.filter fun d : Fin k ↦ c v < c d) ⊆ Finset.univ.erase v := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      exact Finset.mem_erase.mpr ⟨fun heq ↦ lt_irrefl _ (heq ▸ hd), Finset.mem_univ d⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle
    have hk : 0 < k := Nat.zero_lt_of_lt v.isLt
    omega⟩

/-- **Single-vote sorted promotion**: when candidate `v` receives one vote, the sorted popularity
vector `sortCountsDesc c` increments by `1` at `rankAbove c v` (whose prior value equals `c v`). -/
theorem sortCountsDesc_voteNextCounts {k : ℕ} (c : Fin k → ℕ) (v : Fin k) :
    let idx := rankAbove c v
    sortCountsDesc c idx = c v ∧
      sortCountsDesc (voteNextCounts c v) =
        Function.update (sortCountsDesc c) idx (sortCountsDesc c idx + 1) := by
  intro idx
  set s := sortCountsDesc c
  set m := c v
  have hs_anti : Antitone s := sortCountsDesc_antitone c
  have hm_mult : (List.ofFn s : Multiset ℕ) = (List.ofFn c : Multiset ℕ) :=
    coe_ofFn_sortCountsDesc c
  have hcard_gt :
      (Finset.univ.filter fun i : Fin k ↦ m < s i).card = idx.val := by
    rw [← countP_coe_ofFn_eq_card_filter s (fun x ↦ m < x), hm_mult,
      countP_coe_ofFn_eq_card_filter c (fun x ↦ m < x)]
    rfl
  have hcard_ge :
      idx.val + 1 ≤ (Finset.univ.filter fun i : Fin k ↦ m ≤ s i).card := by
    rw [← countP_coe_ofFn_eq_card_filter s (fun x ↦ m ≤ x), hm_mult,
      countP_coe_ofFn_eq_card_filter c (fun x ↦ m ≤ x)]
    have hsub :
        insert v (Finset.univ.filter fun d : Fin k ↦ m < c d) ⊆
          Finset.univ.filter fun d : Fin k ↦ m ≤ c d := by
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd').2.le⟩
    have hv_not : v ∉ Finset.univ.filter fun d : Fin k ↦ m < c d := by
      intro hmem
      exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv_not] at hle
    exact hle
  have hs_le_m : s idx ≤ m := by
    by_contra hgt
    have hm_lt : m < s idx := Nat.lt_of_not_ge hgt
    have hsub :
        (Finset.univ.filter fun j : Fin k ↦ j ≤ idx) ⊆
          Finset.univ.filter fun j : Fin k ↦ m < s j := by
      intro j hj
      have hj_le : j ≤ idx := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_lt.trans_le (hs_anti hj_le)⟩
    have hbij :
        (Finset.univ.filter fun j : Fin k ↦ j ≤ idx).card = idx.val + 1 := by
      have h1 :
          (Finset.univ.filter fun j : Fin k ↦ j ≤ idx).card =
            (Finset.range (idx.val + 1)).card := by
        refine Finset.card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦ ?_)
        · have hj_le : j.val ≤ idx.val := Fin.le_def.mp (Finset.mem_filter.mp hj).2
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)
        · have hr_lt : r < idx.val + 1 := Finset.mem_range.mp hr
          exact ⟨⟨r, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hr_lt) idx.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.lt_succ_iff.mp hr_lt)⟩,
            rfl⟩
      rw [h1, Finset.card_range]
    have hle_card := Finset.card_le_card hsub
    omega
  have hm_le_s : m ≤ s idx := by
    by_contra hlt
    have hs_lt : s idx < m := Nat.lt_of_not_ge hlt
    have hsub :
        (Finset.univ.filter fun j : Fin k ↦ m ≤ s j) ⊆
          Finset.univ.filter fun j : Fin k ↦ j < idx := by
      intro j hj
      have hj_ge : m ≤ s j := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hnot
      have hidx_le : idx ≤ j := le_of_not_gt hnot
      have hsj : s j ≤ s idx := hs_anti hidx_le
      omega
    have hbij :
        (Finset.univ.filter fun j : Fin k ↦ j < idx).card = idx.val := by
      have h1 :
          (Finset.univ.filter fun j : Fin k ↦ j < idx).card = (Finset.range idx.val).card := by
        refine Finset.card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦ ?_)
        · exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hj).2)
        · have hr_lt : r < idx.val := Finset.mem_range.mp hr
          exact ⟨⟨r, hr_lt.trans idx.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hr_lt⟩, rfl⟩
      rw [h1, Finset.card_range]
    have hle_card := Finset.card_le_card hsub
    omega
  have hs_eq_m : s idx = m := le_antisymm hs_le_m hm_le_s
  have hprev_gt : ∀ j : Fin k, j < idx → m < s j := by
    intro j hj_lt
    by_contra hnot
    have hsj_le : s j ≤ m := Nat.le_of_not_lt hnot
    have hsub :
        (Finset.univ.filter fun q : Fin k ↦ m < s q) ⊆
          Finset.univ.filter fun q : Fin k ↦ q < j := by
      intro q hq
      have hq_gt : m < s q := (Finset.mem_filter.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hq_ge
      have hj_le_q : j ≤ q := le_of_not_gt hq_ge
      have hsq : s q ≤ s j := hs_anti hj_le_q
      omega
    have hbij :
        (Finset.univ.filter fun q : Fin k ↦ q < j).card = j.val := by
      have h1 :
          (Finset.univ.filter fun q : Fin k ↦ q < j).card = (Finset.range j.val).card := by
        refine Finset.card_bij (fun q _ ↦ q.val) (fun q hq ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦ ?_)
        · exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hq).2)
        · have hr_lt : r < j.val := Finset.mem_range.mp hr
          exact ⟨⟨r, hr_lt.trans j.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hr_lt⟩, rfl⟩
      rw [h1, Finset.card_range]
    have hle_card := Finset.card_le_card hsub
    have hj_val : j.val < idx.val := Fin.lt_def.mp hj_lt
    omega
  have hupd_anti : Antitone (Function.update s idx (s idx + 1)) := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · simp only [Function.update_apply]
      by_cases hb : b = idx
      · have ha : a ≠ idx := by
          rw [← hb]
          exact hlt.ne
        rw [ite_eq_left hb, ite_eq_right ha, hs_eq_m]
        have hgt_a : m < s a := hprev_gt a (hb ▸ hlt)
        omega
      · rw [ite_eq_right hb]
        by_cases ha : a = idx
        · rw [ite_eq_left ha]
          have hba : s b ≤ s idx := hs_anti (ha ▸ hab)
          omega
        · rw [ite_eq_right ha]
          exact hs_anti hab
  refine ⟨hs_eq_m, ?_⟩
  rw [sortCountsDesc_eq_iff hupd_anti, voteNextCounts_def]
  apply (Multiset.cons_inj_right m).mp
  have h1 := cons_coe_ofFn_update c v (m + 1)
  have h2 := cons_coe_ofFn_update s idx (s idx + 1)
  rw [hs_eq_m] at h2
  change c v ::ₘ _ = _
  rw [h1, ← hm_mult, ← h2, hs_eq_m]

/-! ### Voting States, Popularity Tableaux, and Fiber Multiplicity `#V(T)` -/

/-- The popularity-sorted **state** `(p_1, ..., p_k)` of a voting sequence `V` after `t` votes. -/
def votingStateAt {n k : ℕ} (V : Fin n → Fin k) (t : Fin (n + 1)) : Fin k → ℕ :=
  sortCountsDesc (voteCountsAt V t)

@[simp]
theorem votingStateAt_zero {n k : ℕ} (V : Fin n → Fin k) :
    votingStateAt V 0 = fun _ ↦ 0 := by
  simp only [votingStateAt, voteCountsAt_zero, sortCountsDesc_zero]

theorem votingStateAt_antitone {n k : ℕ} (V : Fin n → Fin k) (t : Fin (n + 1)) :
    Antitone (votingStateAt V t) :=
  sortCountsDesc_antitone (voteCountsAt V t)

/-- The final popularity-sorted **end state** `(v_1, ..., v_k)` of `V : Fin n → Fin k`. -/
def votingEndState {n k : ℕ} (V : Fin n → Fin k) : Fin k → ℕ :=
  votingStateAt V (Fin.last n)

theorem votingEndState_def {n k : ℕ} (V : Fin n → Fin k) :
    votingEndState V = sortCountsDesc (voteCounts V) :=
  rfl

theorem votingEndState_antitone {n k : ℕ} (V : Fin n → Fin k) :
    Antitone (votingEndState V) :=
  votingStateAt_antitone V (Fin.last n)

@[simp]
theorem votingStateAt_snoc_castSucc {n k : ℕ} (V : Fin n → Fin k) (v : Fin k) (t : Fin (n + 1)) :
    votingStateAt (Fin.snoc V v) t.castSucc = votingStateAt V t := by
  simp only [votingStateAt, voteCountsAt_snoc_castSucc]

/-- Prefix Young diagram of `V` after `t` votes. -/
def votingDiagramAt {n k : ℕ} (V : Fin n → Fin k) (t : Fin (n + 1)) : YoungDiagram :=
  diagramOfVec (votingStateAt V t) (votingStateAt_antitone V t)

@[simp]
theorem votingDiagramAt_zero {n k : ℕ} (V : Fin n → Fin k) :
    votingDiagramAt V 0 = ⊥ := by
  simp only [votingDiagramAt, votingStateAt_zero, diagramOfVec_zero]

@[simp]
theorem card_votingDiagramAt {n k : ℕ} (V : Fin n → Fin k) (t : Fin (n + 1)) :
    (votingDiagramAt V t).card = t.val := by
  rw [votingDiagramAt, card_diagramOfVec, votingStateAt, sum_sortCountsDesc,
    sum_voteCountsAt_uncond]

/-- Vote `t` adds the addable cell `((rankAbove ...).val, voteCountsAt V t.castSucc (V t))` to
`votingDiagramAt V t.castSucc`. -/
theorem votingDiagramAt_succ {n k : ℕ} (V : Fin n → Fin k) (t : Fin n) :
    let idx := rankAbove (voteCountsAt V t.castSucc) (V t)
    (votingDiagramAt V t.castSucc).IsAddable (idx.val, voteCountsAt V t.castSucc (V t)) ∧
      votingDiagramAt V t.succ =
        (votingDiagramAt V t.castSucc).addCell (idx.val, voteCountsAt V t.castSucc (V t)) := by
  intro idx
  obtain ⟨hs_eq, hupd⟩ := sortCountsDesc_voteNextCounts (voteCountsAt V t.castSucc) (V t)
  have hupd_anti :
      Antitone
        (Function.update (votingStateAt V t.castSucc) idx
          (votingStateAt V t.castSucc idx + 1)) := by
    dsimp only [votingStateAt, idx]
    rw [← hupd]
    exact sortCountsDesc_antitone _
  have hstep := diagramOfVec_update_succ (votingStateAt_antitone V t.castSucc) idx hupd_anti
  have hdiag_eq :
      votingDiagramAt V t.succ =
        diagramOfVec
          (Function.update (votingStateAt V t.castSucc) idx (votingStateAt V t.castSucc idx + 1))
          hupd_anti := by
    ext d
    change d ∈ diagramCells (sortCountsDesc (voteCountsAt V t.succ)) ↔
      d ∈ diagramCells (Function.update (votingStateAt V t.castSucc) idx
        (votingStateAt V t.castSucc idx + 1))
    dsimp only [votingStateAt, idx]
    rw [voteCountsAt_succ, hupd]
  rw [hdiag_eq, ← hs_eq]
  exact ⟨hstep.1, hstep.2⟩

/-- Final Young diagram of `V` after all `n` votes are cast. -/
def votingDiagram {n k : ℕ} (V : Fin n → Fin k) : YoungDiagram :=
  votingDiagramAt V (Fin.last n)

theorem votingDiagram_def {n k : ℕ} (V : Fin n → Fin k) :
    votingDiagram V = diagramOfVec (votingEndState V) (votingEndState_antitone V) :=
  rfl

@[simp]
theorem card_votingDiagram {n k : ℕ} (V : Fin n → Fin k) :
    (votingDiagram V).card = n := by
  rw [votingDiagram, card_votingDiagramAt, Fin.val_last]

theorem colLen_zero_votingDiagram_le {n k : ℕ} (V : Fin n → Fin k) :
    (votingDiagram V).colLen 0 ≤ k :=
  colLen_zero_diagramOfVec_le (votingEndState_antitone V)

@[simp]
theorem rowLen_votingDiagram {n k : ℕ} (V : Fin n → Fin k) (i : Fin k) :
    (votingDiagram V).rowLen i.val = votingEndState V i :=
  rowLen_diagramOfVec_of_lt (votingEndState_antitone V) i.isLt

@[simp]
theorem votingDiagramAt_snoc_castSucc {n k : ℕ} (V : Fin n → Fin k) (v : Fin k)
    (t : Fin (n + 1)) :
    votingDiagramAt (Fin.snoc V v) t.castSucc = votingDiagramAt V t := by
  ext d
  simp only [votingDiagramAt, YoungDiagram.mem_cells, mem_diagramOfVec,
    votingStateAt_snoc_castSucc]

/-- Appending vote `v` adds `((rankAbove (voteCounts V) v).val, voteCounts V v)` to
`votingDiagram V`. -/
theorem votingDiagram_snoc {n k : ℕ} (V : Fin n → Fin k) (v : Fin k) :
    (votingDiagram V).IsAddable ((rankAbove (voteCounts V) v).val, voteCounts V v) ∧
      votingDiagram (Fin.snoc V v) =
        (votingDiagram V).addCell ((rankAbove (voteCounts V) v).val, voteCounts V v) := by
  have h := votingDiagramAt_succ (Fin.snoc V v) (Fin.last n)
  dsimp only at h
  rw [votingDiagramAt_snoc_castSucc, Fin.succ_last, voteCountsAt_snoc_castSucc, Fin.snoc_last,
    ← voteCounts_def] at h
  exact h

/-- Saturated chain in Young's lattice induced by popularity resolution of `V`. -/
def votingChain {n k : ℕ} (V : Fin n → Fin k) : LatticeChain (votingDiagram V) where
  toFun s :=
    votingDiagramAt V (s.cast (congrArg (· + 1) (card_votingDiagram V)))
  apply_zero' := by
    simp only [Fin.cast_zero, votingDiagramAt_zero]
  apply_last' := by
    simp only [Fin.cast_last]
    rfl
  step_le' s := by
    have hc1 : s.castSucc.cast (congrArg (· + 1) (card_votingDiagram V)) =
        (s.cast (card_votingDiagram V)).castSucc := Fin.ext rfl
    have hc2 : s.succ.cast (congrArg (· + 1) (card_votingDiagram V)) =
        (s.cast (card_votingDiagram V)).succ := Fin.ext rfl
    rw [hc1, hc2, (votingDiagramAt_succ V _).2]
    exact YoungDiagram.le_addCell _ _
  step_card' s := by
    rw [card_votingDiagramAt, card_votingDiagramAt, Fin.val_cast, Fin.val_cast,
      Fin.val_succ, Fin.val_castSucc]

@[simp]
theorem votingChain_apply {n k : ℕ} (V : Fin n → Fin k)
    (s : Fin ((votingDiagram V).card + 1)) :
    votingChain V s =
      votingDiagramAt V (s.cast (congrArg (· + 1) (card_votingDiagram V))) :=
  rfl

/-- The **standard Young tableau** produced by popularity-resolving `V : Fin n → Fin k`. -/
noncomputable def votingTableau {n k : ℕ} (V : Fin n → Fin k) :
    StandardYoungTableau (votingDiagram V) :=
  (StandardYoungTableau.equivLatticeChain (votingDiagram V)).symm (votingChain V)

@[simp]
theorem subdiagramAt_votingTableau {n k : ℕ} (V : Fin n → Fin k)
    (s : Fin ((votingDiagram V).card + 1)) :
    (votingTableau V).subdiagramAt s =
      votingDiagramAt V (s.cast (congrArg (· + 1) (card_votingDiagram V))) := by
  rw [votingTableau, ← StandardYoungTableau.equivLatticeChain_apply,
    Equiv.apply_symm_apply, votingChain_apply]

/-- A majority voting sequence `V` **resolves** to a standard Young tableau `T` of shape `μ` when
`(votingDiagram V, votingTableau V) = (μ, T)`. -/
def VotingResolvesTo {n k : ℕ} (V : Fin n → Fin k) {μ : YoungDiagram}
    (T : StandardYoungTableau μ) : Prop :=
  (⟨votingDiagram V, votingTableau V⟩ : Sigma StandardYoungTableau) = ⟨μ, T⟩

/-- Stepwise prefix-diagram characterization of `VotingResolvesTo V T`. -/
theorem votingResolvesTo_iff_subdiagramAt {n k : ℕ} (V : Fin n → Fin k) {μ : YoungDiagram}
    (T : StandardYoungTableau μ) :
    VotingResolvesTo V T ↔
      ∃ h : μ.card = n,
        ∀ s : Fin (μ.card + 1),
          votingDiagramAt V (s.cast (congrArg (· + 1) h)) = T.subdiagramAt s := by
  rw [VotingResolvesTo, sigma_standardYoungTableau_eq_iff]
  constructor
  · rintro ⟨hcard, hsub⟩
    refine ⟨hcard.symm.trans (card_votingDiagram V), fun s ↦ ?_⟩
    have hs := hsub s
    rw [subdiagramAt_votingTableau, Fin.cast_cast] at hs
    exact hs
  · rintro ⟨hcard, hsub⟩
    refine ⟨(card_votingDiagram V).trans hcard.symm, fun s ↦ ?_⟩
    rw [subdiagramAt_votingTableau, Fin.cast_cast]
    exact hsub s

theorem votingDiagram_eq_of_resolvesTo {n k : ℕ} {V : Fin n → Fin k} {μ : YoungDiagram}
    {T : StandardYoungTableau μ} (h : VotingResolvesTo V T) :
    votingDiagram V = μ :=
  congrArg Sigma.fst h

theorem votingEndState_eq_of_resolvesTo {n k : ℕ} {V : Fin n → Fin k} {μ : YoungDiagram}
    {T : StandardYoungTableau μ} (h : VotingResolvesTo V T) (i : Fin k) :
    votingEndState V i = μ.rowLen i.val := by
  rw [← rowLen_votingDiagram V i, votingDiagram_eq_of_resolvesTo h]

/-- The finite set of `k`-candidate voting sequences resolving to `T`. -/
noncomputable def votingFiber (k : ℕ) {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    Finset (Fin μ.card → Fin k) := by
  classical
  exact Finset.univ.filter fun V ↦ VotingResolvesTo V T

@[simp]
theorem mem_votingFiber {k : ℕ} {μ : YoungDiagram} {T : StandardYoungTableau μ}
    {V : Fin μ.card → Fin k} :
    V ∈ votingFiber k T ↔ VotingResolvesTo V T := by
  classical
  simp only [votingFiber, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Multiplicity `#V(T)`**: the number of `k`-candidate voting sequences resolving to `T`. -/
noncomputable def votingCount (k : ℕ) {μ : YoungDiagram} (T : StandardYoungTableau μ) : ℕ :=
  (votingFiber k T).card

theorem votingCount_def (k : ℕ) {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    votingCount k T = (votingFiber k T).card :=
  rfl

@[simp]
theorem votingCount_bot (k : ℕ) (T : StandardYoungTableau ⊥) :
    votingCount k T = 1 := by
  have hcard0 : (⊥ : YoungDiagram).card = 0 := rfl
  have huniq : votingFiber k T = Finset.univ := by
    ext V
    rw [mem_votingFiber]
    simp only [Finset.mem_univ, iff_true]
    rw [votingResolvesTo_iff_subdiagramAt]
    refine ⟨hcard0, fun s ↦ ?_⟩
    have hs0 : s = 0 := Fin.ext (Nat.lt_one_iff.mp s.isLt)
    subst hs0
    simp only [Fin.cast_zero, votingDiagramAt_zero, StandardYoungTableau.subdiagramAt_zero]
  simp only [votingCount_def, huniq, Finset.card_univ, Fintype.card_fun, hcard0,
    Fintype.card_fin, pow_zero]

/-! ### Voting Bounce Recurrence and Tableau Equinumeracy -/

/-- Valid final-voter candidate choices extending `V'` (resolving to `T'`) to `T` at corner `c`. -/
def validFinalCandidates {n k : ℕ} (V' : Fin n → Fin k) (c : ℕ × ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun v : Fin k ↦ voteCounts V' v = c.2

@[simp]
theorem mem_validFinalCandidates {n k : ℕ} {V' : Fin n → Fin k} {c : ℕ × ℕ} {v : Fin k} :
    v ∈ validFinalCandidates V' c ↔ voteCounts V' v = c.2 := by
  simp only [validFinalCandidates, Finset.mem_filter, Finset.mem_univ, true_and]

/-- For any `V'` resolving to `T'` (`T` with `c = T.maxCell hμ` deleted), the number of candidates
with tally `c.2` in `V'` equals `(validFinalPrefs k μ c).card` (`= bounceFactor k T c`). -/
theorem card_validFinalCandidates_eq_validFinalPrefs {k : ℕ} {μ : YoungDiagram} (hμ : 0 < μ.card)
    (T : StandardYoungTableau μ) {V' : Fin (μ.erase (T.maxCell hμ)).card → Fin k}
    (hV' : VotingResolvesTo V' (T.restrict (T.isCorner_maxCell hμ) (T.apply_maxCell hμ))) :
    (validFinalCandidates V' (T.maxCell hμ)).card =
      (validFinalPrefs k μ (T.maxCell hμ)).card := by
  let c := T.maxCell hμ
  have hc : μ.IsCorner c := T.isCorner_maxCell hμ
  have hm :
      (List.ofFn (voteCounts V') : Multiset ℕ) =
        (List.ofFn (votingEndState V') : Multiset ℕ) :=
    (coe_ofFn_sortCountsDesc (voteCounts V')).symm
  have hcnt := congrArg (Multiset.count c.2) hm
  rw [count_coe_ofFn_eq_card_filter, count_coe_ofFn_eq_card_filter] at hcnt
  change (validFinalCandidates V' c).card = _ at hcnt
  rw [hcnt]
  refine congrArg Finset.card ?_
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_validFinalPrefs,
    votingEndState_eq_of_resolvesTo hV' p]
  constructor
  · intro hlen
    refine ⟨?_, hlen⟩
    by_contra hlt_p
    have hp_lt : p.val < c.1 := Nat.lt_of_not_ge hlt_p
    have hmem_p : (p.val, c.2) ∈ μ := μ.up_left_mem hp_lt.le le_rfl hc.mem
    have hne_p : (p.val, c.2) ≠ c := fun heq ↦ by
      have h1 := congrArg Prod.fst heq
      omega
    have hlt_row := YoungDiagram.mem_iff_lt_rowLen.mp (hc.mem_erase_iff.mpr ⟨hmem_p, hne_p⟩)
    dsimp only [c] at hlt_row hlen
    omega
  · exact And.right

/-- Stepwise fiber characterization of `VotingResolvesTo` under `Fin.snoc`: `Fin.snoc V' v` resolves
to `T` iff `V'` resolves to `T'` and `voteCounts V' v = c.2`. -/
theorem votingResolvesTo_snoc_iff {k : ℕ} {μ : YoungDiagram} (hμ : 0 < μ.card)
    (T : StandardYoungTableau μ) (V' : Fin (μ.erase (T.maxCell hμ)).card → Fin k) (v : Fin k) :
    let hc := T.isCorner_maxCell hμ
    VotingResolvesTo
        (Fin.snoc V' v ∘ Fin.cast hc.card_erase.symm) T ↔
      VotingResolvesTo V' (T.restrict hc (T.apply_maxCell hμ)) ∧
        v ∈ validFinalCandidates V' (T.maxCell hμ) := by
  intro hc
  let c := T.maxCell hμ
  let T' := T.restrict hc (T.apply_maxCell hμ)
  have hcast_snoc :
      ∀ s : Fin ((μ.erase c).card + 2),
        votingDiagramAt (Fin.snoc V' v ∘ Fin.cast hc.card_erase.symm)
            (s.cast (congrArg (· + 1) hc.card_erase)) =
          votingDiagramAt (Fin.snoc V' v) s := by
    intro s
    have hcnt :
        voteCountsAt (Fin.snoc V' v ∘ Fin.cast hc.card_erase.symm)
            (s.cast (congrArg (· + 1) hc.card_erase)) =
          voteCountsAt (Fin.snoc V' v) s := by
      induction s using Fin.induction with
      | zero =>
        rfl
      | succ r ihr =>
        have hr_eq :
            r.succ.cast (congrArg (· + 1) hc.card_erase) = (r.cast hc.card_erase).succ :=
          Fin.ext rfl
        have hrc_eq :
            (r.cast hc.card_erase).castSucc =
              r.castSucc.cast (congrArg (· + 1) hc.card_erase) :=
          Fin.ext rfl
        rw [hr_eq, voteCountsAt_succ, voteCountsAt_succ, hrc_eq, ihr]
        rfl
    ext d
    change d ∈ diagramCells (sortCountsDesc (voteCountsAt _ _)) ↔
      d ∈ diagramCells (sortCountsDesc (voteCountsAt _ _))
    rw [hcnt]
  rw [votingResolvesTo_iff_subdiagramAt, votingResolvesTo_iff_subdiagramAt]
  constructor
  · rintro ⟨hw, hsub⟩
    have hV' : ∀ s : Fin ((μ.erase c).card + 1), votingDiagramAt V' s = T'.subdiagramAt s := by
      intro s
      rw [subdiagramAt_restrict_maxCell hμ T s]
      have hs := hsub (s.cast hc.card_erase).castSucc
      have hsc :
          ((s.cast hc.card_erase).castSucc).cast (congrArg (· + 1) hw) =
            (s.castSucc).cast (congrArg (· + 1) hc.card_erase) :=
        Fin.ext rfl
      rw [hsc, hcast_snoc] at hs
      rw [← hs, votingDiagramAt_snoc_castSucc]
    have hV'_cast :
        ∀ s : Fin ((μ.erase c).card + 1),
          votingDiagramAt V' (s.cast (congrArg (· + 1) (rfl : (μ.erase c).card = _))) =
            T'.subdiagramAt s :=
      hV'
    have hresV' : VotingResolvesTo V' T' :=
      (votingResolvesTo_iff_subdiagramAt V' T').mpr ⟨rfl, hV'_cast⟩
    have hdiagV' : votingDiagram V' = μ.erase c := votingDiagram_eq_of_resolvesTo hresV'
    have hlast := hsub (Fin.last μ.card)
    have hlastc :
        (Fin.last μ.card).cast (congrArg (· + 1) hw) =
          (Fin.last ((μ.erase c).card + 1)).cast (congrArg (· + 1) hc.card_erase) :=
      Fin.ext hc.card_erase.symm
    rw [hlastc, hcast_snoc, StandardYoungTableau.subdiagramAt_last] at hlast
    change votingDiagram (Fin.snoc V' v) = μ at hlast
    obtain ⟨hadd1, hsnoc⟩ := votingDiagram_snoc V' v
    rw [hdiagV'] at hadd1 hsnoc
    have hadd_eq :
        (μ.erase c).addCell ((rankAbove (voteCounts V') v).val, voteCounts V' v) =
          (μ.erase c).addCell c :=
      hsnoc.symm.trans (hlast.trans hc.addCell_erase.symm)
    have hc_add : (μ.erase c).IsAddable c := hc.isAddable_erase
    have hcell_eq : ((rankAbove (voteCounts V') v).val, voteCounts V' v) = c := by
      have hmem :
          ((rankAbove (voteCounts V') v).val, voteCounts V' v) ∈ (μ.erase c).addCell c := by
        rw [← hadd_eq]
        exact YoungDiagram.mem_addCell_self _ _
      exact (hc_add.mem_addCell_iff.mp hmem).resolve_left hadd1.notMem
    exact ⟨⟨rfl, hV'_cast⟩, mem_validFinalCandidates.mpr (congrArg Prod.snd hcell_eq)⟩
  · rintro ⟨⟨hw', hV'⟩, hv⟩
    have hresV' : VotingResolvesTo V' T' :=
      (votingResolvesTo_iff_subdiagramAt V' T').mpr ⟨hw', hV'⟩
    have hdiagV' : votingDiagram V' = μ.erase c := votingDiagram_eq_of_resolvesTo hresV'
    have hv_eq : voteCounts V' v = c.2 := mem_validFinalCandidates.mp hv
    have hc1_lt_k : c.1 < k := by
      by_contra hge
      have hnot : v ∉ validFinalCandidates V' c := by
        have hcard0 : (validFinalPrefs k μ c).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro p hp
          have hp_ge := (mem_validFinalPrefs.mp hp).1
          have hp_lt := p.isLt
          omega
        have hcand0 : (validFinalCandidates V' c).card = 0 := by
          rw [card_validFinalCandidates_eq_validFinalPrefs hμ T hresV', hcard0]
        rw [Finset.card_eq_zero] at hcand0
        rw [hcand0]
        exact Finset.notMem_empty v
      exact hnot hv
    have hrank_eq : (rankAbove (voteCounts V') v).val = c.1 := by
      change (Finset.univ.filter fun d : Fin k ↦ voteCounts V' v < voteCounts V' d).card = c.1
      rw [hv_eq]
      rw [← countP_coe_ofFn_eq_card_filter (voteCounts V') (fun x ↦ c.2 < x),
        ← coe_ofFn_sortCountsDesc (voteCounts V'), ← votingEndState_def,
        countP_coe_ofFn_eq_card_filter (votingEndState V') (fun x ↦ c.2 < x)]
      have hfilt :
          (Finset.univ.filter fun i : Fin k ↦ c.2 < votingEndState V' i) =
            Finset.univ.filter fun i : Fin k ↦ i.val < c.1 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          votingEndState_eq_of_resolvesTo hresV' i]
        constructor
        · intro hgt
          by_contra hge
          have hc1_le : c.1 ≤ i.val := Nat.le_of_not_lt hge
          have hle_c1 : (μ.erase c).rowLen i.val ≤ (μ.erase c).rowLen c.1 :=
            (μ.erase c).rowLen_anti c.1 i.val hc1_le
          have hc1_len : (μ.erase c).rowLen c.1 = c.2 := hc.isAddable_erase.snd_eq_rowLen.symm
          dsimp only [c] at hgt hle_c1 hc1_len
          omega
        · intro hlt_i
          have hmem_i : (i.val, c.2) ∈ μ := μ.up_left_mem hlt_i.le le_rfl hc.mem
          have hne_i : (i.val, c.2) ≠ c := fun heq ↦ by
            have h1 := congrArg Prod.fst heq
            omega
          exact YoungDiagram.mem_iff_lt_rowLen.mp (hc.mem_erase_iff.mpr ⟨hmem_i, hne_i⟩)
      rw [hfilt]
      have hbij :
          (Finset.univ.filter fun i : Fin k ↦ i.val < c.1).card = (Finset.range c.1).card := by
        refine Finset.card_bij (fun i _ ↦ i.val)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦ ?_)
        have hr_lt : r < c.1 := Finset.mem_range.mp hr
        exact ⟨⟨r, hr_lt.trans hc1_lt_k⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_lt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    refine ⟨rfl, fun s ↦ ?_⟩
    let s' : Fin ((μ.erase c).card + 2) := s.cast (congrArg (· + 1) hc.card_erase.symm)
    have hs_eq :
        s.cast (congrArg (· + 1) (rfl : μ.card = μ.card)) =
          s'.cast (congrArg (· + 1) hc.card_erase) :=
      Fin.ext rfl
    have hs_back : s'.cast (congrArg (· + 1) hc.card_erase) = s :=
      Fin.ext rfl
    rw [hs_eq, hcast_snoc, ← hs_back]
    refine Fin.lastCases ?_ ?_ s'
    · rw [Fin.cast_last, StandardYoungTableau.subdiagramAt_last]
      change votingDiagram (Fin.snoc V' v) = μ
      rw [(votingDiagram_snoc V' v).2, hdiagV', hrank_eq, hv_eq]
      exact hc.addCell_erase
    · intro r
      have hr_id : r.cast (congrArg (· + 1) hw') = r := Fin.ext rfl
      rw [votingDiagramAt_snoc_castSucc, ← hr_id, hV' r, subdiagramAt_restrict_maxCell hμ T r]
      exact congrArg T.subdiagramAt (Fin.ext rfl)

private theorem sigma_subtype_eq {α β : Type} {Q : α → β → Prop}
    {x y : Sigma fun a : α ↦ { b : β // Q a b }}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨a₁, b₁, hb₁⟩
  rcases y with ⟨a₂, b₂, hb₂⟩
  dsimp only at h1 h2
  subst h1
  subst h2
  rfl

/-- Sigma-type corner decomposition of `votingFiber k T`: deleting `c = T.maxCell hμ` identifies
`votingFiber k T` with `(V' : votingFiber k T') × validFinalCandidates V' c`. -/
noncomputable def votingFiberCornerEquiv (k : ℕ) {μ : YoungDiagram} (hμ : 0 < μ.card)
    (T : StandardYoungTableau μ) :
    { V : Fin μ.card → Fin k // VotingResolvesTo V T } ≃
      Sigma fun V' :
        { V' : Fin (μ.erase (T.maxCell hμ)).card → Fin k //
            VotingResolvesTo V' (T.restrict (T.isCorner_maxCell hμ) (T.apply_maxCell hμ)) } ↦
          { v : Fin k // v ∈ validFinalCandidates V'.1 (T.maxCell hμ) } := by
  let hc := T.isCorner_maxCell hμ
  let eDom :
      ((Fin (μ.erase (T.maxCell hμ)).card → Fin k) × Fin k) ≃ (Fin μ.card → Fin k) :=
    (Equiv.prodComm _ _).trans
      ((Fin.snocEquiv fun _ ↦ Fin k).trans
        (Equiv.arrowCongr (finCongr hc.card_erase) (Equiv.refl (Fin k))))
  have heDom_apply :
      ∀ (V' : Fin (μ.erase (T.maxCell hμ)).card → Fin k) (v : Fin k),
        eDom (V', v) = Fin.snoc V' v ∘ Fin.cast hc.card_erase.symm :=
    fun _ _ ↦ funext fun _ ↦ rfl
  refine
    { toFun := fun V ↦
        let pair := eDom.symm V.1
        have hres : VotingResolvesTo (eDom pair) T := by
          rw [eDom.apply_symm_apply]
          exact V.2
        have hiff := (votingResolvesTo_snoc_iff hμ T pair.1 pair.2).mp (heDom_apply _ _ ▸ hres)
        ⟨⟨pair.1, hiff.1⟩, ⟨pair.2, hiff.2⟩⟩
      invFun := fun ⟨V', v⟩ ↦
        ⟨eDom (V'.1, v.1),
          heDom_apply V'.1 v.1 ▸ (votingResolvesTo_snoc_iff hμ T V'.1 v.1).mpr ⟨V'.2, v.2⟩⟩
      left_inv := fun V ↦ Subtype.ext (eDom.apply_symm_apply V.1)
      right_inv := fun ⟨V', v⟩ ↦ by
        have hsymm : eDom.symm (eDom (V'.1, v.1)) = (V'.1, v.1) :=
          eDom.symm_apply_apply (V'.1, v.1)
        refine sigma_subtype_eq ?_ ?_
        · exact Subtype.ext (congrArg Prod.fst hsymm)
        · exact congrArg Prod.snd hsymm }

/-- If `μ` has strictly more than `k` nonempty rows, no `k`-candidate voting sequence can resolve
to `T`. -/
theorem votingCount_eq_zero_of_lt_colLen_zero {k : ℕ} {μ : YoungDiagram}
    (T : StandardYoungTableau μ) (hgt : k < μ.colLen 0) :
    votingCount k T = 0 := by
  rw [votingCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro V hmem
  have hdiag : votingDiagram V = μ := votingDiagram_eq_of_resolvesTo (mem_votingFiber.mp hmem)
  have hle : (votingDiagram V).colLen 0 ≤ k := colLen_zero_votingDiagram_le V
  rw [hdiag] at hle
  omega

/-- **Voting Corner Recurrence (`\label{lem:voting_bounce}`, multiplicative form)**: deleting the
largest entry from `c = T.maxCell hμ` satisfies `#V(T) = β(c) · #V(T')`. -/
theorem votingCount_eq_bounceFactor_mul_restrict (k : ℕ) {μ : YoungDiagram} (hμ : 0 < μ.card)
    (T : StandardYoungTableau μ) :
    let hc := T.isCorner_maxCell hμ
    votingCount k T =
      bounceFactor k T (T.maxCell hμ) *
        votingCount k (T.restrict hc (T.apply_maxCell hμ)) := by
  classical
  intro hc
  let c := T.maxCell hμ
  let T' := T.restrict hc (T.apply_maxCell hμ)
  by_cases hrows' : (μ.erase c).colLen 0 ≤ k
  · have hcard_T :
        votingCount k T =
          Fintype.card { V : Fin μ.card → Fin k // VotingResolvesTo V T } := by
      rw [votingCount_def, ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun V ↦ mem_votingFiber)
    have hcard_T' :
        votingCount k T' =
          Fintype.card { V' : Fin (μ.erase c).card → Fin k // VotingResolvesTo V' T' } := by
      rw [votingCount_def, ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun V' ↦ mem_votingFiber)
    rw [hcard_T, Fintype.card_congr (votingFiberCornerEquiv k hμ T), Fintype.card_sigma]
    have hconst :
        ∀ V' : { V' : Fin (μ.erase c).card → Fin k // VotingResolvesTo V' T' },
          Fintype.card { v : Fin k // v ∈ validFinalCandidates V'.1 c } =
            bounceFactor k T c := by
      intro V'
      rw [Fintype.card_coe, card_validFinalCandidates_eq_validFinalPrefs hμ T V'.2,
        card_validFinalPrefs_eq_bounceFactor hμ T hrows']
    rw [Finset.sum_congr rfl fun V' _ ↦ hconst V', Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← hcard_T', mul_comm]
  · have hgt' : k < (μ.erase c).colLen 0 := Nat.lt_of_not_ge hrows'
    have hgt : k < μ.colLen 0 := by
      have hmem : (k, 0) ∈ μ.erase c := YoungDiagram.mem_iff_lt_colLen.mpr hgt'
      exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_of_mem_erase hmem)
    rw [votingCount_eq_zero_of_lt_colLen_zero T hgt,
      votingCount_eq_zero_of_lt_colLen_zero T' hgt', mul_zero]

/-- **Voting Tableau Product Formula**: `#V(T) = ∏_{c ∈ T} β(c)` for every standard Young tableau
`T`. -/
theorem votingCount_eq_prod_bounceFactor (k : ℕ) {μ : YoungDiagram}
    (T : StandardYoungTableau μ) :
    votingCount k T = ∏ c ∈ μ.cells, bounceFactor k T c := by
  obtain ⟨n, hn⟩ : ∃ n, μ.card = n := ⟨μ.card, rfl⟩
  induction n generalizing μ with
  | zero =>
    have hempty : μ.cells = ∅ := Finset.card_eq_zero.mp hn
    have hbot : μ = ⊥ := by
      ext c
      rw [hempty, YoungDiagram.cells_bot]
    subst hbot
    rw [votingCount_bot, YoungDiagram.cells_bot, Finset.prod_empty]
  | succ m ih =>
    have hμ : 0 < μ.card := by omega
    set c := T.maxCell hμ
    have hc : μ.IsCorner c := T.isCorner_maxCell hμ
    set T' := T.restrict hc (T.apply_maxCell hμ)
    have hcard' : (μ.erase c).card = m := by
      have hce := hc.card_erase
      omega
    rw [votingCount_eq_bounceFactor_mul_restrict k hμ T, ih T' hcard']
    have hprod_eq :
        ∏ d ∈ (μ.erase c).cells, bounceFactor k T' d =
          ∏ d ∈ μ.cells.erase c, bounceFactor k T d := by
      rw [hc.cells_erase]
      refine Finset.prod_congr rfl fun d hd ↦ ?_
      have hde : d ∈ μ.erase c := by
        rw [← YoungDiagram.mem_cells, hc.cells_erase]
        exact hd
      exact bounceFactor_restrict_eq hμ T hde
    rw [hprod_eq, Finset.mul_prod_erase μ.cells (bounceFactor k T) hc.mem]

/-- **Tableau-by-Tableau Equinumeracy**: for every standard Young tableau `T`
and any number of lanes/candidates `k`, the number of `k`-lane arrival sequences resolving to `T`
equals the number of `k`-candidate majority voting sequences resolving to `T`. -/
theorem arrivalCount_eq_votingCount (k : ℕ) {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    arrivalCount k T = votingCount k T := by
  rw [arrivalCount_eq_prod_bounceFactor, votingCount_eq_prod_bounceFactor]

/-- **Voting Corner Ratio (`\label{lem:voting_bounce}`, exact quotient form)**: when `μ.colLen 0 ≤
k` and `0 < μ.card`, `#V(T) / #V(T') = β(c)`. -/
theorem votingCount_div_restrict {k : ℕ} {μ : YoungDiagram} (hμ : 0 < μ.card)
    (T : StandardYoungTableau μ) (hrows : μ.colLen 0 ≤ k) :
    let hc := T.isCorner_maxCell hμ
    votingCount k T / votingCount k (T.restrict hc (T.apply_maxCell hμ)) =
      bounceFactor k T (T.maxCell hμ) := by
  intro hc
  rw [← arrivalCount_eq_votingCount, ← arrivalCount_eq_votingCount]
  exact arrivalCount_div_restrict hμ T hrows

/-- Explicit length-`n` statement of `\label{lem:equiv}`: for any `n, k : ℕ` and any standard Young
tableau `T` of shape `μ`, the `k`-lane arrival sequences of length `n` resolving to `T` are
equinumerous with the `k`-candidate voting sequences of length `n` resolving to `T`. -/
theorem card_arrivalResolvesTo_eq_card_votingResolvesTo (n k : ℕ) {μ : YoungDiagram}
    (T : StandardYoungTableau μ)
    [DecidablePred fun A : Fin n → Fin k ↦ ArrivalResolvesTo A T]
    [DecidablePred fun V : Fin n → Fin k ↦ VotingResolvesTo V T] :
    (Finset.univ.filter fun A : Fin n → Fin k ↦ ArrivalResolvesTo A T).card =
      (Finset.univ.filter fun V : Fin n → Fin k ↦ VotingResolvesTo V T).card := by
  by_cases hcard : μ.card = n
  · subst hcard
    have hA :
        (Finset.univ.filter fun A : Fin μ.card → Fin k ↦ ArrivalResolvesTo A T).card =
          arrivalCount k T := by
      rw [arrivalCount_def]
      refine congrArg Finset.card ?_
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_arrivalFiber]
    have hV :
        (Finset.univ.filter fun V : Fin μ.card → Fin k ↦ VotingResolvesTo V T).card =
          votingCount k T := by
      rw [votingCount_def]
      refine congrArg Finset.card ?_
      ext V
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_votingFiber]
    rw [hA, hV, arrivalCount_eq_votingCount]
  · have hA0 : (Finset.univ.filter fun A : Fin n → Fin k ↦ ArrivalResolvesTo A T).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro A hmem
      obtain ⟨hc, _⟩ := (arrivalResolvesTo_iff_subdiagramAt A T).mp (Finset.mem_filter.mp hmem).2
      exact hcard hc
    have hV0 : (Finset.univ.filter fun V : Fin n → Fin k ↦ VotingResolvesTo V T).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro V hmem
      obtain ⟨hc, _⟩ := (votingResolvesTo_iff_subdiagramAt V T).mp (Finset.mem_filter.mp hmem).2
      exact hcard hc
    rw [hA0, hV0]

/-! ### Concrete Verification of Example 3 (`111223333`) and Remark 7 (`#A(T) = #V(T)` vs Sets) -/

/-- The 9-vote 3-candidate voting sequence `V = 111223333` from Example 3 (`\label{ex:}` and Figure
3, `main.tex:346-433`), written in 0-indexed candidates as `![0, 0, 0, 1, 1, 2, 2, 2, 2]`. -/
def exampleVotingSeq : VotingSeq 9 3 :=
  ![0, 0, 0, 1, 1, 2, 2, 2, 2]

/-- Raw candidate vote counts `(3, 2, 4)` of `111223333` fail to be weakly decreasing, witnessing
why naive candidate-indexed rows do not form a Young diagram (`main.tex:347`). -/
theorem not_antitone_voteCounts_exampleVotingSeq :
    voteCounts exampleVotingSeq = ![3, 2, 4] ∧ ¬ Antitone (voteCounts exampleVotingSeq) := by
  have hcnt : voteCounts exampleVotingSeq = ![3, 2, 4] := by
    ext d
    rw [voteCounts_def, ← getD_voteCountsList]
    fin_cases d
    · decide
    · decide
    · decide
  refine ⟨hcnt, fun hanti ↦ ?_⟩
  have h12 : (1 : Fin 3) ≤ 2 := by decide
  have hle := hanti h12
  rw [hcnt] at hle
  have hv1 : (![3, 2, 4] : Fin 3 → ℕ) 1 = 2 := rfl
  have hv2 : (![3, 2, 4] : Fin 3 → ℕ) 2 = 4 := rfl
  rw [hv1, hv2] at hle
  omega

/-- Popularity-resolved end state of `111223333` is `(4, 3, 2)` (`main.tex:432`). -/
theorem votingEndState_exampleVotingSeq :
    votingEndState exampleVotingSeq = ![4, 3, 2] := by
  rw [votingEndState_def, not_antitone_voteCounts_exampleVotingSeq.1]
  ext i
  fin_cases i
  · decide
  · decide
  · decide

/-- Underlying Young diagram of shape `(4, 3, 2)` produced by `exampleVotingSeq`. -/
abbrev exampleVotingDiagram : YoungDiagram :=
  votingDiagram exampleVotingSeq

/-- Popularity-resolved standard Young tableau of `111223333` equals `{{1, 2, 3, 9}, {4, 5, 8},
{6, 7}}` (rightmost tableau in Figure 3, `main.tex:405`), verified on key entries including voters
8 and 9 promoted to rows 2 and 1. -/
theorem votingTableau_exampleVotingSeq_entries :
    ∃ (hc00 : (0, 0) ∈ exampleVotingDiagram)
      (hc03 : (0, 3) ∈ exampleVotingDiagram)
      (hc12 : (1, 2) ∈ exampleVotingDiagram)
      (hc21 : (2, 1) ∈ exampleVotingDiagram),
      (votingTableau exampleVotingSeq ⟨(0, 0), hc00⟩).val + 1 = 1 ∧
        (votingTableau exampleVotingSeq ⟨(0, 3), hc03⟩).val + 1 = 9 ∧
        (votingTableau exampleVotingSeq ⟨(1, 2), hc12⟩).val + 1 = 8 ∧
        (votingTableau exampleVotingSeq ⟨(2, 1), hc21⟩).val + 1 = 7 := by
  have hend := votingEndState_exampleVotingSeq
  have hmem_iff :
      ∀ c : ℕ × ℕ,
        c ∈ exampleVotingDiagram ↔
          ∃ i : Fin 3, c.1 = i.val ∧ c.2 < (![4, 3, 2] : Fin 3 → ℕ) i := by
    intro c
    rw [exampleVotingDiagram, votingDiagram_def, mem_diagramOfVec]
    simp only [hend]
  have hc00 : (0, 0) ∈ exampleVotingDiagram := (hmem_iff (0, 0)).mpr ⟨0, rfl, by decide⟩
  have hc03 : (0, 3) ∈ exampleVotingDiagram := (hmem_iff (0, 3)).mpr ⟨0, rfl, by decide⟩
  have hc12 : (1, 2) ∈ exampleVotingDiagram := (hmem_iff (1, 2)).mpr ⟨1, rfl, by decide⟩
  have hc21 : (2, 1) ∈ exampleVotingDiagram := (hmem_iff (2, 1)).mpr ⟨2, rfl, by decide⟩
  have hsub :
      ∀ s : Fin 10,
        votingDiagramAt exampleVotingSeq s =
          diagramOfVec
            (sortCountsDesc fun d : Fin 3 ↦
              (voteCountsList exampleVotingSeq s.val).getD d.val 0)
            (sortCountsDesc_antitone _) := by
    intro s
    ext c
    change c ∈ diagramCells (sortCountsDesc (voteCountsAt exampleVotingSeq s)) ↔
      c ∈ diagramCells (sortCountsDesc fun d : Fin 3 ↦
        (voteCountsList exampleVotingSeq s.val).getD d.val 0)
    have hfn :
        (fun d : Fin 3 ↦ (voteCountsList exampleVotingSeq s.val).getD d.val 0) =
          voteCountsAt exampleVotingSeq s := by
      ext d
      exact getD_voteCountsList exampleVotingSeq s d
    rw [hfn]
  have hval :
      ∀ (c : ℕ × ℕ) (hc : c ∈ exampleVotingDiagram),
        (votingTableau exampleVotingSeq ⟨c, hc⟩).val =
          (Finset.univ.filter fun i : Fin 9 ↦
            c ∉ diagramCells
              (sortCountsDesc fun d : Fin 3 ↦
                (voteCountsList exampleVotingSeq (i.val + 1)).getD d.val 0)).card := by
    intro c hc
    have hcard : exampleVotingDiagram.card = 9 := card_votingDiagram exampleVotingSeq
    rw [votingTableau, StandardYoungTableau.equivLatticeChain_symm_apply]
    refine Finset.card_bij (fun i _ ↦ i.cast hcard) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h))
      (fun j hj ↦ ?_)
    · have hi' := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem ↦ hi' ?_⟩
      rw [votingChain_apply]
      have hsucc_eq : i.succ.cast (congrArg (· + 1) hcard) = (i.cast hcard).succ := Fin.ext rfl
      rw [hsucc_eq, hsub ((i.cast hcard).succ), ← YoungDiagram.mem_cells]
      exact hmem
    · have hj' := (Finset.mem_filter.mp hj).2
      refine ⟨j.cast hcard.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem ↦ hj' ?_⟩,
        Fin.ext rfl⟩
      rw [votingChain_apply] at hmem
      have hcast_eq :
          ((j.cast hcard.symm).succ).cast (congrArg (· + 1) hcard) = j.succ := Fin.ext rfl
      rw [hcast_eq, hsub j.succ] at hmem
      exact hmem
  refine ⟨hc00, hc03, hc12, hc21, ?_, ?_, ?_, ?_⟩
  · rw [hval (0, 0) hc00]
    decide
  · rw [hval (0, 3) hc03]
    decide
  · rw [hval (1, 2) hc12]
    decide
  · rw [hval (2, 1) hc21]
    decide

/-- **Remark 7 (`main.tex:453-455`)**: while `arrivalCount 3 exampleShape311Tableau =
votingCount 3 exampleShape311Tableau = 12`, the actual sets of sequences `arrivalFiber` and
`votingFiber` resolving to `exampleShape311Tableau` are distinct (`12231` resolves to `T` as an
arrival sequence, whereas as a voting sequence its sorted tally is `(2, 2, 1) ≠ (3, 1, 1)`). -/
theorem arrivalFiber_ne_votingFiber_exampleShape311 :
    arrivalCount 3 exampleShape311Tableau = votingCount 3 exampleShape311Tableau ∧
      arrivalFiber 3 exampleShape311Tableau ≠ votingFiber 3 exampleShape311Tableau := by
  refine ⟨arrivalCount_eq_votingCount 3 exampleShape311Tableau, fun heq ↦ ?_⟩
  let hcard : exampleShape311Diagram.card = 5 := card_arrivalDiagram exampleShape311Rep
  let w : Fin exampleShape311Diagram.card → Fin 3 := (![0, 1, 1, 2, 0] : ArrivalSeq 5 3) ∘
    Fin.cast hcard
  have hw_arr : w ∈ arrivalFiber 3 exampleShape311Tableau := by
    rw [← exampleShape311Seqs_complete]
    simp only [List.mem_toFinset, List.mem_map]
    refine ⟨![0, 1, 1, 2, 0], by decide, rfl⟩
  have hw_vot : VotingResolvesTo w exampleShape311Tableau :=
    mem_votingFiber.mp (heq ▸ hw_arr)
  have hv_row0 := votingEndState_eq_of_resolvesTo hw_vot 0
  have ha_row0 : exampleShape311Diagram.rowLen (0 : Fin 3).val = 3 := by
    change (arrivalDiagram exampleShape311Rep).rowLen (0 : Fin 3).val = 3
    rw [rowLen_arrivalDiagram exampleShape311Rep 0, arrivalEndState_apply_eq_list]
    decide
  have hcnt_w : voteCounts w = voteCounts (![0, 1, 1, 2, 0] : VotingSeq 5 3) := by
    ext d
    rw [voteCounts_eq_card_filter, voteCounts_eq_card_filter]
    refine Finset.card_bij (fun s _ ↦ s.cast hcard) (fun s hs ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h))
      (fun t ht ↦ ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
    · refine ⟨t.cast hcard.symm, ?_, Fin.ext rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa only [w, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using
        (Finset.mem_filter.mp ht).2
  have hv_val0 : votingEndState w 0 = 2 := by
    rw [votingEndState_def, hcnt_w]
    have hc_base : voteCounts (![0, 1, 1, 2, 0] : VotingSeq 5 3) = ![2, 2, 1] := by
      ext d
      rw [voteCounts_def, ← getD_voteCountsList]
      fin_cases d
      · decide
      · decide
      · decide
    rw [hc_base]
    decide
  rw [ha_row0, hv_val0] at hv_row0
  omega

end Papers.arxiv_2607_26334
