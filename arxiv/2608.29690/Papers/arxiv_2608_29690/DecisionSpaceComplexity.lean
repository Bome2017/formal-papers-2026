module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roderich Wallrath, "Transformer-Based Flow Shop
Scheduling Using MILP-Generated Training Data", arXiv:2608.29690 (v1),
https://arxiv.org/abs/2608.29690v1. Original paper copyright (c) 2026 Roderich Wallrath, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Operation-Token Vocabulary and Combinatorial Decision-Space Complexity

Formalization of the global operation-token vocabulary and exact combinatorial decision-space
cardinalities from Sections 3.1, 4, and 4.2 of Roderich Wallrath, *Transformer-Based Flow Shop
Scheduling Using MILP-Generated Training Data* (`arXiv:2608.29690v1`).

## Main declarations

All declarations reside in the `Papers.arxiv_2608_29690` namespace:

- **Pool operation-token vocabulary**: `OpToken`, `poolVocab`, `poolVocabEquiv`, `card_poolVocab`,
  `card_poolVocab_bounds`, `card_poolVocab_study_benchmark`.
- **Remaining sequencing and worker-assignment space**: `RemainingSeqCompletion`,
  `EligibleSeqCompletion`, `seqSpaceCount`, `sum_remaining_ops_eq`, `seqSpaceCount_eq_of_sum_eq`,
  `card_remainingSeqCompletion`, `eligibleSeqCompletionEmbedding`,
  `card_eligibleSeqCompletion_le_seqSpaceCount`, `seqSpaceCount_zero`, `seqSpaceCount_const_self`,
  `seqSpaceCount_le_of_le`, `seqSpaceCount_study_first_machine_fixed`,
  `seqSpaceCount_study_first_machine_fixed_val`,
  `card_remainingSeqCompletion_study_first_machine_fixed`,
  `seqSpaceCount_study_first_machine_fixed_bounds`.
- **Joint job-selection and sequencing space**: `extJobSets`, `extJobSetsEquiv`, `card_extJobSets`,
  `card_extJobSets_pos`, `TotalCompletionSpace`, `totalSpaceCount`, `card_totalCompletionSpace`,
  `choose_sub_antitone`, `choose_study_job_selection_min`, `choose_study_job_selection_max`,
  `study_job_selection_factor_bounds`, `totalSpaceCount_study_full`,
  `totalSpaceCount_study_full_val`, `card_totalCompletionSpace_study_full`,
  `totalSpaceCount_study_full_bounds`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.29690v1`):
- Section 3.1 and Section 4: global pool vocabulary
  $\mathcal{V}$ and benchmark vocabulary cardinality $4 \cdot 38 = 152$.
- Section 4.2 (*Problem complexity*): remaining sequencing space $S_{\mathrm{seq}}$, joint
  job-selection and sequencing space $S_{\mathrm{total}}$, job-selection factor range $[1, 50388]$,
  and full training solution space $\binom{20}{8} (8!)^4 3^{32} \approx 6.17 \times 10^{38}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29690

/-! ### 1. Global operation-token vocabulary over the candidate job pool -/

section PoolVocabulary

/-- An operation token `(j, k, w)` over `N_pool` pool jobs, `M` machines, and `W` worker groups. -/
abbrev OpToken (N_pool M W : ℕ) : Type :=
  Fin N_pool × Fin M × Fin W

/-- Global vocabulary of distinct feasible `(job, machine, worker)` tokens over `Fin N_pool`,
`Fin M`, and per-job eligible worker-group sets `elig`. -/
def poolVocab (M : ℕ) {N_pool W : ℕ} (elig : Fin N_pool → Finset (Fin W)) :
    Finset (OpToken N_pool M W) :=
  Finset.univ.filter (fun tok ↦ tok.2.2 ∈ elig tok.1)

lemma poolVocab_def (M : ℕ) {N_pool W : ℕ} (elig : Fin N_pool → Finset (Fin W)) :
    poolVocab M elig = Finset.univ.filter (fun tok ↦ tok.2.2 ∈ elig tok.1) := rfl

@[simp, grind =]
lemma mem_poolVocab {M N_pool W : ℕ} {elig : Fin N_pool → Finset (Fin W)}
    {tok : OpToken N_pool M W} :
    tok ∈ poolVocab M elig ↔ tok.2.2 ∈ elig tok.1 := by
  simp [poolVocab]

/-- Equivalence between `poolVocab M elig` and `Fin M × Sigma (fun j ↦ elig j)`. -/
def poolVocabEquiv (M : ℕ) {N_pool W : ℕ} (elig : Fin N_pool → Finset (Fin W)) :
    poolVocab M elig ≃ Fin M × Sigma (fun j : Fin N_pool ↦ elig j) where
  toFun tok := (tok.1.2.1, ⟨tok.1.1, ⟨tok.1.2.2, mem_poolVocab.mp tok.2⟩⟩)
  invFun p := ⟨(p.2.1, p.1, p.2.2.1), mem_poolVocab.mpr p.2.2.2⟩
  left_inv tok := by ext <;> rfl
  right_inv p := by rcases p with ⟨m, ⟨j, ⟨w, hw⟩⟩⟩; rfl

@[simp]
lemma poolVocabEquiv_apply (M : ℕ) {N_pool W : ℕ} (elig : Fin N_pool → Finset (Fin W))
    (tok : poolVocab M elig) :
    poolVocabEquiv M elig tok =
      (tok.1.2.1, ⟨tok.1.1, ⟨tok.1.2.2, mem_poolVocab.mp tok.2⟩⟩) := rfl

@[simp]
lemma poolVocabEquiv_symm_apply_coe (M : ℕ) {N_pool W : ℕ} (elig : Fin N_pool → Finset (Fin W))
    (p : Fin M × Sigma (fun j : Fin N_pool ↦ elig j)) :
    ((poolVocabEquiv M elig).symm p : OpToken N_pool M W) = (p.2.1, p.1, p.2.2.1) := rfl

/-- The cardinality of `poolVocab M elig` equals `M * ∑ j, (elig j).card`. -/
theorem card_poolVocab (M : ℕ) {N_pool W : ℕ} (elig : Fin N_pool → Finset (Fin W)) :
    (poolVocab M elig).card = M * ∑ j : Fin N_pool, (elig j).card := by
  rw [← Fintype.card_coe, Fintype.card_congr (poolVocabEquiv M elig), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_sigma]
  simp [Fintype.card_coe]

/-- When every pool job has at least one eligible worker group, `(poolVocab M elig).card` lies
between `M * N_pool` and `M * N_pool * W`. -/
theorem card_poolVocab_bounds {M N_pool W : ℕ} {elig : Fin N_pool → Finset (Fin W)}
    (hpos : ∀ j : Fin N_pool, 1 ≤ (elig j).card) :
    M * N_pool ≤ (poolVocab M elig).card ∧ (poolVocab M elig).card ≤ M * N_pool * W := by
  rw [card_poolVocab]
  constructor
  · have hlow : N_pool ≤ ∑ j : Fin N_pool, (elig j).card := by
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N_pool))) (fun j _ ↦ hpos j)
    exact Nat.mul_le_mul_left M hlow
  · have hhigh : ∑ j : Fin N_pool, (elig j).card ≤ N_pool * W := by
      have hle : ∀ j ∈ (Finset.univ : Finset (Fin N_pool)), (elig j).card ≤ W := fun j _ ↦ by
        simpa using Finset.card_le_univ (elig j)
      simpa using Finset.sum_le_sum hle
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left M hhigh

/-- For `N_pool = 20`, `M = 4`, `W = 3`, and `38` eligible `(job, worker)` pairs, the vocabulary
has exact size `152`. -/
theorem card_poolVocab_study_benchmark {elig : Fin 20 → Finset (Fin 3)}
    (helig : ∑ j : Fin 20, (elig j).card = 38) :
    (poolVocab 4 elig).card = 152 := by
  rw [card_poolVocab, helig]

end PoolVocabulary

/-! ### 2. Remaining machine-sequencing and worker-assignment space -/

section RemainingSequencing

/-- Remaining completion carrier for `N` selected jobs across `M` machines with `W_card` worker
groups when `t m` operations are fixed on machine `m`: per-machine permutations of the `N - t m`
remaining jobs paired with worker assignments for each remaining slot. -/
abbrev RemainingSeqCompletion (N M W_card : ℕ) (t : Fin M → ℕ) : Type :=
  ((m : Fin M) → Equiv.Perm (Fin (N - t m))) ×
    ((m : Fin M) → Fin (N - t m) → Fin W_card)

/-- Eligibility-restricted remaining completion carrier when remaining slot `r` on machine `m`
must take a worker from `eligSlot m r`. -/
abbrev EligibleSeqCompletion (N M W_card : ℕ) (t : Fin M → ℕ)
    (eligSlot : (m : Fin M) → Fin (N - t m) → Finset (Fin W_card)) : Type :=
  ((m : Fin M) → Equiv.Perm (Fin (N - t m))) ×
    ((m : Fin M) → (r : Fin (N - t m)) → eligSlot m r)

/-- Combinatorial count `(∏ m, (N - t m)!) * W_card ^ (M * N - ∑ m, t m)` of remaining machine
sequences and unconstrained worker assignments. -/
def seqSpaceCount (N M W_card : ℕ) (t : Fin M → ℕ) : ℕ :=
  (∏ m : Fin M, Nat.factorial (N - t m)) * W_card ^ (M * N - ∑ m : Fin M, t m)

lemma seqSpaceCount_def (N M W_card : ℕ) (t : Fin M → ℕ) :
    seqSpaceCount N M W_card t =
      (∏ m : Fin M, Nat.factorial (N - t m)) * W_card ^ (M * N - ∑ m : Fin M, t m) := rfl

/-- When `t m ≤ N` for every machine `m`, the total number of remaining operations across all `M`
machines equals `M * N - ∑ m, t m`. -/
theorem sum_remaining_ops_eq {N M : ℕ} {t : Fin M → ℕ} (ht : ∀ m : Fin M, t m ≤ N) :
    ∑ m : Fin M, (N - t m) = M * N - ∑ m : Fin M, t m := by
  have hadd : ∑ m : Fin M, (N - t m) + ∑ m : Fin M, t m = M * N := by
    rw [← Finset.sum_add_distrib]
    have hpoint : ∀ m ∈ (Finset.univ : Finset (Fin M)), N - t m + t m = N := fun m _ ↦
      Nat.sub_add_cancel (ht m)
    simpa using Finset.sum_congr rfl hpoint
  omega

/-- When the per-machine prefix counts sum to `t_p`, `seqSpaceCount` equals
`(∏ m, (N - t m)!) * W_card ^ (M * N - t_p)`. -/
theorem seqSpaceCount_eq_of_sum_eq {N M W_card t_p : ℕ} {t : Fin M → ℕ}
    (htp : ∑ m : Fin M, t m = t_p) :
    seqSpaceCount N M W_card t =
      (∏ m : Fin M, Nat.factorial (N - t m)) * W_card ^ (M * N - t_p) := by
  rw [seqSpaceCount_def, htp]

/-- Exact cardinality of `RemainingSeqCompletion N M W_card t` when `∀ m, t m ≤ N`. -/
theorem card_remainingSeqCompletion {N M W_card : ℕ} {t : Fin M → ℕ}
    (ht : ∀ m : Fin M, t m ≤ N) :
    Fintype.card (RemainingSeqCompletion N M W_card t) = seqSpaceCount N M W_card t := by
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, seqSpaceCount_def,
    ← sum_remaining_ops_eq ht, ← Finset.prod_pow_eq_pow_sum]
  congr 1 <;> refine Finset.prod_congr rfl fun m _ ↦ ?_
  · rw [Fintype.card_perm, Fintype.card_fin]
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Canonical injection from eligibility-restricted remaining completions into
`RemainingSeqCompletion N M W_card t`. -/
def eligibleSeqCompletionEmbedding (N M W_card : ℕ) (t : Fin M → ℕ)
    (eligSlot : (m : Fin M) → Fin (N - t m) → Finset (Fin W_card)) :
    EligibleSeqCompletion N M W_card t eligSlot ↪ RemainingSeqCompletion N M W_card t where
  toFun c := (c.1, fun m r ↦ (c.2 m r).1)
  inj' := by
    rintro ⟨σ₁, w₁⟩ ⟨σ₂, w₂⟩ h
    injection h with hσ hw
    subst hσ
    congr
    funext m r
    exact Subtype.ext (congr_fun (congr_fun hw m) r)

@[simp]
lemma eligibleSeqCompletionEmbedding_apply (N M W_card : ℕ) (t : Fin M → ℕ)
    (eligSlot : (m : Fin M) → Fin (N - t m) → Finset (Fin W_card))
    (c : EligibleSeqCompletion N M W_card t eligSlot) :
    eligibleSeqCompletionEmbedding N M W_card t eligSlot c =
      (c.1, fun m r ↦ (c.2 m r).1) := rfl

/-- Under arbitrary per-slot worker-eligibility subsets of `Fin W_card`, the number of feasible
remaining completions is at most `seqSpaceCount N M W_card t`. -/
theorem card_eligibleSeqCompletion_le_seqSpaceCount {N M W_card : ℕ} {t : Fin M → ℕ}
    (eligSlot : (m : Fin M) → Fin (N - t m) → Finset (Fin W_card))
    (ht : ∀ m : Fin M, t m ≤ N) :
    Fintype.card (EligibleSeqCompletion N M W_card t eligSlot) ≤
      seqSpaceCount N M W_card t := by
  rw [← card_remainingSeqCompletion ht]
  exact Fintype.card_le_of_embedding (eligibleSeqCompletionEmbedding N M W_card t eligSlot)

@[simp, grind =]
theorem seqSpaceCount_zero (N M W_card : ℕ) :
    seqSpaceCount N M W_card 0 = (Nat.factorial N) ^ M * W_card ^ (M * N) := by
  simp [seqSpaceCount]

@[simp, grind =]
theorem seqSpaceCount_const_self (N M W_card : ℕ) :
    seqSpaceCount N M W_card (fun _ ↦ N) = 1 := by
  simp [seqSpaceCount]

/-- Antitonicity of `seqSpaceCount` in the per-machine prefix counts `t` when `0 < W_card`. -/
theorem seqSpaceCount_le_of_le {N M W_card : ℕ} {t₁ t₂ : Fin M → ℕ}
    (hW : 0 < W_card) (ht₁₂ : ∀ m, t₁ m ≤ t₂ m) (ht₂ : ∀ m, t₂ m ≤ N) :
    seqSpaceCount N M W_card t₂ ≤ seqSpaceCount N M W_card t₁ := by
  rw [seqSpaceCount_def, seqSpaceCount_def]
  refine Nat.mul_le_mul ?_ ?_
  · refine Finset.prod_le_prod fun m _ ↦ Nat.factorial_le ?_
    have h₁ := ht₁₂ m; have h₂ := ht₂ m; omega
  · refine Nat.pow_le_pow_right hW ?_
    have hsum : ∑ m : Fin M, t₁ m ≤ ∑ m : Fin M, t₂ m := Finset.sum_le_sum fun m _ ↦ ht₁₂ m
    omega

/-- Factored formula `(8!) ^ 3 * 3 ^ 24` for `seqSpaceCount 8 4 3 ![8, 0, 0, 0]`. -/
theorem seqSpaceCount_study_first_machine_fixed :
    seqSpaceCount 8 4 3 ![8, 0, 0, 0] = (Nat.factorial 8) ^ 3 * 3 ^ 24 := by
  rw [seqSpaceCount_def, Fin.prod_univ_four, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.sub_self,
    Nat.sub_zero, Nat.factorial_zero, one_mul, add_zero]
  ring

/-- Exact integer evaluation of `seqSpaceCount 8 4 3 ![8, 0, 0, 0]`. -/
theorem seqSpaceCount_study_first_machine_fixed_val :
    seqSpaceCount 8 4 3 ![8, 0, 0, 0] = 18512781851614145937408000 := by
  rw [seqSpaceCount_study_first_machine_fixed]
  norm_num [Nat.factorial]

/-- Exact cardinality of `RemainingSeqCompletion 8 4 3 ![8, 0, 0, 0]`. -/
theorem card_remainingSeqCompletion_study_first_machine_fixed :
    Fintype.card (RemainingSeqCompletion 8 4 3 ![8, 0, 0, 0]) =
      18512781851614145937408000 := by
  have ht : ∀ m : Fin 4, (![8, 0, 0, 0] : Fin 4 → ℕ) m ≤ 8 := by
    intro m
    fin_cases m <;> simp
  rw [card_remainingSeqCompletion ht, seqSpaceCount_study_first_machine_fixed_val]

/-- Two-sided scientific bounds on `seqSpaceCount 8 4 3 ![8, 0, 0, 0]` (`≈ 1.85 × 10 ^ 25`). -/
theorem seqSpaceCount_study_first_machine_fixed_bounds :
    184 * 10 ^ 23 < seqSpaceCount 8 4 3 ![8, 0, 0, 0] ∧
      185 * 10 ^ 23 < seqSpaceCount 8 4 3 ![8, 0, 0, 0] ∧
      seqSpaceCount 8 4 3 ![8, 0, 0, 0] < 186 * 10 ^ 23 ∧
      1845 * 10 ^ 22 < seqSpaceCount 8 4 3 ![8, 0, 0, 0] ∧
      seqSpaceCount 8 4 3 ![8, 0, 0, 0] < 1855 * 10 ^ 22 := by
  rw [seqSpaceCount_study_first_machine_fixed_val]
  norm_num

end RemainingSequencing

/-! ### 3. Joint job-selection and sequencing decision space -/

section JointDecisionSpace

/-- Family of `N`-element job subsets of `Fin N_pool` extending a prefix job set `J_pre`. -/
def extJobSets {N_pool : ℕ} (J_pre : Finset (Fin N_pool)) (N : ℕ) :
    Finset (Finset (Fin N_pool)) :=
  (Finset.univ.powersetCard N).filter (fun S ↦ J_pre ⊆ S)

lemma extJobSets_def {N_pool : ℕ} (J_pre : Finset (Fin N_pool)) (N : ℕ) :
    extJobSets J_pre N = (Finset.univ.powersetCard N).filter (fun S ↦ J_pre ⊆ S) := rfl

@[simp, grind =]
lemma mem_extJobSets {N_pool : ℕ} {J_pre S : Finset (Fin N_pool)} {N : ℕ} :
    S ∈ extJobSets J_pre N ↔ S.card = N ∧ J_pre ⊆ S := by
  simp [extJobSets, Finset.mem_powersetCard]

@[simp, grind =]
lemma extJobSets_empty (N_pool N : ℕ) :
    extJobSets (∅ : Finset (Fin N_pool)) N =
      (Finset.univ : Finset (Fin N_pool)).powersetCard N := by
  ext S; simp

/-- Explicit bijection between `extJobSets J_pre N` (`J_pre.card ≤ N`) and
`(Finset.univ \ J_pre).powersetCard (N - J_pre.card)` via `S ↦ S \ J_pre` and `T ↦ J_pre ∪ T`. -/
def extJobSetsEquiv {N_pool : ℕ} (J_pre : Finset (Fin N_pool)) {N : ℕ}
    (hpre : J_pre.card ≤ N) :
    extJobSets J_pre N ≃
      (Finset.univ \ J_pre : Finset (Fin N_pool)).powersetCard (N - J_pre.card) where
  toFun S :=
    ⟨S.1 \ J_pre, by
      obtain ⟨hcard, hsub⟩ := mem_extJobSets.mp S.2
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S.1) (Finset.Subset.refl _), ?_⟩
      rw [Finset.card_sdiff_of_subset hsub, hcard]⟩
  invFun T :=
    ⟨J_pre ∪ T.1, by
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp T.2
      have hdisj : Disjoint J_pre T.1 := Disjoint.mono_right hsub disjoint_sdiff_self_right
      rw [mem_extJobSets]
      refine ⟨?_, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hcard, Nat.add_sub_of_le hpre]⟩
  left_inv S := by
    obtain ⟨_, hsub⟩ := mem_extJobSets.mp S.2
    ext a
    exact Finset.ext_iff.mp (Finset.union_sdiff_of_subset hsub) a
  right_inv T := by
    obtain ⟨hsub, _⟩ := Finset.mem_powersetCard.mp T.2
    have hdisj : Disjoint J_pre T.1 := Disjoint.mono_right hsub disjoint_sdiff_self_right
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨ha, hnot⟩ ↦ ha.resolve_left hnot,
      fun ha ↦ ⟨Or.inr ha, Finset.disjoint_right.mp hdisj ha⟩⟩

@[simp]
lemma extJobSetsEquiv_apply_coe {N_pool : ℕ} (J_pre : Finset (Fin N_pool)) {N : ℕ}
    (hpre : J_pre.card ≤ N) (S : extJobSets J_pre N) :
    ((extJobSetsEquiv J_pre hpre S :
        (Finset.univ \ J_pre : Finset (Fin N_pool)).powersetCard (N - J_pre.card)) :
      Finset (Fin N_pool)) = S.1 \ J_pre := rfl

@[simp]
lemma extJobSetsEquiv_symm_apply_coe {N_pool : ℕ} (J_pre : Finset (Fin N_pool)) {N : ℕ}
    (hpre : J_pre.card ≤ N)
    (T : (Finset.univ \ J_pre : Finset (Fin N_pool)).powersetCard (N - J_pre.card)) :
    ((extJobSetsEquiv J_pre hpre).symm T : Finset (Fin N_pool)) = J_pre ∪ T.1 := rfl

/-- Exact cardinality `(extJobSets J_pre N).card =
Nat.choose (N_pool - J_pre.card) (N - J_pre.card)` when `J_pre.card ≤ N`. -/
theorem card_extJobSets {N_pool N : ℕ} (J_pre : Finset (Fin N_pool))
    (hpre : J_pre.card ≤ N) :
    (extJobSets J_pre N).card = Nat.choose (N_pool - J_pre.card) (N - J_pre.card) := by
  rw [← Fintype.card_coe, Fintype.card_congr (extJobSetsEquiv J_pre hpre),
    Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ J_pre), Finset.card_univ, Fintype.card_fin]

/-- Non-vacuity of `extJobSets J_pre N` whenever `J_pre.card ≤ N` and `N ≤ N_pool`. -/
theorem card_extJobSets_pos {N_pool N : ℕ} (J_pre : Finset (Fin N_pool))
    (hpre : J_pre.card ≤ N) (hN : N ≤ N_pool) :
    0 < (extJobSets J_pre N).card := by
  rw [card_extJobSets J_pre hpre]
  exact Nat.choose_pos (Nat.sub_le_sub_right hN J_pre.card)

/-- Joint completion carrier combining an `N`-job extension of `J_pre` with a remaining
machine-sequencing and worker-assignment completion. -/
abbrev TotalCompletionSpace {N_pool : ℕ} (J_pre : Finset (Fin N_pool))
    (N M W_card : ℕ) (t : Fin M → ℕ) : Type :=
  extJobSets J_pre N × RemainingSeqCompletion N M W_card t

/-- Total joint decision-space count `Nat.choose (N_pool - n_pre) (N - n_pre) * seqSpaceCount`. -/
def totalSpaceCount (N_pool N M W_card n_pre : ℕ) (t : Fin M → ℕ) : ℕ :=
  Nat.choose (N_pool - n_pre) (N - n_pre) * seqSpaceCount N M W_card t

lemma totalSpaceCount_def (N_pool N M W_card n_pre : ℕ) (t : Fin M → ℕ) :
    totalSpaceCount N_pool N M W_card n_pre t =
      Nat.choose (N_pool - n_pre) (N - n_pre) * seqSpaceCount N M W_card t := rfl

/-- Exact cardinality of `TotalCompletionSpace J_pre N M W_card t` when `J_pre.card ≤ N` and
`∀ m, t m ≤ N`. -/
theorem card_totalCompletionSpace {N_pool N M W_card : ℕ} (J_pre : Finset (Fin N_pool))
    {t : Fin M → ℕ} (hpre : J_pre.card ≤ N) (ht : ∀ m : Fin M, t m ≤ N) :
    Fintype.card (TotalCompletionSpace J_pre N M W_card t) =
      totalSpaceCount N_pool N M W_card J_pre.card t := by
  rw [Fintype.card_prod, Fintype.card_coe, card_extJobSets J_pre hpre,
    card_remainingSeqCompletion ht, totalSpaceCount_def]

@[simp, grind =]
theorem totalSpaceCount_zero_zero (N_pool N M W_card : ℕ) :
    totalSpaceCount N_pool N M W_card 0 0 =
      Nat.choose N_pool N * ((Nat.factorial N) ^ M * W_card ^ (M * N)) := by
  simp [totalSpaceCount]

@[simp, grind =]
theorem totalSpaceCount_self_n_pre {N_pool N M W_card : ℕ} (t : Fin M → ℕ) :
    totalSpaceCount N_pool N M W_card N t = seqSpaceCount N M W_card t := by
  simp [totalSpaceCount]

/-- Antitonicity of `Nat.choose (N_pool - n) (N - n)` for `n₁ ≤ n₂ ≤ N` and `n₂ ≤ N_pool`. -/
theorem choose_sub_antitone {N_pool N n₁ n₂ : ℕ}
    (hn₁₂ : n₁ ≤ n₂) (hn₂ : n₂ ≤ N) (hpool : n₂ ≤ N_pool) :
    Nat.choose (N_pool - n₂) (N - n₂) ≤ Nat.choose (N_pool - n₁) (N - n₁) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn₁₂
  clear hn₁₂
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep :
        Nat.choose (N_pool - (n₁ + (d + 1))) (N - (n₁ + (d + 1))) ≤
          Nat.choose (N_pool - (n₁ + d)) (N - (n₁ + d)) := by
      have hA : N_pool - (n₁ + d) = N_pool - (n₁ + (d + 1)) + 1 := by omega
      have hB : N - (n₁ + d) = N - (n₁ + (d + 1)) + 1 := by omega
      rw [hA, hB, Nat.choose_succ_succ]
      exact Nat.le_add_right _ _
    exact le_trans hstep (ih (by omega) (by omega))

/-- Minimum job-selection factor `Nat.choose (20 - 8) (8 - 8) = 1` when `n_pre = 8`. -/
theorem choose_study_job_selection_min : Nat.choose (20 - 8) (8 - 8) = 1 := by decide

/-- Maximum non-empty-prefix job-selection factor `Nat.choose (20 - 1) (8 - 1) = 50388`. -/
theorem choose_study_job_selection_max : Nat.choose (20 - 1) (8 - 1) = 50388 := by decide

/-- For `(N_pool, N) = (20, 8)` and `1 ≤ n_pre ≤ 8`, the job-selection factor lies in
`[1, 50388]`. -/
theorem study_job_selection_factor_bounds {n_pre : ℕ} (hlow : 1 ≤ n_pre) (hhigh : n_pre ≤ 8) :
    1 ≤ Nat.choose (20 - n_pre) (8 - n_pre) ∧
      Nat.choose (20 - n_pre) (8 - n_pre) ≤ 50388 := by
  refine ⟨?_, ?_⟩
  · rw [← choose_study_job_selection_min]
    exact choose_sub_antitone hhigh le_rfl (by omega)
  · rw [← choose_study_job_selection_max]
    exact choose_sub_antitone hlow hhigh (by omega)

/-- Factored formula `Nat.choose 20 8 * (8!) ^ 4 * 3 ^ 32` for `totalSpaceCount 20 8 4 3 0 0`. -/
theorem totalSpaceCount_study_full :
    totalSpaceCount 20 8 4 3 0 0 = Nat.choose 20 8 * (Nat.factorial 8) ^ 4 * 3 ^ 32 := by
  rw [totalSpaceCount_zero_zero, Nat.mul_assoc]

/-- Exact integer evaluation of the full training solution space `totalSpaceCount 20 8 4 3 0 0`. -/
theorem totalSpaceCount_study_full_val :
    totalSpaceCount 20 8 4 3 0 0 = 616920744663483669806229902013235200000 := by
  have hch : Nat.choose 20 8 = 125970 := by decide
  rw [totalSpaceCount_study_full, hch]
  norm_num [Nat.factorial]

/-- Exact cardinality of `TotalCompletionSpace (∅ : Finset (Fin 20)) 8 4 3 0`. -/
theorem card_totalCompletionSpace_study_full :
    Fintype.card (TotalCompletionSpace (∅ : Finset (Fin 20)) 8 4 3 0) =
      616920744663483669806229902013235200000 := by
  have hpre : (∅ : Finset (Fin 20)).card ≤ 8 := by simp
  rw [card_totalCompletionSpace (t := (0 : Fin 4 → ℕ)) ∅ hpre (fun _ ↦ Nat.zero_le 8),
    Finset.card_empty, totalSpaceCount_study_full_val]

/-- Two-sided scientific bounds on `totalSpaceCount 20 8 4 3 0 0` (`≈ 6.17 × 10 ^ 38`), together
with `40000 * 10 ^ 33 < totalSpaceCount 20 8 4 3 0 0`. -/
theorem totalSpaceCount_study_full_bounds :
    616 * 10 ^ 36 < totalSpaceCount 20 8 4 3 0 0 ∧
      totalSpaceCount 20 8 4 3 0 0 < 617 * 10 ^ 36 ∧
      totalSpaceCount 20 8 4 3 0 0 < 618 * 10 ^ 36 ∧
      6165 * 10 ^ 35 < totalSpaceCount 20 8 4 3 0 0 ∧
      totalSpaceCount 20 8 4 3 0 0 < 6175 * 10 ^ 35 ∧
      40000 * 10 ^ 33 < totalSpaceCount 20 8 4 3 0 0 := by
  rw [totalSpaceCount_study_full_val]
  norm_num

end JointDecisionSpace

end Papers.arxiv_2608_29690
