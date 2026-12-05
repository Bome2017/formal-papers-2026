module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Martínez, Iker Malaina,
   "Wythoff-Fibonacci Sequences and a Perturbed Greedy Almost-involution",
   arXiv:2607.00814 (v1, 2026-07-01), https://arxiv.org/abs/2607.00814v1. Original paper
   copyright (c) 2026 Luis Martínez, Iker Malaina, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
   of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00814.WythoffFibPartition

/-!
# Perturbed Greedy Sequence Definitions and Initial Values

This module formalizes the perturbed greedy sequence $q^\star_j$, its excluded sets $U^\star_j$,
$W^\star_j$, $S^\star_j$, its auxiliary bounds $M^\star(j)$, $m^\star(j)$, $n^\star(j)$, the
initial values $L(0), \dots, L(5)$ (and verification $q^\star_j = L(j)$ for $0 \le j \le 5$), and
the three-way partition sequences $f^\star, g^\star, h^\star$ and sets
$T^\star_1, T^\star_2, T^\star_3$ from Section 3 of Martínez and Malaina (`arXiv:2607.00814v1`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_00814.perturbedGreedySeq`,
  `Papers.arxiv_2607_00814.perturbedGreedyPrefixSet`,
  `Papers.arxiv_2607_00814.perturbedGreedyShiftSet`,
  `Papers.arxiv_2607_00814.perturbedGreedyExcludedSet`,
  `Papers.arxiv_2607_00814.perturbedGreedySeq_eq_iff`,
  `Papers.arxiv_2607_00814.perturbedGreedySeq_eq_sInf`: the perturbed greedy sequence $q^\star_j$
  ($q^\star_0 = 0$, $q^\star_1 = 3$, and
  $q^\star_j = \mathrm{mex}(S^\star_j \cap \mathbb{Z}_{\ge 0})$ for $j \ge 2$) along with
  $U^\star_j$, $W^\star_j$, $S^\star_j$, and guarded `sInf` characterization.
* `Papers.arxiv_2607_00814.perturbedGreedyUpperBound`,
  `Papers.arxiv_2607_00814.perturbedGreedyLowerBound`,
  `Papers.arxiv_2607_00814.perturbedGreedyPrefixLimit`,
  `Papers.arxiv_2607_00814.isGreatest_perturbedGreedyPrefixLimit`: the auxiliary bounds
  $M^\star(j) = \mathrm{LWF}(j)$, $m^\star(j) = M^\star(j) - j + 1$, and
  $n^\star(j) = \max\{k \mid \{0, \dots, k\} \subseteq U^\star_j\}$.
* `Papers.arxiv_2607_00814.perturbedGreedyInitial`,
  `Papers.arxiv_2607_00814.perturbedGreedySeq_le_five`: initial values $L(0), \dots, L(5)$ and
  verification that $q^\star_j = L(j)$ for $0 \le j \le 5$.
* `Papers.arxiv_2607_00814.partitionSeqOne`, `Papers.arxiv_2607_00814.partitionSeqTwo`,
  `Papers.arxiv_2607_00814.partitionSeqThree`, `Papers.arxiv_2607_00814.partitionSetOne`,
  `Papers.arxiv_2607_00814.partitionSetTwo`, `Papers.arxiv_2607_00814.partitionSetThree`,
  `Papers.arxiv_2607_00814.partitionSets_small_values`: the three sequences
  $f^\star, g^\star, h^\star$ and their positive ranges $T^\star_1, T^\star_2, T^\star_3$.

## Source correspondence

* Section 3 definition of $q^\star_j$, $U^\star_j$, $W^\star_j$, $S^\star_j$
  (`paper.tex`, lines 157–160):
  `Papers.arxiv_2607_00814.perturbedGreedySeq`,
  `Papers.arxiv_2607_00814.perturbedGreedyPrefixSet`,
  `Papers.arxiv_2607_00814.perturbedGreedyShiftSet`,
  `Papers.arxiv_2607_00814.perturbedGreedyExcludedSet`,
  `Papers.arxiv_2607_00814.perturbedGreedySeq_eq_sInf`.
* Auxiliary notations and partition sets (`paper.tex`, lines
  170–180): `Papers.arxiv_2607_00814.perturbedGreedyUpperBound`,
  `Papers.arxiv_2607_00814.perturbedGreedyLowerBound`,
  `Papers.arxiv_2607_00814.perturbedGreedyPrefixLimit`,
  `Papers.arxiv_2607_00814.isGreatest_perturbedGreedyPrefixLimit`,
  `Papers.arxiv_2607_00814.perturbedGreedyInitial`,
  `Papers.arxiv_2607_00814.partitionSeqOne`, `Papers.arxiv_2607_00814.partitionSeqTwo`,
  `Papers.arxiv_2607_00814.partitionSeqThree`, `Papers.arxiv_2607_00814.partitionSetOne`,
  `Papers.arxiv_2607_00814.partitionSetTwo`, `Papers.arxiv_2607_00814.partitionSetThree`,
  `Papers.arxiv_2607_00814.partitionSets_small_values`.
* Theorem 3.1 initial values (`\label{propqsj}`, `paper.tex`,
  lines 182 and 238–239): `Papers.arxiv_2607_00814.perturbedGreedySeq_le_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_00814

/-!
## Perturbed greedy sequence and auxiliary definitions
-/

section Definitions

/-- Strong-recursive definition of $q^\star_j$: $q^\star_0 = 0$, $q^\star_1 = 3$, and for
$j \ge 2$, $q^\star_j = \mathrm{mex}_1(S^\star_j \cap \mathbb{Z}_{\ge 0})$. -/
def perturbedGreedySeq (j : ℕ) : ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf (fun n rec ↦
    if n = 0 then 0
    else if n = 1 then 3
    else
      let U : Finset ℕ := (Finset.range n).attach.image fun k ↦ rec k.1 (Finset.mem_range.1 k.2)
      let W : Finset ℤ :=
        (Finset.range n).attach.image fun k ↦
          (rec k.1 (Finset.mem_range.1 k.2) : ℤ) - (k.1 : ℤ) + (n : ℤ)
      Nat.mexGap 1 (U ∪ ((W.filter (0 ≤ ·)).image Int.toNat))) j

private lemma mem_image_toNat_filter_nonneg_iff {S : Finset ℤ} {x : ℕ} :
    x ∈ (S.filter (0 ≤ ·)).image Int.toNat ↔ (x : ℤ) ∈ S := by
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
    rwa [Int.toNat_of_nonneg hz0]
  · intro hx
    exact ⟨(x : ℤ), ⟨hx, Int.natCast_nonneg x⟩, Int.toNat_natCast x⟩

/-- Exact unfolding equation for `perturbedGreedySeq`. -/
theorem perturbedGreedySeq_eq (j : ℕ) :
    perturbedGreedySeq j =
      if j = 0 then 0
      else if j = 1 then 3
      else
        Nat.mexGap 1
          (((Finset.range j).image perturbedGreedySeq) ∪
            ((((Finset.range j).image fun k : ℕ ↦
              (perturbedGreedySeq k : ℤ) - (k : ℤ) + (j : ℤ)).filter (0 ≤ ·)).image
              Int.toNat)) := by
  rw [perturbedGreedySeq, WellFounded.fix_eq]
  dsimp only
  split_ifs with h0 h1
  · rfl
  · rfl
  · refine congrArg (Nat.mexGap 1) ?_
    congr 1
    · ext x
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
    · refine congrArg (Finset.image Int.toNat) (congrArg (Finset.filter _) ?_)
      ext z
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

@[simp, grind =]
theorem perturbedGreedySeq_zero : perturbedGreedySeq 0 = 0 := by
  rw [perturbedGreedySeq_eq]; simp

@[simp, grind =]
theorem perturbedGreedySeq_one : perturbedGreedySeq 1 = 3 := by
  rw [perturbedGreedySeq_eq]; simp

/-- Unfolding of $q^\star_j$ as $\mathrm{mex}_1$ for $j \ge 2$. -/
theorem perturbedGreedySeq_eq_mex {j : ℕ} (hj : 2 ≤ j) :
    perturbedGreedySeq j =
      Nat.mexGap 1
        (((Finset.range j).image perturbedGreedySeq) ∪
          ((((Finset.range j).image fun k : ℕ ↦
            (perturbedGreedySeq k : ℤ) - (k : ℤ) + (j : ℤ)).filter (0 ≤ ·)).image
            Int.toNat)) := by
  rw [perturbedGreedySeq_eq, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The prefix value set $U^\star_j = \{q^\star_k \mid 0 \le k < j\} \subseteq \mathbb{Z}$. -/
def perturbedGreedyPrefixSet (j : ℕ) : Set ℤ :=
  {z | ∃ k < j, (perturbedGreedySeq k : ℤ) = z}

/-- Definitional unfolding of `perturbedGreedyPrefixSet`. -/
theorem perturbedGreedyPrefixSet_def (j : ℕ) :
    perturbedGreedyPrefixSet j = {z | ∃ k < j, (perturbedGreedySeq k : ℤ) = z} := by
  rfl

@[simp, grind =]
theorem mem_perturbedGreedyPrefixSet_iff {j : ℕ} {z : ℤ} :
    z ∈ perturbedGreedyPrefixSet j ↔ ∃ k < j, (perturbedGreedySeq k : ℤ) = z := by
  rfl

/-- Characterization of $U^\star_{j + 1} = U^\star_j \cup \{q^\star_j\}$. -/
theorem mem_perturbedGreedyPrefixSet_succ_iff {j : ℕ} {z : ℤ} :
    z ∈ perturbedGreedyPrefixSet (j + 1) ↔
      z ∈ perturbedGreedyPrefixSet j ∨ (perturbedGreedySeq j : ℤ) = z := by
  simp only [mem_perturbedGreedyPrefixSet_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hk) with rfl | hlt
    · exact Or.inr h
    · exact Or.inl ⟨k, hlt, h⟩
  · rintro (⟨k, hk, h⟩ | rfl)
    · exact ⟨k, Nat.lt_succ_of_lt hk, h⟩
    · exact ⟨j, Nat.lt_succ_self j, rfl⟩

/-- The shifted difference set $W^\star_j = \{q^\star_k - k + j \mid 0 \le k < j\} \subseteq
\mathbb{Z}$. -/
def perturbedGreedyShiftSet (j : ℕ) : Set ℤ :=
  {z | ∃ k < j, (perturbedGreedySeq k : ℤ) - (k : ℤ) + (j : ℤ) = z}

/-- Definitional unfolding of `perturbedGreedyShiftSet`. -/
theorem perturbedGreedyShiftSet_def (j : ℕ) :
    perturbedGreedyShiftSet j =
      {z | ∃ k < j, (perturbedGreedySeq k : ℤ) - (k : ℤ) + (j : ℤ) = z} := by
  rfl

@[simp, grind =]
theorem mem_perturbedGreedyShiftSet_iff {j : ℕ} {z : ℤ} :
    z ∈ perturbedGreedyShiftSet j ↔
      ∃ k < j, (perturbedGreedySeq k : ℤ) - (k : ℤ) + (j : ℤ) = z := by
  rfl

/-- Recursion for the shifted difference set:
$z \in W^\star_{j + 1} \iff (z - 1) \in W^\star_j \lor z = q^\star_j + 1$. -/
theorem mem_perturbedGreedyShiftSet_succ_iff {j : ℕ} {z : ℤ} :
    z ∈ perturbedGreedyShiftSet (j + 1) ↔
      z - 1 ∈ perturbedGreedyShiftSet j ∨ z = (perturbedGreedySeq j : ℤ) + 1 := by
  simp only [mem_perturbedGreedyShiftSet_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hk) with rfl | hlt
    · exact Or.inr (by omega)
    · exact Or.inl ⟨k, hlt, by omega⟩
  · rintro (⟨k, hk, h⟩ | rfl)
    · exact ⟨k, Nat.lt_succ_of_lt hk, by omega⟩
    · exact ⟨j, Nat.lt_succ_self j, by omega⟩

/-- The excluded set $S^\star_j = U^\star_j \cup W^\star_j \subseteq \mathbb{Z}$. -/
def perturbedGreedyExcludedSet (j : ℕ) : Set ℤ :=
  perturbedGreedyPrefixSet j ∪ perturbedGreedyShiftSet j

/-- Definitional unfolding of `perturbedGreedyExcludedSet`. -/
theorem perturbedGreedyExcludedSet_def (j : ℕ) :
    perturbedGreedyExcludedSet j = perturbedGreedyPrefixSet j ∪ perturbedGreedyShiftSet j := by
  rfl

@[simp, grind =]
theorem mem_perturbedGreedyExcludedSet_iff {j : ℕ} {z : ℤ} :
    z ∈ perturbedGreedyExcludedSet j ↔
      z ∈ perturbedGreedyPrefixSet j ∨ z ∈ perturbedGreedyShiftSet j := by
  rfl

/-- Characterization of $x \in \mathbb{N}$ lying in $S^\star_j \cap \mathbb{Z}_{\ge 0}$ via its
integer cast. -/
theorem natCast_mem_perturbedGreedyExcludedSet_iff {j x : ℕ} :
    (x : ℤ) ∈ perturbedGreedyExcludedSet j ↔
      (∃ k < j, perturbedGreedySeq k = x) ∨
        ∃ k < j, (perturbedGreedySeq k : ℤ) - (k : ℤ) + (j : ℤ) = (x : ℤ) := by
  simp only [mem_perturbedGreedyExcludedSet_iff, mem_perturbedGreedyPrefixSet_iff,
    mem_perturbedGreedyShiftSet_iff]
  constructor
  · rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩)
    · exact Or.inl ⟨k, hk, Int.ofNat.inj h⟩
    · exact Or.inr ⟨k, hk, h⟩
  · rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩)
    · exact Or.inl ⟨k, hk, by exact_mod_cast h⟩
    · exact Or.inr ⟨k, hk, h⟩

/-- Exact characterization of $q^\star_j = t$ for $j \ge 2$ in terms of $S^\star_j$:
$t \notin S^\star_j$ and every $0 \le x < t$ satisfies $(x : \mathbb{Z}) \in S^\star_j$. -/
theorem perturbedGreedySeq_eq_iff {j t : ℕ} (hj : 2 ≤ j) :
    perturbedGreedySeq j = t ↔
      (t : ℤ) ∉ perturbedGreedyExcludedSet j ∧
        ∀ x < t, (x : ℤ) ∈ perturbedGreedyExcludedSet j := by
  rw [perturbedGreedySeq_eq_mex hj, Nat.mexGap_one_eq_iff]
  have hmem : ∀ y : ℕ,
      y ∈ Finset.image perturbedGreedySeq (Finset.range j) ∪
          Finset.image Int.toNat
            (Finset.filter (0 ≤ ·)
              (Finset.image (fun k : ℕ ↦ (perturbedGreedySeq k : ℤ) - (k : ℤ) + (j : ℤ))
                (Finset.range j))) ↔
        (y : ℤ) ∈ perturbedGreedyExcludedSet j := by
    intro y
    rw [Finset.mem_union, mem_image_toNat_filter_nonneg_iff,
      natCast_mem_perturbedGreedyExcludedSet_iff]
    simp only [Finset.mem_image, Finset.mem_range]
  simp only [hmem]

/-- Guarded `sInf` characterization of $q^\star_j = \min(\mathbb{Z}_{\ge 0} \setminus S^\star_j)$
for $j \ge 2$, together with nonemptiness of the nonnegative complement. -/
theorem perturbedGreedySeq_eq_sInf {j : ℕ} (hj : 2 ≤ j) :
    {x : ℕ | (x : ℤ) ∉ perturbedGreedyExcludedSet j}.Nonempty ∧
      perturbedGreedySeq j = sInf {x : ℕ | (x : ℤ) ∉ perturbedGreedyExcludedSet j} := by
  obtain ⟨hnot, hlt⟩ := (perturbedGreedySeq_eq_iff hj).1 rfl
  refine ⟨⟨perturbedGreedySeq j, hnot⟩, le_antisymm ?_ (Nat.sInf_le hnot)⟩
  exact le_csInf ⟨perturbedGreedySeq j, hnot⟩ fun x hx ↦
    not_lt.1 fun hxl ↦ hx (hlt x hxl)

/-- The upper window endpoint $M^\star(j) = \mathrm{LWF}(j)$. -/
noncomputable def perturbedGreedyUpperBound (j : ℕ) : ℕ :=
  lowerWythoffFib j

/-- Definitional unfolding of `perturbedGreedyUpperBound`. -/
theorem perturbedGreedyUpperBound_def (j : ℕ) :
    perturbedGreedyUpperBound j = lowerWythoffFib j := by
  rfl

/-- The lower window endpoint $m^\star(j) = M^\star(j) - j + 1$. -/
noncomputable def perturbedGreedyLowerBound (j : ℕ) : ℕ :=
  perturbedGreedyUpperBound j - j + 1

/-- Definitional unfolding of `perturbedGreedyLowerBound`. -/
theorem perturbedGreedyLowerBound_def (j : ℕ) :
    perturbedGreedyLowerBound j = perturbedGreedyUpperBound j - j + 1 := by
  rfl

/-- Exact integer-cast identity $(m^\star(j) : \mathbb{Z}) = (M^\star(j) : \mathbb{Z}) - j + 1$ for
$j \ge 1$. -/
theorem intCast_perturbedGreedyLowerBound {j : ℕ} (hj : 1 ≤ j) :
    (perturbedGreedyLowerBound j : ℤ) =
      (perturbedGreedyUpperBound j : ℤ) - (j : ℤ) + 1 := by
  have hle : j ≤ lowerWythoffFib j := le_lowerWythoffFib hj
  rw [perturbedGreedyLowerBound_def, perturbedGreedyUpperBound_def]
  omega

/-- Positivity bound $1 \le m^\star(j)$ for $j \ge 1$. -/
theorem one_le_perturbedGreedyLowerBound {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ perturbedGreedyLowerBound j := by
  have h1 := intCast_perturbedGreedyLowerBound hj
  have hle := le_lowerWythoffFib hj
  rw [perturbedGreedyUpperBound_def] at h1
  omega

/-- Order bound $m^\star(j) \le M^\star(j)$ for $j \ge 1$. -/
theorem perturbedGreedyLowerBound_le_upperBound {j : ℕ} (hj : 1 ≤ j) :
    perturbedGreedyLowerBound j ≤ perturbedGreedyUpperBound j := by
  have h1 := intCast_perturbedGreedyLowerBound hj
  omega

/-- The prefix coverage limit $n^\star(j) = \max \{k \in \mathbb{N} \mid \{0, \dots, k\} \subseteq
U^\star_j\}$, valid whenever $0 \in U^\star_j$ (in particular for $j \ge 1$). -/
noncomputable def perturbedGreedyPrefixLimit (j : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ i ≤ k, (i : ℤ) ∈ perturbedGreedyPrefixSet j}

/-- Definitional unfolding of `perturbedGreedyPrefixLimit`. -/
theorem perturbedGreedyPrefixLimit_def (j : ℕ) :
    perturbedGreedyPrefixLimit j =
      sSup {k : ℕ | ∀ i ≤ k, (i : ℤ) ∈ perturbedGreedyPrefixSet j} := by
  rfl

/-- For every $j \ge 1$, `perturbedGreedyPrefixLimit j` is the greatest natural number $k$ such
that $\{0, \dots, k\} \subseteq U^\star_j$ (confirming nonemptiness and upper boundedness of the
`sSup` domain). -/
theorem isGreatest_perturbedGreedyPrefixLimit {j : ℕ} (hj : 1 ≤ j) :
    IsGreatest {k : ℕ | ∀ i ≤ k, (i : ℤ) ∈ perturbedGreedyPrefixSet j}
      (perturbedGreedyPrefixLimit j) := by
  classical
  let S : Set ℕ := {m : ℕ | ∀ i ≤ m, (i : ℤ) ∈ perturbedGreedyPrefixSet j}
  have h0 : 0 ∈ S := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨0, hj, by simp⟩
  let B := ((Finset.range j).image perturbedGreedySeq).max'
    (Finset.Nonempty.image ⟨0, Finset.mem_range.2 hj⟩ _)
  have hbdd : BddAbove S := by
    refine ⟨B, fun m hm ↦ ?_⟩
    obtain ⟨t, ht, htm⟩ := hm m le_rfl
    have ht_mem : perturbedGreedySeq t ∈ (Finset.range j).image perturbedGreedySeq :=
      Finset.mem_image.2 ⟨t, Finset.mem_range.2 ht, rfl⟩
    have hm_eq : perturbedGreedySeq t = m := Int.ofNat.inj htm
    exact hm_eq ▸ Finset.le_max' _ _ ht_mem
  rw [perturbedGreedyPrefixLimit_def]
  exact ⟨Nat.sSup_mem ⟨0, h0⟩ hbdd, fun m hm ↦ le_csSup hbdd hm⟩

/-- Characterization of $n^\star(j) = k$ whenever $j \ge 1$: every $i \le k$ is in $U^\star_j$ and
$k + 1 \notin U^\star_j$. -/
theorem perturbedGreedyPrefixLimit_eq_iff {j k : ℕ} (hj : 1 ≤ j) :
    perturbedGreedyPrefixLimit j = k ↔
      (∀ i ≤ k, (i : ℤ) ∈ perturbedGreedyPrefixSet j) ∧
        (k + 1 : ℤ) ∉ perturbedGreedyPrefixSet j := by
  obtain ⟨hmem_lim, hmax_lim⟩ := isGreatest_perturbedGreedyPrefixLimit hj
  constructor
  · rintro rfl
    refine ⟨hmem_lim, fun hnext ↦ ?_⟩
    have hsucc : ∀ i ≤ perturbedGreedyPrefixLimit j + 1, (i : ℤ) ∈ perturbedGreedyPrefixSet j := by
      intro i hi
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact hnext
      · exact hmem_lim i (by omega)
    have := hmax_lim hsucc
    omega
  · rintro ⟨hk, hnot⟩
    refine le_antisymm ?_ (hmax_lim hk)
    by_contra hlt
    push Not at hlt
    exact hnot (hmem_lim (k + 1) hlt)

/-- Initial values $L(0) = 0, L(1) = 3, L(2) = 1, L(3) = 4, L(4) = 2, L(5) = 8$. -/
def perturbedGreedyInitial (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 3
  | 2 => 1
  | 3 => 4
  | 4 => 2
  | 5 => 8
  | _ => 0

/-- Definitional unfolding of `perturbedGreedyInitial`. -/
theorem perturbedGreedyInitial_def (j : ℕ) :
    perturbedGreedyInitial j =
      match j with
      | 0 => 0
      | 1 => 3
      | 2 => 1
      | 3 => 4
      | 4 => 2
      | 5 => 8
      | _ => 0 := by
  rfl

@[simp, grind =] theorem perturbedGreedyInitial_zero : perturbedGreedyInitial 0 = 0 := by rfl
@[simp, grind =] theorem perturbedGreedyInitial_one : perturbedGreedyInitial 1 = 3 := by rfl
@[simp, grind =] theorem perturbedGreedyInitial_two : perturbedGreedyInitial 2 = 1 := by rfl
@[simp, grind =] theorem perturbedGreedyInitial_three : perturbedGreedyInitial 3 = 4 := by rfl
@[simp, grind =] theorem perturbedGreedyInitial_four : perturbedGreedyInitial 4 = 2 := by rfl
@[simp, grind =] theorem perturbedGreedyInitial_five : perturbedGreedyInitial 5 = 8 := by rfl

/-- Initial values $q^\star_j = L(j)$ for $0 \le j \le 5$. -/
theorem perturbedGreedySeq_le_five {j : ℕ} (hj : j ≤ 5) :
    perturbedGreedySeq j = perturbedGreedyInitial j := by
  have h0 : perturbedGreedySeq 0 = 0 := perturbedGreedySeq_zero
  have h1 : perturbedGreedySeq 1 = 3 := perturbedGreedySeq_one
  have h2 : perturbedGreedySeq 2 = 1 := by
    rw [perturbedGreedySeq_eq_iff (by omega)]
    constructor
    · rw [natCast_mem_perturbedGreedyExcludedSet_iff]
      rintro (⟨k, hk, heq⟩ | ⟨k, hk, heq⟩)
      · have hk_cases : k = 0 ∨ k = 1 := by omega
        rcases hk_cases with rfl | rfl <;> [rw [h0] at heq; rw [h1] at heq] <;> omega
      · have hk_cases : k = 0 ∨ k = 1 := by omega
        rcases hk_cases with rfl | rfl <;> [rw [h0] at heq; rw [h1] at heq] <;> omega
    · intro x hx
      have hx0 : x = 0 := by omega
      subst hx0
      rw [natCast_mem_perturbedGreedyExcludedSet_iff]
      exact Or.inl ⟨0, by omega, h0⟩
  have h3 : perturbedGreedySeq 3 = 4 := by
    rw [perturbedGreedySeq_eq_iff (by omega)]
    constructor
    · rw [natCast_mem_perturbedGreedyExcludedSet_iff]
      rintro (⟨k, hk, heq⟩ | ⟨k, hk, heq⟩)
      · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk_cases with rfl | rfl | rfl <;>
          [rw [h0] at heq; rw [h1] at heq; rw [h2] at heq] <;> omega
      · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk_cases with rfl | rfl | rfl <;>
          [rw [h0] at heq; rw [h1] at heq; rw [h2] at heq] <;> omega
    · intro x hx
      rw [natCast_mem_perturbedGreedyExcludedSet_iff]
      interval_cases x
      · exact Or.inl ⟨0, by omega, h0⟩
      · exact Or.inl ⟨2, by omega, h2⟩
      · exact Or.inr ⟨2, by omega, by omega⟩
      · exact Or.inl ⟨1, by omega, h1⟩
  have h4 : perturbedGreedySeq 4 = 2 := by
    rw [perturbedGreedySeq_eq_iff (by omega)]
    constructor
    · rw [natCast_mem_perturbedGreedyExcludedSet_iff]
      rintro (⟨k, hk, heq⟩ | ⟨k, hk, heq⟩)
      · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl <;>
          [rw [h0] at heq; rw [h1] at heq; rw [h2] at heq; rw [h3] at heq] <;> omega
      · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl <;>
          [rw [h0] at heq; rw [h1] at heq; rw [h2] at heq; rw [h3] at heq] <;> omega
    · intro x hx
      rw [natCast_mem_perturbedGreedyExcludedSet_iff]
      interval_cases x
      · exact Or.inl ⟨0, by omega, h0⟩
      · exact Or.inl ⟨2, by omega, h2⟩
  have h5 : perturbedGreedySeq 5 = 8 := by
    rw [perturbedGreedySeq_eq_iff (by omega)]
    constructor
    · rw [natCast_mem_perturbedGreedyExcludedSet_iff]
      rintro (⟨k, hk, heq⟩ | ⟨k, hk, heq⟩)
      · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;>
          [rw [h0] at heq; rw [h1] at heq; rw [h2] at heq; rw [h3] at heq; rw [h4] at heq] <;>
          omega
      · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;>
          [rw [h0] at heq; rw [h1] at heq; rw [h2] at heq; rw [h3] at heq; rw [h4] at heq] <;>
          omega
    · intro x hx
      rw [natCast_mem_perturbedGreedyExcludedSet_iff]
      interval_cases x
      · exact Or.inl ⟨0, by omega, h0⟩
      · exact Or.inl ⟨2, by omega, h2⟩
      · exact Or.inl ⟨4, by omega, h4⟩
      · exact Or.inl ⟨1, by omega, h1⟩
      · exact Or.inl ⟨3, by omega, h3⟩
      · exact Or.inr ⟨0, by omega, by omega⟩
      · exact Or.inr ⟨3, by omega, by omega⟩
      · exact Or.inr ⟨1, by omega, by omega⟩
  interval_cases j <;> simp [h0, h1, h2, h3, h4, h5]

/-- The first partition sequence $f^\star(n) = \mathrm{UWF}(n)$. -/
noncomputable def partitionSeqOne (n : ℕ) : ℕ :=
  upperWythoffFib n

/-- The second partition sequence $g^\star(n) = \mathrm{UWF}(n) - 1$. -/
noncomputable def partitionSeqTwo (n : ℕ) : ℕ :=
  upperWythoffFib n - 1

/-- The third partition sequence $h^\star(n)$ given by $h^\star(1) = 5$, $h^\star(2) = 6$, and
$h^\star(n) = 2\,\mathrm{LWF}(n) + n$ for $n \ge 3$ (normalized by $h^\star(0) = 0$). -/
noncomputable def partitionSeqThree (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 1 then 5
  else if n = 2 then 6
  else 2 * lowerWythoffFib n + n

/-- Definitional unfolding of `partitionSeqOne`. -/
theorem partitionSeqOne_def (n : ℕ) : partitionSeqOne n = upperWythoffFib n := by
  rfl

/-- Definitional unfolding of `partitionSeqTwo`. -/
theorem partitionSeqTwo_def (n : ℕ) : partitionSeqTwo n = upperWythoffFib n - 1 := by
  rfl

/-- Integer-cast formula $(g^\star(n) : \mathbb{Z}) = (\mathrm{UWF}(n) : \mathbb{Z}) - 1$ for
$n \ge 1$. -/
theorem intCast_partitionSeqTwo {n : ℕ} (hn : 1 ≤ n) :
    (partitionSeqTwo n : ℤ) = (upperWythoffFib n : ℤ) - 1 := by
  have := lt_upperWythoffFib hn
  rw [partitionSeqTwo_def]
  omega

/-- Definitional unfolding of `partitionSeqThree`. -/
theorem partitionSeqThree_def (n : ℕ) :
    partitionSeqThree n =
      if n = 0 then 0
      else if n = 1 then 5
      else if n = 2 then 6
      else 2 * lowerWythoffFib n + n := by
  rfl

@[simp, grind =]
theorem partitionSeqThree_zero : partitionSeqThree 0 = 0 := by rfl

@[simp, grind =]
theorem partitionSeqThree_one : partitionSeqThree 1 = 5 := by rfl

@[simp, grind =]
theorem partitionSeqThree_two : partitionSeqThree 2 = 6 := by rfl

/-- Explicit closed formula $h^\star(n) = 2\,\mathrm{LWF}(n) + n$ for all $n \ge 3$. -/
theorem partitionSeqThree_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    partitionSeqThree n = 2 * lowerWythoffFib n + n := by
  rw [partitionSeqThree_def, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- The partition set $T^\star_1 = \{f^\star(n) \mid n \ge 1\}$. -/
noncomputable def partitionSetOne : Set ℕ :=
  partitionSeqOne '' Set.Ici 1

/-- The partition set $T^\star_2 = \{g^\star(n) \mid n \ge 1\}$. -/
noncomputable def partitionSetTwo : Set ℕ :=
  partitionSeqTwo '' Set.Ici 1

/-- The partition set $T^\star_3 = \{h^\star(n) \mid n \ge 1\}$. -/
noncomputable def partitionSetThree : Set ℕ :=
  partitionSeqThree '' Set.Ici 1

/-- Definitional unfolding of `partitionSetOne`. -/
theorem partitionSetOne_def : partitionSetOne = partitionSeqOne '' Set.Ici 1 := by rfl

/-- Definitional unfolding of `partitionSetTwo`. -/
theorem partitionSetTwo_def : partitionSetTwo = partitionSeqTwo '' Set.Ici 1 := by rfl

/-- Definitional unfolding of `partitionSetThree`. -/
theorem partitionSetThree_def : partitionSetThree = partitionSeqThree '' Set.Ici 1 := by rfl

@[simp, grind =]
theorem mem_partitionSetOne_iff {x : ℕ} :
    x ∈ partitionSetOne ↔ ∃ n ≥ 1, partitionSeqOne n = x := by
  simp [partitionSetOne]

@[simp, grind =]
theorem mem_partitionSetTwo_iff {x : ℕ} :
    x ∈ partitionSetTwo ↔ ∃ n ≥ 1, partitionSeqTwo n = x := by
  simp [partitionSetTwo]

@[simp, grind =]
theorem mem_partitionSetThree_iff {x : ℕ} :
    x ∈ partitionSetThree ↔ ∃ n ≥ 1, partitionSeqThree n = x := by
  simp [partitionSetThree]

/-- Equality $T^\star_1 = B^\star$. -/
theorem partitionSetOne_eq_upperWythoffFibSet : partitionSetOne = upperWythoffFibSet := by
  rw [partitionSetOne_def, upperWythoffFibSet_def]
  rfl

/-- Concrete first ten terms of $f^\star$, $g^\star$, and $h^\star$, matching the initial listings
of $T^\star_1, T^\star_2, T^\star_3$. -/
theorem partitionSets_small_values :
    (partitionSeqOne 1 = 2 ∧ partitionSeqOne 2 = 4 ∧ partitionSeqOne 3 = 8 ∧
      partitionSeqOne 4 = 10 ∧ partitionSeqOne 5 = 12 ∧ partitionSeqOne 6 = 15 ∧
      partitionSeqOne 7 = 18 ∧ partitionSeqOne 8 = 21 ∧ partitionSeqOne 9 = 23 ∧
      partitionSeqOne 10 = 26) ∧
    (partitionSeqTwo 1 = 1 ∧ partitionSeqTwo 2 = 3 ∧ partitionSeqTwo 3 = 7 ∧
      partitionSeqTwo 4 = 9 ∧ partitionSeqTwo 5 = 11 ∧ partitionSeqTwo 6 = 14 ∧
      partitionSeqTwo 7 = 17 ∧ partitionSeqTwo 8 = 20 ∧ partitionSeqTwo 9 = 22 ∧
      partitionSeqTwo 10 = 25) ∧
    (partitionSeqThree 1 = 5 ∧ partitionSeqThree 2 = 6 ∧ partitionSeqThree 3 = 13 ∧
      partitionSeqThree 4 = 16 ∧ partitionSeqThree 5 = 19 ∧ partitionSeqThree 6 = 24 ∧
      partitionSeqThree 7 = 29 ∧ partitionSeqThree 8 = 34 ∧ partitionSeqThree 9 = 37 ∧
      partitionSeqThree 10 = 42) := by
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10⟩ := lowerWythoffFib_small_values
  obtain ⟨hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10⟩ := upperWythoffFib_small_values
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨partitionSeqThree_one, partitionSeqThree_two, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [partitionSeqOne_def]; exact hu1
  · rw [partitionSeqOne_def]; exact hu2
  · rw [partitionSeqOne_def]; exact hu3
  · rw [partitionSeqOne_def]; exact hu4
  · rw [partitionSeqOne_def]; exact hu5
  · rw [partitionSeqOne_def]; exact hu6
  · rw [partitionSeqOne_def]; exact hu7
  · rw [partitionSeqOne_def]; exact hu8
  · rw [partitionSeqOne_def]; exact hu9
  · rw [partitionSeqOne_def]; exact hu10
  · rw [partitionSeqTwo_def]; omega
  · rw [partitionSeqTwo_def]; omega
  · rw [partitionSeqTwo_def]; omega
  · rw [partitionSeqTwo_def]; omega
  · rw [partitionSeqTwo_def]; omega
  · rw [partitionSeqTwo_def]; omega
  · rw [partitionSeqTwo_def]; omega
  · rw [partitionSeqTwo_def]; omega
  · rw [partitionSeqTwo_def]; omega
  · rw [partitionSeqTwo_def]; omega
  · rw [partitionSeqThree_of_three_le (by omega)]; omega
  · rw [partitionSeqThree_of_three_le (by omega)]; omega
  · rw [partitionSeqThree_of_three_le (by omega)]; omega
  · rw [partitionSeqThree_of_three_le (by omega)]; omega
  · rw [partitionSeqThree_of_three_le (by omega)]; omega
  · rw [partitionSeqThree_of_three_le (by omega)]; omega
  · rw [partitionSeqThree_of_three_le (by omega)]; omega
  · rw [partitionSeqThree_of_three_le (by omega)]; omega

end Definitions

end Papers.arxiv_2607_00814
