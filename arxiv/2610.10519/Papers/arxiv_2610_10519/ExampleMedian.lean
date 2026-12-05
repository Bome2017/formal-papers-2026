module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Luka Radić, Vikrant Singhal, Amartya Sanyal,
"Why Forget-Only Unlearning Needs Memorization", arXiv:2610.10519 (v1),
https://arxiv.org/abs/2610.10519. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2610.10519/README.md.
-/

public import Papers.arxiv_2610_10519.Impossibility

/-!
# Example 3: Empirical Median Shared-Deletion Witnesses

This module formalizes the empirical median learner and its constructive shared-deletion witnesses
across dataset parity and deletion budget from Section 3 (`\label{ex:median}`,
`section_impossibility.tex` lines 167–176) and Appendix B.3 (`appendix_impossibility_proofs.tex`
lines 338–450) of Radić, Singhal, and Sanyal, *Why Forget-Only Unlearning Needs Memorization*
(`arXiv:2610.10519`):

1. **Empirical median learner (`Papers.«arxiv-2610.10519».empiricalMedian`)**:
   For sorted values $x_0 \le \dots \le x_{k-1}$, returns $x_{\lfloor k/2 \rfloor}$ for odd $k$,
   $\frac{1}{2}(x_{k/2 - 1} + x_{k/2})$ for positive even $k$, and $0$ for $S = \emptyset$.
2. **Even dataset size $n = 2r$ ($r \ge 2$)**:
   * $m \in \{1, 2\}$: $(2, m, c, |\cdot|; 0, 0)$-shared-deletion witness on $[-c, c]$
     (`Papers.«arxiv-2610.10519».exists_isSharedDeletionExample_empiricalMedian_even_le_two`,
     `Papers.«arxiv-2610.10519».admitsSharedDeletionExample_empiricalMedian_even_le_two`).
   * $m \ge 3$: $(2, m, 2c, |\cdot|; 0, 0)$-shared-deletion witness on $[-c, c]$
     (`Papers.«arxiv-2610.10519».exists_isSharedDeletionExample_empiricalMedian_even_ge_three`,
     `Papers.«arxiv-2610.10519».admitsSharedDeletionExample_empiricalMedian_even_ge_three`).
3. **Odd dataset size $n = 2r - 1$ ($r \ge 2$)**:
   * $m = 1$: $(2, 1, c, |\cdot|; 0, 0)$-shared-deletion witness on $[-c, c]$
     (`Papers.«arxiv-2610.10519».exists_isSharedDeletionExample_empiricalMedian_odd_one`,
     `Papers.«arxiv-2610.10519».admitsSharedDeletionExample_empiricalMedian_odd_one`).
   * $m \ge 2$: $(2, m, 2c, |\cdot|; 0, 0)$-shared-deletion witness on $[-c, c]$
     (`Papers.«arxiv-2610.10519».exists_isSharedDeletionExample_empiricalMedian_odd_ge_two`,
     `Papers.«arxiv-2610.10519».admitsSharedDeletionExample_empiricalMedian_odd_ge_two`).

## Main declarations

* `Papers.«arxiv-2610.10519».empiricalMedian`,
  `Papers.«arxiv-2610.10519».empiricalMedian_ofList_even`,
  `Papers.«arxiv-2610.10519».empiricalMedian_ofList_odd`: empirical median definition and evaluation
  on
  sorted lists.
* `Papers.«arxiv-2610.10519».exists_isSharedDeletionExample_empiricalMedian_even_le_two`,
  `Papers.«arxiv-2610.10519».exists_isSharedDeletionExample_empiricalMedian_even_ge_three`,
  `Papers.«arxiv-2610.10519».exists_isSharedDeletionExample_empiricalMedian_odd_one`,
  `Papers.«arxiv-2610.10519».exists_isSharedDeletionExample_empiricalMedian_odd_ge_two`,
  `Papers.«arxiv-2610.10519».admitsSharedDeletionExample_empiricalMedian_even_le_two`,
  `Papers.«arxiv-2610.10519».admitsSharedDeletionExample_empiricalMedian_even_ge_three`,
  `Papers.«arxiv-2610.10519».admitsSharedDeletionExample_empiricalMedian_odd_one`,
  `Papers.«arxiv-2610.10519».admitsSharedDeletionExample_empiricalMedian_odd_ge_two`: constructive
  shared-deletion witnesses for Example 3 (`\label{ex:median}`).

## Source correspondence

* `section_impossibility.tex`:
  - `\label{ex:median}` (Example 3, lines 167–176).
* `appendix_impossibility_proofs.tex`:
  - Proof of Example 3 (lines 338–450).

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_10519

section EmpiricalMedian

/-- The empirical median $\mathcal{A}_c^{\mathrm{med}}(S)$ of a real sample
$S \colon \mathrm{Multiset}\, \mathbb{R}$: for sorted values $x_0 \le \dots \le x_{k-1}$, returns
$x_{\lfloor k/2 \rfloor}$ when $k$ is odd, $\frac{1}{2}(x_{k/2 - 1} + x_{k/2})$ when $k > 0$ is
even, and $0$ when $S = \emptyset$ (`section_impossibility.tex` lines 169–170). -/
@[expose] noncomputable def empiricalMedian (S : Multiset ℝ) : ℝ :=
  let xs := S.sort (· ≤ ·)
  let k := xs.length
  if hk : k = 0 then 0
  else if Odd k then xs[k / 2]'(Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide))
  else
    (xs[k / 2 - 1]'(by omega) + xs[k / 2]'(Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide))) / 2

/-- Definitional unfolding of `empiricalMedian`. -/
theorem empiricalMedian_def (S : Multiset ℝ) :
    empiricalMedian S =
      let xs := S.sort (· ≤ ·)
      let k := xs.length
      if hk : k = 0 then 0
      else if Odd k then xs[k / 2]'(Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide))
      else
        (xs[k / 2 - 1]'(by omega) +
          xs[k / 2]'(Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide))) / 2 := rfl

/-- Evaluating `empiricalMedian` on an explicit sorted list of even length $2r$ ($r \ge 1$). -/
theorem empiricalMedian_ofList_even {l : List ℝ} (hl : l.Pairwise (· ≤ ·)) {r : ℕ}
    (hr : 1 ≤ r) (hlen : l.length = 2 * r) :
    empiricalMedian (Multiset.ofList l) =
      (l[r - 1]'(by omega) + l[r]'(by omega)) / 2 := by
  have hsort : (Multiset.ofList l).sort (· ≤ ·) = l := by
    rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self (· ≤ ·) hl
  have hk : ((Multiset.ofList l).sort (· ≤ ·)).length = 2 * r := by rw [hsort, hlen]
  have hne : ((Multiset.ofList l).sort (· ≤ ·)).length ≠ 0 := by omega
  have hnot_odd : ¬ Odd ((Multiset.ofList l).sort (· ≤ ·)).length := by
    rw [hk]; exact Nat.not_odd_iff_even.2 ⟨r, by omega⟩
  have hdiv : 2 * r / 2 = r := Nat.mul_div_right r (by decide)
  simp only [empiricalMedian, hsort, hlen, hdiv]
  rw [dite_eq_right (fun h ↦ absurd h (by omega)),
    ite_eq_right (fun h ↦ absurd h (Nat.not_odd_iff_even.2 ⟨r, by omega⟩))]

/-- Evaluating `empiricalMedian` on an explicit sorted list of odd length $2r - 1$ ($r \ge 1$). -/
theorem empiricalMedian_ofList_odd {l : List ℝ} (hl : l.Pairwise (· ≤ ·)) {r : ℕ}
    (hr : 1 ≤ r) (hlen : l.length = 2 * r - 1) :
    empiricalMedian (Multiset.ofList l) = l[r - 1]'(by omega) := by
  have hsort : (Multiset.ofList l).sort (· ≤ ·) = l := by
    rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self (· ≤ ·) hl
  have hk : ((Multiset.ofList l).sort (· ≤ ·)).length = 2 * r - 1 := by rw [hsort, hlen]
  have hne : ((Multiset.ofList l).sort (· ≤ ·)).length ≠ 0 := by omega
  have hodd : Odd ((Multiset.ofList l).sort (· ≤ ·)).length := by
    rw [hk]; exact ⟨r - 1, by omega⟩
  have hdiv : (2 * r - 1) / 2 = r - 1 := by omega
  simp only [empiricalMedian, hsort, hlen, hdiv]
  rw [dite_eq_right (fun h ↦ absurd h (by omega))]
  split_ifs with h
  · rfl
  · exact absurd ⟨r - 1, by omega⟩ h

/-- Helper: a sorted list consisting of `a` copies of `x` followed by `b` copies of `y` is
`Pairwise (· ≤ ·)` whenever `x ≤ y`. -/
private lemma pairwise_replicate_append_replicate {x y : ℝ} (hxy : x ≤ y) (a b : ℕ) :
    (List.replicate a x ++ List.replicate b y).Pairwise (· ≤ ·) := by
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate.2 (Or.inr le_rfl),
    List.pairwise_replicate.2 (Or.inr le_rfl), ?_⟩
  intro u hu v hv
  rw [List.mem_replicate] at hu hv
  rw [hu.2, hv.2]
  exact hxy

/-- Helper: any element of `Multiset.ofList (List.replicate a x ++ List.replicate b y)` lies in
`Set.Icc (-c) c` whenever both `x` and `y` do. -/
private lemma mem_Icc_of_replicate_append_replicate {c x y : ℝ} (hx : x ∈ Set.Icc (-c) c)
    (hy : y ∈ Set.Icc (-c) c) (a b : ℕ) :
    ∀ z ∈ Multiset.ofList (List.replicate a x ++ List.replicate b y), z ∈ Set.Icc (-c) c := by
  intro z hz
  simp only [Multiset.mem_coe, List.mem_append, List.mem_replicate] at hz
  rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact hx
  · exact hy

/-- Helper: extracting `retainedDataset S₁ U` and `retainedDataset S₂ U` from additive
decompositions `S₁ = Multiset.ofList l₁' + U` and `S₂ = Multiset.ofList l₂' + U`. -/
private lemma retainedDataset_pair_of_add {S₁ S₂ U : Multiset ℝ} {l₁' l₂' : List ℝ}
    (hS₁ : S₁ = Multiset.ofList l₁' + U) (hS₂ : S₂ = Multiset.ofList l₂' + U) :
    retainedDataset S₁ U = Multiset.ofList l₁' ∧ retainedDataset S₂ U = Multiset.ofList l₂' :=
  ⟨by rw [hS₁, retainedDataset_add_right], by rw [hS₂, retainedDataset_add_right]⟩

/-- **Example 3 (Empirical median, explicit witness, even $n = 2r$, $m \in \{1, 2\}$)**:
for $c > 0$, even dataset size $n = 2r$ ($r \ge 2$), and $m \in \{1, 2\}$, constructs datasets
$(S_0, S_1)$ supported on $[-c, c]$ and a shared deletion request $U$ forming a
$(2, m, c, |\cdot|; 0, 0)$-shared-deletion example for `empiricalMedian`. -/
theorem exists_isSharedDeletionExample_empiricalMedian_even_le_two {c : ℝ} (hc : 0 < c)
    {r m : ℕ} (hr : 2 ≤ r) (hm1 : 1 ≤ m) (hm2 : m ≤ 2) {α : ℝ} (hα : 1 < α) :
    ∃ (S : Fin 2 → Multiset ℝ) (U : Multiset ℝ),
      (∀ i : Fin 2, ∀ x ∈ S i, x ∈ Set.Icc (-c) c) ∧
      IsSharedDeletionExample (2 * r) 2 m α c 0 0 (deterministicLearner empiricalMedian) S U := by
  interval_cases m
  · -- m = 1: S₁ = {-c, 0, ..., 0}, S₂ = {-c, ..., -c, c, ..., c}, U = {-c}
    let l₁ : List ℝ := List.replicate 1 (-c) ++ List.replicate (2 * r - 1) (0 : ℝ)
    let l₂ : List ℝ := List.replicate r (-c) ++ List.replicate r c
    let l₁' : List ℝ := List.replicate (2 * r - 1) (0 : ℝ)
    let l₂' : List ℝ := List.replicate (r - 1) (-c) ++ List.replicate r c
    let S₁ : Multiset ℝ := Multiset.ofList l₁
    let S₂ : Multiset ℝ := Multiset.ofList l₂
    let U : Multiset ℝ := {-c}
    have hl₁ : l₁.Pairwise (· ≤ ·) :=
      pairwise_replicate_append_replicate (by linarith) 1 (2 * r - 1)
    have hl₂ : l₂.Pairwise (· ≤ ·) := pairwise_replicate_append_replicate (by linarith) r r
    have hl₁' : l₁'.Pairwise (· ≤ ·) := List.pairwise_replicate.2 (Or.inr le_rfl)
    have hl₂' : l₂'.Pairwise (· ≤ ·) :=
      pairwise_replicate_append_replicate (by linarith) (r - 1) r
    have hsupp₁ : ∀ x ∈ S₁, x ∈ Set.Icc (-c) c :=
      mem_Icc_of_replicate_append_replicate ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
        1 (2 * r - 1)
    have hsupp₂ : ∀ x ∈ S₂, x ∈ Set.Icc (-c) c :=
      mem_Icc_of_replicate_append_replicate ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ r r
    have hret₁ : retainedDataset S₁ U = Multiset.ofList l₁' := by
      dsimp [S₁, l₁, l₁', U]; rw [retainedDataset_eq_sub]; simp
    have hret₂ : retainedDataset S₂ U = Multiset.ofList l₂' := by
      have hr_eq : r = 1 + (r - 1) := by omega
      dsimp [S₂, l₂, l₂', U]; rw [retainedDataset_eq_sub, hr_eq, List.replicate_add]; simp
    have hm₁ : empiricalMedian S₁ = 0 := by
      rw [empiricalMedian_ofList_even hl₁ (r := r) (by omega) (by simp [l₁]; omega)]
      simp only [l₁]
      rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega),
        List.getElem_replicate, List.getElem_replicate]
      ring
    have hm₂ : empiricalMedian S₂ = 0 := by
      rw [empiricalMedian_ofList_even hl₂ (r := r) (by omega) (by simp [l₂]; omega)]
      simp only [l₂]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp),
        List.getElem_replicate, List.getElem_replicate]
      ring
    have hm₁' : empiricalMedian (retainedDataset S₁ U) = 0 := by
      rw [hret₁, empiricalMedian_ofList_odd hl₁' (r := r) (by omega) (by simp [l₁'])]
      simp only [l₁']
      rw [List.getElem_replicate]
    have hm₂' : empiricalMedian (retainedDataset S₂ U) = c := by
      rw [hret₂, empiricalMedian_ofList_odd hl₂' (r := r) (by omega) (by simp [l₂']; omega)]
      simp only [l₂']
      rw [List.getElem_append_right (by simp), List.getElem_replicate]
    refine ⟨![S₁, S₂], U, fun i ↦ by fin_cases i <;> assumption,
      isSharedDeletionExample_deterministicLearner le_rfl hα hc empiricalMedian ?_ ?_ (by simp [U])
        ?_ ?_⟩
    · intro i; fin_cases i <;> simp [S₁, S₂, l₁, l₂] <;> omega
    · intro i; fin_cases i
      · simp [S₁, l₁, U]
      · have hr_eq : r = 1 + (r - 1) := by omega
        dsimp [S₂, l₂, U]; rw [hr_eq, List.replicate_add]; simp
    · intro i j; fin_cases i <;> fin_cases j <;> simp [hm₁, hm₂]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [abs_of_pos hc]
  · -- m = 2: S₁ = {-c^{r-1}, 0^{r+1}}, S₂ = {0^{r+1}, c^{r-1}}, U = {0, 0}
    let l₁ : List ℝ := List.replicate (r - 1) (-c) ++ List.replicate (r + 1) (0 : ℝ)
    let l₂ : List ℝ := List.replicate (r + 1) (0 : ℝ) ++ List.replicate (r - 1) c
    let l₁' : List ℝ := List.replicate (r - 1) (-c) ++ List.replicate (r - 1) (0 : ℝ)
    let l₂' : List ℝ := List.replicate (r - 1) (0 : ℝ) ++ List.replicate (r - 1) c
    let S₁ : Multiset ℝ := Multiset.ofList l₁
    let S₂ : Multiset ℝ := Multiset.ofList l₂
    let U : Multiset ℝ := (0 : ℝ) ::ₘ {(0 : ℝ)}
    have hl₁ : l₁.Pairwise (· ≤ ·) :=
      pairwise_replicate_append_replicate (by linarith) (r - 1) (r + 1)
    have hl₂ : l₂.Pairwise (· ≤ ·) :=
      pairwise_replicate_append_replicate (by linarith) (r + 1) (r - 1)
    have hl₁' : l₁'.Pairwise (· ≤ ·) :=
      pairwise_replicate_append_replicate (by linarith) (r - 1) (r - 1)
    have hl₂' : l₂'.Pairwise (· ≤ ·) :=
      pairwise_replicate_append_replicate (by linarith) (r - 1) (r - 1)
    have hsupp₁ : ∀ x ∈ S₁, x ∈ Set.Icc (-c) c :=
      mem_Icc_of_replicate_append_replicate ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
        (r - 1) (r + 1)
    have hsupp₂ : ∀ x ∈ S₂, x ∈ Set.Icc (-c) c :=
      mem_Icc_of_replicate_append_replicate ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
        (r + 1) (r - 1)
    have hrep2 : List.replicate (r + 1) (0 : ℝ) =
        (0 : ℝ) :: (0 : ℝ) :: List.replicate (r - 1) (0 : ℝ) := by
      rw [← List.replicate_succ, ← List.replicate_succ]; congr 1; omega
    have hS₁_eq : S₁ = Multiset.ofList l₁' + U := by
      dsimp [S₁, l₁, l₁', U]; rw [hrep2]; apply Quot.sound
      rw [List.append_assoc]
      exact List.Perm.append_left _ (List.perm_append_comm (l₁ := [(0 : ℝ), 0]))
    have hS₂_eq : S₂ = Multiset.ofList l₂' + U := by
      dsimp [S₂, l₂, l₂', U]; rw [hrep2]; apply Quot.sound
      exact List.perm_append_comm (l₁ := [(0 : ℝ), 0])
    obtain ⟨hret₁, hret₂⟩ := retainedDataset_pair_of_add hS₁_eq hS₂_eq
    have hm₁ : empiricalMedian S₁ = 0 := by
      rw [empiricalMedian_ofList_even hl₁ (r := r) (by omega) (by simp [l₁]; omega)]
      simp only [l₁]
      rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp),
        List.getElem_replicate, List.getElem_replicate]
      ring
    have hm₂ : empiricalMedian S₂ = 0 := by
      rw [empiricalMedian_ofList_even hl₂ (r := r) (by omega) (by simp [l₂]; omega)]
      simp only [l₂]
      rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp),
        List.getElem_replicate, List.getElem_replicate]
      ring
    have hm₁' : empiricalMedian (retainedDataset S₁ U) = -c / 2 := by
      rw [hret₁, empiricalMedian_ofList_even hl₁' (r := r - 1) (by omega) (by simp [l₁']; omega)]
      simp only [l₁']
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp),
        List.getElem_replicate, List.getElem_replicate]
      ring
    have hm₂' : empiricalMedian (retainedDataset S₂ U) = c / 2 := by
      rw [hret₂, empiricalMedian_ofList_even hl₂' (r := r - 1) (by omega) (by simp [l₂']; omega)]
      simp only [l₂']
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp),
        List.getElem_replicate, List.getElem_replicate]
      ring
    refine ⟨![S₁, S₂], U, fun i ↦ by fin_cases i <;> assumption,
      isSharedDeletionExample_deterministicLearner le_rfl hα hc empiricalMedian ?_ ?_ (by simp [U])
        ?_ ?_⟩
    · intro i; fin_cases i <;> simp [S₁, S₂, l₁, l₂] <;> omega
    · intro i; fin_cases i
      · rw [hS₁_eq]; exact le_add_left le_rfl
      · rw [hS₂_eq]; exact le_add_left le_rfl
    · intro i j; fin_cases i <;> fin_cases j <;> simp [hm₁, hm₂]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change c ≤ |empiricalMedian (retainedDataset S₁ U) - empiricalMedian (retainedDataset S₂ U)|
        rw [hm₁', hm₂', show -c / 2 - c / 2 = -c by ring, abs_neg, abs_of_pos hc]
      · change c ≤ |empiricalMedian (retainedDataset S₂ U) - empiricalMedian (retainedDataset S₁ U)|
        rw [hm₁', hm₂', show c / 2 - -c / 2 = c by ring, abs_of_pos hc]
      · exact absurd rfl hij

/-- **Example 3 (Empirical median, even $n = 2r$, $m \in \{1, 2\}$)**:
for $c > 0$, even dataset size $n = 2r$ ($r \ge 2$), and $m \in \{1, 2\}$, `empiricalMedian` admits
a $(2, m, c, |\cdot|; 0, 0)$-shared-deletion example. -/
theorem admitsSharedDeletionExample_empiricalMedian_even_le_two {c : ℝ} (hc : 0 < c)
    {r m : ℕ} (hr : 2 ≤ r) (hm1 : 1 ≤ m) (hm2 : m ≤ 2) {α : ℝ} (hα : 1 < α) :
    AdmitsSharedDeletionExample (2 * r) 2 m α c 0 0 (deterministicLearner empiricalMedian) := by
  obtain ⟨_, _, _, hsde⟩ :=
    exists_isSharedDeletionExample_empiricalMedian_even_le_two hc hr hm1 hm2 hα
  exact hsde.admitsSharedDeletionExample

/-- **Example 3 (Empirical median, explicit witness, even $n = 2r$, $m \ge 3$)**:
for $c > 0$, even dataset size $n = 2r$ ($r \ge 2$), and deletion budget $m \ge 3$ (covering all
$3 \le m \le 2r - 1$, including $r = 2, n = 4, m = 3$ and $m = n - 2, n - 1$), constructs datasets
$(S_0, S_1)$ supported on $[-c, c]$ and a shared deletion request $U$ of size $3 \le m$ forming a
$(2, m, 2c, |\cdot|; 0, 0)$-shared-deletion example for `empiricalMedian`. -/
theorem exists_isSharedDeletionExample_empiricalMedian_even_ge_three {c : ℝ} (hc : 0 < c)
    {r m : ℕ} (hr : 2 ≤ r) (hm3 : 3 ≤ m) {α : ℝ} (hα : 1 < α) :
    ∃ (S : Fin 2 → Multiset ℝ) (U : Multiset ℝ),
      (∀ i : Fin 2, ∀ x ∈ S i, x ∈ Set.Icc (-c) c) ∧
      IsSharedDeletionExample (2 * r) 2 m α (2 * c) 0 0
        (deterministicLearner empiricalMedian) S U := by
  let l₁ : List ℝ := List.replicate (r - 1) (-c) ++ List.replicate (r + 1) (0 : ℝ)
  let l₂ : List ℝ := List.replicate (r + 1) (0 : ℝ) ++ List.replicate (r - 1) c
  let l₁' : List ℝ := List.replicate (r - 1) (-c) ++ List.replicate (r - 2) (0 : ℝ)
  let l₂' : List ℝ := List.replicate (r - 2) (0 : ℝ) ++ List.replicate (r - 1) c
  let S₁ : Multiset ℝ := Multiset.ofList l₁
  let S₂ : Multiset ℝ := Multiset.ofList l₂
  let U : Multiset ℝ := (0 : ℝ) ::ₘ (0 : ℝ) ::ₘ {(0 : ℝ)}
  have hl₁ : l₁.Pairwise (· ≤ ·) :=
    pairwise_replicate_append_replicate (by linarith) (r - 1) (r + 1)
  have hl₂ : l₂.Pairwise (· ≤ ·) :=
    pairwise_replicate_append_replicate (by linarith) (r + 1) (r - 1)
  have hl₁' : l₁'.Pairwise (· ≤ ·) :=
    pairwise_replicate_append_replicate (by linarith) (r - 1) (r - 2)
  have hl₂' : l₂'.Pairwise (· ≤ ·) :=
    pairwise_replicate_append_replicate (by linarith) (r - 2) (r - 1)
  have hsupp₁ : ∀ x ∈ S₁, x ∈ Set.Icc (-c) c :=
    mem_Icc_of_replicate_append_replicate ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
      (r - 1) (r + 1)
  have hsupp₂ : ∀ x ∈ S₂, x ∈ Set.Icc (-c) c :=
    mem_Icc_of_replicate_append_replicate ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
      (r + 1) (r - 1)
  have hrep3 : List.replicate (r + 1) (0 : ℝ) =
      (0 : ℝ) :: (0 : ℝ) :: (0 : ℝ) :: List.replicate (r - 2) (0 : ℝ) := by
    rw [← List.replicate_succ, ← List.replicate_succ, ← List.replicate_succ]; congr 1; omega
  have hS₁_eq : S₁ = Multiset.ofList l₁' + U := by
    dsimp [S₁, l₁, l₁', U]; rw [hrep3]; apply Quot.sound
    rw [List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm (l₁ := [(0 : ℝ), 0, 0]))
  have hS₂_eq : S₂ = Multiset.ofList l₂' + U := by
    dsimp [S₂, l₂, l₂', U]; rw [hrep3]; apply Quot.sound
    exact List.perm_append_comm (l₁ := [(0 : ℝ), 0, 0])
  obtain ⟨hret₁, hret₂⟩ := retainedDataset_pair_of_add hS₁_eq hS₂_eq
  have hm₁ : empiricalMedian S₁ = 0 := by
    rw [empiricalMedian_ofList_even hl₁ (r := r) (by omega) (by simp [l₁]; omega)]
    simp only [l₁]
    rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp),
      List.getElem_replicate, List.getElem_replicate]
    ring
  have hm₂ : empiricalMedian S₂ = 0 := by
    rw [empiricalMedian_ofList_even hl₂ (r := r) (by omega) (by simp [l₂]; omega)]
    simp only [l₂]
    rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp),
      List.getElem_replicate, List.getElem_replicate]
    ring
  have hm₁' : empiricalMedian (retainedDataset S₁ U) = -c := by
    have hlen₁' : 2 * (r - 1) - 1 = l₁'.length := by simp [l₁']; omega
    rw [hret₁, empiricalMedian_ofList_odd hl₁' (r := r - 1) (by omega) hlen₁'.symm]
    simp only [l₁']
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
  have hm₂' : empiricalMedian (retainedDataset S₂ U) = c := by
    have hlen₂' : 2 * (r - 1) - 1 = l₂'.length := by simp [l₂']; omega
    rw [hret₂, empiricalMedian_ofList_odd hl₂' (r := r - 1) (by omega) hlen₂'.symm]
    simp only [l₂']
    rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
  have hUcard : U.card = 3 := rfl
  refine ⟨![S₁, S₂], U, fun i ↦ by fin_cases i <;> assumption,
    isSharedDeletionExample_deterministicLearner le_rfl hα (by linarith) empiricalMedian ?_ ?_
      (by rw [hUcard]; omega) ?_ ?_⟩
  · intro i; fin_cases i <;> simp [S₁, S₂, l₁, l₂] <;> omega
  · intro i; fin_cases i
    · rw [hS₁_eq]; exact le_add_left le_rfl
    · rw [hS₂_eq]; exact le_add_left le_rfl
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hm₁, hm₂]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change 2 * c ≤
        |empiricalMedian (retainedDataset S₁ U) - empiricalMedian (retainedDataset S₂ U)|
      rw [hm₁', hm₂', show -c - c = -(2 * c) by ring, abs_neg, abs_of_pos (by linarith)]
    · change 2 * c ≤
        |empiricalMedian (retainedDataset S₂ U) - empiricalMedian (retainedDataset S₁ U)|
      rw [hm₁', hm₂', show c - -c = 2 * c by ring, abs_of_pos (by linarith)]
    · exact absurd rfl hij

/-- **Example 3 (Empirical median, even $n = 2r$, $m \ge 3$)**:
for $c > 0$, even dataset size $n = 2r$ ($r \ge 2$), and deletion budget $m \ge 3$,
`empiricalMedian` admits a $(2, m, 2c, |\cdot|; 0, 0)$-shared-deletion example. -/
theorem admitsSharedDeletionExample_empiricalMedian_even_ge_three {c : ℝ} (hc : 0 < c)
    {r m : ℕ} (hr : 2 ≤ r) (hm3 : 3 ≤ m) {α : ℝ} (hα : 1 < α) :
    AdmitsSharedDeletionExample (2 * r) 2 m α (2 * c) 0 0 (deterministicLearner empiricalMedian) :=
    by
  obtain ⟨_, _, _, hsde⟩ :=
    exists_isSharedDeletionExample_empiricalMedian_even_ge_three hc hr hm3 hα
  exact hsde.admitsSharedDeletionExample

/-- **Example 3 (Empirical median, explicit witness, odd $n = 2r - 1$, $m = 1$)**:
for $c > 0$, odd dataset size $n = 2r - 1$ ($r \ge 2$), and $m = 1$, constructs datasets $(S_0,
S_1)$
supported on $[-c, c]$ and a shared deletion request $U$ forming a
$(2, 1, c, |\cdot|; 0, 0)$-shared-deletion example for `empiricalMedian`. -/
theorem exists_isSharedDeletionExample_empiricalMedian_odd_one {c : ℝ} (hc : 0 < c)
    {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα : 1 < α) :
    ∃ (S : Fin 2 → Multiset ℝ) (U : Multiset ℝ),
      (∀ i : Fin 2, ∀ x ∈ S i, x ∈ Set.Icc (-c) c) ∧
      IsSharedDeletionExample (2 * r - 1) 2 1 α c 0 0
        (deterministicLearner empiricalMedian) S U := by
  let l₁ : List ℝ := List.replicate (r - 1) (-c) ++ List.replicate r c
  let l₂ : List ℝ := List.replicate (2 * r - 1) c
  let l₁' : List ℝ := List.replicate (r - 1) (-c) ++ List.replicate (r - 1) c
  let l₂' : List ℝ := List.replicate (2 * r - 2) c
  let S₁ : Multiset ℝ := Multiset.ofList l₁
  let S₂ : Multiset ℝ := Multiset.ofList l₂
  let U : Multiset ℝ := {c}
  have hl₁ : l₁.Pairwise (· ≤ ·) := pairwise_replicate_append_replicate (by linarith) (r - 1) r
  have hl₂ : l₂.Pairwise (· ≤ ·) := List.pairwise_replicate.2 (Or.inr le_rfl)
  have hl₁' : l₁'.Pairwise (· ≤ ·) :=
    pairwise_replicate_append_replicate (by linarith) (r - 1) (r - 1)
  have hl₂' : l₂'.Pairwise (· ≤ ·) := List.pairwise_replicate.2 (Or.inr le_rfl)
  have hsupp₁ : ∀ x ∈ S₁, x ∈ Set.Icc (-c) c :=
    mem_Icc_of_replicate_append_replicate ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (r - 1) r
  have hsupp₂ : ∀ x ∈ S₂, x ∈ Set.Icc (-c) c := by
    intro x hx
    simp only [S₂, l₂, Multiset.mem_coe, List.mem_replicate] at hx
    rw [hx.2]
    exact ⟨by linarith, le_rfl⟩
  have hrep1 : List.replicate r c = c :: List.replicate (r - 1) c := by
    rw [← List.replicate_succ]; congr 1; omega
  have hrep2 : List.replicate (2 * r - 1) c = c :: List.replicate (2 * r - 2) c := by
    rw [← List.replicate_succ]; congr 1; omega
  have hS₁_eq : S₁ = Multiset.ofList l₁' + U := by
    dsimp [S₁, l₁, l₁', U]; rw [hrep1]; apply Quot.sound
    rw [List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm (l₁ := [c]))
  have hS₂_eq : S₂ = Multiset.ofList l₂' + U := by
    dsimp [S₂, l₂, l₂', U]; rw [hrep2]; apply Quot.sound
    exact List.perm_append_comm (l₁ := [c])
  obtain ⟨hret₁, hret₂⟩ := retainedDataset_pair_of_add hS₁_eq hS₂_eq
  have hm₁ : empiricalMedian S₁ = c := by
    rw [empiricalMedian_ofList_odd hl₁ (r := r) (by omega) (by simp [l₁]; omega)]
    simp only [l₁]
    rw [List.getElem_append_right (by simp), List.getElem_replicate]
  have hm₂ : empiricalMedian S₂ = c := by
    rw [empiricalMedian_ofList_odd hl₂ (r := r) (by omega) (by simp [l₂])]
    simp only [l₂]; rw [List.getElem_replicate]
  have hm₁' : empiricalMedian (retainedDataset S₁ U) = 0 := by
    rw [hret₁, empiricalMedian_ofList_even hl₁' (r := r - 1) (by omega) (by simp [l₁']; omega)]
    simp only [l₁']
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp),
      List.getElem_replicate, List.getElem_replicate]
    ring
  have hm₂' : empiricalMedian (retainedDataset S₂ U) = c := by
    rw [hret₂, empiricalMedian_ofList_even hl₂' (r := r - 1) (by omega) (by simp [l₂']; omega)]
    simp only [l₂']; rw [List.getElem_replicate, List.getElem_replicate]; ring
  refine ⟨![S₁, S₂], U, fun i ↦ by fin_cases i <;> assumption,
    isSharedDeletionExample_deterministicLearner le_rfl hα hc empiricalMedian ?_ ?_ (by simp [U])
      ?_ ?_⟩
  · intro i; fin_cases i <;> simp [S₁, S₂, l₁, l₂]; omega
  · intro i; fin_cases i
    · rw [hS₁_eq]; exact le_add_left le_rfl
    · rw [hS₂_eq]; exact le_add_left le_rfl
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hm₁, hm₂]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change c ≤ |empiricalMedian (retainedDataset S₁ U) - empiricalMedian (retainedDataset S₂ U)|
      rw [hm₁', hm₂', zero_sub, abs_neg, abs_of_pos hc]
    · change c ≤ |empiricalMedian (retainedDataset S₂ U) - empiricalMedian (retainedDataset S₁ U)|
      rw [hm₁', hm₂', sub_zero, abs_of_pos hc]
    · exact absurd rfl hij

/-- **Example 3 (Empirical median, odd $n = 2r - 1$, $m = 1$)**:
for $c > 0$, odd dataset size $n = 2r - 1$ ($r \ge 2$), and $m = 1$, `empiricalMedian` admits
a $(2, 1, c, |\cdot|; 0, 0)$-shared-deletion example. -/
theorem admitsSharedDeletionExample_empiricalMedian_odd_one {c : ℝ} (hc : 0 < c)
    {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα : 1 < α) :
    AdmitsSharedDeletionExample (2 * r - 1) 2 1 α c 0 0 (deterministicLearner empiricalMedian) := by
  obtain ⟨_, _, _, hsde⟩ := exists_isSharedDeletionExample_empiricalMedian_odd_one hc hr hα
  exact hsde.admitsSharedDeletionExample

/-- **Example 3 (Empirical median, explicit witness, odd $n = 2r - 1$, $m \ge 2$)**:
for $c > 0$, odd dataset size $n = 2r - 1$ ($r \ge 2$), and deletion budget $m \ge 2$ (covering all
$2 \le m \le 2r - 2$, including $r = 2, n = 3, m = 2$ and $m = n - 2, n - 1$), constructs datasets
$(S_0, S_1)$ supported on $[-c, c]$ and a shared deletion request $U$ of size $2 \le m$ forming a
$(2, m, 2c, |\cdot|; 0, 0)$-shared-deletion example for `empiricalMedian`. -/
theorem exists_isSharedDeletionExample_empiricalMedian_odd_ge_two {c : ℝ} (hc : 0 < c)
    {r m : ℕ} (hr : 2 ≤ r) (hm2 : 2 ≤ m) {α : ℝ} (hα : 1 < α) :
    ∃ (S : Fin 2 → Multiset ℝ) (U : Multiset ℝ),
      (∀ i : Fin 2, ∀ x ∈ S i, x ∈ Set.Icc (-c) c) ∧
      IsSharedDeletionExample (2 * r - 1) 2 m α (2 * c) 0 0
        (deterministicLearner empiricalMedian) S U := by
  let l₁ : List ℝ := List.replicate (r - 1) (-c) ++ List.replicate r (0 : ℝ)
  let l₂ : List ℝ := List.replicate r (0 : ℝ) ++ List.replicate (r - 1) c
  let l₁' : List ℝ := List.replicate (r - 1) (-c) ++ List.replicate (r - 2) (0 : ℝ)
  let l₂' : List ℝ := List.replicate (r - 2) (0 : ℝ) ++ List.replicate (r - 1) c
  let S₁ : Multiset ℝ := Multiset.ofList l₁
  let S₂ : Multiset ℝ := Multiset.ofList l₂
  let U : Multiset ℝ := (0 : ℝ) ::ₘ {(0 : ℝ)}
  have hl₁ : l₁.Pairwise (· ≤ ·) := pairwise_replicate_append_replicate (by linarith) (r - 1) r
  have hl₂ : l₂.Pairwise (· ≤ ·) := pairwise_replicate_append_replicate (by linarith) r (r - 1)
  have hl₁' : l₁'.Pairwise (· ≤ ·) :=
    pairwise_replicate_append_replicate (by linarith) (r - 1) (r - 2)
  have hl₂' : l₂'.Pairwise (· ≤ ·) :=
    pairwise_replicate_append_replicate (by linarith) (r - 2) (r - 1)
  have hsupp₁ : ∀ x ∈ S₁, x ∈ Set.Icc (-c) c :=
    mem_Icc_of_replicate_append_replicate ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
      (r - 1) r
  have hsupp₂ : ∀ x ∈ S₂, x ∈ Set.Icc (-c) c :=
    mem_Icc_of_replicate_append_replicate ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
      r (r - 1)
  have hrep : List.replicate r (0 : ℝ) =
      (0 : ℝ) :: (0 : ℝ) :: List.replicate (r - 2) (0 : ℝ) := by
    rw [← List.replicate_succ, ← List.replicate_succ]; congr 1; omega
  have hS₁_eq : S₁ = Multiset.ofList l₁' + U := by
    dsimp [S₁, l₁, l₁', U]; rw [hrep]; apply Quot.sound
    rw [List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm (l₁ := [(0 : ℝ), 0]))
  have hS₂_eq : S₂ = Multiset.ofList l₂' + U := by
    dsimp [S₂, l₂, l₂', U]; rw [hrep]; apply Quot.sound
    exact List.perm_append_comm (l₁ := [(0 : ℝ), 0])
  obtain ⟨hret₁, hret₂⟩ := retainedDataset_pair_of_add hS₁_eq hS₂_eq
  have hm₁ : empiricalMedian S₁ = 0 := by
    rw [empiricalMedian_ofList_odd hl₁ (r := r) (by omega) (by simp [l₁]; omega)]
    simp only [l₁]
    rw [List.getElem_append_right (by simp), List.getElem_replicate]
  have hm₂ : empiricalMedian S₂ = 0 := by
    rw [empiricalMedian_ofList_odd hl₂ (r := r) (by omega) (by simp [l₂]; omega)]
    simp only [l₂]
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
  have hm₁' : empiricalMedian (retainedDataset S₁ U) = -c := by
    rw [hret₁, empiricalMedian_ofList_odd hl₁' (r := r - 1) (by omega) (by simp [l₁']; omega)]
    simp only [l₁']
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
  have hm₂' : empiricalMedian (retainedDataset S₂ U) = c := by
    rw [hret₂, empiricalMedian_ofList_odd hl₂' (r := r - 1) (by omega) (by simp [l₂']; omega)]
    simp only [l₂']
    rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
  have hUcard : U.card = 2 := rfl
  refine ⟨![S₁, S₂], U, fun i ↦ by fin_cases i <;> assumption,
    isSharedDeletionExample_deterministicLearner le_rfl hα (by linarith) empiricalMedian ?_ ?_
      (by rw [hUcard]; omega) ?_ ?_⟩
  · intro i; fin_cases i <;> simp [S₁, S₂, l₁, l₂] <;> omega
  · intro i; fin_cases i
    · rw [hS₁_eq]; exact le_add_left le_rfl
    · rw [hS₂_eq]; exact le_add_left le_rfl
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hm₁, hm₂]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change 2 * c ≤
        |empiricalMedian (retainedDataset S₁ U) - empiricalMedian (retainedDataset S₂ U)|
      rw [hm₁', hm₂', show -c - c = -(2 * c) by ring, abs_neg, abs_of_pos (by linarith)]
    · change 2 * c ≤
        |empiricalMedian (retainedDataset S₂ U) - empiricalMedian (retainedDataset S₁ U)|
      rw [hm₁', hm₂', show c - -c = 2 * c by ring, abs_of_pos (by linarith)]
    · exact absurd rfl hij

/-- **Example 3 (Empirical median, odd $n = 2r - 1$, $m \ge 2$)**:
for $c > 0$, odd dataset size $n = 2r - 1$ ($r \ge 2$), and deletion budget $m \ge 2$,
`empiricalMedian` admits a $(2, m, 2c, |\cdot|; 0, 0)$-shared-deletion example. -/
theorem admitsSharedDeletionExample_empiricalMedian_odd_ge_two {c : ℝ} (hc : 0 < c)
    {r m : ℕ} (hr : 2 ≤ r) (hm2 : 2 ≤ m) {α : ℝ} (hα : 1 < α) :
    AdmitsSharedDeletionExample (2 * r - 1) 2 m α (2 * c) 0 0 (deterministicLearner empiricalMedian)
    := by
  obtain ⟨_, _, _, hsde⟩ := exists_isSharedDeletionExample_empiricalMedian_odd_ge_two hc hr hm2 hα
  exact hsde.admitsSharedDeletionExample

end EmpiricalMedian

end Papers.arxiv_2610_10519
