module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Fernandez Abad, Sophie Klumper,
   Guido Schäfer, "Beyond Stability: Improved Efficiency Guarantees for $α$-Stable Matchings",
   arXiv:2607.17949, https://arxiv.org/abs/2607.17949. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17949.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integer Linear Programming Characterizations of $\alpha$-Stability

Formalization of the first half of Section 5 (Propositions 3 and 4, `prop:LP_alpha_stab2` and
`prop:LP_alpha_stab1`, equations (2)--(6)) of *Beyond Stability: Improved Efficiency Guarantees
for $\alpha$-Stable Matchings* (`arXiv:2607.17949`, `main.tex:506-543`).

## Formalization Note on Proposition 4 (`prop:LP_alpha_stab1`, `main.tex:530-539`)

While Proposition 3 (`prop:LP_alpha_stab2`) holds unconditionally for all matchings, the converse
direction of Proposition 4 (`prop:LP_alpha_stab1`) requires that every right agent $j \in R$ be
matched under $M$ (e.g., that $M$ is a perfect matching). Whenever a right agent $j$ is lonely,
$x_{kj} = 0$ for all $k \in L$, so the inequality
$\sum_{k : \alpha w_{ji} > w_{jk}} x_{kj} - \sum_{l : v_{il} \ge \alpha v_{ij}} x_{il} \le 0$
holds trivially for every $(i, j) \in E(\mathrm{PG})$ even if $(i, j)$ is $\alpha$-blocking.
We prove:
1. the unconditional forward direction (`lpConstraintOne_of_isAlphaStable`),
2. a concrete counterexample for every $\alpha \in (0, 1]$ on a symmetric, nonempty preference
   graph with a nonempty maximal matching (`lpConstraintOne_counterexample`),
3. the exact characterization for arbitrary matchings
   (`lpConstraintOne_iff_no_matchedRight_alphaBlocking`), and
4. the sharp repair under right-coverage / perfection
   (`isAlphaStable_iff_lpConstraintOne_of_coversRight`,
   `isAlphaStable_iff_lpConstraintOne_of_isPerfect`).

## Main definitions

* `assignmentMatrix`: the 0--1 assignment matrix $x(M)$ of a matching `M` (`main.tex:508`).
* `PreferenceGraph.SatisfiesMatchingConstraints`: matching constraints (2)--(4)
  (`main.tex:510-514`).
* `PreferenceGraph.LPConstraintTwo`: linear $\alpha$-stability constraint (5) (`main.tex:520-521`).
* `PreferenceGraph.LPConstraintOne`: linear $\alpha$-stability constraint (6) (`main.tex:533-534`).

## Main results

* `PreferenceGraph.satisfiesMatchingConstraints_assignmentMatrix`: `x(M)` satisfies (2)--(4).
* `PreferenceGraph.exists_matching_of_satisfiesMatchingConstraints`: every solution to (2)--(4)
  is the assignment matrix of a matching `M`.
* `PreferenceGraph.isAlphaStable_iff_lpConstraintTwo`: Proposition 3 (`prop:LP_alpha_stab2`).
* `PreferenceGraph.lpConstraintOne_of_isAlphaStable`,
  `PreferenceGraph.isAlphaStable_iff_lpConstraintOne_of_coversRight`,
  `PreferenceGraph.isAlphaStable_iff_lpConstraintOne_of_isPerfect`,
  `lpConstraintOne_counterexample`: Proposition 4 (`prop:LP_alpha_stab1`) analysis, counterexample,
  and sharp repair.
-/

public section

namespace Papers.arxiv_2607_17949

open Finset

variable {L R : Type*}

/-- The 0--1 assignment matrix $x(M) = (x_{ij})_{i \in L, j \in R}$ of a matching `M`:
`x_{ij} = 1` if `M i = some j` and `0` otherwise (`main.tex:508`). -/
def assignmentMatrix [DecidableEq R] (M : L ≃. R) (i : L) (j : R) : ℝ :=
  if M i = some j then 1 else 0

@[simp]
theorem assignmentMatrix_of_eq_some [DecidableEq R] {M : L ≃. R} {i : L} {j : R}
    (h : M i = some j) : assignmentMatrix M i j = 1 := by
  simp [assignmentMatrix, h]

@[simp]
theorem assignmentMatrix_of_ne_some [DecidableEq R] {M : L ≃. R} {i : L} {j : R}
    (h : M i ≠ some j) : assignmentMatrix M i j = 0 := by
  simp [assignmentMatrix, h]

theorem assignmentMatrix_zero_or_one [DecidableEq R] (M : L ≃. R) (i : L) (j : R) :
    assignmentMatrix M i j = 0 ∨ assignmentMatrix M i j = 1 := by
  unfold assignmentMatrix
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

namespace PreferenceGraph

/-- The matching ILP constraints (2)--(4) (`main.tex:510-514`) on a matrix `x : L → R → ℝ`
supported on `E(PG)`. -/
def SatisfiesMatchingConstraints [Fintype L] [Fintype R] (G : PreferenceGraph L R)
    (x : L → R → ℝ) : Prop :=
  (∀ i : L, ∑ j : R, x i j ≤ 1) ∧
  (∀ j : R, ∑ i : L, x i j ≤ 1) ∧
  (∀ i j, x i j = 0 ∨ x i j = 1) ∧
  (∀ i j, ¬ G.IsCompatible i j → x i j = 0)

/-- Characterization of `SatisfiesMatchingConstraints`. -/
theorem satisfiesMatchingConstraints_iff [Fintype L] [Fintype R] (G : PreferenceGraph L R)
    (x : L → R → ℝ) :
    G.SatisfiesMatchingConstraints x ↔
      (∀ i : L, ∑ j : R, x i j ≤ 1) ∧
      (∀ j : R, ∑ i : L, x i j ≤ 1) ∧
      (∀ i j, x i j = 0 ∨ x i j = 1) ∧
      (∀ i j, ¬ G.IsCompatible i j → x i j = 0) := by
  rfl

/-- Row sum of `assignmentMatrix M` over `j : R` is `1` if `i` is matched and `0` if lonely. -/
theorem sum_assignmentMatrix_row [Fintype R] [DecidableEq R] (M : L ≃. R) (i : L) :
    ∑ j : R, assignmentMatrix M i j = if (M i).isSome then 1 else 0 := by
  cases h : M i with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ => assignmentMatrix_of_ne_some (by simp [h])
  | some j₀ =>
    simp only [Option.isSome_some, ↓reduceIte]
    rw [Finset.sum_eq_single j₀]
    · exact assignmentMatrix_of_eq_some h
    · intro j _ hne
      exact assignmentMatrix_of_ne_some (by rw [h]; exact fun heq => hne (Option.some.inj heq).symm)
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem

/-- Column sum of `assignmentMatrix M` over `i : L` is `1` if `j` is matched and `0` if lonely. -/
theorem sum_assignmentMatrix_col [Fintype L] [DecidableEq R] (M : L ≃. R) (j : R) :
    ∑ i : L, assignmentMatrix M i j = if (M.symm j).isSome then 1 else 0 := by
  cases h : M.symm j with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => assignmentMatrix_of_ne_some fun hij => ?_
    have := M.eq_some_iff.mpr hij
    rw [h] at this
    cases this
  | some i₀ =>
    simp only [Option.isSome_some, ↓reduceIte]
    have hi₀ : M i₀ = some j := M.eq_some_iff.mp h
    rw [Finset.sum_eq_single i₀]
    · exact assignmentMatrix_of_eq_some hi₀
    · intro i _ hne
      exact assignmentMatrix_of_ne_some fun hij => hne (M.inj hij hi₀)
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem

/-- The assignment matrix of any matching `M` for `G` satisfies constraints (2)--(4). -/
theorem satisfiesMatchingConstraints_assignmentMatrix [Fintype L] [Fintype R] [DecidableEq R]
    {G : PreferenceGraph L R} {M : L ≃. R} (hM : G.IsMatching M) :
    G.SatisfiesMatchingConstraints (assignmentMatrix M) := by
  rw [G.satisfiesMatchingConstraints_iff]
  refine ⟨fun i => ?_, fun j => ?_, fun i j => assignmentMatrix_zero_or_one M i j,
    fun i j hnc => ?_⟩
  · rw [sum_assignmentMatrix_row]
    split_ifs <;> norm_num
  · rw [sum_assignmentMatrix_col]
    split_ifs <;> norm_num
  · refine assignmentMatrix_of_ne_some fun hij => hnc ((G.isMatching_iff.mp hM) i j hij)

/-- Every 0--1 matrix satisfying constraints (2)--(4) is the assignment matrix of a matching for
`G` (`main.tex:509-514`). -/
theorem exists_matching_of_satisfiesMatchingConstraints [Fintype L] [Fintype R] [DecidableEq R]
    {G : PreferenceGraph L R} {x : L → R → ℝ} (hx : G.SatisfiesMatchingConstraints x) :
    ∃ M : L ≃. R, G.IsMatching M ∧ assignmentMatrix M = x := by
  classical
  rw [G.satisfiesMatchingConstraints_iff] at hx
  obtain ⟨hrow, hcol, hbin, hsupp⟩ := hx
  have hx_nonneg : ∀ i j, 0 ≤ x i j := fun i j => by
    rcases hbin i j with h | h <;> linarith
  have huniq_row : ∀ i j₁ j₂, x i j₁ = 1 → x i j₂ = 1 → j₁ = j₂ := by
    intro i j₁ j₂ h1 h2
    by_contra hne
    have hsum : x i j₁ + x i j₂ ≤ ∑ j : R, x i j := by
      have hsub : ({j₁, j₂} : Finset R) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hx_nonneg i j
      rwa [Finset.sum_pair hne] at hle
    linarith [hrow i]
  have huniq_col : ∀ i₁ i₂ j, x i₁ j = 1 → x i₂ j = 1 → i₁ = i₂ := by
    intro i₁ i₂ j h1 h2
    by_contra hne
    have hsum : x i₁ j + x i₂ j ≤ ∑ i : L, x i j := by
      have hsub : ({i₁, i₂} : Finset L) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hx_nonneg i j
      rwa [Finset.sum_pair hne] at hle
    linarith [hcol j]
  let M : L ≃. R := {
    toFun := fun i => if h : ∃ j, x i j = 1 then some h.choose else none
    invFun := fun j => if h : ∃ i, x i j = 1 then some h.choose else none
    inv := fun i j => by
      constructor
      · intro h
        by_cases he : ∃ i', x i' j = 1
        · simp only [he, ↓reduceDIte, Option.some.injEq] at h
          have hxij : x i j = 1 := h ▸ he.choose_spec
          have hr : ∃ j', x i j' = 1 := ⟨j, hxij⟩
          simp only [hr, ↓reduceDIte, Option.some.injEq]
          exact huniq_row i hr.choose j hr.choose_spec hxij
        · simp [he] at h
      · intro h
        by_cases hr : ∃ j', x i j' = 1
        · simp only [hr, ↓reduceDIte, Option.some.injEq] at h
          have hxij : x i j = 1 := h ▸ hr.choose_spec
          have he : ∃ i', x i' j = 1 := ⟨i, hxij⟩
          simp only [he, ↓reduceDIte, Option.some.injEq]
          exact huniq_col he.choose i j he.choose_spec hxij
        · simp [hr] at h
  }
  have hM_iff : ∀ i j, M i = some j ↔ x i j = 1 := by
    intro i j
    change (if h : ∃ j', x i j' = 1 then some h.choose else none) = some j ↔ x i j = 1
    constructor
    · intro h
      by_cases hr : ∃ j', x i j' = 1
      · simp only [hr, ↓reduceDIte, Option.some.injEq] at h
        exact h ▸ hr.choose_spec
      · simp [hr] at h
    · intro hxij
      have hr : ∃ j', x i j' = 1 := ⟨j, hxij⟩
      simp only [hr, ↓reduceDIte, Option.some.injEq]
      exact huniq_row i hr.choose j hr.choose_spec hxij
  refine ⟨M, (G.isMatching_iff).mpr fun i j hij => ?_, ?_⟩
  · by_contra hnc
    have h1 := (hM_iff i j).mp hij
    have h0 := hsupp i j hnc
    linarith
  · funext i j
    rcases hbin i j with h0 | h1
    · rw [h0]
      exact assignmentMatrix_of_ne_some fun hij => by linarith [(hM_iff i j).mp hij]
    · rw [h1]
      exact assignmentMatrix_of_eq_some ((hM_iff i j).mpr h1)

/-- Linear constraint (5) of Proposition 3 (`prop:LP_alpha_stab2`, `main.tex:520-521`):
for every compatible `(i, j)`,
$\sum_{l : v_{il} \ge \alpha v_{ij}} x_{il} + \sum_{k : w_{jk} \ge \alpha w_{ji}} x_{kj} \ge 1$. -/
noncomputable def LPConstraintTwo [Fintype L] [Fintype R] (G : PreferenceGraph L R)
    (α : ℝ) (x : L → R → ℝ) : Prop := by
  classical
  exact ∀ i j, G.IsCompatible i j →
    (1 : ℝ) ≤
      (∑ l ∈ Finset.univ.filter (fun l : R => α * G.v i j ≤ G.v i l), x i l) +
      (∑ k ∈ Finset.univ.filter (fun k : L => α * G.w j i ≤ G.w j k), x k j)

/-- Linear constraint (6) of Proposition 4 (`prop:LP_alpha_stab1`, `main.tex:533-534`):
for every compatible `(i, j)`,
$\sum_{k : \alpha w_{ji} > w_{jk}} x_{kj} - \sum_{l : v_{il} \ge \alpha v_{ij}} x_{il} \le 0$. -/
noncomputable def LPConstraintOne [Fintype L] [Fintype R] (G : PreferenceGraph L R)
    (α : ℝ) (x : L → R → ℝ) : Prop := by
  classical
  exact ∀ i j, G.IsCompatible i j →
    (∑ k ∈ Finset.univ.filter (fun k : L => G.w j k < α * G.w j i), x k j) -
      (∑ l ∈ Finset.univ.filter (fun l : R => α * G.v i j ≤ G.v i l), x i l) ≤ 0

/-- Helper evaluating a filtered row sum of `assignmentMatrix M`. -/
private theorem sum_filter_assignmentMatrix_row [Fintype R] [DecidableEq R]
    (M : L ≃. R) (i : L) (P : R → Prop) [DecidablePred P] :
    ∑ l ∈ Finset.univ.filter P, assignmentMatrix M i l =
      match M i with
      | some l₀ => if P l₀ then 1 else 0
      | none => 0 := by
  cases h : M i with
  | none =>
    exact Finset.sum_eq_zero fun l _ => assignmentMatrix_of_ne_some (by simp [h])
  | some l₀ =>
    by_cases hp : P l₀
    · simp only [hp, ↓reduceIte]
      rw [Finset.sum_eq_single l₀]
      · exact assignmentMatrix_of_eq_some h
      · intro l _ hne
        exact assignmentMatrix_of_ne_some
          (by rw [h]; exact fun heq => hne (Option.some.inj heq).symm)
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hp⟩) hnot
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_eq_zero fun l hl => assignmentMatrix_of_ne_some fun heq => ?_
      have hll₀ : l = l₀ := Option.some.inj (heq.symm.trans h)
      exact hp (hll₀ ▸ (Finset.mem_filter.mp hl).2)

/-- Helper evaluating a filtered column sum of `assignmentMatrix M`. -/
private theorem sum_filter_assignmentMatrix_col [Fintype L] [DecidableEq R]
    (M : L ≃. R) (j : R) (P : L → Prop) [DecidablePred P] :
    ∑ k ∈ Finset.univ.filter P, assignmentMatrix M k j =
      match M.symm j with
      | some k₀ => if P k₀ then 1 else 0
      | none => 0 := by
  cases h : M.symm j with
  | none =>
    refine Finset.sum_eq_zero fun k _ => assignmentMatrix_of_ne_some fun hkj => ?_
    have := M.eq_some_iff.mpr hkj
    rw [h] at this
    cases this
  | some k₀ =>
    have hk₀ : M k₀ = some j := M.eq_some_iff.mp h
    by_cases hp : P k₀
    · simp only [hp, ↓reduceIte]
      rw [Finset.sum_eq_single k₀]
      · exact assignmentMatrix_of_eq_some hk₀
      · intro k _ hne
        exact assignmentMatrix_of_ne_some fun hkj => hne (M.inj hkj hk₀)
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hp⟩) hnot
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk => assignmentMatrix_of_ne_some fun hkj => ?_
      have hkk₀ : k = k₀ := M.inj hkj hk₀
      exact hp (hkk₀ ▸ (Finset.mem_filter.mp hk).2)

private theorem left_sum_eq_ite [Fintype R] [DecidableEq R] {G : PreferenceGraph L R}
    {α : ℝ} (hα : 0 < α) (M : L ≃. R) {i : L} {j : R} (hcomp : G.IsCompatible i j)
    [DecidablePred (fun l : R => α * G.v i j ≤ G.v i l)]
    [Decidable (α * G.v i j ≤ G.leftVal M i)] :
    ∑ l ∈ Finset.univ.filter (fun l : R => α * G.v i j ≤ G.v i l), assignmentMatrix M i l =
      if α * G.v i j ≤ G.leftVal M i then 1 else 0 := by
  rw [sum_filter_assignmentMatrix_row]
  cases h : M i with
  | none =>
    have hpos : 0 < α * G.v i j := mul_pos hα (G.isCompatible_iff_pos.mp hcomp).1
    have hnot : ¬ α * G.v i j ≤ G.leftVal M i := by
      rw [G.leftVal_of_eq_none h]
      linarith
    simp [hnot]
  | some l₀ =>
    simp only [G.leftVal_of_eq_some h]

private theorem right_ge_sum_eq_ite [Fintype L] [DecidableEq R] {G : PreferenceGraph L R}
    {α : ℝ} (hα : 0 < α) (M : L ≃. R) {i : L} {j : R} (hcomp : G.IsCompatible i j)
    [DecidablePred (fun k : L => α * G.w j i ≤ G.w j k)]
    [Decidable (α * G.w j i ≤ G.rightVal M j)] :
    ∑ k ∈ Finset.univ.filter (fun k : L => α * G.w j i ≤ G.w j k), assignmentMatrix M k j =
      if α * G.w j i ≤ G.rightVal M j then 1 else 0 := by
  rw [sum_filter_assignmentMatrix_col]
  cases h : M.symm j with
  | none =>
    have hpos : 0 < α * G.w j i := mul_pos hα (G.isCompatible_iff_pos.mp hcomp).2
    have hnot : ¬ α * G.w j i ≤ G.rightVal M j := by
      rw [G.rightVal_of_eq_none h]
      linarith
    simp [hnot]
  | some k₀ =>
    simp only [G.rightVal_of_eq_some h]

/-- **Proposition 3 (`prop:LP_alpha_stab2`, `main.tex:518-528`)**: for any matching `M` for `G`
and any $\alpha > 0$, `M` is $\alpha$-stable if and only if its assignment matrix `x(M)`
satisfies linear constraint (5) (`LPConstraintTwo`). -/
theorem isAlphaStable_iff_lpConstraintTwo [Fintype L] [Fintype R] [DecidableEq R]
    {G : PreferenceGraph L R} {α : ℝ} (hα : 0 < α) {M : L ≃. R} (hM : G.IsMatching M) :
    G.IsAlphaStable α M ↔ G.LPConstraintTwo α (assignmentMatrix M) := by
  classical
  rw [G.isAlphaStable_iff]
  unfold LPConstraintTwo
  simp only [hM, true_and]
  refine forall₂_congr fun i j => ?_
  constructor
  · intro hnb hcomp
    rw [left_sum_eq_ite hα M hcomp, right_ge_sum_eq_ite hα M hcomp]
    by_cases hv : α * G.v i j ≤ G.leftVal M i <;> by_cases hw : α * G.w j i ≤ G.rightVal M j
    · simp only [hv, hw, ↓reduceIte]; norm_num
    · simp only [hv, hw, ↓reduceIte]; norm_num
    · simp only [hv, hw, ↓reduceIte]; norm_num
    · exfalso
      push Not at hv hw
      exact hnb (G.isAlphaBlocking_iff.mpr ⟨hcomp, hv, hw⟩)
  · intro hlp hblk
    rw [G.isAlphaBlocking_iff] at hblk
    obtain ⟨hcomp, hv, hw⟩ := hblk
    have h := hlp hcomp
    rw [left_sum_eq_ite hα M hcomp, right_ge_sum_eq_ite hα M hcomp] at h
    have hnv : ¬ α * G.v i j ≤ G.leftVal M i := not_le.mpr hv
    have hnw : ¬ α * G.w j i ≤ G.rightVal M j := not_le.mpr hw
    simp only [hnv, hnw, ↓reduceIte, add_zero] at h
    linarith

/-- **Proposition 4 (`prop:LP_alpha_stab1`, exact characterization, `main.tex:530-539`)**: for any
matching `M` and $\alpha > 0$, `x(M)` satisfies linear constraint (6) (`LPConstraintOne`) if and
only if no $\alpha$-blocking pair `(i, j)` has `j` matched under `M`. -/
theorem lpConstraintOne_iff_no_matchedRight_alphaBlocking [Fintype L] [Fintype R] [DecidableEq R]
    {G : PreferenceGraph L R} {α : ℝ} (hα : 0 < α) (M : L ≃. R) :
    G.LPConstraintOne α (assignmentMatrix M) ↔
      ∀ i j, (M.symm j).isSome → ¬ G.IsAlphaBlocking α M i j := by
  classical
  unfold LPConstraintOne
  constructor
  · intro hlp i j hjsome hblk
    rw [G.isAlphaBlocking_iff] at hblk
    obtain ⟨hcomp, hv, hw⟩ := hblk
    have h := hlp i j hcomp
    rw [left_sum_eq_ite hα M hcomp, sum_filter_assignmentMatrix_col] at h
    obtain ⟨k₀, hk₀⟩ := Option.isSome_iff_exists.mp hjsome
    rw [hk₀] at h
    rw [G.rightVal_of_eq_some hk₀] at hw
    have hnv : ¬ α * G.v i j ≤ G.leftVal M i := not_le.mpr hv
    simp only [hw, hnv, ↓reduceIte, sub_zero] at h
    linarith
  · intro hno i j hcomp
    rw [left_sum_eq_ite hα M hcomp, sum_filter_assignmentMatrix_col]
    cases hk₀ : M.symm j with
    | none =>
      split_ifs <;> norm_num
    | some k₀ =>
      by_cases hw : G.w j k₀ < α * G.w j i
      · have hv : α * G.v i j ≤ G.leftVal M i := by
          by_contra hlt
          push Not at hlt
          refine hno i j (by simp [hk₀]) (G.isAlphaBlocking_iff.mpr ⟨hcomp, hlt, ?_⟩)
          rwa [G.rightVal_of_eq_some hk₀]
        simp [hw, hv]
      · simp only [hw, ↓reduceIte]
        split_ifs <;> norm_num

/-- **Proposition 4 (`prop:LP_alpha_stab1`, unconditional forward direction, `main.tex:538`)**:
every $\alpha$-stable matching ($\alpha > 0$) satisfies linear constraint (6). -/
theorem lpConstraintOne_of_isAlphaStable [Fintype L] [Fintype R] [DecidableEq R]
    {G : PreferenceGraph L R} {α : ℝ} (hα : 0 < α) {M : L ≃. R} (hM : G.IsAlphaStable α M) :
    G.LPConstraintOne α (assignmentMatrix M) :=
  (lpConstraintOne_iff_no_matchedRight_alphaBlocking hα M).mpr fun i j _ =>
    (G.isAlphaStable_iff.mp hM).2 i j

/-- **Proposition 4 (`prop:LP_alpha_stab1`, sharp repair under right-coverage)**: if `M` is a
matching for `G` that covers the right side `R` (every `j ∈ R` is matched under `M`) and
$\alpha > 0$, then `M` is $\alpha$-stable iff `x(M)` satisfies linear constraint (6). -/
theorem isAlphaStable_iff_lpConstraintOne_of_coversRight [Fintype L] [Fintype R] [DecidableEq R]
    {G : PreferenceGraph L R} {α : ℝ} (hα : 0 < α) {M : L ≃. R}
    (hM : G.IsMatching M) (hcov : CoversRight M) :
    G.IsAlphaStable α M ↔ G.LPConstraintOne α (assignmentMatrix M) := by
  rw [lpConstraintOne_iff_no_matchedRight_alphaBlocking hα M, G.isAlphaStable_iff]
  simp only [hM, true_and]
  exact ⟨fun h i j _ => h i j, fun h i j => h i j ((coversRight_iff.mp hcov) j)⟩

/-- **Proposition 4 (`prop:LP_alpha_stab1`, perfect-matching corollary)**: for every perfect
matching `M` of `G` and $\alpha > 0$, `M` is $\alpha$-stable iff `x(M)` satisfies linear
constraint (6). -/
theorem isAlphaStable_iff_lpConstraintOne_of_isPerfect [Fintype L] [Fintype R] [DecidableEq R]
    {G : PreferenceGraph L R} {α : ℝ} (hα : 0 < α) {M : L ≃. R} (hperf : G.IsPerfect M) :
    G.IsAlphaStable α M ↔ G.LPConstraintOne α (assignmentMatrix M) :=
  isAlphaStable_iff_lpConstraintOne_of_coversRight hα (G.isPerfect_iff.mp hperf).1
    (coversRight_iff.mpr (G.isPerfect_iff.mp hperf).2.2)

/-- Adding the lonely-agent indicator `1 - ∑ k, x k j` to linear constraint (6) yields linear
constraint (5) identically for every matching `M`. -/
theorem lpConstraintOne_corrected_iff_lpConstraintTwo [Fintype L] [Fintype R] [DecidableEq R]
    (G : PreferenceGraph L R) (α : ℝ) (M : L ≃. R) :
    (∀ i j, G.IsCompatible i j →
      (∑ k ∈ Finset.univ.filter (fun k : L => G.w j k < α * G.w j i), assignmentMatrix M k j) +
        (1 - ∑ k : L, assignmentMatrix M k j) -
        (∑ l ∈ Finset.univ.filter (fun l : R => α * G.v i j ≤ G.v i l),
          assignmentMatrix M i l) ≤ 0) ↔
    G.LPConstraintTwo α (assignmentMatrix M) := by
  classical
  unfold LPConstraintTwo
  refine forall₂_congr fun i j => imp_congr_right fun _ => ?_
  have hpart :
      (∑ k ∈ Finset.univ.filter (fun k : L => G.w j k < α * G.w j i), assignmentMatrix M k j) +
      (∑ k ∈ Finset.univ.filter (fun k : L => α * G.w j i ≤ G.w j k), assignmentMatrix M k j) =
      ∑ k : L, assignmentMatrix M k j := by
    have hcomp : Finset.univ.filter (fun k : L => α * G.w j i ≤ G.w j k) =
        Finset.univ.filter (fun k : L => ¬ G.w j k < α * G.w j i) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [hcomp]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : L => G.w j k < α * G.w j i)
      (fun k => assignmentMatrix M k j)
  constructor <;> intro h <;> linarith

end PreferenceGraph

/-! ### Counterexamples to the Unrepaired Converse of Proposition 4 (`prop:LP_alpha_stab1`) -/

private theorem fin2_cases' (x : Fin 2) : x = 0 ∨ x = 1 := by
  omega

/-- Concrete counterexample to the literal converse of Proposition 4 (`prop:LP_alpha_stab1`,
`main.tex:530-539`) for every $\alpha \in (0, 1]$: a symmetric ($\mu = 1$), nonempty 2-by-2
preference graph `G` with a **nonempty maximal** matching `M = {(0, 0)}` whose assignment matrix
satisfies linear constraint (6) (`LPConstraintOne`) for every compatible pair `(i, j)`, yet `M` is
not $\alpha$-stable (blocked by `(0, 1)` where right agent `1` is lonely). -/
theorem lpConstraintOne_counterexample {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ (G : PreferenceGraph (Fin 2) (Fin 2)) (M : Fin 2 ≃. Fin 2),
      G.NonemptyEdges ∧ G.IsMuBounded 1 ∧ G.IsNonemptyMatching M ∧ G.IsMaximal M ∧
      G.LPConstraintOne α (assignmentMatrix M) ∧ ¬ G.IsAlphaStable α M := by
  let G : PreferenceGraph (Fin 2) (Fin 2) := {
    v := fun i j =>
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 2 / α
      | 1, 0 => 1
      | 1, 1 => 0
    w := fun j i =>
      match j, i with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 0 => 2 / α
      | 1, 1 => 0
    v_nonneg := fun i j => by
      rcases fin2_cases' i with rfl | rfl <;> rcases fin2_cases' j with rfl | rfl <;> positivity
    w_nonneg := fun j i => by
      rcases fin2_cases' j with rfl | rfl <;> rcases fin2_cases' i with rfl | rfl <;> positivity
  }
  let M : Fin 2 ≃. Fin 2 := PEquiv.single (0 : Fin 2) (0 : Fin 2)
  have hcomp00 : G.IsCompatible 0 0 :=
    (G.isCompatible_iff).mpr ⟨by change (1 : ℝ) ≠ 0; norm_num, by change (1 : ℝ) ≠ 0; norm_num⟩
  have hcomp01 : G.IsCompatible 0 1 :=
    (G.isCompatible_iff).mpr ⟨by change 2 / α ≠ 0; positivity, by change 2 / α ≠ 0; positivity⟩
  have hM : G.IsMatching M := G.isMatching_single hcomp00
  have hm0 : M 0 = some 0 := PEquiv.single_apply 0 0
  have hm1 : M 1 = none := PEquiv.single_apply_of_ne (show (0 : Fin 2) ≠ 1 by decide) (0 : Fin 2)
  have hms0 : M.symm 0 = some 0 := M.eq_some_iff.mpr hm0
  have hms1 : M.symm 1 = none := by
    cases h : M.symm 1 with
    | none => rfl
    | some i =>
      have hi := M.eq_some_iff.mp h
      rcases fin2_cases' i with rfl | rfl
      · rw [hm0] at hi; cases hi
      · rw [hm1] at hi; cases hi
  refine ⟨G, M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (G.nonemptyEdges_iff).mpr ⟨0, 0, hcomp00⟩
  · rw [G.isMuBounded_iff]
    intro i j _
    rcases fin2_cases' i with rfl | rfl <;> rcases fin2_cases' j with rfl | rfl <;>
      simp [G]
  · exact (G.isNonemptyMatching_iff).mpr ⟨hM, 0, 0, hm0⟩
  · refine (G.isMaximal_iff).mpr ⟨hM, fun i j hcomp hi hj => ?_⟩
    rcases fin2_cases' i with rfl | rfl <;> rcases fin2_cases' j with rfl | rfl
    · rw [hm0] at hi; cases hi
    · rw [hm0] at hi; cases hi
    · rw [hms0] at hj; cases hj
    · exact (G.isCompatible_iff.mp hcomp).1 rfl
  · rw [G.lpConstraintOne_iff_no_matchedRight_alphaBlocking hα0 M]
    intro i j hjsome hblk
    rw [G.isAlphaBlocking_iff] at hblk
    obtain ⟨_, _, hw⟩ := hblk
    rcases fin2_cases' j with rfl | rfl
    · rw [G.rightVal_of_eq_some hms0] at hw
      rcases fin2_cases' i with rfl | rfl
      · change (1 : ℝ) < α * 1 at hw; linarith
      · change (1 : ℝ) < α * 1 at hw; linarith
    · rw [hms1] at hjsome; cases hjsome
  · intro hstab
    refine (G.isAlphaStable_iff.mp hstab).2 0 1 (G.isAlphaBlocking_iff.mpr ⟨hcomp01, ?_, ?_⟩)
    · rw [G.leftVal_of_eq_some hm0]
      change (1 : ℝ) < α * (2 / α)
      have hmul : α * (2 / α) = 2 := by field_simp [hα0.ne']
      linarith
    · rw [G.rightVal_of_eq_none hms1]
      change (0 : ℝ) < α * (2 / α)
      positivity

/-- Even on a complete symmetric ($\mu = 1$) 2-by-2 preference graph with a nonempty matching,
the literal converse of Proposition 4 (`prop:LP_alpha_stab1`) fails whenever a right agent is
lonely. -/
theorem lpConstraintOne_counterexample_complete {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ (G : PreferenceGraph (Fin 2) (Fin 2)) (M : Fin 2 ≃. Fin 2),
      G.IsComplete ∧ G.IsMuBounded 1 ∧ G.IsNonemptyMatching M ∧
      G.LPConstraintOne α (assignmentMatrix M) ∧ ¬ G.IsAlphaStable α M := by
  let G : PreferenceGraph (Fin 2) (Fin 2) := {
    v := fun _ _ => 1
    w := fun _ _ => 1
    v_nonneg := fun _ _ => zero_le_one
    w_nonneg := fun _ _ => zero_le_one
  }
  let M : Fin 2 ≃. Fin 2 := PEquiv.single (0 : Fin 2) (0 : Fin 2)
  have hcomp : G.IsComplete :=
    (G.isComplete_iff).mpr fun _ _ => (G.isCompatible_iff).mpr ⟨one_ne_zero, one_ne_zero⟩
  have hm0 : M 0 = some 0 := PEquiv.single_apply 0 0
  have hm1 : M 1 = none := PEquiv.single_apply_of_ne (show (0 : Fin 2) ≠ 1 by decide) (0 : Fin 2)
  have hms0 : M.symm 0 = some 0 := M.eq_some_iff.mpr hm0
  have hms1 : M.symm 1 = none := by
    cases h : M.symm 1 with
    | none => rfl
    | some i =>
      have hi := M.eq_some_iff.mp h
      rcases fin2_cases' i with rfl | rfl
      · rw [hm0] at hi; cases hi
      · rw [hm1] at hi; cases hi
  refine ⟨G, M, hcomp, ?_, ?_, ?_, ?_⟩
  · rw [G.isMuBounded_iff]
    intro _ _ _; simp [G]
  · exact (G.isNonemptyMatching_iff).mpr ⟨G.isMatching_single ((G.isComplete_iff.mp hcomp) 0 0),
      0, 0, hm0⟩
  · rw [G.lpConstraintOne_iff_no_matchedRight_alphaBlocking hα0 M]
    intro i j hjsome hblk
    rw [G.isAlphaBlocking_iff] at hblk
    obtain ⟨_, _, hw⟩ := hblk
    rcases fin2_cases' j with rfl | rfl
    · rw [G.rightVal_of_eq_some hms0] at hw
      change (1 : ℝ) < α * 1 at hw
      linarith
    · rw [hms1] at hjsome; cases hjsome
  · intro hstab
    refine (G.isAlphaStable_iff.mp hstab).2 1 1
      (G.isAlphaBlocking_iff.mpr ⟨(G.isComplete_iff.mp hcomp) 1 1, ?_, ?_⟩)
    · rw [G.leftVal_of_eq_none hm1]
      change (0 : ℝ) < α * 1
      linarith
    · rw [G.rightVal_of_eq_none hms1]
      change (0 : ℝ) < α * 1
      linarith

end Papers.arxiv_2607_17949
