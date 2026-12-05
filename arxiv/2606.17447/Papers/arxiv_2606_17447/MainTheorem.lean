module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orion Shtrezi, "The greedy 3-sumfree
   sequence $S_{1,g,g+1}$", arXiv:2606.17447, https://arxiv.org/abs/2606.17447. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Papers.arxiv_2606_17447.Preliminaries

import Papers.arxiv_2606_17447.Included
import Papers.arxiv_2606_17447.Omitted

/-!
# Main Theorem: Characterization and Eventual Periodicity of $S_{1,g,g+1}$

This module completes the formalization of Orion Shtrezi, *"The greedy 3-sumfree sequence
$S_{1,g,g+1}$"* (`arXiv:2606.17447`), under standard Lean axioms.

Combining the omitted-integer covering theorem and the admitted-integer exclusion theorem by strong
induction on positive integers, we establish the exact set equality $S_{1,g,g+1} = A_g$ for every
integer $g \ge 2$ (`range_greedyThreeSumfreeSeq_eq_admittedSet`), deduce the repaired all-integer
congruence characterization (`mem_range_greedyThreeSumfreeSeq_iff`) together with its nonnegative
and natural-number forms (`mem_range_greedyThreeSumfreeSeq_iff_of_nonneg`,
`natCast_mem_range_greedyThreeSumfreeSeq_iff`), construct the explicit closed-form enumeration
`greedyThreeSumfreeClosedForm` (`greedyThreeSumfreeSeq_eq_closedForm`), verify the preperiod of
length $g + 4$, quasi-periodicity, and eventual periodicity modulo $10g + 3$ with exact period
$2g + 1$, and confirm the concrete OEIS benchmarks `A026471` ($g = 2$) and `A026475` ($g = 3$).

## Main declarations

* `Papers.arxiv_2606_17447.range_greedyThreeSumfreeSeq_eq_admittedSet`,
  `Papers.arxiv_2606_17447.mem_range_greedyThreeSumfreeSeq_iff_mem_admittedSet`: exact equality
  of the range of $S_{1,g,g+1}$ and $A_g$ for $g \ge 2$.
* `Papers.arxiv_2606_17447.mem_range_greedyThreeSumfreeSeq_iff`,
  `Papers.arxiv_2606_17447.mem_range_greedyThreeSumfreeSeq_iff_of_nonneg`,
  `Papers.arxiv_2606_17447.natCast_mem_range_greedyThreeSumfreeSeq_iff`: congruence
  characterization of membership in $S_{1,g,g+1}$ modulo $10g + 3$.
* `Papers.arxiv_2606_17447.neg_counterexample_eq_main`,
  `Papers.arxiv_2606_17447.neg_nineteen_counterexample_two`: negative-integer counterexamples to
  applying the literal congruence formula without a nonnegativity hypothesis.
* `Papers.arxiv_2606_17447.greedyThreeSumfreeClosedForm`,
  `Papers.arxiv_2606_17447.greedyThreeSumfreeSeq_eq_closedForm`: closed-form 0-based indexing of
  $S_{1,g,g+1}$ for $g \ge 2$.
* `Papers.arxiv_2606_17447.greedyThreeSumfreeSeq_add_period`,
  `Papers.arxiv_2606_17447.periodic_greedyThreeSumfreeSeq_mod`,
  `Papers.arxiv_2606_17447.not_periodic_greedyThreeSumfreeSeq_mod_of_lt`,
  `Papers.arxiv_2606_17447.greedyThreeSumfreeSeq_preperiod_sharp`: quasi-periodicity, eventual
  periodicity modulo $10g + 3$ with exact period $2g + 1$, and sharpness of the preperiod $g + 4$.
* `Papers.arxiv_2606_17447.greedyThreeSumfreeSeq_repeatingBlock_mod_first`,
  `Papers.arxiv_2606_17447.greedyThreeSumfreeSeq_repeatingBlock_mod_second`: explicit residue
  block $6g + 2, \dots, 7g + 1, g, \dots, 2g$ modulo $10g + 3$.
* `Papers.arxiv_2606_17447.greedyThreeSumfreeSeq_one_two_three_prefix`,
  `Papers.arxiv_2606_17447.greedyThreeSumfreeSeq_one_three_four_prefix`: concrete prefix
  computations matching OEIS A026471 ($S_{1,2,3}$) and OEIS A026475 ($S_{1,3,4}$).

## Source correspondence

* Theorem 1 and Eq. (1):
  `range_greedyThreeSumfreeSeq_eq_admittedSet`, `mem_range_greedyThreeSumfreeSeq_iff`,
  `mem_range_greedyThreeSumfreeSeq_iff_of_nonneg`, `natCast_mem_range_greedyThreeSumfreeSeq_iff`,
  `periodic_greedyThreeSumfreeSeq_mod`, and `not_periodic_greedyThreeSumfreeSeq_mod_of_lt`.
* Section 1: concrete benchmark sequences $S_{1,2,3}$ (OEIS A026471) and
  $S_{1,3,4}$ (OEIS A026475) in `greedyThreeSumfreeSeq_one_two_three_prefix` and
  `greedyThreeSumfreeSeq_one_three_four_prefix`.
* Section 4 (proof of Theorem 1): strong induction for $S_{1,g,g+1} = A_g$, explicit preperiod
  $1, g, \dots, 2g, 2g + 1, 6g + 1$ of length $g + 4$, and repeating residue block
  $6g + 2, \dots, 7g + 1, g, \dots, 2g$ of length $2g + 1$ modulo $10g + 3$.
-/

public section

namespace Papers.arxiv_2606_17447

/-! ### Exact set equality $S_{1,g,g+1} = A_g$ by strong induction -/

private lemma mem_range_iff_mem_admittedSet_of_le_add_one {g z : ℤ} (hg : 2 ≤ g)
    (hz : z ≤ g + 1) :
    z ∈ Set.range (greedyThreeSumfreeSeq 1 g (g + 1)) ↔ z ∈ admittedSet g := by
  have h1 : Set.range (greedyThreeSumfreeSeq 1 g (g + 1)) ∩ Set.Iic (g + 1) = {1, g, g + 1} :=
    range_greedyThreeSumfreeSeq_inter_Iic (by omega) (by omega)
  have h2 : admittedSet g ∩ Set.Iic (g + 1) = {1, g, g + 1} :=
    admittedSet_inter_Iic_add_one hg
  have h_eq :
      z ∈ Set.range (greedyThreeSumfreeSeq 1 g (g + 1)) ∩ Set.Iic (g + 1) ↔
        z ∈ admittedSet g ∩ Set.Iic (g + 1) := by
    rw [h1, h2]
  simpa only [Set.mem_inter_iff, Set.mem_Iic, hz, and_true] using h_eq

private lemma natCast_mem_range_iff_mem_admittedSet {g : ℤ} (hg : 2 ≤ g) :
    ∀ k : ℕ, (k : ℤ) ∈ Set.range (greedyThreeSumfreeSeq 1 g (g + 1)) ↔
      (k : ℤ) ∈ admittedSet g := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hle : (k : ℤ) ≤ g + 1
    · exact mem_range_iff_mem_admittedSet_of_le_add_one hg hle
    · have hgt : g + 1 < (k : ℤ) := by omega
      have h_inter :
          Set.range (greedyThreeSumfreeSeq 1 g (g + 1)) ∩ Set.Iio (k : ℤ) =
            admittedSet g ∩ Set.Iio (k : ℤ) := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Iio]
        constructor
        · rintro ⟨hu, huk⟩
          refine ⟨?_, huk⟩
          by_cases hu0 : u ≤ 0
          · have hpos : ∀ m : ℕ, 0 < greedyThreeSumfreeSeq 1 g (g + 1) m :=
              greedyThreeSumfreeSeq_pos (by omega) (by omega) (by omega)
            obtain ⟨m, rfl⟩ := hu
            exact False.elim (by have := hpos m; omega)
          · have hu_pos : 0 < u := by omega
            have hlt : u.toNat < k := by omega
            have hu_eq : (u.toNat : ℤ) = u := Int.toNat_of_nonneg (by omega)
            rw [← hu_eq] at hu ⊢
            exact (ih u.toNat hlt).mp hu
        · rintro ⟨hu, huk⟩
          refine ⟨?_, huk⟩
          by_cases hu0 : u ≤ 0
          · have hpos := pos_of_mem_admittedSet hg hu
            omega
          · have hu_pos : 0 < u := by omega
            have hlt : u.toNat < k := by omega
            have hu_eq : (u.toNat : ℤ) = u := Int.toNat_of_nonneg (by omega)
            rw [← hu_eq] at hu ⊢
            exact (ih u.toNat hlt).mpr hu
      rw [mem_range_greedyThreeSumfreeSeq_iff_of_gt (by omega) (by omega) (by omega) hgt,
        h_inter, ← isForced_iff_mem_threeSumSet_Iio hg]
      constructor
      · intro hnot
        by_contra hnotA
        exact hnot (isForced_of_gt_of_notMem_admittedSet hg hgt hnotA)
      · intro hA
        exact not_isForced_of_mem_admittedSet hg hA

/-- For every integer $g \ge 2$, an integer `z` belongs to the range of `greedyThreeSumfreeSeq 1 g
(g + 1)` if and only if `z` belongs to `admittedSet g`. -/
theorem mem_range_greedyThreeSumfreeSeq_iff_mem_admittedSet {g z : ℤ} (hg : 2 ≤ g) :
    z ∈ Set.range (greedyThreeSumfreeSeq 1 g (g + 1)) ↔ z ∈ admittedSet g := by
  by_cases hz : z ≤ 0
  · exact mem_range_iff_mem_admittedSet_of_le_add_one hg (by omega)
  · have hz_eq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
    rw [← hz_eq]
    exact natCast_mem_range_iff_mem_admittedSet hg z.toNat

/-- For every integer $g \ge 2$, the range of `greedyThreeSumfreeSeq 1 g (g + 1)` equals
`admittedSet g`. -/
theorem range_greedyThreeSumfreeSeq_eq_admittedSet {g : ℤ} (hg : 2 ≤ g) :
    Set.range (greedyThreeSumfreeSeq 1 g (g + 1)) = admittedSet g :=
  Set.ext fun _ ↦ mem_range_greedyThreeSumfreeSeq_iff_mem_admittedSet hg

/-! ### Main congruence characterization and negative-integer counterexamples -/

/-- Repaired all-integer congruence characterization of $S_{1,g,g+1}$ modulo $10g + 3$ for
$g \ge 2$: `z` lies in the range of `greedyThreeSumfreeSeq 1 g (g + 1)` if and only if
`z ∈ {1, 2 * g + 1, 6 * g + 1}` or `0 ≤ z` and `z % (10 * g + 3)` belongs to
`[g, 2 * g] ∪ [6 * g + 2, 7 * g + 1]`. -/
theorem mem_range_greedyThreeSumfreeSeq_iff {g z : ℤ} (hg : 2 ≤ g) :
    z ∈ Set.range (greedyThreeSumfreeSeq 1 g (g + 1)) ↔
      z ∈ ({1, 2 * g + 1, 6 * g + 1} : Set ℤ) ∨
        (0 ≤ z ∧ z % (10 * g + 3) ∈ Set.Icc g (2 * g) ∪ Set.Icc (6 * g + 2) (7 * g + 1)) := by
  rw [mem_range_greedyThreeSumfreeSeq_iff_mem_admittedSet hg, mem_admittedSet_iff_mod hg]

/-- Congruence characterization of $S_{1,g,g+1}$ modulo $10g + 3$ for nonnegative integers `0 ≤ z`
when $g \ge 2$. -/
theorem mem_range_greedyThreeSumfreeSeq_iff_of_nonneg {g z : ℤ} (hg : 2 ≤ g) (hz : 0 ≤ z) :
    z ∈ Set.range (greedyThreeSumfreeSeq 1 g (g + 1)) ↔
      z ∈ ({1, 2 * g + 1, 6 * g + 1} : Set ℤ) ∨
        z % (10 * g + 3) ∈ Set.Icc g (2 * g) ∪ Set.Icc (6 * g + 2) (7 * g + 1) := by
  rw [mem_range_greedyThreeSumfreeSeq_iff_mem_admittedSet hg,
    mem_admittedSet_iff_mod_of_nonneg hg hz]

/-- Natural-number specialization of the congruence characterization of $S_{1,g,g+1}$ modulo
$10g + 3$ for $g \ge 2$. -/
theorem natCast_mem_range_greedyThreeSumfreeSeq_iff {g : ℤ} (hg : 2 ≤ g) (n : ℕ) :
    (n : ℤ) ∈ Set.range (greedyThreeSumfreeSeq 1 g (g + 1)) ↔
      (n : ℤ) ∈ ({1, 2 * g + 1, 6 * g + 1} : Set ℤ) ∨
        (n : ℤ) % (10 * g + 3) ∈ Set.Icc g (2 * g) ∪ Set.Icc (6 * g + 2) (7 * g + 1) :=
  mem_range_greedyThreeSumfreeSeq_iff_of_nonneg hg (Int.natCast_nonneg n)

/-- Parametric negative-integer counterexample showing why a nonnegativity hypothesis is required in
the congruence characterization: for every $g \ge 2$, $-(8g + 3)$ has Euclidean residue $2g$ modulo
$10g + 3$, yet belongs to neither `admittedSet g` nor the range of `greedyThreeSumfreeSeq 1 g
(g + 1)`. -/
theorem neg_counterexample_eq_main {g : ℤ} (hg : 2 ≤ g) :
    (-(8 * g + 3)) % (10 * g + 3) ∈ Set.Icc g (2 * g) ∪ Set.Icc (6 * g + 2) (7 * g + 1) ∧
      -(8 * g + 3) ∉ admittedSet g ∧
      -(8 * g + 3) ∉ Set.range (greedyThreeSumfreeSeq 1 g (g + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h_eq : -(8 * g + 3) = 2 * g + (10 * g + 3) * (-1) := by omega
    rw [h_eq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    exact Or.inl ⟨by omega, le_rfl⟩
  · intro hmem
    have hpos := pos_of_mem_admittedSet hg hmem
    omega
  · rw [mem_range_greedyThreeSumfreeSeq_iff_mem_admittedSet hg]
    intro hmem
    have hpos := pos_of_mem_admittedSet hg hmem
    omega

/-- Concrete counterexample at $g = 2$, $z = -19$: $(-19) \bmod 23 = 4 \in [2, 4]$, while
$-19 \notin A_2$ and $-19 \notin S_{1,2,3}$. -/
theorem neg_nineteen_counterexample_two :
    (-19 : ℤ) % (10 * 2 + 3) ∈
        Set.Icc (2 : ℤ) (2 * 2) ∪ Set.Icc (6 * 2 + 2) (7 * 2 + 1) ∧
      (-19 : ℤ) ∉ admittedSet 2 ∧
      (-19 : ℤ) ∉ Set.range (greedyThreeSumfreeSeq 1 2 (2 + 1)) := by
  have h := neg_counterexample_eq_main (g := 2) (by omega)
  have heq : -(8 * (2 : ℤ) + 3) = -19 := by omega
  rwa [heq] at h

/-! ### Closed-form indexing, preperiod, and eventual periodicity -/

/-- Explicit closed-form 0-based enumeration of `admittedSet g` (and hence of
`greedyThreeSumfreeSeq 1 g (g + 1)`) for $g \ge 2$: a preperiod of length $g + 4$ given by
$1, g, g + 1, \dots, 2g, 2g + 1, 6g + 1$, followed by blocks of length $2g + 1$ running through
$k(10g + 3) + [6g + 2, 7g + 1]$ and $(k + 1)(10g + 3) + [g, 2g]$. -/
def greedyThreeSumfreeClosedForm (g : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 1
  else if (n : ℤ) ≤ g + 1 then g + (n : ℤ) - 1
  else if (n : ℤ) = g + 2 then 2 * g + 1
  else if (n : ℤ) = g + 3 then 6 * g + 1
  else
    let mIdx := n - (g + 4).toNat
    let p := (2 * g + 1).toNat
    let k := mIdx / p
    let r := mIdx % p
    if (r : ℤ) < g then (k : ℤ) * (10 * g + 3) + (6 * g + 2 + (r : ℤ))
    else ((k + 1 : ℕ) : ℤ) * (10 * g + 3) + (r : ℤ)

/-- Unfolding identity for `greedyThreeSumfreeClosedForm`. -/
theorem greedyThreeSumfreeClosedForm_def (g : ℤ) (n : ℕ) :
    greedyThreeSumfreeClosedForm g n =
      if n = 0 then 1
      else if (n : ℤ) ≤ g + 1 then g + (n : ℤ) - 1
      else if (n : ℤ) = g + 2 then 2 * g + 1
      else if (n : ℤ) = g + 3 then 6 * g + 1
      else
        let mIdx := n - (g + 4).toNat
        let p := (2 * g + 1).toNat
        let k := mIdx / p
        let r := mIdx % p
        if (r : ℤ) < g then (k : ℤ) * (10 * g + 3) + (6 * g + 2 + (r : ℤ))
        else ((k + 1 : ℕ) : ℤ) * (10 * g + 3) + (r : ℤ) := by
  rfl

private lemma closedForm_zero (g : ℤ) : greedyThreeSumfreeClosedForm g 0 = 1 := by
  rw [greedyThreeSumfreeClosedForm_def]
  split_ifs <;> first | rfl | omega

private lemma closedForm_Icc {g : ℤ} {i : ℕ} (hi1 : 1 ≤ i) (hi2 : (i : ℤ) ≤ g + 1) :
    greedyThreeSumfreeClosedForm g i = g + (i : ℤ) - 1 := by
  rw [greedyThreeSumfreeClosedForm_def]
  split_ifs <;> first | rfl | omega

private lemma closedForm_add_two {g : ℤ} {n : ℕ} (hg : 2 ≤ g) (hn : (n : ℤ) = g + 2) :
    greedyThreeSumfreeClosedForm g n = 2 * g + 1 := by
  rw [greedyThreeSumfreeClosedForm_def]
  split_ifs <;> first | rfl | omega

private lemma closedForm_add_three {g : ℤ} {n : ℕ} (hg : 2 ≤ g) (hn : (n : ℤ) = g + 3) :
    greedyThreeSumfreeClosedForm g n = 6 * g + 1 := by
  rw [greedyThreeSumfreeClosedForm_def]
  split_ifs <;> first | rfl | omega

private lemma closedForm_tail {g : ℤ} {n : ℕ} (hg : 2 ≤ g) (hn : g + 4 ≤ (n : ℤ)) :
    greedyThreeSumfreeClosedForm g n =
      if (((n - (g + 4).toNat) % (2 * g + 1).toNat : ℕ) : ℤ) < g then
        (((n - (g + 4).toNat) / (2 * g + 1).toNat : ℕ) : ℤ) * (10 * g + 3) +
          (6 * g + 2 + (((n - (g + 4).toNat) % (2 * g + 1).toNat : ℕ) : ℤ))
      else
        ((((n - (g + 4).toNat) / (2 * g + 1).toNat + 1 : ℕ) : ℤ)) * (10 * g + 3) +
          (((n - (g + 4).toNat) % (2 * g + 1).toNat : ℕ) : ℤ) := by
  rw [greedyThreeSumfreeClosedForm_def]
  dsimp only
  split_ifs <;> omega

private lemma closedForm_tail_step_lt {g : ℤ} (hg : 2 ≤ g) (k r : ℕ)
    (hr : r < (2 * g + 1).toNat) :
    greedyThreeSumfreeClosedForm g ((g + 4).toNat + k * (2 * g + 1).toNat + r) =
      if (r : ℤ) < g then (k : ℤ) * (10 * g + 3) + (6 * g + 2 + (r : ℤ))
      else ((k + 1 : ℕ) : ℤ) * (10 * g + 3) + (r : ℤ) := by
  have hn : g + 4 ≤ (((g + 4).toNat + k * (2 * g + 1).toNat + r : ℕ) : ℤ) := by omega
  have hm_eq :
      ((g + 4).toNat + k * (2 * g + 1).toNat + r) - (g + 4).toNat =
        k * (2 * g + 1).toNat + r := by
    omega
  have hp_pos : 0 < (2 * g + 1).toNat := by omega
  have hdiv : (k * (2 * g + 1).toNat + r) / (2 * g + 1).toNat = k := by
    rw [Nat.mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hr, add_zero]
  have hmod : (k * (2 * g + 1).toNat + r) % (2 * g + 1).toNat = r := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rw [closedForm_tail hg hn, hm_eq, hdiv, hmod]

/-- For every integer $g \ge 2$, `greedyThreeSumfreeClosedForm g` is strictly increasing. -/
theorem strictMono_greedyThreeSumfreeClosedForm {g : ℤ} (hg : 2 ≤ g) :
    StrictMono (greedyThreeSumfreeClosedForm g) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  by_cases h0 : n = 0
  · subst h0
    rw [closedForm_zero, closedForm_Icc le_rfl (by omega)]
    omega
  · by_cases h1 : (n : ℤ) + 1 ≤ g + 1
    · rw [closedForm_Icc (by omega) (by omega), closedForm_Icc (by omega) (by omega)]
      push_cast
      omega
    · by_cases h2 : (n : ℤ) = g + 1
      · rw [closedForm_Icc (by omega) (by omega), closedForm_add_two hg (by omega)]
        omega
      · by_cases h3 : (n : ℤ) = g + 2
        · rw [closedForm_add_two hg h3, closedForm_add_three hg (by omega)]
          omega
        · by_cases h4 : (n : ℤ) = g + 3
          · have hsucc : n + 1 = (g + 4).toNat + 0 * (2 * g + 1).toNat + 0 := by omega
            rw [closedForm_add_three hg h4, hsucc, closedForm_tail_step_lt hg 0 0 (by omega)]
            split_ifs <;> omega
          · have hn4 : g + 4 ≤ (n : ℤ) := by omega
            have hp_pos : 0 < (2 * g + 1).toNat := by omega
            let mIdx := n - (g + 4).toNat
            let k := mIdx / (2 * g + 1).toNat
            let r := mIdx % (2 * g + 1).toNat
            have hr_lt : r < (2 * g + 1).toNat := Nat.mod_lt mIdx hp_pos
            have hm_decomp : mIdx = k * (2 * g + 1).toNat + r := by
              have hdm := Nat.div_add_mod mIdx (2 * g + 1).toNat
              dsimp only [k, r]
              rw [Nat.mul_comm] at hdm
              omega
            have hn_eq : n = (g + 4).toNat + k * (2 * g + 1).toNat + r := by omega
            have hn_val := closedForm_tail_step_lt hg k r hr_lt
            rw [← hn_eq] at hn_val
            by_cases hr1 : r + 1 < (2 * g + 1).toNat
            · have hsucc_eq : n + 1 = (g + 4).toNat + k * (2 * g + 1).toNat + (r + 1) := by omega
              have hsucc_val := closedForm_tail_step_lt hg k (r + 1) hr1
              rw [← hsucc_eq] at hsucc_val
              have hk_succ : ((k + 1 : ℕ) : ℤ) * (10 * g + 3) =
                  (k : ℤ) * (10 * g + 3) + (10 * g + 3) := by
                push_cast
                rw [add_mul, one_mul]
              rw [hn_val, hsucc_val]
              simp only [hk_succ]
              split_ifs <;> push_cast at * <;> omega
            · have hr_eq_p : r + 1 = (2 * g + 1).toNat := by omega
              have hsucc_eq : n + 1 = (g + 4).toNat + (k + 1) * (2 * g + 1).toNat + 0 := by
                have hmul :
                    (k + 1) * (2 * g + 1).toNat =
                      k * (2 * g + 1).toNat + (2 * g + 1).toNat := by
                  rw [add_mul, one_mul]
                omega
              have hsucc_val := closedForm_tail_step_lt hg (k + 1) 0 hp_pos
              rw [← hsucc_eq] at hsucc_val
              rw [hn_val, hsucc_val]
              split_ifs <;> · push_cast; omega

/-- For every integer $g \ge 2$, the range of `greedyThreeSumfreeClosedForm g` equals
`admittedSet g`. -/
theorem range_greedyThreeSumfreeClosedForm {g : ℤ} (hg : 2 ≤ g) :
    Set.range (greedyThreeSumfreeClosedForm g) = admittedSet g := by
  ext z
  constructor
  · rintro ⟨n, rfl⟩
    by_cases h0 : n = 0
    · subst h0
      rw [closedForm_zero]
      exact one_mem_admittedSet g
    · by_cases h1 : (n : ℤ) ≤ g + 1
      · rw [closedForm_Icc (by omega) h1]
        exact blockI_subset_admittedSet g 0 (mem_blockI.mpr ⟨by simp; omega, by simp; omega⟩)
      · by_cases h2 : (n : ℤ) = g + 2
        · rw [closedForm_add_two hg h2]
          exact two_mul_add_one_mem_admittedSet g
        · by_cases h3 : (n : ℤ) = g + 3
          · rw [closedForm_add_three hg h3]
            exact six_mul_add_one_mem_admittedSet g
          · have hn4 : g + 4 ≤ (n : ℤ) := by omega
            have hp_pos : 0 < (2 * g + 1).toNat := by omega
            let mIdx := n - (g + 4).toNat
            let k := mIdx / (2 * g + 1).toNat
            let r := mIdx % (2 * g + 1).toNat
            have hr_lt : r < (2 * g + 1).toNat := Nat.mod_lt mIdx hp_pos
            have hm_decomp : mIdx = k * (2 * g + 1).toNat + r := by
              have hdm := Nat.div_add_mod mIdx (2 * g + 1).toNat
              dsimp only [k, r]
              rw [Nat.mul_comm] at hdm
              omega
            have hn_eq : n = (g + 4).toNat + k * (2 * g + 1).toNat + r := by omega
            have hval := closedForm_tail_step_lt hg k r hr_lt
            rw [← hn_eq] at hval
            rw [hval]
            split_ifs with hrg
            · exact blockJ_subset_admittedSet g k (mem_blockJ.mpr ⟨by omega, by omega⟩)
            · exact blockI_subset_admittedSet g (k + 1) (mem_blockI.mpr ⟨by omega, by omega⟩)
  · intro hz
    rw [mem_admittedSet] at hz
    rcases hz with rfl | rfl | rfl | ⟨k, hkI | hkJ⟩
    · exact ⟨0, closedForm_zero g⟩
    · refine ⟨(g + 2).toNat, closedForm_add_two hg (by omega)⟩
    · refine ⟨(g + 3).toNat, closedForm_add_three hg (by omega)⟩
    · rw [mem_blockI] at hkI
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [Nat.cast_zero, zero_mul, zero_add] at hkI
        refine ⟨(z - g + 1).toNat, ?_⟩
        rw [closedForm_Icc (by omega) (by omega)]
        omega
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        let r := (z - ((k' + 1 : ℕ) : ℤ) * (10 * g + 3)).toNat
        have hr_lt : r < (2 * g + 1).toNat := by omega
        have hr_ge : g ≤ (r : ℤ) := by omega
        refine ⟨(g + 4).toNat + k' * (2 * g + 1).toNat + r, ?_⟩
        rw [closedForm_tail_step_lt hg k' r hr_lt]
        split_ifs <;> omega
    · rw [mem_blockJ] at hkJ
      let r := (z - (k : ℤ) * (10 * g + 3) - (6 * g + 2)).toNat
      have hr_lt : r < (2 * g + 1).toNat := by omega
      have hrg : (r : ℤ) < g := by omega
      refine ⟨(g + 4).toNat + k * (2 * g + 1).toNat + r, ?_⟩
      rw [closedForm_tail_step_lt hg k r hr_lt]
      split_ifs; omega

private lemma eq_of_strictMono_of_range_eq {f h : ℕ → ℤ} (hf : StrictMono f) (hh : StrictMono h)
    (hrange : Set.range f = Set.range h) : ∀ n : ℕ, f n = h n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hfn_mem : f n ∈ Set.range h := hrange ▸ ⟨n, rfl⟩
    obtain ⟨k, hk⟩ := hfn_mem
    have hnk : n ≤ k := by
      by_contra hlt
      have hkn : k < n := by omega
      have heq : f k = f n := (ih k hkn).trans hk
      exact absurd (hf.injective heq) (by omega)
    have hhn_mem : h n ∈ Set.range f := hrange.symm ▸ ⟨n, rfl⟩
    obtain ⟨l, hl⟩ := hhn_mem
    have hnl : n ≤ l := by
      by_contra hlt
      have hln : l < n := by omega
      have heq : h l = h n := (ih l hln).symm.trans hl
      exact absurd (hh.injective heq) (by omega)
    exact le_antisymm (hl ▸ hf.monotone hnl) (hk ▸ hh.monotone hnk)

/-- For every integer $g \ge 2$ and index $n \in \mathbb{N}$, the $n$-th term of
`greedyThreeSumfreeSeq 1 g (g + 1)` equals `greedyThreeSumfreeClosedForm g n`. -/
theorem greedyThreeSumfreeSeq_eq_closedForm {g : ℤ} (hg : 2 ≤ g) (n : ℕ) :
    greedyThreeSumfreeSeq 1 g (g + 1) n = greedyThreeSumfreeClosedForm g n :=
  eq_of_strictMono_of_range_eq (strictMono_greedyThreeSumfreeSeq (by omega) (by omega))
    (strictMono_greedyThreeSumfreeClosedForm hg)
    ((range_greedyThreeSumfreeSeq_eq_admittedSet hg).trans
      (range_greedyThreeSumfreeClosedForm hg).symm)
    n

/-- Preperiod formula on the initial block $I_0 = [g, 2g]$: for $1 \le i \le g + 1$, the $i$-th
term of `greedyThreeSumfreeSeq 1 g (g + 1)` is `g + i - 1`. -/
theorem greedyThreeSumfreeSeq_preperiod_Icc {g : ℤ} (hg : 2 ≤ g) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : (i : ℤ) ≤ g + 1) :
    greedyThreeSumfreeSeq 1 g (g + 1) i = g + (i : ℤ) - 1 := by
  rw [greedyThreeSumfreeSeq_eq_closedForm hg i, closedForm_Icc hi1 hi2]

/-- Preperiod term at 0-based index `g + 2`: `greedyThreeSumfreeSeq 1 g (g + 1) (g + 2).toNat`
equals `2 * g + 1`. -/
theorem greedyThreeSumfreeSeq_preperiod_two_mul_add_one {g : ℤ} (hg : 2 ≤ g) :
    greedyThreeSumfreeSeq 1 g (g + 1) (g + 2).toNat = 2 * g + 1 := by
  rw [greedyThreeSumfreeSeq_eq_closedForm hg _, closedForm_add_two hg (by omega)]

/-- Preperiod term at 0-based index `g + 3`: `greedyThreeSumfreeSeq 1 g (g + 1) (g + 3).toNat`
equals `6 * g + 1`. -/
theorem greedyThreeSumfreeSeq_preperiod_six_mul_add_one {g : ℤ} (hg : 2 ≤ g) :
    greedyThreeSumfreeSeq 1 g (g + 1) (g + 3).toNat = 6 * g + 1 := by
  rw [greedyThreeSumfreeSeq_eq_closedForm hg _, closedForm_add_three hg (by omega)]

/-- Quasi-periodicity after the preperiod of length $g + 4$: for every $n \ge g + 4$, advancing
the index by $2g + 1$ increases the value of `greedyThreeSumfreeSeq 1 g (g + 1)` by $10g + 3$. -/
theorem greedyThreeSumfreeSeq_add_period {g : ℤ} (hg : 2 ≤ g) {n : ℕ} (hn : g + 4 ≤ (n : ℤ)) :
    greedyThreeSumfreeSeq 1 g (g + 1) (n + (2 * g + 1).toNat) =
      greedyThreeSumfreeSeq 1 g (g + 1) n + (10 * g + 3) := by
  rw [greedyThreeSumfreeSeq_eq_closedForm hg _, greedyThreeSumfreeSeq_eq_closedForm hg n]
  have hp_pos : 0 < (2 * g + 1).toNat := by omega
  have hshift :
      n + (2 * g + 1).toNat - (g + 4).toNat = (n - (g + 4).toNat) + (2 * g + 1).toNat := by
    omega
  have hdiv :
      ((n - (g + 4).toNat) + (2 * g + 1).toNat) / (2 * g + 1).toNat =
        (n - (g + 4).toNat) / (2 * g + 1).toNat + 1 :=
    Nat.add_div_right (n - (g + 4).toNat) hp_pos
  have hmod :
      ((n - (g + 4).toNat) + (2 * g + 1).toNat) % (2 * g + 1).toNat =
        (n - (g + 4).toNat) % (2 * g + 1).toNat :=
    Nat.add_mod_right (n - (g + 4).toNat) (2 * g + 1).toNat
  rw [closedForm_tail hg (by omega), closedForm_tail hg hn, hshift, hdiv, hmod]
  split_ifs <;> · push_cast; rw [add_mul, one_mul]; omega

/-- Periodicity of residues modulo `10 * g + 3` after the preperiod of length $g + 4$: for every
$n \ge g + 4$, shifting the index by $2g + 1$ preserves the remainder modulo $10g + 3$. -/
theorem greedyThreeSumfreeSeq_add_period_mod {g : ℤ} (hg : 2 ≤ g) {n : ℕ}
    (hn : g + 4 ≤ (n : ℤ)) :
    greedyThreeSumfreeSeq 1 g (g + 1) (n + (2 * g + 1).toNat) % (10 * g + 3) =
      greedyThreeSumfreeSeq 1 g (g + 1) n % (10 * g + 3) := by
  rw [greedyThreeSumfreeSeq_add_period hg hn, Int.add_emod_right]

/-- After the first $g + 4$ terms, `greedyThreeSumfreeSeq 1 g (g + 1)` modulo `10 * g + 3` is
periodic with period `2 * g + 1`. -/
theorem periodic_greedyThreeSumfreeSeq_mod {g : ℤ} (hg : 2 ≤ g) :
    Function.Periodic
      (fun n : ℕ ↦ greedyThreeSumfreeSeq 1 g (g + 1) ((g + 4).toNat + n) % (10 * g + 3))
      (2 * g + 1).toNat := by
  intro n
  dsimp only
  rw [← add_assoc]
  exact greedyThreeSumfreeSeq_add_period_mod hg (by omega)

/-- First half of the repeating residue block modulo `10 * g + 3`: for $0 \le j < g$, the term at
index `(g + 4) + k * (2 * g + 1) + j` has residue `6 * g + 2 + j` modulo `10 * g + 3`. -/
theorem greedyThreeSumfreeSeq_repeatingBlock_mod_first {g : ℤ} (hg : 2 ≤ g) (k : ℕ)
    {j : ℕ} (hj : (j : ℤ) < g) :
    greedyThreeSumfreeSeq 1 g (g + 1) ((g + 4).toNat + k * (2 * g + 1).toNat + j) %
        (10 * g + 3) =
      6 * g + 2 + (j : ℤ) := by
  rw [greedyThreeSumfreeSeq_eq_closedForm hg _, closedForm_tail_step_lt hg k j (by omega)]
  split_ifs
  have heq : (k : ℤ) * (10 * g + 3) + (6 * g + 2 + (j : ℤ)) =
      (6 * g + 2 + (j : ℤ)) + (10 * g + 3) * (k : ℤ) := by
    rw [mul_comm (k : ℤ), add_comm]
  rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

/-- Second half of the repeating residue block modulo `10 * g + 3`: for $g \le j < 2g + 1$, the
term at index `(g + 4) + k * (2 * g + 1) + j` has residue `j` modulo `10 * g + 3`. -/
theorem greedyThreeSumfreeSeq_repeatingBlock_mod_second {g : ℤ} (hg : 2 ≤ g) (k : ℕ)
    {j : ℕ} (hj1 : g ≤ (j : ℤ)) (hj2 : (j : ℤ) < 2 * g + 1) :
    greedyThreeSumfreeSeq 1 g (g + 1) ((g + 4).toNat + k * (2 * g + 1).toNat + j) %
        (10 * g + 3) =
      (j : ℤ) := by
  rw [greedyThreeSumfreeSeq_eq_closedForm hg _, closedForm_tail_step_lt hg k j (by omega)]
  split_ifs with hjg
  · omega
  · have heq : ((k + 1 : ℕ) : ℤ) * (10 * g + 3) + (j : ℤ) =
        (j : ℤ) + (10 * g + 3) * ((k + 1 : ℕ) : ℤ) := by
      rw [mul_comm ((k + 1 : ℕ) : ℤ), add_comm]
    rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

/-- Exactness (minimality) of the period `2 * g + 1`: no positive integer `d < 2 * g + 1` is a
period of the tail of `greedyThreeSumfreeSeq 1 g (g + 1)` modulo `10 * g + 3`. -/
theorem not_periodic_greedyThreeSumfreeSeq_mod_of_lt {g : ℤ} (hg : 2 ≤ g) {d : ℕ}
    (hd0 : 0 < d) (hd : (d : ℤ) < 2 * g + 1) :
    ¬ Function.Periodic
        (fun n : ℕ ↦ greedyThreeSumfreeSeq 1 g (g + 1) ((g + 4).toNat + n) % (10 * g + 3)) d := by
  intro hper
  have h0 := hper 0
  simp only [zero_add] at h0
  have hr0 :
      greedyThreeSumfreeSeq 1 g (g + 1) ((g + 4).toNat + 0) % (10 * g + 3) = 6 * g + 2 := by
    have hrep := greedyThreeSumfreeSeq_repeatingBlock_mod_first hg 0 (j := 0) (by omega)
    simpa only [zero_mul, add_zero, Nat.cast_zero] using hrep
  by_cases hdg : (d : ℤ) < g
  · have hrd :
        greedyThreeSumfreeSeq 1 g (g + 1) ((g + 4).toNat + d) % (10 * g + 3) =
          6 * g + 2 + (d : ℤ) := by
      have hrep := greedyThreeSumfreeSeq_repeatingBlock_mod_first hg 0 hdg
      simpa only [zero_mul, add_zero] using hrep
    rw [hrd, hr0] at h0
    omega
  · have hrd :
        greedyThreeSumfreeSeq 1 g (g + 1) ((g + 4).toNat + d) % (10 * g + 3) = (d : ℤ) := by
      have hrep := greedyThreeSumfreeSeq_repeatingBlock_mod_second hg 0 (by omega) hd
      simpa only [zero_mul, add_zero] using hrep
    rw [hrd, hr0] at h0
    omega

/-- Sharpness of the preperiod length $g + 4$: the last preperiod term at 0-based index `g + 3`
does not match the term `2 * g + 1` steps later modulo `10 * g + 3`. -/
theorem greedyThreeSumfreeSeq_preperiod_sharp {g : ℤ} (hg : 2 ≤ g) :
    greedyThreeSumfreeSeq 1 g (g + 1) ((g + 3).toNat + (2 * g + 1).toNat) % (10 * g + 3) ≠
      greedyThreeSumfreeSeq 1 g (g + 1) (g + 3).toNat % (10 * g + 3) := by
  have hidx :
      (g + 3).toNat + (2 * g + 1).toNat =
        (g + 4).toNat + 0 * (2 * g + 1).toNat + (2 * g).toNat := by
    omega
  have hlhs :
      greedyThreeSumfreeSeq 1 g (g + 1) ((g + 3).toNat + (2 * g + 1).toNat) % (10 * g + 3) =
        2 * g := by
    rw [hidx, greedyThreeSumfreeSeq_repeatingBlock_mod_second hg 0 (by omega) (by omega)]
    omega
  have hrhs :
      greedyThreeSumfreeSeq 1 g (g + 1) (g + 3).toNat % (10 * g + 3) = 6 * g + 1 := by
    rw [greedyThreeSumfreeSeq_preperiod_six_mul_add_one hg,
      Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hlhs, hrhs]
  omega

/-! ### Intended-domain concrete benchmarks: OEIS A026471 ($S_{1,2,3}$) and A026475 ($S_{1,3,4}$) -/

private lemma list_ofFn_eleven (f : ℕ → ℤ) :
    List.ofFn (fun i : Fin 11 ↦ f i) =
      [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10] := by
  simp [List.ofFn_succ]

/-- Concrete benchmark for $g = 2$ (OEIS A026471): the first eleven terms of
`greedyThreeSumfreeSeq 1 2 3` are `[1, 2, 3, 4, 5, 13, 14, 15, 25, 26, 27]`. -/
theorem greedyThreeSumfreeSeq_one_two_three_prefix :
    List.ofFn (fun i : Fin 11 ↦ greedyThreeSumfreeSeq 1 2 3 i) =
      [1, 2, 3, 4, 5, 13, 14, 15, 25, 26, 27] := by
  have h3 : (3 : ℤ) = 2 + 1 := rfl
  rw [list_ofFn_eleven (fun n ↦ greedyThreeSumfreeSeq 1 2 3 n)]
  simp only [h3, greedyThreeSumfreeSeq_eq_closedForm (g := 2) (by omega)]
  decide

/-- Concrete benchmark for $g = 3$ (OEIS A026475): the first eleven terms of
`greedyThreeSumfreeSeq 1 3 4` are `[1, 3, 4, 5, 6, 7, 19, 20, 21, 22, 36]`. -/
theorem greedyThreeSumfreeSeq_one_three_four_prefix :
    List.ofFn (fun i : Fin 11 ↦ greedyThreeSumfreeSeq 1 3 4 i) =
      [1, 3, 4, 5, 6, 7, 19, 20, 21, 22, 36] := by
  have h4 : (4 : ℤ) = 3 + 1 := rfl
  rw [list_ofFn_eleven (fun n ↦ greedyThreeSumfreeSeq 1 3 4 n)]
  simp only [h4, greedyThreeSumfreeSeq_eq_closedForm (g := 3) (by omega)]
  decide

end Papers.arxiv_2606_17447
