module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "On a conjecture
   concerning antipodal labelings for cycles", arXiv:2609.29477,
   https://arxiv.org/abs/2609.29477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29477.QuotientWalk
public import Papers.arxiv_2609_29477.UpperBound

/-!
# Proof of Juan and Liu's Conjecture on Antipodal Labelings for Cycles

This module completes the proof of Theorem 1 from Section 2 (lines
185--433) of John M. Campbell, *"On a conjecture concerning antipodal labelings for cycles"*
(`arXiv:2609.29477`):

* `OrderedAntipodalLabeling.two_mul_sub_two_le_fStep_add_sum_epsilonStep`: Equation (37),
  $f_0 + f_{4k-2} + \sum_{i=0}^{4k-3} \varepsilon_i \geq 2k - 2$.
* `OrderedAntipodalLabeling.sum_epsilonStep_eq`: Equation (38),
  $\sum_{i=0}^{4k-3} \varepsilon_i = 2 \sum_{i=0}^{4k-2} f_i - f_0 - f_{4k-2} - (4k - 2)k$.
* `OrderedAntipodalLabeling.fStep_add_sum_epsilonStep_eq`: Equation (39),
  $f_0 + f_{4k-2} + \sum_{i=0}^{4k-3} \varepsilon_i = 2\mathrm{sp}(f) - (4k - 2)k$.
* `two_mul_sq_sub_one_le_labelingSpan`: Equation (40),
  $\mathrm{sp}(f) \geq 2k^2 - 1$ for every antipodal labeling $f$ of $C_{4k}$.
* `two_mul_sq_sub_one_le_antipodalNumber_cycleGraph_four_mul`: Equation (4),
  $\mathrm{an}(C_{4k}) \geq 2k^2 - 1$ for every positive integer $k$.
* `main_theorem` / `antipodalNumber_cycleGraph_four_mul`: **Theorem 1**,
  $\mathrm{an}(C_{4k}) = 2k^2 - 1$ for every positive integer $k$.
* `antipodalNumber_cycleGraph_eight` and `remark_correction_suboptimal`: the $C_8$ evaluation
  $\mathrm{an}(C_8) = 7 < 9 = \mathrm{sp}(\text{remarkSpanNineLabeling})$ from Remark 1.
-/

public section

namespace Papers.arxiv_2609_29477

open SimpleGraph

namespace OrderedAntipodalLabeling

variable {k : ℕ} [NeZero k] (L : OrderedAntipodalLabeling k)

/-- Equation (37):
$f_0 + f_{4k-2} + \sum_{i=0}^{4k-3} \varepsilon_i \geq 2k - 2$. -/
theorem two_mul_sub_two_le_fStep_add_sum_epsilonStep :
    2 * k - 2 ≤ L.fStep 0 + L.fStep (4 * k - 2) +
      ∑ i ∈ Finset.range (4 * k - 2), L.epsilonStep i :=
  L.two_mul_sub_two_le_metW.trans L.metW_le

private theorem sum_pair_fStep_eq (m : ℕ) :
    L.fStep 0 + L.fStep m + ∑ i ∈ Finset.range m, (L.fStep i + L.fStep (i + 1)) =
      2 * ∑ i ∈ Finset.range (m + 1), L.fStep i := by
  rw [Finset.sum_add_distrib]
  have h1 : (∑ i ∈ Finset.range m, L.fStep i) + L.fStep m =
      ∑ i ∈ Finset.range (m + 1), L.fStep i :=
    (Finset.sum_range_succ L.fStep m).symm
  have h2 : (∑ i ∈ Finset.range m, L.fStep (i + 1)) + L.fStep 0 =
      ∑ i ∈ Finset.range (m + 1), L.fStep i :=
    (Finset.sum_range_succ' L.fStep m).symm
  omega

/-- Additive form of the reindexing identity (Equation (38), ):
$f_0 + f_{4k-2} + \sum_{i=0}^{4k-3} \varepsilon_i + (4k - 2)k = 2 \sum_{i=0}^{4k-2} f_i$. -/
theorem fStep_add_sum_epsilonStep_add_eq_two_mul_sum_fStep :
    L.fStep 0 + L.fStep (4 * k - 2) +
      (∑ i ∈ Finset.range (4 * k - 2), L.epsilonStep i) + (4 * k - 2) * k =
      2 * ∑ i ∈ Finset.range (4 * k - 1), L.fStep i := by
  have hk : 0 < k := L.hk_pos
  have hsum :
      (∑ i ∈ Finset.range (4 * k - 2), L.epsilonStep i) + (4 * k - 2) * k =
        ∑ i ∈ Finset.range (4 * k - 2), (L.fStep i + L.fStep (i + 1)) := by
    have hconst : (4 * k - 2) * k = ∑ _i ∈ Finset.range (4 * k - 2), k := by
      simp [Finset.sum_const, Finset.card_range]
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [add_comm, L.add_epsilonStep hi]
  have hpair := L.sum_pair_fStep_eq (4 * k - 2)
  rw [show 4 * k - 2 + 1 = 4 * k - 1 by omega] at hpair
  omega

/-- Equation (38):
$\sum_{i=0}^{4k-3} \varepsilon_i = 2 \sum_{i=0}^{4k-2} f_i - f_0 - f_{4k-2} - (4k - 2)k$. -/
theorem sum_epsilonStep_eq :
    ∑ i ∈ Finset.range (4 * k - 2), L.epsilonStep i =
      2 * (∑ i ∈ Finset.range (4 * k - 1), L.fStep i) -
        L.fStep 0 - L.fStep (4 * k - 2) - (4 * k - 2) * k := by
  have h := L.fStep_add_sum_epsilonStep_add_eq_two_mul_sum_fStep
  omega

/-- Additive form of Equation (39):
$f_0 + f_{4k-2} + \sum_{i=0}^{4k-3} \varepsilon_i + (4k - 2)k = 2\mathrm{sp}(f)$. -/
theorem fStep_add_sum_epsilonStep_add_eq_two_mul_labelingSpan :
    L.fStep 0 + L.fStep (4 * k - 2) +
      (∑ i ∈ Finset.range (4 * k - 2), L.epsilonStep i) + (4 * k - 2) * k =
      2 * labelingSpan L.f := by
  rw [L.labelingSpan_eq_sum_fStep, L.fStep_add_sum_epsilonStep_add_eq_two_mul_sum_fStep]

/-- Equation (39):
$f_0 + f_{4k-2} + \sum_{i=0}^{4k-3} \varepsilon_i = 2\mathrm{sp}(f) - (4k - 2)k$. -/
theorem fStep_add_sum_epsilonStep_eq :
    L.fStep 0 + L.fStep (4 * k - 2) +
      ∑ i ∈ Finset.range (4 * k - 2), L.epsilonStep i =
      2 * labelingSpan L.f - (4 * k - 2) * k := by
  have h := L.fStep_add_sum_epsilonStep_add_eq_two_mul_labelingSpan
  omega

/-- Equation (40) for a normalized ordered antipodal labeling $L$:
$\mathrm{sp}(f) \geq 2k^2 - 1$. -/
theorem two_mul_sq_sub_one_le_labelingSpan :
    2 * k ^ 2 - 1 ≤ labelingSpan L.f := by
  have hk : 0 < k := L.hk_pos
  have h1 := L.two_mul_sub_two_le_fStep_add_sum_epsilonStep
  have h2 := L.fStep_add_sum_epsilonStep_add_eq_two_mul_labelingSpan
  have h3 : (2 * k - 2) + (4 * k - 2) * k + 2 = 4 * k ^ 2 := by
    cases k with
    | zero => omega
    | succ m =>
      have hsub1 : 2 * (m + 1) - 2 = 2 * m := by omega
      have hsub2 : 4 * (m + 1) - 2 = 4 * m + 2 := by omega
      rw [hsub1, hsub2]
      ring
  omega

end OrderedAntipodalLabeling

/-! ## General lower bound and proof of Theorem 1 -/

/-- Equation (40):
For every positive integer $k$ and every antipodal labeling $f$ of $C_{4k}$,
$\mathrm{sp}(f) \geq 2k^2 - 1$. -/
theorem two_mul_sq_sub_one_le_labelingSpan {k : ℕ} (hk : 1 ≤ k)
    {f : Fin (4 * k) → ℕ} (hf : IsAntipodalLabeling (cycleGraph (4 * k)) f) :
    2 * k ^ 2 - 1 ≤ labelingSpan f := by
  have : NeZero k := ⟨by omega⟩
  let L := OrderedAntipodalLabeling.ofAntipodalLabeling f hf
  rw [← OrderedAntipodalLabeling.labelingSpan_ofAntipodalLabeling f hf]
  exact L.two_mul_sq_sub_one_le_labelingSpan

/-- Equation (4) (, Section 2, lines 133--136, 429--430):
$\mathrm{an}(C_{4k}) \geq 2k^2 - 1$ for every positive integer $k$. -/
theorem two_mul_sq_sub_one_le_antipodalNumber_cycleGraph_four_mul {k : ℕ} (hk : 1 ≤ k) :
    2 * k ^ 2 - 1 ≤ antipodalNumber (cycleGraph (4 * k)) :=
  le_antipodalNumber_of_forall fun _ hf ↦ two_mul_sq_sub_one_le_labelingSpan hk hf

/-- Equation (3) (, Juan and Liu 2012, Theorem 9):
$2k^2 - \lfloor k / 2 \rfloor \leq \mathrm{an}(C_{4k}) \leq 2k^2 - 1$ for every integer $k > 1$. -/
theorem juanLiu_bounds_cycleGraph_four_mul {k : ℕ} (hk : 1 < k) :
    2 * k ^ 2 - k / 2 ≤ antipodalNumber (cycleGraph (4 * k)) ∧
      antipodalNumber (cycleGraph (4 * k)) ≤ 2 * k ^ 2 - 1 := by
  have hk1 : 1 ≤ k := by omega
  have hlow := two_mul_sq_sub_one_le_antipodalNumber_cycleGraph_four_mul hk1
  have hhigh := antipodalNumber_cycleGraph_four_mul_le hk1
  refine ⟨?_, hhigh⟩
  have hdiv : 1 ≤ k / 2 := by omega
  omega

/-- **Theorem 1** (, Section 2, lines 185--187):
The relation $\mathrm{an}(C_{4k}) = 2k^2 - 1$ holds for every positive integer $k$. -/
theorem antipodalNumber_cycleGraph_four_mul {k : ℕ} (hk : 1 ≤ k) :
    antipodalNumber (cycleGraph (4 * k)) = 2 * k ^ 2 - 1 :=
  le_antisymm
    (antipodalNumber_cycleGraph_four_mul_le hk)
    (two_mul_sq_sub_one_le_antipodalNumber_cycleGraph_four_mul hk)

/-- **Theorem 1** (, Section 2, lines 185--187), alias matching the paper's
:
$\mathrm{an}(C_{4k}) = 2k^2 - 1$ for every positive integer $k$. -/
theorem main_theorem {k : ℕ} (hk : 1 ≤ k) :
    antipodalNumber (cycleGraph (4 * k)) = 2 * k ^ 2 - 1 :=
  antipodalNumber_cycleGraph_four_mul hk

/-- Integer-cast formulation of **Theorem 1**:
$(\mathrm{an}(C_{4k}) : \mathbb{Z}) = 2k^2 - 1$ for every positive integer $k$. -/
theorem main_theorem_int {k : ℕ} (hk : 1 ≤ k) :
    (antipodalNumber (cycleGraph (4 * k)) : ℤ) = 2 * (k : ℤ) ^ 2 - 1 := by
  have hpos : 1 ≤ 2 * k ^ 2 := by nlinarith
  rw [main_theorem hk, Nat.cast_sub hpos]
  push_cast
  rfl

/-- Evaluation $\mathrm{an}(C_8) = 7$ cited in Remark 1 (, Section 2,
line 145). -/
theorem antipodalNumber_cycleGraph_eight :
    antipodalNumber (cycleGraph 8) = 7 := by
  have h := antipodalNumber_cycleGraph_four_mul (k := 2) (by decide)
  simpa using h

/-- Remark 1 (, Section 2, lines 139--146):
The $C_8$ antipodal labeling `remarkSpanNineLabeling` (labels $0, 0, 3, 3, 6, 6, 9, 9$ along
$z_0, z_4, z_1, z_5, z_2, z_6, z_3, z_7$) has span $9 > 7 = \mathrm{an}(C_8)$, whereas
`remarkSpanSevenLabeling` (cyclic labels $0, 5, 2, 7, 0, 5, 2, 7$) achieves the optimal span
$\mathrm{an}(C_8) = 7$. -/
theorem remark_correction_suboptimal :
    IsAntipodalLabeling (cycleGraph 8) remarkSpanNineLabeling ∧
      labelingSpan remarkSpanNineLabeling = 9 ∧
      IsAntipodalLabeling (cycleGraph 8) remarkSpanSevenLabeling ∧
      labelingSpan remarkSpanSevenLabeling = 7 ∧
      antipodalNumber (cycleGraph 8) = 7 :=
  ⟨isAntipodalLabeling_remarkSpanNineLabeling,
    labelingSpan_remarkSpanNineLabeling,
    isAntipodalLabeling_remarkSpanSevenLabeling,
    labelingSpan_remarkSpanSevenLabeling,
    antipodalNumber_cycleGraph_eight⟩

end Papers.arxiv_2609_29477
