module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Pournader, "Completing the Boundary
   Case of the Mahmoodian-Mirzakhani Conjecture and 117 New Computational 5-Cycle Decompositions
   of Complete Tripartite Graphs", arXiv:2608.17227 (arXiv:2608.17227v1),
   https://arxiv.org/abs/2608.17227v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17227.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Papers.arxiv_2608_17227.Cyclic
import Papers.arxiv_2608_17227.EvenCaseA2
import Papers.arxiv_2608_17227.EvenCaseA3
import Papers.arxiv_2608_17227.EvenCaseOddSum
import Papers.arxiv_2608_17227.NecessaryConditions
import Papers.arxiv_2608_17227.Param
import Papers.arxiv_2608_17227.Scaling

/-!
# Boundary 5-Cycle Decompositions of Complete Tripartite Graphs

Main existence theorems and admissibility equivalences for $5$-cycle decompositions of complete
tripartite graphs $K_{r,s,t}$ on the extremal Mahmoodian–Mirzakhani boundary $t = 4rs / (r + s)$,
for odd triples, even triples, and general same-parity triples, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_17227.oddBoundary_hasFiveCycleDecomposition_of_mul_eq`,
  `Papers.arxiv_2608_17227.oddBoundary_hasFiveCycleDecomposition`: every odd triple
  `r ≤ s ≤ t` satisfying `t = 4rs / (r + s)` (or `t * (r + s) = 4 * r * s`) admits a $5$-cycle
  decomposition of `completeTripartiteGraph r s t`.
* `Papers.arxiv_2608_17227.oddBoundary_isMahmoodianMirzakhaniAdmissible_of_mul_eq`,
  `Papers.arxiv_2608_17227.oddBoundary_isMahmoodianMirzakhaniAdmissible`,
  `Papers.arxiv_2608_17227.oddBoundary_hasFiveCycleDecomposition_of_admissible`,
  `Papers.arxiv_2608_17227.oddBoundary_hasFiveCycleDecomposition_iff_admissible`: automatic
  admissibility and equivalence between $5$-cycle decomposability and the Mahmoodian–Mirzakhani
  conditions on the odd boundary.
* `Papers.arxiv_2608_17227.evenBoundary_hasFiveCycleDecomposition_of_mul_eq`,
  `Papers.arxiv_2608_17227.evenBoundary_hasFiveCycleDecomposition`: every positive even triple
  `r ≤ s ≤ t` on the boundary `t = 4rs / (r + s)` admits a $5$-cycle decomposition.
* `Papers.arxiv_2608_17227.fullBoundary_hasFiveCycleDecomposition_of_mul_eq`,
  `Papers.arxiv_2608_17227.fullBoundary_hasFiveCycleDecomposition`,
  `Papers.arxiv_2608_17227.fullBoundary_isMahmoodianMirzakhaniAdmissible`,
  `Papers.arxiv_2608_17227.fullBoundary_hasFiveCycleDecomposition_of_admissible`,
  `Papers.arxiv_2608_17227.fullBoundary_hasFiveCycleDecomposition_iff_admissible`: full boundary
  theorem and Mahmoodian–Mirzakhani equivalence for all same-parity triples `r ≤ s ≤ t` on the
  boundary `t = 4rs / (r + s)`.
* `Papers.arxiv_2608_17227.hasFiveCycleDecomposition_completeTripartite_15_21_35`,
  `Papers.arxiv_2608_17227.hasFiveCycleDecomposition_completeTripartite_45_55_99`,
  `Papers.arxiv_2608_17227.hasFiveCycleDecomposition_completeTripartite_30_70_84`,
  `Papers.arxiv_2608_17227.hasFiveCycleDecomposition_completeTripartite_12_20_30`,
  `Papers.arxiv_2608_17227.hasFiveCycleDecomposition_completeTripartite_6_12_16`: concrete
  distinct-part boundary witnesses across the odd and even parametric families.

## Source correspondence

Anchored to `tripartite_5_cycle.tex` (arXiv:2608.17227v1):

* Theorem 1.1 (`\label{thm:main}`, lines 168–171) and its proof in Section 3 (lines 426–435):
  `oddBoundary_hasFiveCycleDecomposition_of_mul_eq`, `oddBoundary_hasFiveCycleDecomposition`.
* Corollary 4.1 (`\label{cor:odd-boundary}`, lines 441–446) and automatic $5$-divisibility remark
  (lines 459–461): `oddBoundary_isMahmoodianMirzakhaniAdmissible_of_mul_eq`,
  `oddBoundary_isMahmoodianMirzakhaniAdmissible`,
  `oddBoundary_hasFiveCycleDecomposition_of_admissible`,
  `oddBoundary_hasFiveCycleDecomposition_iff_admissible`.
* Even boundary sufficiency cited in Section 4 (lines 448–450, 457–458), proved directly under
  standard Lean axioms via `evenBoundary_classification` and the four even-family constructions:
  `evenBoundary_hasFiveCycleDecomposition_of_mul_eq`, `evenBoundary_hasFiveCycleDecomposition`.
* Corollary 4.2 (`\label{cor:full-boundary}`, lines 452–461):
  `fullBoundary_hasFiveCycleDecomposition_of_mul_eq`, `fullBoundary_hasFiveCycleDecomposition`,
  `fullBoundary_isMahmoodianMirzakhaniAdmissible`,
  `fullBoundary_hasFiveCycleDecomposition_of_admissible`,
  `fullBoundary_hasFiveCycleDecomposition_iff_admissible`.
* Section 6, Remark 3 (lines 756–763) and parametric family witnesses:
  `hasFiveCycleDecomposition_completeTripartite_15_21_35`,
  `hasFiveCycleDecomposition_completeTripartite_45_55_99`,
  `hasFiveCycleDecomposition_completeTripartite_30_70_84`,
  `hasFiveCycleDecomposition_completeTripartite_12_20_30`,
  `hasFiveCycleDecomposition_completeTripartite_6_12_16`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17227

section OddBoundary

/-- Cleared-denominator integer form of the odd boundary theorem: if `r ≤ s ≤ t` are odd natural
numbers satisfying `t * (r + s) = 4 * r * s`, then `K_{r, s, t}` admits a $5$-cycle
decomposition. -/
theorem oddBoundary_hasFiveCycleDecomposition_of_mul_eq {r s t : ℕ}
    (hr : Odd r) (hs : Odd s) (ht : Odd t) (hrs : r ≤ s) (hst : s ≤ t)
    (hbd : t * (r + s) = 4 * r * s) :
    HasFiveCycleDecomposition (completeTripartiteGraph r s t) := by
  obtain ⟨h, g, a, b, _, hg, ha, hb, _, hg0, _, _, hr_eq, hs_eq, ht_eq, _, hab, hga, hle, _⟩ :=
    oddBoundary_param hr hs ht hrs hst hbd
  have hprim : HasFiveCycleDecomposition (completeTripartiteGraph (g * a) (g * b) (a * b)) :=
    cyclic_hasFiveCycleDecomposition hg ha hb hg0 hab hga hle
  rw [hr_eq, hs_eq, ht_eq, mul_assoc, mul_assoc, mul_assoc]
  exact completeTripartiteGraph_scaling hprim h

/-- Every triple of odd integers `r ≤ s ≤ t` satisfying the rational boundary identity
`t = 4rs / (r + s)` admits a $5$-cycle decomposition of `K_{r, s, t}`. -/
theorem oddBoundary_hasFiveCycleDecomposition {r s t : ℕ}
    (hr : Odd r) (hs : Odd s) (ht : Odd t) (hrs : r ≤ s) (hst : s ≤ t)
    (hbd : (t : ℚ) = 4 * (r : ℚ) * s / (r + s)) :
    HasFiveCycleDecomposition (completeTripartiteGraph r s t) := by
  have hr0 : 0 < r := hr.pos
  have hrs_pos : 0 < r + s := Nat.add_pos_left hr0 s
  exact oddBoundary_hasFiveCycleDecomposition_of_mul_eq hr hs ht hrs hst
    ((boundary_mul_eq_iff_rat hrs_pos).mp hbd)

/-- Every odd triple `r ≤ s ≤ t` satisfying `t * (r + s) = 4 * r * s` automatically satisfies all
Mahmoodian–Mirzakhani admissibility conditions. -/
theorem oddBoundary_isMahmoodianMirzakhaniAdmissible_of_mul_eq {r s t : ℕ}
    (hr : Odd r) (hs : Odd s) (ht : Odd t) (hrs : r ≤ s) (hst : s ≤ t)
    (hbd : t * (r + s) = 4 * r * s) :
    IsMahmoodianMirzakhaniAdmissible r s t := by
  have hr0 : 0 < r := hr.pos
  have hpar : r % 2 = s % 2 ∧ s % 2 = t % 2 := by
    rw [Nat.odd_iff.mp hr, Nat.odd_iff.mp hs, Nat.odd_iff.mp ht]
    exact ⟨rfl, rfl⟩
  exact isMahmoodianMirzakhaniAdmissible_of_le hr0 hrs hst hpar (boundary_five_dvd hbd) hbd.le

/-- Every odd triple `r ≤ s ≤ t` on the rational boundary `t = 4rs / (r + s)` automatically
satisfies all Mahmoodian–Mirzakhani admissibility conditions. -/
theorem oddBoundary_isMahmoodianMirzakhaniAdmissible {r s t : ℕ}
    (hr : Odd r) (hs : Odd s) (ht : Odd t) (hrs : r ≤ s) (hst : s ≤ t)
    (hbd : (t : ℚ) = 4 * (r : ℚ) * s / (r + s)) :
    IsMahmoodianMirzakhaniAdmissible r s t := by
  have hrs_pos : 0 < r + s := Nat.add_pos_left hr.pos s
  exact oddBoundary_isMahmoodianMirzakhaniAdmissible_of_mul_eq hr hs ht hrs hst
    ((boundary_mul_eq_iff_rat hrs_pos).mp hbd)

/-- Sufficiency of the Mahmoodian–Mirzakhani necessary conditions on the odd boundary: for odd `r`
with `r ≤ s ≤ t` and `t = 4rs / (r + s)`, admissibility implies that `K_{r, s, t}` admits a
$5$-cycle decomposition. -/
theorem oddBoundary_hasFiveCycleDecomposition_of_admissible {r s t : ℕ}
    (hr : Odd r) (hrs : r ≤ s) (hst : s ≤ t)
    (hbd : (t : ℚ) = 4 * (r : ℚ) * s / (r + s))
    (hadm : IsMahmoodianMirzakhaniAdmissible r s t) :
    HasFiveCycleDecomposition (completeTripartiteGraph r s t) := by
  obtain ⟨_, _, _, ⟨hrs_par, hst_par⟩, _⟩ := (isMahmoodianMirzakhaniAdmissible_iff r s t).mp hadm
  have hr1 : r % 2 = 1 := Nat.odd_iff.mp hr
  have hs : Odd s := Nat.odd_iff.mpr (hrs_par.symm.trans hr1)
  have ht : Odd t := Nat.odd_iff.mpr (hst_par.symm.trans (hrs_par.symm.trans hr1))
  exact oddBoundary_hasFiveCycleDecomposition hr hs ht hrs hst hbd

/-- Equivalence between $5$-cycle decomposability and Mahmoodian–Mirzakhani admissibility for odd
triples `r ≤ s ≤ t` on the boundary `t = 4rs / (r + s)`. -/
theorem oddBoundary_hasFiveCycleDecomposition_iff_admissible {r s t : ℕ}
    (hr : Odd r) (hs : Odd s) (ht : Odd t) (hrs : r ≤ s) (hst : s ≤ t)
    (hbd : (t : ℚ) = 4 * (r : ℚ) * s / (r + s)) :
    HasFiveCycleDecomposition (completeTripartiteGraph r s t) ↔
      IsMahmoodianMirzakhaniAdmissible r s t :=
  ⟨mahmoodianMirzakhani_necessary_conditions hr.pos hs.pos ht.pos,
   fun _ ↦ oddBoundary_hasFiveCycleDecomposition hr hs ht hrs hst hbd⟩

end OddBoundary

section EvenAndFullBoundary

/-- Cleared-denominator integer form of the even boundary theorem: every triple of positive even
integers `r ≤ s ≤ t` satisfying `t * (r + s) = 4 * r * s` admits a $5$-cycle decomposition of
`K_{r, s, t}`. -/
theorem evenBoundary_hasFiveCycleDecomposition_of_mul_eq {r s t : ℕ}
    (hr0 : 0 < r) (hr : Even r) (hs : Even s) (ht : Even t)
    (hrs : r ≤ s) (hst : s ≤ t) (hbd : t * (r + s) = 4 * r * s) :
    HasFiveCycleDecomposition (completeTripartiteGraph r s t) := by
  obtain ⟨scale, r₀, s₀, t₀, _, hr_eq, hs_eq, ht_eq, hfam⟩ :=
    evenBoundary_classification hr0 hr hs ht hrs hst hbd
  have hprim : HasFiveCycleDecomposition (completeTripartiteGraph r₀ s₀ t₀) := by
    rcases hfam with
      ⟨g, a, b, hg, ha, hb, hg0, hab, hga, hle, rfl, rfl, rfl⟩ |
      ⟨g, a, b, hg, ha, hb, hg0, ha0, hab, hle, hgt, rfl, rfl, rfl⟩ |
      ⟨G₀, a, b, hG₀, hG₀2, ha, hb, hab, hGa, hle, ha3, hb3, rfl, rfl, rfl⟩ |
      ⟨g, a, b, hg, ha0, hab_lt, hb3a, hab, _, rfl, rfl, rfl⟩
    · exact cyclic_hasFiveCycleDecomposition hg ha hb hg0 hab hga hle
    · exact evenCaseA2_hasFiveCycleDecomposition hg ha hb hg0 ha0 hab hle hgt
    · exact evenCaseA3_hasFiveCycleDecomposition hG₀ hG₀2 ha hb hab hGa hle ha3 hb3
    · exact evenCaseOddSum_hasFiveCycleDecomposition hg ha0 hab_lt hb3a hab
  rw [hr_eq, hs_eq, ht_eq]
  exact completeTripartiteGraph_scaling hprim scale

/-- Every triple of positive even integers `r ≤ s ≤ t` on the rational boundary
`t = 4rs / (r + s)` admits a $5$-cycle decomposition of `K_{r, s, t}`. -/
theorem evenBoundary_hasFiveCycleDecomposition {r s t : ℕ}
    (hr0 : 0 < r) (hr : Even r) (hs : Even s) (ht : Even t)
    (hrs : r ≤ s) (hst : s ≤ t)
    (hbd : (t : ℚ) = 4 * (r : ℚ) * s / (r + s)) :
    HasFiveCycleDecomposition (completeTripartiteGraph r s t) := by
  have hrs_pos : 0 < r + s := Nat.add_pos_left hr0 s
  exact evenBoundary_hasFiveCycleDecomposition_of_mul_eq hr0 hr hs ht hrs hst
    ((boundary_mul_eq_iff_rat hrs_pos).mp hbd)

private theorem completeTripartiteGraph_zero_zero_eq_bot (t : ℕ) :
    completeTripartiteGraph 0 0 t = ⊥ := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i
  · exact x.elim0
  · exact x.elim0
  · fin_cases j
    · exact y.elim0
    · exact y.elim0
    · simp

/-- Cleared-denominator integer form of the full boundary theorem: for any natural numbers
`r ≤ s ≤ t` of the same parity satisfying `t * (r + s) = 4 * r * s`, the complete tripartite graph
`K_{r, s, t}` admits a $5$-cycle decomposition. -/
theorem fullBoundary_hasFiveCycleDecomposition_of_mul_eq {r s t : ℕ}
    (hrs : r ≤ s) (hst : s ≤ t)
    (hpar : r % 2 = s % 2 ∧ s % 2 = t % 2)
    (hbd : t * (r + s) = 4 * r * s) :
    HasFiveCycleDecomposition (completeTripartiteGraph r s t) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have hs0 : s = 0 := by
      rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
      · exact hs0
      · have ht_pos : 0 < t := lt_of_lt_of_le hs_pos hst
        have hts : t * s = 0 := by simpa using hbd
        exact absurd hts (Nat.mul_pos ht_pos hs_pos).ne'
    subst hs0
    rw [completeTripartiteGraph_zero_zero_eq_bot]
    exact hasFiveCycleDecomposition_bot
  · rcases Nat.even_or_odd r with hr | hr
    · have hr_mod : r % 2 = 0 := Nat.even_iff.mp hr
      have hs : Even s := Nat.even_iff.mpr (hpar.1.symm.trans hr_mod)
      have ht : Even t := Nat.even_iff.mpr (hpar.2.symm.trans (hpar.1.symm.trans hr_mod))
      exact evenBoundary_hasFiveCycleDecomposition_of_mul_eq hr0 hr hs ht hrs hst hbd
    · have hr_mod : r % 2 = 1 := Nat.odd_iff.mp hr
      have hs : Odd s := Nat.odd_iff.mpr (hpar.1.symm.trans hr_mod)
      have ht : Odd t := Nat.odd_iff.mpr (hpar.2.symm.trans (hpar.1.symm.trans hr_mod))
      exact oddBoundary_hasFiveCycleDecomposition_of_mul_eq hr hs ht hrs hst hbd

/-- Full boundary theorem: for positive integers `r ≤ s ≤ t` of the same parity satisfying
`t = 4rs / (r + s)`, the complete tripartite graph `K_{r, s, t}` admits a $5$-cycle
decomposition. -/
theorem fullBoundary_hasFiveCycleDecomposition {r s t : ℕ}
    (hr0 : 0 < r) (hrs : r ≤ s) (hst : s ≤ t)
    (hpar : r % 2 = s % 2 ∧ s % 2 = t % 2)
    (hbd : (t : ℚ) = 4 * (r : ℚ) * s / (r + s)) :
    HasFiveCycleDecomposition (completeTripartiteGraph r s t) := by
  have hrs_pos : 0 < r + s := Nat.add_pos_left hr0 s
  exact fullBoundary_hasFiveCycleDecomposition_of_mul_eq hrs hst hpar
    ((boundary_mul_eq_iff_rat hrs_pos).mp hbd)

/-- Every triple of positive integers `r ≤ s ≤ t` of the same parity on the boundary
`t = 4rs / (r + s)` automatically satisfies all Mahmoodian–Mirzakhani admissibility conditions. -/
theorem fullBoundary_isMahmoodianMirzakhaniAdmissible {r s t : ℕ}
    (hr0 : 0 < r) (hrs : r ≤ s) (hst : s ≤ t)
    (hpar : r % 2 = s % 2 ∧ s % 2 = t % 2)
    (hbd : (t : ℚ) = 4 * (r : ℚ) * s / (r + s)) :
    IsMahmoodianMirzakhaniAdmissible r s t := by
  have hmul : t * (r + s) = 4 * r * s :=
    (boundary_mul_eq_iff_rat (Nat.add_pos_left hr0 s)).mp hbd
  exact isMahmoodianMirzakhaniAdmissible_of_le hr0 hrs hst hpar (boundary_five_dvd hmul) hmul.le

/-- Sufficiency of Mahmoodian–Mirzakhani admissibility on the full boundary `t = 4rs / (r + s)`. -/
theorem fullBoundary_hasFiveCycleDecomposition_of_admissible {r s t : ℕ}
    (hrs : r ≤ s) (hst : s ≤ t)
    (hbd : (t : ℚ) = 4 * (r : ℚ) * s / (r + s))
    (hadm : IsMahmoodianMirzakhaniAdmissible r s t) :
    HasFiveCycleDecomposition (completeTripartiteGraph r s t) := by
  obtain ⟨hr0, _, _, hpar, _⟩ := (isMahmoodianMirzakhaniAdmissible_iff r s t).mp hadm
  exact fullBoundary_hasFiveCycleDecomposition hr0 hrs hst hpar hbd

/-- Equivalence between $5$-cycle decomposability and Mahmoodian–Mirzakhani admissibility for
positive same-parity triples `r ≤ s ≤ t` on the boundary `t = 4rs / (r + s)`. -/
theorem fullBoundary_hasFiveCycleDecomposition_iff_admissible {r s t : ℕ}
    (hr0 : 0 < r) (hrs : r ≤ s) (hst : s ≤ t)
    (hpar : r % 2 = s % 2 ∧ s % 2 = t % 2)
    (hbd : (t : ℚ) = 4 * (r : ℚ) * s / (r + s)) :
    HasFiveCycleDecomposition (completeTripartiteGraph r s t) ↔
      IsMahmoodianMirzakhaniAdmissible r s t :=
  ⟨mahmoodianMirzakhani_necessary_conditions hr0 (lt_of_lt_of_le hr0 hrs)
     (lt_of_lt_of_le hr0 (hrs.trans hst)),
   fun _ ↦ fullBoundary_hasFiveCycleDecomposition hr0 hrs hst hpar hbd⟩

end EvenAndFullBoundary

section Witnesses

/-- Distinct-part primitive odd boundary witness (`g = 3, a = 5, b = 7`): `K_{15, 21, 35}` admits a
$5$-cycle decomposition. -/
theorem hasFiveCycleDecomposition_completeTripartite_15_21_35 :
    HasFiveCycleDecomposition (completeTripartiteGraph 15 21 35) :=
  oddBoundary_hasFiveCycleDecomposition ⟨7, rfl⟩ ⟨10, rfl⟩ ⟨17, rfl⟩
    (by decide) (by decide) (by norm_num)

/-- Distinct-part primitive odd boundary witness (`g = 5, a = 9, b = 11`): `K_{45, 55, 99}` admits
a $5$-cycle decomposition. -/
theorem hasFiveCycleDecomposition_completeTripartite_45_55_99 :
    HasFiveCycleDecomposition (completeTripartiteGraph 45 55 99) :=
  oddBoundary_hasFiveCycleDecomposition ⟨22, rfl⟩ ⟨27, rfl⟩ ⟨49, rfl⟩
    (by decide) (by decide) (by norm_num)

/-- Distinct-part even boundary witness (`g = 5, a = 3, b = 7` with `a + b = 2 * g`):
`K_{30, 70, 84}` admits a $5$-cycle decomposition. -/
theorem hasFiveCycleDecomposition_completeTripartite_30_70_84 :
    HasFiveCycleDecomposition (completeTripartiteGraph 30 70 84) :=
  fullBoundary_hasFiveCycleDecomposition (by decide) (by decide) (by decide)
    (by decide) (by norm_num)

/-- Distinct-part even boundary witness (`G₀ = 2, a = 3, b = 5` with `a + b = 4 * G₀`):
`K_{12, 20, 30}` admits a $5$-cycle decomposition. -/
theorem hasFiveCycleDecomposition_completeTripartite_12_20_30 :
    HasFiveCycleDecomposition (completeTripartiteGraph 12 20 30) :=
  fullBoundary_hasFiveCycleDecomposition (by decide) (by decide) (by decide)
    (by decide) (by norm_num)

/-- Distinct-part even boundary witness (`g = 3, a = 1, b = 2` with odd `g = a + b`):
`K_{6, 12, 16}` admits a $5$-cycle decomposition. -/
theorem hasFiveCycleDecomposition_completeTripartite_6_12_16 :
    HasFiveCycleDecomposition (completeTripartiteGraph 6 12 16) :=
  fullBoundary_hasFiveCycleDecomposition (by decide) (by decide) (by decide)
    (by decide) (by norm_num)

end Witnesses

end Papers.arxiv_2608_17227

end
