module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Li, "A Data-embedded Solution
   Paradigm for Nonconvex Probable Event Constrained Optimization", arXiv:2604.18997,
   https://arxiv.org/abs/2604.18997. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.18997/README.md.
-/

public import Papers.arxiv_2604_18997.Accuracy

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Illustrative Examples and Intended-Domain Non-Vacuity for PECO and DEP

Concrete instantiations of the illustrative examples in Sections 2.2.1 and 3.1.1 and joint
satisfiability of the main PECO/DEP theorems (Propositions 1–5 and Theorem 6) from Qifeng Li,
*A Data-embedded Solution Paradigm for Nonconvex Probable Event Constrained Optimization*
(`arXiv:2604.18997`).

## Main declarations

- `Papers.«arxiv-2604.18997».bimodalMixture1D`,
  `Papers.«arxiv-2604.18997».not_convex_probableRealizations_bimodalMixture1D`: nonconvexity of the
  probable realization set `Ξ_α` for a bimodal Gaussian mixture (`sn-article.tex:241-250`,
  `\label{upxialpha}`).
- `Papers.«arxiv-2604.18997».sampleBenchmarkConstraints`,
  `Papers.«arxiv-2604.18997».sampleBenchmarkSolver`: concrete 4-scenario non-degenerate PECO/DEP
  benchmark with two distinct solution-determining data sets (`R 0 = {0}`, `R 1 = {1}`) and BFDS
  `{1}`.
- `Papers.«arxiv-2604.18997».sampleBenchmark_theorem_1_eval`: joint verification of Condition 1
  (`IsSandwichConsistent`), Assumption 1, BFDS equivalence (Proposition 4), SDDS optimality
  characterization (Proposition 5), and exact reliability evaluation `ϱ(2) = 1` in Theorem 6
  (`\label{thm:varrho}`).

## Source correspondence

- `\label{upxialpha}` (`sn-article.tex:241-250`): `bimodalMixture1D`,
  `not_convex_probableRealizations_bimodalMixture1D`.
- `\label{pro:adpfs}` / `\label{pro:adpos2}` / `\label{thm:varrho}` (`sn-article.tex:426-523`):
  `sampleBenchmark_isBFDS`, `sampleBenchmark_mem_sddsFamily_iff`,
  `sampleBenchmark_theorem_1_eval`.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2604_18997

/-! ### Nonconvexity of `Ξ_α` under a Bimodal Mixture (`\label{upxialpha}`) -/

section BimodalNonconvexity

/-- Bimodal Gaussian mixture weight `0.5 * exp(-(x + 2)^2) + 0.5 * exp(-(x - 3)^2 / 1.8)`
modeling the two modes at `x = -2` and `x = 3` in Section 2.2.1 (`\label{upxialpha}`). -/
noncomputable def bimodalMixture1D (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-(x + 2) ^ 2) + (1 / 2 : ℝ) * Real.exp (-(x - 3) ^ 2 / 1.8)

theorem bimodalMixture1D_def (x : ℝ) :
    bimodalMixture1D x =
      (1 / 2 : ℝ) * Real.exp (-(x + 2) ^ 2) + (1 / 2 : ℝ) * Real.exp (-(x - 3) ^ 2 / 1.8) :=
  rfl

/-- At `x = -2`, the first mode contributes `1/2` and the second mode is positive, so
`1/2 < bimodalMixture1D (-2)`. -/
theorem half_lt_bimodalMixture1D_neg_two : (1 / 2 : ℝ) < bimodalMixture1D (-2) := by
  rw [bimodalMixture1D_def]
  have h1 : (-((-2 : ℝ) + 2) ^ 2) = 0 := by norm_num
  have h2 : 0 < (1 / 2 : ℝ) * Real.exp (-((-2 : ℝ) - 3) ^ 2 / 1.8) := by positivity
  rw [h1, Real.exp_zero]
  linarith

/-- At `x = 3`, the second mode contributes `1/2` and the first mode is positive, so
`1/2 < bimodalMixture1D 3`. -/
theorem half_lt_bimodalMixture1D_three : (1 / 2 : ℝ) < bimodalMixture1D 3 := by
  rw [bimodalMixture1D_def]
  have h1 : 0 < (1 / 2 : ℝ) * Real.exp (-((3 : ℝ) + 2) ^ 2) := by positivity
  have h2 : (-((3 : ℝ) - 3) ^ 2 / 1.8) = 0 := by norm_num
  rw [h2, Real.exp_zero]
  linarith

/-- At the midpoint `x = 1/2 = (1/2) * (-2) + (1/2) * 3`, `bimodalMixture1D (1/2) < 1/2` since
`exp(-6.25) < 1/2` and `exp(-6.25 / 1.8) < 1/2`. -/
theorem bimodalMixture1D_half_lt_half : bimodalMixture1D (1 / 2) < (1 / 2 : ℝ) := by
  rw [bimodalMixture1D_def]
  have he1 : Real.exp (-((1 / 2 : ℝ) + 2) ^ 2) < (1 / 2 : ℝ) := by
    have hlt : -((1 / 2 : ℝ) + 2) ^ 2 < -1 := by norm_num
    have hexp : Real.exp (-((1 / 2 : ℝ) + 2) ^ 2) < Real.exp (-1) := Real.exp_lt_exp.mpr hlt
    have heinv : Real.exp (-1) < (1 / 2 : ℝ) := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    exact hexp.trans heinv
  have he2 : Real.exp (-((1 / 2 : ℝ) - 3) ^ 2 / 1.8) < (1 / 2 : ℝ) := by
    have hlt : -((1 / 2 : ℝ) - 3) ^ 2 / 1.8 < -1 := by norm_num
    have hexp : Real.exp (-((1 / 2 : ℝ) - 3) ^ 2 / 1.8) < Real.exp (-1) := Real.exp_lt_exp.mpr hlt
    have heinv : Real.exp (-1) < (1 / 2 : ℝ) := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    exact hexp.trans heinv
  linarith

/-- For `α = 1/2`, the probable realization set `probableRealizations bimodalMixture1D (1/2)`
contains both `-2` and `3` but excludes their midpoint `1/2`, proving that `Ξ_α` is nonconvex
even on the convex domain `ℝ` (`sn-article.tex:241-250`). -/
theorem not_convex_probableRealizations_bimodalMixture1D :
    ¬ Convex ℝ (probableRealizations bimodalMixture1D (1 / 2)) := by
  intro hconv
  have hmem1 : (-2 : ℝ) ∈ probableRealizations bimodalMixture1D (1 / 2) :=
    le_of_lt half_lt_bimodalMixture1D_neg_two
  have hmem2 : (3 : ℝ) ∈ probableRealizations bimodalMixture1D (1 / 2) :=
    le_of_lt half_lt_bimodalMixture1D_three
  have hmid := hconv hmem1 hmem2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcalc : (1 / 2 : ℝ) • (-2 : ℝ) + (1 / 2 : ℝ) • (3 : ℝ) = (1 / 2 : ℝ) := by
    rw [smul_eq_mul, smul_eq_mul]
    norm_num
  rw [hcalc, mem_probableRealizations_iff] at hmid
  linarith [bimodalMixture1D_half_lt_half]

end BimodalNonconvexity

/-! ### Joint Intended-Domain Instantiation of PECO, DEP, BFDS, SDDS, and Theorem 6 -/

section JointBenchmark

/-- Four-scenario probability weights `p = (3/10, 3/10, 1/4, 3/20)` summing to `1`: at threshold
`α = 1/5`, scenarios `0`, `1`, `2` are probable (`p ξ ≥ 1/5`), whereas scenario `3` is rare
(`p 3 = 3/20 < 1/5`). -/
noncomputable def sampleBenchmarkProb : Fin 4 → ℝ
  | 0 => 3 / 10
  | 1 => 3 / 10
  | 2 => 1 / 4
  | 3 => 3 / 20

/-- Constraint function `g : Fin 2 → ℝ → Fin 4 → ℝ`:
- scenario `0` enforces `1 ≤ x` (`1 - x ≤ 0`);
- scenario `1` enforces `1 ≤ x ≤ 2` (`1 - x ≤ 0` and `x - 2 ≤ 0`);
- scenario `2` enforces `0 ≤ x` (`-x ≤ 0`);
- rare scenario `3` enforces `10 ≤ x` (`10 - x ≤ 0`). -/
def sampleBenchmarkConstraints : Fin 2 → ℝ → Fin 4 → ℝ
  | 0, x, 0 => 1 - x
  | 1, _x, 0 => 0
  | 0, x, 1 => 1 - x
  | 1, x, 1 => x - 2
  | 0, x, 2 => -x
  | 1, _x, 2 => 0
  | 0, x, 3 => 10 - x
  | 1, _x, 3 => 0

/-- Exact global minimizer `xStarD : Set (Fin 4) → ℝ` of `f(x) = x` subject to `-1 ≤ x` and the
constraints in `S`: returns `1` if `0 ∈ S ∨ 1 ∈ S`, `0` if `2 ∈ S` (and `0, 1 ∉ S`), and `-1`
otherwise. -/
noncomputable def sampleBenchmarkSolver (S : Set (Fin 4)) : ℝ := by
  classical
  exact if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S then 1 else if (2 : Fin 4) ∈ S then 0 else -1

/-- The probable realization set at `α = 1/5` is `{0, 1, 2}` (cardinality `3`). -/
theorem sampleBenchmark_probableRealizations :
    probableRealizations sampleBenchmarkProb (1 / 5) = {0, 1, 2} := by
  ext ξ
  fin_cases ξ <;> simp [sampleBenchmarkProb, probableRealizations_def] <;> norm_num

private lemma sampleBenchmark_jointSatisfied_iff (x : ℝ) (ξ : Fin 4) :
    ChanceConstrained.JointSatisfied sampleBenchmarkConstraints x ξ ↔
      match ξ with
      | 0 => 1 ≤ x
      | 1 => 1 ≤ x ∧ x ≤ 2
      | 2 => 0 ≤ x
      | 3 => 10 ≤ x := by
  fin_cases ξ <;> simp [Fin.forall_fin_two, sampleBenchmarkConstraints]

/-- The PECO feasible set at `α = 1/5` is `Icc 1 2 = {x : ℝ | 1 ≤ x ∧ x ≤ 2}`. -/
theorem sampleBenchmark_pecoFeasibleSet :
    pecoFeasibleSet sampleBenchmarkProb sampleBenchmarkConstraints (1 / 5) = Icc 1 2 := by
  ext x
  rw [mem_pecoFeasibleSet_iff, isPECOFeasible_iff, sampleBenchmark_probableRealizations]
  simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq,
    sampleBenchmark_jointSatisfied_iff, mem_Icc]
  constructor
  · rintro ⟨_, h1, _⟩; exact h1
  · rintro ⟨h1, h2⟩; exact ⟨h1, ⟨h1, h2⟩, le_trans zero_le_one h1⟩

/-- `{1}` is the unique boundary-forming data set (BFDS) of `probableRealizations` in the
benchmark (`\label{def:adpfs}`, Proposition 4). -/
theorem sampleBenchmark_isBFDS :
    IsBFDS sampleBenchmarkConstraints (probableRealizations sampleBenchmarkProb (1 / 5)) {1} := by
  rw [sampleBenchmark_probableRealizations, isBFDS_iff]
  refine ⟨by
    intro ξ hξ
    simp only [mem_singleton_iff] at hξ
    subst hξ
    simp, ?_, ?_⟩
  · ext x
    simp only [mem_depFeasibleSet_iff, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp,
      forall_eq, sampleBenchmark_jointSatisfied_iff]
    constructor
    · intro h1; exact ⟨h1.1, h1, le_trans zero_le_one h1.1⟩
    · rintro ⟨_, h1, _⟩; exact h1
  · intro T hT hTeq
    rw [singleton_subset_iff]
    by_contra h1not
    have h3not : (3 : ℝ) ∉ depFeasibleSet sampleBenchmarkConstraints ({0, 1, 2} : Set (Fin 4)) := by
      simp only [mem_depFeasibleSet_iff, sampleBenchmark_jointSatisfied_iff]
      intro hall
      have h1 := hall 1 (by simp)
      norm_num at h1
    rw [← hTeq] at h3not
    apply h3not
    intro ξ hξ
    have hξ' := hT hξ
    simp only [mem_insert_iff, mem_singleton_iff] at hξ'
    rcases hξ' with rfl | rfl | rfl
    · rw [sampleBenchmark_jointSatisfied_iff]; norm_num
    · exact False.elim (h1not hξ)
    · rw [sampleBenchmark_jointSatisfied_iff]; norm_num

/-- Condition 1 (`IsSandwichConsistent`) holds for `sampleBenchmarkSolver`. -/
theorem sampleBenchmark_sandwichConsistent :
    IsSandwichConsistent sampleBenchmarkSolver := by
  have hmono : Monotone sampleBenchmarkSolver := by
    intro A B hAB
    by_cases h01A : (0 : Fin 4) ∈ A ∨ (1 : Fin 4) ∈ A
    · have h01B : (0 : Fin 4) ∈ B ∨ (1 : Fin 4) ∈ B :=
        h01A.elim (fun h0 ↦ Or.inl (hAB h0)) (fun h1 ↦ Or.inr (hAB h1))
      simp [sampleBenchmarkSolver, h01A, h01B]
    · by_cases h01B : (0 : Fin 4) ∈ B ∨ (1 : Fin 4) ∈ B
      · by_cases h2A : (2 : Fin 4) ∈ A <;>
          simp only [sampleBenchmarkSolver, h01A, h01B, h2A, ↓reduceIte] <;> norm_num
      · by_cases h2A : (2 : Fin 4) ∈ A
        · have h2B : (2 : Fin 4) ∈ B := hAB h2A
          simp [sampleBenchmarkSolver, h01A, h01B, h2A, h2B]
        · by_cases h2B : (2 : Fin 4) ∈ B <;>
            simp only [sampleBenchmarkSolver, h01A, h01B, h2A, h2B, ↓reduceIte] <;> norm_num
  intro A B C hAB hBC hAC
  exact le_antisymm (hmono hBC) (hAC ▸ hmono hAB)

/-- Two-element SDDS family enumeration `R 0 = {0}` and `R 1 = {1}` for the benchmark. -/
def sampleBenchmarkSDDS : Fin 2 → Finset (Fin 4)
  | 0 => {0}
  | 1 => {1}

/-- The SDDS family of `probableRealizations` consists of the two distinct singletons `{0}` and
`{1}` (`\label{def:rdsf}`). -/
theorem sampleBenchmark_mem_sddsFamily_iff (R' : Finset (Fin 4)) :
    (R' : Set (Fin 4)) ∈
        sddsFamily sampleBenchmarkSolver (probableRealizations sampleBenchmarkProb (1 / 5)) ↔
      ∃ i ∈ (Finset.univ : Finset (Fin 2)), R' = sampleBenchmarkSDDS i := by
  rw [sampleBenchmark_probableRealizations]
  have hS : sampleBenchmarkSolver ({0, 1, 2} : Set (Fin 4)) = 1 := by
    simp [sampleBenchmarkSolver]
  constructor
  · intro hR'
    rw [mem_sddsFamily_iff, isSDDS_iff, hS] at hR'
    rcases hR' with ⟨_, hRval, hRmin⟩
    have h01 : (0 : Fin 4) ∈ R' ∨ (1 : Fin 4) ∈ R' := by
      simp only [sampleBenchmarkSolver] at hRval
      split_ifs at hRval with h01
      · simpa using h01
      · norm_num at hRval
      · norm_num at hRval
    rcases h01 with h0 | h1
    · refine ⟨0, Finset.mem_univ 0, ?_⟩
      ext ξ
      simp only [sampleBenchmarkSDDS, Finset.mem_singleton]
      refine ⟨fun hξ ↦ ?_, fun hξ ↦ hξ ▸ h0⟩
      by_contra hne
      have hsub : ({0} : Set (Fin 4)) ⊆ (R' : Set (Fin 4)) \ {ξ} := by
        intro y hy
        simp only [mem_singleton_iff] at hy
        subst hy
        exact ⟨Finset.mem_coe.mpr h0, fun h0ξ ↦ hne h0ξ.symm⟩
      have h0val : sampleBenchmarkSolver ({0} : Set (Fin 4)) = 1 := by
        simp [sampleBenchmarkSolver]
      have hsol : sampleBenchmarkSolver ((R' : Set (Fin 4)) \ {ξ}) = sampleBenchmarkSolver ↑R' :=
        sampleBenchmark_sandwichConsistent _ _ _ hsub sdiff_subset (h0val.trans hRval.symm)
      exact hRmin ξ (Finset.mem_coe.mpr hξ) (hsol.trans hRval)
    · refine ⟨1, Finset.mem_univ 1, ?_⟩
      ext ξ
      simp only [sampleBenchmarkSDDS, Finset.mem_singleton]
      refine ⟨fun hξ ↦ ?_, fun hξ ↦ hξ ▸ h1⟩
      by_contra hne
      have hsub : ({1} : Set (Fin 4)) ⊆ (R' : Set (Fin 4)) \ {ξ} := by
        intro y hy
        simp only [mem_singleton_iff] at hy
        subst hy
        exact ⟨Finset.mem_coe.mpr h1, fun h1ξ ↦ hne h1ξ.symm⟩
      have h1val : sampleBenchmarkSolver ({1} : Set (Fin 4)) = 1 := by
        simp [sampleBenchmarkSolver]
      have hsol : sampleBenchmarkSolver ((R' : Set (Fin 4)) \ {ξ}) = sampleBenchmarkSolver ↑R' :=
        sampleBenchmark_sandwichConsistent _ _ _ hsub sdiff_subset (h1val.trans hRval.symm)
      exact hRmin ξ (Finset.mem_coe.mpr hξ) (hsol.trans hRval)
  · rintro ⟨i, _, rfl⟩
    fin_cases i
    · rw [mem_sddsFamily_iff, isSDDS_iff, hS]
      refine ⟨by
        intro ξ hξ
        simp only [sampleBenchmarkSDDS, Finset.coe_singleton, mem_singleton_iff] at hξ
        subst hξ
        simp, ?_, ?_⟩
      · simp [sampleBenchmarkSDDS, sampleBenchmarkSolver]
      · intro ξ hξ
        simp only [sampleBenchmarkSDDS, Finset.coe_singleton, mem_singleton_iff] at hξ
        subst hξ
        simp only [sampleBenchmarkSDDS, Finset.coe_singleton, Set.sdiff_self,
          sampleBenchmarkSolver, mem_empty_iff_false, or_self, ↓reduceIte, ne_eq]
        norm_num
    · rw [mem_sddsFamily_iff, isSDDS_iff, hS]
      refine ⟨by
        intro ξ hξ
        simp only [sampleBenchmarkSDDS, Finset.coe_singleton, mem_singleton_iff] at hξ
        subst hξ
        simp, ?_, ?_⟩
      · simp [sampleBenchmarkSDDS, sampleBenchmarkSolver]
      · intro ξ hξ
        simp only [sampleBenchmarkSDDS, Finset.coe_singleton, mem_singleton_iff] at hξ
        subst hξ
        simp only [sampleBenchmarkSDDS, Finset.coe_singleton, Set.sdiff_self,
          sampleBenchmarkSolver, mem_empty_iff_false, or_self, ↓reduceIte, ne_eq]
        norm_num

/-- Joint verification of Theorem 6 (`\label{thm:varrho}`) on the 4-scenario benchmark with
`U = {0, 1, 2}` (`dAlpha = 3`), `I = {0, 1}`, and `z = 2`, yielding `ϱ(2) = 1`. -/
theorem sampleBenchmark_theorem_1_eval :
    ((((({0, 1, 2} : Finset (Fin 4)).powersetCard 2).filter fun D_emb : Finset (Fin 4) ↦
        sampleBenchmarkSolver (D_emb : Set (Fin 4)) =
          sampleBenchmarkSolver (probableRealizations sampleBenchmarkProb (1 / 5))).card : ℝ) /
      ((({0, 1, 2} : Finset (Fin 4)).powersetCard 2).card : ℝ)) = 1 := by
  have hthm := theorem_1_accuracy_guarantee sampleBenchmark_sandwichConsistent
    sampleBenchmarkProb (1 / 5) ({0, 1, 2} : Finset (Fin 4))
    (by rw [sampleBenchmark_probableRealizations]; simp)
    (Finset.univ : Finset (Fin 2)) sampleBenchmarkSDDS
    sampleBenchmark_mem_sddsFamily_iff
    (by intro i _; fin_cases i <;> simp [sampleBenchmarkSDDS])
    2
    (by
      intro J _
      have hle : (J.biUnion sampleBenchmarkSDDS).card ≤
          (Finset.univ.biUnion sampleBenchmarkSDDS).card :=
        Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ J))
      have huniv : (Finset.univ.biUnion sampleBenchmarkSDDS).card ≤ 2 := by decide
      exact hle.trans huniv)
  rw [hthm, accuracyMetric_def]
  have hpow :
      ((Finset.univ : Finset (Fin 2)).powerset.filter (·.Nonempty)) = {{0}, {1}, {0, 1}} := by
    decide
  rw [hpow]
  have h0 : ({0} : Finset (Fin 2)) ∉ ({{1}, {0, 1}} : Finset (Finset (Fin 2))) := by decide
  have h1 : ({1} : Finset (Fin 2)) ∉ ({{0, 1}} : Finset (Finset (Fin 2))) := by decide
  rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton]
  have hcU : (({0, 1, 2} : Finset (Fin 4)).card) = 3 := by decide
  have hc0 : (({0} : Finset (Fin 2)).biUnion sampleBenchmarkSDDS).card = 1 := by decide
  have hc1 : (({1} : Finset (Fin 2)).biUnion sampleBenchmarkSDDS).card = 1 := by decide
  have hc01 : (({0, 1} : Finset (Fin 2)).biUnion sampleBenchmarkSDDS).card = 2 := by decide
  have hcard0 : ({0} : Finset (Fin 2)).card = 1 := by decide
  have hcard1 : ({1} : Finset (Fin 2)).card = 1 := by decide
  have hcard01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  rw [hcU, hc0, hc1, hc01, hcard0, hcard1, hcard01]
  norm_num

end JointBenchmark

end Papers.arxiv_2604_18997
