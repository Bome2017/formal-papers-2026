module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Min-Sum Set Cover on
   Parallel Machines", arXiv:2604.11388, https://arxiv.org/abs/2604.11388. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11388.PMC
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5 Counterexamples (`## Formalization Notes`)

Compiling counterexamples documenting three verified subtleties in Section 5 (`main.tex:303-388`)
of Michał Szyfelbein, *Min-Sum Set Cover on Parallel Machines* (`arXiv:2604.11388`):

* `counterexample_unpreprocessed_chernoff` (`main.tex:308, 338`): normalizing `∑_s c(s, j) ≤ 1`
  without preprocessing out `c(s, j) > B_j` and dividing by `B_j` reverses `f(δ)^{B_j} ≤ f(δ)` and
  violates `Pr[C_0 ≥ (1 + δ) B_0] ≤ f(δ)`.
* `counterexample_lemma55_intermediate` (`main.tex:378`): element coverage indicators `Y_u` are
  positively correlated, falsifying `Pr[|cov| < (1 - ε) 𝔼] ≤ exp(-(ε^2 / 2) 𝔼)` (repaired in
  `PMC.lean` via `(1, 0)`-self-bounding concentration).
* `counterexample_naive_lp_rounding_fpt` (`main.tex:256-258, 323-350`): on a 1-machine, 3-set
  instance, EVERY optimal solution of the standard `PMC` LP has probability `0` under independent
  rounding of simultaneously achieving `C_0 ≤ (1 + 1/20) B_0` and
  `|cov| ≥ (1 - 1/100)(1 - 1/e) OPT` (repaired in `PMCRepair.lean` via decoupled heavy-light
  hybrid LP + truncated rounding).
-/

public section

namespace Papers.arxiv_2604_11388

open Finset

/-- **Counterexample 5A (`main.tex:308, 338`)**: Normalizing `∑_s c(s, j) ≤ 1` (so `B_j ≤ 1`)
without preprocessing `c(s, j) > B_j → x_{s, j} = 0` and normalizing by `B_j` invalidates both the
Chernoff exponent inequality `f(δ)^{B_j} ≤ f(δ)` (reversed when `B_j < 1`) and the per-machine
bound `Pr[C_0 ≥ (1 + δ) B_0] ≤ chernoffF δ`. -/
theorem counterexample_unpreprocessed_chernoff :
    ∃ (inst : PMCInstance (Fin 1) (Fin 1) 1) (sol : PMCLPSol inst) (δ : ℝ),
      0 < δ ∧
      (∑ s ∈ inst.family, inst.cost s 0 ≤ 1) ∧ inst.budget 0 ≤ 1 ∧
      chernoffF δ < (chernoffF δ) ^ (inst.budget 0) ∧
      chernoffF δ < ((pmcRoundPMF sol).toOuterMeasure
        {ω | (1 + δ) * inst.budget 0 ≤ machineCost inst.cost (roundedAssign inst ω) 0}).toReal := by
  let inst : PMCInstance (Fin 1) (Fin 1) 1 :=
    { elems := {0}
      family := {0}
      sets := fun _ ↦ {0}
      cost := fun _ _ ↦ 1
      budget := fun _ ↦ (1 : ℝ) / 4
      sets_subset := fun _ _ ↦ Finset.Subset.refl _
      cost_nonneg := fun _ _ _ ↦ by norm_num
      budget_pos := fun _ ↦ by norm_num }
  let sol : PMCLPSol inst :=
    { x := fun _ _ ↦ (1 : ℝ) / 4
      y := fun _ ↦ (1 : ℝ) / 4
      x_nonneg := fun _ _ ↦ by norm_num
      x_le_one := fun _ _ ↦ by norm_num
      x_zero_outside := fun s hs _ ↦ by
        have h0 : s = 0 := Fin.eq_zero s
        subst h0; exact (hs (by simp [inst])).elim
      y_nonneg := fun _ ↦ by norm_num
      y_le_one := fun _ ↦ by norm_num
      cov_le := fun u _ ↦ by
        have h0 : u = 0 := Fin.eq_zero u
        subst h0
        have hfilt : inst.family.filter (fun s ↦ (0 : Fin 1) ∈ inst.sets s) = {0} := by
          ext s; simp [inst]
        rw [hfilt, Finset.sum_singleton, Fin.sum_univ_one]
      budget_le := fun _ ↦ by norm_num [inst] }
  refine ⟨inst, sol, (3 : ℝ), by norm_num, by norm_num [inst], by norm_num [inst], ?_, ?_⟩
  · have hpos : 0 < chernoffF (3 : ℝ) := chernoffF_pos (by norm_num)
    have hlt1 : chernoffF (3 : ℝ) < 1 := chernoffF_lt_one (by norm_num)
    calc chernoffF (3 : ℝ)
        = (chernoffF (3 : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < (chernoffF (3 : ℝ)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_lt_rpow_of_exponent_gt hpos hlt1 (by norm_num)
  · have hch_lt : chernoffF (3 : ℝ) < (1 : ℝ) / 4 := by
      rw [chernoffF_eq_div]
      have hpow : (1 + (3 : ℝ)) ^ (1 + (3 : ℝ)) = 256 := by
        rw [show (1 + (3 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      have hexp : Real.exp (3 : ℝ) < 27 := by
        have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h3 : Real.exp (3 : ℝ) = (Real.exp 1) ^ (3 : ℕ) := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h3]
        nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1)]
      rw [hpow]
      linarith
    let E : Set (PMCSlot inst → Bool) :=
      {ω | (1 + (3 : ℝ)) * inst.budget 0 ≤ machineCost inst.cost (roundedAssign inst ω) 0}
    let ω₁ : PMCSlot inst → Bool := fun _ ↦ true
    have hω₁_mem : ω₁ ∈ E := by
      rw [Set.mem_ofPred_eq, machineCost_roundedAssign]
      have hcard : (Finset.univ : Finset { s // s ∈ inst.family }) = {⟨0, by simp [inst]⟩} := by
        ext ⟨s, hs⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact Fin.eq_zero s
      rw [hcard]
      norm_num [ω₁, inst]
    have hprob_ge : (1 : ℝ) / 4 ≤ ((pmcRoundPMF sol).toOuterMeasure E).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      have hω₁_val : (pmcRoundPMF sol ω₁).toReal = (1 : ℝ) / 4 := by
        rw [pmcRoundPMF_apply_toReal]
        have huniv : (Finset.univ : Finset (PMCSlot inst)) = {(⟨0, by simp [inst]⟩, 0)} := by
          ext ⟨⟨s, hs⟩, j⟩
          simp only [Finset.mem_univ, Finset.mem_singleton, Prod.mk.injEq, Subtype.mk.injEq,
            true_iff]
          exact ⟨Fin.eq_zero s, Fin.eq_zero j⟩
        rw [huniv, Finset.prod_singleton]
        exact bernoulliReal_true_toReal (p := (1 : ℝ) / 4) (by norm_num) (by norm_num)
      calc (1 : ℝ) / 4
          = if ω₁ ∈ E then (pmcRoundPMF sol ω₁).toReal else 0 := by
              rw [ite_eq_left hω₁_mem, hω₁_val]
        _ ≤ ∑ ω : PMCSlot inst → Bool, if ω ∈ E then (pmcRoundPMF sol ω).toReal else 0 :=
            Finset.single_le_sum
              (f := fun ω ↦ if ω ∈ E then (pmcRoundPMF sol ω).toReal else 0)
              (fun ω _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
              (Finset.mem_univ ω₁)
    exact hch_lt.trans_le hprob_ge

/-- **Counterexample 5B (`main.tex:378`)**: The intermediate bound
`Pr[|cov(C)| < (1 - ε) * 𝔼[|cov(C)|]] ≤ exp(-(ε^2 / 2) * 𝔼[|cov(C)|])` fails because element
coverage indicators `Y_u` are positively correlated across shared sets. -/
theorem counterexample_lemma55_intermediate :
    ∃ (inst : PMCInstance (Fin 100) (Fin 2) 1) (sol : PMCLPSol inst) (ε : ℝ),
      sol.IsPreprocessed ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      let expCov := ∑ ω : PMCSlot inst → Bool,
        (pmcRoundPMF sol ω).toReal *
          ((assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card : ℝ)
      Real.exp (-(ε ^ 2 / 2 * expCov)) <
        ((pmcRoundPMF sol).toOuterMeasure
          {ω | ((assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card : ℝ) <
            (1 - ε) * expCov}).toReal := by
  let inst : PMCInstance (Fin 100) (Fin 2) 1 :=
    { elems := Finset.univ
      family := Finset.univ
      sets := fun _ ↦ Finset.univ
      cost := fun _ _ ↦ (1 : ℝ) / 2
      budget := fun _ ↦ 1
      sets_subset := fun _ _ ↦ Finset.Subset.refl _
      cost_nonneg := fun _ _ _ ↦ by norm_num
      budget_pos := fun _ ↦ by norm_num }
  let sol : PMCLPSol inst :=
    { x := fun _ _ ↦ (1 : ℝ) / 2
      y := fun _ ↦ 1
      x_nonneg := fun _ _ ↦ by norm_num
      x_le_one := fun _ _ ↦ by norm_num
      x_zero_outside := fun s hs _ ↦ by simp [inst] at hs
      y_nonneg := fun _ ↦ by norm_num
      y_le_one := fun _ ↦ by norm_num
      cov_le := fun u _ ↦ by
        have : inst.family.filter (fun s ↦ u ∈ inst.sets s) = Finset.univ := by
          ext s; simp [inst]
        rw [this]; norm_num
      budget_le := fun _ ↦ by norm_num [inst] }
  have hprep : sol.IsPreprocessed := by
    rw [isPreprocessed_iff]; intro _ _ _ h; norm_num [inst] at h
  refine ⟨inst, sol, (1 : ℝ) / 2, hprep, ⟨by norm_num, by norm_num⟩, ?_⟩
  dsimp only
  set expCov := ∑ ω : PMCSlot inst → Bool,
    (pmcRoundPMF sol ω).toReal *
      ((assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card : ℝ)
  have hexp_ge : (50 : ℝ) ≤ expCov := by
    have h54 := lemma_pmc_expected_coverage sol
    have hobj : sol.obj = 100 := by rw [lpObj_eq_sum]; norm_num [inst, sol]
    rw [hobj] at h54
    have he : Real.exp (-1) < (1 : ℝ) / 2 := by
      have h2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    linarith
  have hexp_lt : Real.exp (-(((1 : ℝ) / 2) ^ 2 / 2 * expCov)) < (1 : ℝ) / 4 := by
    have h1 : Real.exp (-(((1 : ℝ) / 2) ^ 2 / 2 * expCov)) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-2) < (1 : ℝ) / 4 := by
      have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he2 : (4 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        nlinarith [Real.exp_pos 1]
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
      linarith
    exact h1.trans_lt h2
  let E : Set (PMCSlot inst → Bool) :=
    {ω | ((assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card : ℝ) <
      (1 - (1 : ℝ) / 2) * expCov}
  let ω₀ : PMCSlot inst → Bool := fun _ ↦ false
  have hω₀_cov : assignmentCoverage inst.sets (roundedAssign inst ω₀) inst.elems = ∅ := by
    ext u; simp [mem_assignmentCoverage, mem_roundedAssign, ω₀]
  have hω₀_mem : ω₀ ∈ E := by
    rw [Set.mem_ofPred_eq, hω₀_cov]
    simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  have hω₀_prob : (pmcRoundPMF sol ω₀).toReal = (1 : ℝ) / 4 := by
    rw [pmcRoundPMF_apply_toReal]
    have hterm : ∀ q : PMCSlot inst,
        (bernoulliReal (sol.x q.1.1 q.2) (sol.x_nonneg _ _) (sol.x_le_one _ _) (ω₀ q)).toReal =
          (1 : ℝ) / 2 := fun q ↦ by
      have h := bernoulliReal_false_toReal (p := (1 : ℝ) / 2) (by norm_num) (by norm_num)
      change (bernoulliReal ((1 : ℝ) / 2) _ _ false).toReal = (1 : ℝ) / 2
      linarith
    simp_rw [hterm]
    rw [Finset.prod_const]
    have hcard : (Finset.univ : Finset (PMCSlot inst)).card = 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      simp [inst]
    rw [hcard]; norm_num
  have hprob_ge : (1 : ℝ) / 4 ≤ ((pmcRoundPMF sol).toOuterMeasure E).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    calc (1 : ℝ) / 4 = if ω₀ ∈ E then (pmcRoundPMF sol ω₀).toReal else 0 := by
          rw [ite_eq_left hω₀_mem, hω₀_prob]
      _ ≤ ∑ ω : PMCSlot inst → Bool, if ω ∈ E then (pmcRoundPMF sol ω).toReal else 0 :=
          Finset.single_le_sum
            (f := fun ω ↦ if ω ∈ E then (pmcRoundPMF sol ω).toReal else 0)
            (fun ω _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
            (Finset.mem_univ ω₀)
  exact hexp_lt.trans_le hprob_ge

/-- **Counterexample 5C (Naive independent LP rounding fails Proposition 4.2(b))**:
On a 1-machine, 3-set instance (`|U| = 24`, `B_0 = 20`, `c(A) = 20, |A| = 20`,
`c(B₁) = c(B₂) = 11, |B₁| = |B₂| = 12` disjoint), EVERY optimal solution `sol` of the standard
`PMC` LP relaxation (`main.tex:312-318`) satisfies `sol.x 0 0 = 0`, and independent rounding
`pmcRoundPMF sol` has **probability `0`** of simultaneously satisfying `C_0 ≤ (1 + 1/20) * B_0`
and `|cov(C)| ≥ (1 - 1/100) * (1 - 1/e) * OPT`. -/
theorem counterexample_naive_lp_rounding_fpt :
    ∃ (inst : PMCInstance (Fin 24) (Fin 3) 1),
      pmcOpt inst = 20 ∧
      ∀ sol : PMCLPSol inst, (∀ sol' : PMCLPSol inst, sol'.obj ≤ sol.obj) →
        ((pmcRoundPMF sol).toOuterMeasure
          {ω | IsFeasiblePMC inst (1 + (1 : ℝ) / 20) (roundedAssign inst ω) ∧
            (1 - (1 : ℝ) / 100) * (1 - Real.exp (-1)) * (pmcOpt inst : ℝ) ≤
              ((assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card : ℝ)}).toReal =
          0 := by
  let S0 : Finset (Fin 24) := Finset.univ.filter fun u : Fin 24 ↦ u.val < 20
  let S1 : Finset (Fin 24) := Finset.univ.filter fun u : Fin 24 ↦ u.val < 12
  let S2 : Finset (Fin 24) := Finset.univ.filter fun u : Fin 24 ↦ 12 ≤ u.val
  have hcardS0 : S0.card = 20 := by decide
  have hcardS1 : S1.card = 12 := by decide
  have hcardS2 : S2.card = 12 := by decide
  let inst : PMCInstance (Fin 24) (Fin 3) 1 :=
    { elems := Finset.univ
      family := Finset.univ
      sets := fun s ↦ if s = 0 then S0 else if s = 1 then S1 else S2
      cost := fun s _ ↦ if s = 0 then 20 else 11
      budget := fun _ ↦ 20
      sets_subset := fun _ _ ↦ Finset.subset_univ _
      cost_nonneg := fun s _ _ ↦ by split_ifs <;> norm_num
      budget_pos := fun _ ↦ by norm_num }
  have hopt : pmcOpt inst = 20 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨F, hF, hFcard⟩ := exists_pmcOpt_assignment inst
      rw [← hFcard]
      have hbud := (isFeasiblePMC_iff.mp hF).2 0
      rw [one_mul, machineCost_eq_sum] at hbud
      by_cases h0 : (0 : Fin 3) ∈ F 0
      · have hF0 : F 0 = {0} := by
          ext s
          simp only [Finset.mem_singleton]
          refine ⟨fun hs ↦ ?_, fun h ↦ h ▸ h0⟩
          by_contra hs0
          have hpair : ({0, s} : Finset (Fin 3)) ⊆ F 0 := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair
            (fun x _ _ ↦ inst.cost_nonneg x (by simp [inst]) 0)
          rw [Finset.sum_pair (Ne.symm hs0)] at hle
          simp only [inst, ↓reduceIte, hs0] at hle hbud
          linarith
        have hcov : assignmentCoverage inst.sets F inst.elems = S0 := by
          ext u; simp [mem_assignmentCoverage, Fin.exists_fin_one, hF0, inst]
        rw [hcov, hcardS0]
      · have hcardF : (F 0).card ≤ 1 := by
          by_contra hgt
          push Not at hgt
          have hsub : F 0 ⊆ {1, 2} := by
            intro s hs
            fin_cases s
            · exact (h0 hs).elim
            · simp
            · simp
          have h12 : ({1, 2} : Finset (Fin 3)) ⊆ F 0 :=
            (Finset.eq_of_subset_of_card_le hsub (by
              have : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
              omega)).symm.subset
          have hle := Finset.sum_le_sum_of_subset_of_nonneg h12
            (fun x _ _ ↦ inst.cost_nonneg x (by simp [inst]) 0)
          rw [Finset.sum_pair (by decide)] at hle
          simp only [inst, Fin.isValue] at hle hbud
          norm_num at hle hbud
          linarith
        have hcov_le : (assignmentCoverage inst.sets F inst.elems).card ≤ 12 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcardF with hc0 | hc1
          · have hF0 : F 0 = ∅ := Finset.card_eq_zero.mp hc0
            have : assignmentCoverage inst.sets F inst.elems = ∅ :=
              assignmentCoverage_eq_empty_of_empty _ _ _ fun j ↦ by rw [Fin.eq_zero j]; exact hF0
            rw [this]; simp
          · obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hc1
            have hs0 : s ≠ 0 := fun h ↦ h0 (by rw [hs, h]; simp)
            have hcov : assignmentCoverage inst.sets F inst.elems = inst.sets s := by
              ext u; simp [mem_assignmentCoverage, Fin.exists_fin_one, hs, inst]
            rw [hcov]
            fin_cases s
            · exact (hs0 rfl).elim
            · simp [inst, hcardS1]
            · simp [inst, hcardS2]
        omega
    · let F0 : Assignment (Fin 3) 1 := fun _ ↦ {0}
      have hF0 : IsFeasiblePMC inst 1 F0 := by
        rw [isFeasiblePMC_iff]
        refine ⟨fun _ ↦ Finset.subset_univ _, fun j ↦ ?_⟩
        rw [one_mul, machineCost_eq_sum]; simp [F0, inst]
      have hcov : assignmentCoverage inst.sets F0 inst.elems = S0 := by
        ext u; simp [mem_assignmentCoverage, F0, inst]
      rw [← hcardS0, ← hcov]
      exact le_pmcOpt hF0
  refine ⟨inst, hopt, fun sol hsol_opt ↦ ?_⟩
  let solBase : PMCLPSol inst :=
    { x := fun s _ ↦ if s = 0 then 0 else (10 : ℝ) / 11
      y := fun _ ↦ (10 : ℝ) / 11
      x_nonneg := fun s _ ↦ by split_ifs <;> norm_num
      x_le_one := fun s _ ↦ by split_ifs <;> norm_num
      x_zero_outside := fun s hs _ ↦ by simp [inst] at hs
      y_nonneg := fun _ ↦ by norm_num
      y_le_one := fun _ ↦ by norm_num
      cov_le := fun u _ ↦ by
        simp only [Fin.sum_univ_one]
        by_cases hu : u.val < 12
        · have h1 : (1 : Fin 3) ∈ inst.family.filter (fun s ↦ u ∈ inst.sets s) := by
            simp [inst, S1, hu]
          have hle := Finset.single_le_sum
            (f := fun s : Fin 3 ↦ if s = 0 then (0 : ℝ) else 10 / 11)
            (fun s _ ↦ by split_ifs <;> norm_num) h1
          simpa using hle
        · have h2 : (2 : Fin 3) ∈ inst.family.filter (fun s ↦ u ∈ inst.sets s) := by
            simp [inst, S2, Nat.le_of_not_lt hu]
          have hle := Finset.single_le_sum
            (f := fun s : Fin 3 ↦ if s = 0 then (0 : ℝ) else 10 / 11)
            (fun s _ ↦ by split_ifs <;> norm_num) h2
          simpa using hle
      budget_le := fun _ ↦ by
        simp only [inst, Fin.sum_univ_three]
        norm_num }
  have hbase_obj : solBase.obj = 240 / 11 := by
    rw [lpObj_eq_sum]; simp [solBase, inst]; norm_num
  have hx0_zero : sol.x 0 0 = 0 := by
    have hopt_ge : (240 : ℝ) / 11 ≤ sol.obj := hbase_obj ▸ hsol_opt solBase
    have hbud : 20 * sol.x 0 0 + 11 * sol.x 1 0 + 11 * sol.x 2 0 ≤ 20 := by
      have hb := sol.budget_le 0
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      simp only [inst, Fin.sum_univ_three, Fin.isValue, ↓reduceIte, h10, h20] at hb
      linarith
    have hy1 : ∀ u ∈ S1, sol.y u ≤ sol.x 0 0 + sol.x 1 0 := by
      intro u hu
      have hc := sol.cov_le u (Finset.mem_univ u)
      simp only [Fin.sum_univ_one] at hc
      have hlt : u.val < 12 := (Finset.mem_filter.mp hu).2
      have hfilt : inst.family.filter (fun s ↦ u ∈ inst.sets s) = {0, 1} := by
        ext s; fin_cases s <;> simp [inst, S0, S1, S2] <;> omega
      rw [hfilt, Finset.sum_pair (by decide)] at hc
      exact hc
    have hy2a : ∀ u ∈ S2.filter (fun u : Fin 24 ↦ u.val < 20),
        sol.y u ≤ sol.x 0 0 + sol.x 2 0 := by
      intro u hu
      have hc := sol.cov_le u (Finset.mem_univ u)
      simp only [Fin.sum_univ_one] at hc
      have hge : 12 ≤ u.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have hlt : u.val < 20 := (Finset.mem_filter.mp hu).2
      have hfilt : inst.family.filter (fun s ↦ u ∈ inst.sets s) = {0, 2} := by
        ext s; fin_cases s <;> simp [inst, S0, S1, S2] <;> omega
      rw [hfilt, Finset.sum_pair (by decide)] at hc
      exact hc
    have hy2b : ∀ u ∈ S2.filter (fun u : Fin 24 ↦ 20 ≤ u.val), sol.y u ≤ sol.x 2 0 := by
      intro u hu
      have hc := sol.cov_le u (Finset.mem_univ u)
      simp only [Fin.sum_univ_one] at hc
      have hge : 20 ≤ u.val := (Finset.mem_filter.mp hu).2
      have hfilt : inst.family.filter (fun s ↦ u ∈ inst.sets s) = {2} := by
        ext s; fin_cases s <;> simp [inst, S0, S1, S2] <;> omega
      rw [hfilt, Finset.sum_singleton] at hc
      exact hc
    have hsplit : (Finset.univ : Finset (Fin 24)) =
        S1 ∪ (S2.filter (fun u : Fin 24 ↦ u.val < 20) ∪
          S2.filter (fun u : Fin 24 ↦ 20 ≤ u.val)) := by
      ext u; simp [S1, S2]; omega
    have hd1 : Disjoint S1 (S2.filter (fun u : Fin 24 ↦ u.val < 20) ∪
        S2.filter (fun u : Fin 24 ↦ 20 ≤ u.val)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      omega
    have hd2 : Disjoint (S2.filter (fun u : Fin 24 ↦ u.val < 20))
        (S2.filter (fun u : Fin 24 ↦ 20 ≤ u.val)) := by
      rw [Finset.disjoint_left]
      intro u h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    have hcard2a : (S2.filter (fun u : Fin 24 ↦ u.val < 20)).card = 8 := by decide
    have hcard2b : (S2.filter (fun u : Fin 24 ↦ 20 ≤ u.val)).card = 4 := by decide
    have hobj_ub : sol.obj ≤ 20 * sol.x 0 0 + 12 * sol.x 1 0 + 12 * sol.x 2 0 := by
      rw [lpObj_eq_sum]
      change ∑ u ∈ (Finset.univ : Finset (Fin 24)), sol.y u ≤ _
      rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]
      have hsum1 : ∑ u ∈ S1, sol.y u ≤ 12 * (sol.x 0 0 + sol.x 1 0) := by
        calc ∑ u ∈ S1, sol.y u ≤ ∑ _u ∈ S1, (sol.x 0 0 + sol.x 1 0) := Finset.sum_le_sum hy1
          _ = 12 * (sol.x 0 0 + sol.x 1 0) := by
              rw [Finset.sum_const, hcardS1, nsmul_eq_mul]; ring
      have hsum2a : ∑ u ∈ S2.filter (fun u : Fin 24 ↦ u.val < 20), sol.y u ≤
          8 * (sol.x 0 0 + sol.x 2 0) := by
        calc _ ≤ ∑ _u ∈ S2.filter (fun u : Fin 24 ↦ u.val < 20), (sol.x 0 0 + sol.x 2 0) :=
              Finset.sum_le_sum hy2a
          _ = 8 * (sol.x 0 0 + sol.x 2 0) := by
              rw [Finset.sum_const, hcard2a, nsmul_eq_mul]; ring
      have hsum2b : ∑ u ∈ S2.filter (fun u : Fin 24 ↦ 20 ≤ u.val), sol.y u ≤
          4 * sol.x 2 0 := by
        calc _ ≤ ∑ _u ∈ S2.filter (fun u : Fin 24 ↦ 20 ≤ u.val), sol.x 2 0 :=
              Finset.sum_le_sum hy2b
          _ = 4 * sol.x 2 0 := by rw [Finset.sum_const, hcard2b, nsmul_eq_mul]; ring
      linarith
    have hx0_nn := sol.x_nonneg 0 0
    linarith
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  by_cases hω : ω ∈ (pmcRoundPMF sol).support
  · have hnot_mem : ω ∉ {ω | IsFeasiblePMC inst (1 + (1 : ℝ) / 20) (roundedAssign inst ω) ∧
        (1 - (1 : ℝ) / 100) * (1 - Real.exp (-1)) * (pmcOpt inst : ℝ) ≤
          ((assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card : ℝ)} := by
      rintro ⟨hfeas, hcov_ge⟩
      have h0_false : ω (⟨0, Finset.mem_univ _⟩, 0) = false := by
        have hsupp0 := mem_support_pmcRoundPMF_iff.mp hω (⟨0, Finset.mem_univ _⟩, 0)
        cases hval : ω (⟨0, Finset.mem_univ _⟩, 0) with
        | false => rfl
        | true =>
          rw [hval] at hsupp0
          exact (((mem_support_bernoulliReal_true_iff _ _).mp hsupp0) hx0_zero).elim
      have h0_not : (0 : Fin 3) ∉ roundedAssign inst ω 0 := by
        rw [mem_roundedAssign]
        rintro ⟨_, htrue⟩; rw [h0_false] at htrue; exact Bool.noConfusion htrue
      have hbud := (isFeasiblePMC_iff.mp hfeas).2 0
      rw [machineCost_eq_sum] at hbud
      have hcardF : (roundedAssign inst ω 0).card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hsub : roundedAssign inst ω 0 ⊆ {1, 2} := by
          intro s hs; fin_cases s
          · exact (h0_not hs).elim
          · simp
          · simp
        have h12 : ({1, 2} : Finset (Fin 3)) ⊆ roundedAssign inst ω 0 :=
          (Finset.eq_of_subset_of_card_le hsub (by
            have : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
            omega)).symm.subset
        have hle := Finset.sum_le_sum_of_subset_of_nonneg h12
          (fun x _ _ ↦ inst.cost_nonneg x (Finset.mem_univ x) 0)
        rw [Finset.sum_pair (by decide)] at hle
        simp only [inst, Fin.isValue] at hle hbud
        norm_num at hle hbud
        linarith
      have hcov_le :
          (assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card ≤ 12 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcardF with hc0 | hc1
        · have hF0 : roundedAssign inst ω 0 = ∅ := Finset.card_eq_zero.mp hc0
          have : assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems = ∅ :=
            assignmentCoverage_eq_empty_of_empty _ _ _ fun j ↦ by rw [Fin.eq_zero j]; exact hF0
          rw [this]; simp
        · obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hc1
          have hs0 : s ≠ 0 := fun h ↦ h0_not (by rw [hs, h]; simp)
          have hcov :
              assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems = inst.sets s := by
            ext u; simp [mem_assignmentCoverage, Fin.exists_fin_one, hs, inst]
          rw [hcov]
          fin_cases s
          · exact (hs0 rfl).elim
          · simp [inst, hcardS1]
          · simp [inst, hcardS2]
      have he : Real.exp (-1) < (37 : ℝ) / 100 := by
        have h271 : (271 : ℝ) / 100 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith
      have hcov_le_r : ((assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card : ℝ) ≤
          12 := by exact_mod_cast hcov_le
      rw [hopt] at hcov_ge
      norm_num at hcov_ge
      linarith
    exact ite_eq_right hnot_mem
  · have hzero : pmcRoundPMF sol ω = 0 := by simpa [PMF.mem_support_iff] using hω
    simp [hzero]

end Papers.arxiv_2604_11388
