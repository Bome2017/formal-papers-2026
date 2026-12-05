module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Krishnendu Chatterjee, Ehsan
   Goharshady, Mehrdad Karrabi, Alipasha Montaseri, Carlo Pagano, "Strongly Polynomial Time
   Complexity of Policy Iteration for $L_\infty$ Robust MDPs", arXiv:2601.23229,
   https://arxiv.org/abs/2601.23229. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2601_23229.Homotopy
public import Papers.arxiv_2601_23229.MarkovChain
public import Papers.arxiv_2601_23229.RMC

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Counterexamples and Non-Vacuity Witnesses for `arXiv:2601.23229`

This module collects compiling counterexamples for the three literal discrepancies
identified in `arXiv:2601.23229`, together with a concrete non-degenerate joint non-vacuity
witness for `RMC-PI`:

## Main definitions

* `Papers.arxiv_2601_23229.counterexampleRMC`: concrete 3-state $L_\infty$ RMC with
  $\gamma = 1/2$, $\boldsymbol{c} = (0, 0, 10)$, and $\delta = (0.1, 0, 0)$.
* `Papers.arxiv_2601_23229.counterexamplePolicy`: environment policy with
  $P^\rho_0 = (0.3, 0.5, 0.2)$ (optimal policy has $P^*_0 = (0.4, 0.3, 0.3)$).

## Main results

* `Papers.arxiv_2601_23229.rmc_lowerbound_potential_raw_counterexample`: disproves the
  unclipped literal Lemma 3 (`lemma:lowerbound_potential`, `rmc.tex:72-77`).
* `Papers.arxiv_2601_23229.rmc_lower_upper_combination_raw_counterexample`: disproves the
  unclipped literal Lemma 5 (`lemma:lower_upper_combination`, `rmc.tex:112-119`).
* `Papers.arxiv_2601_23229.rmc_prop_siegel_small_n_counterexample`: disproves literal
  `prop: Siegel` (`appendix.tex:365-375`) at $n = 2, N = 1$.
* `Papers.arxiv_2601_23229.rmcPI_nonvacuity_witness`: non-degenerate joint non-vacuity
  witness showing `RMC-PI` starts strictly suboptimal on `counterexampleRMC` and terminates
  at the optimal value.
-/

public section

namespace Papers.arxiv_2601_23229

open scoped BigOperators Matrix

/-- Concrete 3-state $L_\infty$ RMC used for the counterexamples to literal Lemma 3 and
Lemma 5 (and as a non-degenerate intended-domain witness). -/
noncomputable def counterexampleRMC : LInfRMC (Fin 3) where
  cost := ![0, 0, 10]
  succ _ := Finset.univ
  nominal := !![4/10, 4/10, 2/10; 0, 1, 0; 0, 0, 1]
  radius := ![1/10, 0, 0]
  nominal_nonneg s t := by fin_cases s <;> fin_cases t <;> norm_num
  nominal_sum s := by fin_cases s <;> simp [Fin.sum_univ_three]; norm_num
  nominal_supp _ _ h := (h (Finset.mem_univ _)).elim
  radius_nonneg s := by fin_cases s <;> norm_num

/-- Concrete policy `ρ` for `counterexampleRMC` with `P^ρ_0 = (0.3, 0.5, 0.2)`. -/
noncomputable def counterexamplePolicy : EnvPolicy counterexampleRMC where
  toFun := ![![3/10, 5/10, 2/10], ![0, 1, 0], ![0, 0, 1]]
  mem s := by
    refine ⟨fun t ↦ by fin_cases s <;> fin_cases t <;> norm_num, ?_,
      fun _ h ↦ (h (Finset.mem_univ _)).elim,
      fun t ↦ by fin_cases s <;> fin_cases t <;> simp [counterexampleRMC] <;> norm_num⟩
    fin_cases s <;> simp [Fin.sum_univ_three]; norm_num

private lemma counterexampleRMC_optVal :
    rmcOptimalValue counterexampleRMC (γ := 1 / 2) (by norm_num) (by norm_num) =
      ![15 / 4, 0, 20] := by
  symm
  have hc := contractingWith_rmcBellman counterexampleRMC (γ := 1 / 2) (by norm_num) (by norm_num)
  refine hc.fixedPoint_unique ?_
  change rmcBellman counterexampleRMC (1 / 2) ![15 / 4, 0, 20] = ![15 / 4, 0, 20]
  have hle_at : ∀ s : Fin 3,
      rmcBellman counterexampleRMC (1 / 2) ![15 / 4, 0, 20] s ≤
        (![15 / 4, 0, 20] : Fin 3 → ℝ) s := by
    have h0 : rmcBellman counterexampleRMC (1 / 2) ![15 / 4, 0, 20] 0 ≤ 15 / 4 := by
      rw [rmcBellman_apply, rmcImprove_toFun]
      set p := homotopy (counterexampleRMC.succ 0) (counterexampleRMC.nominal 0)
        (counterexampleRMC.radius 0) ![15 / 4, 0, 20]
      have hp : p ∈ lInfUncertaintySet (counterexampleRMC.succ 0) (counterexampleRMC.nominal 0)
          (counterexampleRMC.radius 0) :=
        homotopy_mem (S := Fin 3) ![15 / 4, 0, 20] (counterexampleRMC.radius_nonneg 0)
          (counterexampleRMC.nominal_nonneg 0) (counterexampleRMC.nominal_sum 0)
          (counterexampleRMC.nominal_supp 0)
      have hsum : p 0 + p 1 + p 2 = 1 := by simpa [Fin.sum_univ_three] using hp.2.1
      have h1 : |p 1 - 4 / 10| ≤ 1 / 10 := by
        have := hp.2.2.2 1
        rwa [show counterexampleRMC.nominal 0 1 = 4 / 10 by norm_num [counterexampleRMC],
          show counterexampleRMC.radius 0 = 1 / 10 by norm_num [counterexampleRMC]] at this
      have h2 : |p 2 - 2 / 10| ≤ 1 / 10 := by
        have := hp.2.2.2 2
        rwa [show counterexampleRMC.nominal 0 2 = 2 / 10 by norm_num [counterexampleRMC],
          show counterexampleRMC.radius 0 = 1 / 10 by norm_num [counterexampleRMC]] at this
      have hp1 : 3 / 10 ≤ p 1 := by linarith [(abs_le.mp h1).1]
      have hp2 : p 2 ≤ 3 / 10 := by linarith [(abs_le.mp h2).2]
      have hdot : p ⬝ᵥ ![15 / 4, 0, 20] = p 0 * (15 / 4) + p 1 * 0 + p 2 * 20 := by
        simp [dotProduct, Fin.sum_univ_three]
      have hcost : counterexampleRMC.cost 0 = 0 := by simp [counterexampleRMC]
      rw [hcost, hdot]; linarith
    have h1 : rmcBellman counterexampleRMC (1 / 2) ![15 / 4, 0, 20] 1 ≤ 0 := by
      rw [rmcBellman_apply, rmcImprove_toFun]
      set p := homotopy (counterexampleRMC.succ 1) (counterexampleRMC.nominal 1)
        (counterexampleRMC.radius 1) ![15 / 4, 0, 20]
      have hp : p ∈ lInfUncertaintySet (counterexampleRMC.succ 1) (counterexampleRMC.nominal 1)
          (counterexampleRMC.radius 1) :=
        homotopy_mem (S := Fin 3) ![15 / 4, 0, 20] (counterexampleRMC.radius_nonneg 1)
          (counterexampleRMC.nominal_nonneg 1) (counterexampleRMC.nominal_sum 1)
          (counterexampleRMC.nominal_supp 1)
      have hp0 : p 0 = 0 := by
        have := hp.2.2.2 0
        rw [show counterexampleRMC.nominal 1 0 = 0 by norm_num [counterexampleRMC],
          show counterexampleRMC.radius 1 = 0 by norm_num [counterexampleRMC]] at this
        simpa using this
      have hp2 : p 2 = 0 := by
        have := hp.2.2.2 2
        rw [show counterexampleRMC.nominal 1 2 = 0 by norm_num [counterexampleRMC],
          show counterexampleRMC.radius 1 = 0 by norm_num [counterexampleRMC]] at this
        simpa using this
      have hdot : p ⬝ᵥ ![15 / 4, 0, 20] = p 0 * (15 / 4) + p 1 * 0 + p 2 * 20 := by
        simp [dotProduct, Fin.sum_univ_three]
      have hcost : counterexampleRMC.cost 1 = 0 := by simp [counterexampleRMC]
      rw [hcost, hdot, hp0, hp2]; norm_num
    have h2 : rmcBellman counterexampleRMC (1 / 2) ![15 / 4, 0, 20] 2 ≤ 20 := by
      rw [rmcBellman_apply, rmcImprove_toFun]
      set p := homotopy (counterexampleRMC.succ 2) (counterexampleRMC.nominal 2)
        (counterexampleRMC.radius 2) ![15 / 4, 0, 20]
      have hp : p ∈ lInfUncertaintySet (counterexampleRMC.succ 2) (counterexampleRMC.nominal 2)
          (counterexampleRMC.radius 2) :=
        homotopy_mem (S := Fin 3) ![15 / 4, 0, 20] (counterexampleRMC.radius_nonneg 2)
          (counterexampleRMC.nominal_nonneg 2) (counterexampleRMC.nominal_sum 2)
          (counterexampleRMC.nominal_supp 2)
      have hsum : p 0 + p 1 + p 2 = 1 := by simpa [Fin.sum_univ_three] using hp.2.1
      have hp0 : p 0 = 0 := by
        have := hp.2.2.2 0
        rw [show counterexampleRMC.nominal 2 0 = 0 by norm_num [counterexampleRMC],
          show counterexampleRMC.radius 2 = 0 by norm_num [counterexampleRMC]] at this
        simpa using this
      have hp1 : p 1 = 0 := by
        have := hp.2.2.2 1
        rw [show counterexampleRMC.nominal 2 1 = 0 by norm_num [counterexampleRMC],
          show counterexampleRMC.radius 2 = 0 by norm_num [counterexampleRMC]] at this
        simpa using this
      have hdot : p ⬝ᵥ ![15 / 4, 0, 20] = p 0 * (15 / 4) + p 1 * 0 + p 2 * 20 := by
        simp [dotProduct, Fin.sum_univ_three]
      have hcost : counterexampleRMC.cost 2 = 10 := by simp [counterexampleRMC]
      rw [hcost, hdot]; linarith
    intro s; fin_cases s <;> assumption
  have hge_at : ∀ s : Fin 3,
      (![15 / 4, 0, 20] : Fin 3 → ℝ) s ≤
        rmcBellman counterexampleRMC (1 / 2) ![15 / 4, 0, 20] s := by
    have h0 : (15 / 4 : ℝ) ≤ rmcBellman counterexampleRMC (1 / 2) ![15 / 4, 0, 20] 0 := by
      let q : Fin 3 → ℝ := ![4 / 10, 3 / 10, 3 / 10]
      have hq : q ∈ lInfUncertaintySet (counterexampleRMC.succ 0) (counterexampleRMC.nominal 0)
          (counterexampleRMC.radius 0) := by
        refine ⟨fun t ↦ by fin_cases t <;> norm_num [q], by simp [q, Fin.sum_univ_three]; norm_num,
          fun _ h ↦ (h (Finset.mem_univ _)).elim,
          fun t ↦ by fin_cases t <;> simp [q, counterexampleRMC] <;> norm_num⟩
      have h := rmcBellman_ge_of_mem counterexampleRMC (γ := 1 / 2) (by norm_num)
        ![15 / 4, 0, 20] 0 hq
      have hval : counterexampleRMC.cost 0 + (1 / 2 : ℝ) * (q ⬝ᵥ ![15 / 4, 0, 20]) = 15 / 4 := by
        simp [q, counterexampleRMC, dotProduct, Fin.sum_univ_three]; norm_num
      linarith
    have h1 : (0 : ℝ) ≤ rmcBellman counterexampleRMC (1 / 2) ![15 / 4, 0, 20] 1 := by
      have h := rmcBellman_ge_of_mem counterexampleRMC (γ := 1 / 2) (by norm_num)
        ![15 / 4, 0, 20] 1 (counterexampleRMC.nominal_mem 1)
      have hval : counterexampleRMC.cost 1 +
          (1 / 2 : ℝ) * (counterexampleRMC.nominal 1 ⬝ᵥ ![15 / 4, 0, 20]) = 0 := by
        simp [counterexampleRMC, dotProduct, Fin.sum_univ_three]
      linarith
    have h2 : (20 : ℝ) ≤ rmcBellman counterexampleRMC (1 / 2) ![15 / 4, 0, 20] 2 := by
      have h := rmcBellman_ge_of_mem counterexampleRMC (γ := 1 / 2) (by norm_num)
        ![15 / 4, 0, 20] 2 (counterexampleRMC.nominal_mem 2)
      have hval : counterexampleRMC.cost 2 +
          (1 / 2 : ℝ) * (counterexampleRMC.nominal 2 ⬝ᵥ ![15 / 4, 0, 20]) = 20 := by
        simp [counterexampleRMC, dotProduct, Fin.sum_univ_three]; norm_num
      linarith
    intro s; fin_cases s <;> assumption
  ext s; exact le_antisymm (hle_at s) (hge_at s)

private lemma counterexampleRMC_optPol_row0 :
    (rmcOptimalPolicy counterexampleRMC (γ := 1 / 2) (by norm_num) (by norm_num)).toFun 0 =
      ![4 / 10, 3 / 10, 3 / 10] := by
  have hfp := congr_fun (rmcBellman_optimalValue counterexampleRMC (γ := 1 / 2)
    (by norm_num) (by norm_num)) 0
  set p := (rmcOptimalPolicy counterexampleRMC (γ := 1 / 2) (by norm_num) (by norm_num)).toFun 0
  have hp := (rmcOptimalPolicy counterexampleRMC (γ := 1 / 2) (by norm_num) (by norm_num)).mem 0
  have hsum : p 0 + p 1 + p 2 = 1 := by
    have := hp.2.1; rwa [Fin.sum_univ_three] at this
  have h1 : |p 1 - 4 / 10| ≤ 1 / 10 := by
    have := hp.2.2.2 1
    rwa [show counterexampleRMC.nominal 0 1 = 4 / 10 by norm_num [counterexampleRMC],
      show counterexampleRMC.radius 0 = 1 / 10 by norm_num [counterexampleRMC]] at this
  have h2 : |p 2 - 2 / 10| ≤ 1 / 10 := by
    have := hp.2.2.2 2
    rwa [show counterexampleRMC.nominal 0 2 = 2 / 10 by norm_num [counterexampleRMC],
      show counterexampleRMC.radius 0 = 1 / 10 by norm_num [counterexampleRMC]] at this
  have hp1 : 3 / 10 ≤ p 1 := by linarith [(abs_le.mp h1).1]
  have hp2 : p 2 ≤ 3 / 10 := by linarith [(abs_le.mp h2).2]
  have hfp' : (0 : ℝ) + 1 / 2 * (p 0 * (15 / 4) + p 1 * 0 + p 2 * 20) = 15 / 4 := by
    change counterexampleRMC.cost 0 +
      (1 / 2 : ℝ) * (p ⬝ᵥ rmcOptimalValue counterexampleRMC (by norm_num) (by norm_num)) =
      rmcOptimalValue counterexampleRMC (by norm_num) (by norm_num) 0 at hfp
    rw [counterexampleRMC_optVal] at hfp
    have hcost : counterexampleRMC.cost 0 = 0 := by simp [counterexampleRMC]
    rw [hcost] at hfp
    simpa [dotProduct, Fin.sum_univ_three] using hfp
  have hp0 : p 0 = 4 / 10 := by linarith
  have hp1_eq : p 1 = 3 / 10 := by linarith
  have hp2_eq : p 2 = 3 / 10 := by linarith
  ext t; fin_cases t <;> simp [hp0, hp1_eq, hp2_eq]

private lemma counterexamplePolicy_val :
    mcValue counterexamplePolicy.toMatrix counterexampleRMC.cost (1 / 2) =
      ![40 / 17, 0, 20] := by
  symm
  refine eq_mcValue_of_eq_mcBellman counterexamplePolicy.toMatrix_mem_rowStochastic
    counterexampleRMC.cost (by norm_num) (by norm_num) ?_
  ext s
  fin_cases s
  · rw [mcBellman_apply, EnvPolicy.toMatrix_mulVec]
    simp [counterexamplePolicy, counterexampleRMC, dotProduct, Fin.sum_univ_three]; norm_num
  · rw [mcBellman_apply, EnvPolicy.toMatrix_mulVec]
    simp [counterexamplePolicy, counterexampleRMC, dotProduct, Fin.sum_univ_three]
  · rw [mcBellman_apply, EnvPolicy.toMatrix_mulVec]
    simp [counterexamplePolicy, counterexampleRMC, dotProduct, Fin.sum_univ_three]; norm_num

/-- **Disproof of literal Lemma 3 (`lemma:lowerbound_potential`, `rmc.tex:72-77`)**:
Without the feasibility condition $P^*_{s,s'} \ge P^\rho_{s,s'} \land P^\rho_{s,s''} \ge
P^*_{s,s''}$
(equivalently clipping $\min(\dots)$ at $0$), there exists a 3-state $L_\infty$ RMC, policy $\rho$,
and triple $(s, s', s'')$ with $v^*_s - v^\rho_s = 95/68 < 2 = \gamma f_\rho(s, s', s'')$. -/
theorem rmc_lowerbound_potential_raw_counterexample :
    ∃ (M : LInfRMC (Fin 3)) (ρ : EnvPolicy M) (s s' s'' : Fin 3),
      rmcOptimalValue M (γ := 1 / 2) (by norm_num) (by norm_num) s -
        mcValue ρ.toMatrix M.cost (1 / 2) s <
      (1 / 2 : ℝ) * rmcPotentialRaw M (γ := 1 / 2) (by norm_num) (by norm_num) ρ s s' s'' := by
  refine ⟨counterexampleRMC, counterexamplePolicy, 0, 1, 2, ?_⟩
  rw [counterexampleRMC_optVal, counterexamplePolicy_val, rmcPotentialRaw_apply,
    counterexampleRMC_optVal, counterexampleRMC_optPol_row0]
  simp only [counterexamplePolicy, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  norm_num

/-- **Disproof of literal Lemma 5 (`lemma:lower_upper_combination`, `rmc.tex:112-119`)**:
With unclipped `rmcPotentialRaw`, the global maximizer on `counterexampleRMC` is the unfeasible
triple `(0, 1, 2)` (value `4` vs feasible max `2`), so `ρ' = ρ*` satisfies the slack inequality
`0 ≥ (1/2) * (-0.2)` while violating `‖v* - v^{ρ'}‖ ≥ ((1-γ)/(2n^2)) ‖v* - v^ρ‖`. -/
theorem rmc_lower_upper_combination_raw_counterexample :
    ∃ (M : LInfRMC (Fin 3)) (ρ ρ' : EnvPolicy M) (s s' s'' : Fin 3),
      (∀ a b c, rmcPotentialRaw M (γ := 1 / 2) (by norm_num) (by norm_num) ρ a b c ≤
        rmcPotentialRaw M (γ := 1 / 2) (by norm_num) (by norm_num) ρ s s' s'') ∧
      min ((rmcOptimalPolicy M (γ := 1 / 2) (by norm_num) (by norm_num)).toFun s s' -
            ρ'.toFun s s')
          (ρ'.toFun s s'' -
            (rmcOptimalPolicy M (γ := 1 / 2) (by norm_num) (by norm_num)).toFun s s'') ≥
        (1 / 2 : ℝ) *
          min ((rmcOptimalPolicy M (γ := 1 / 2) (by norm_num) (by norm_num)).toFun s s' -
                ρ.toFun s s')
              (ρ.toFun s s'' -
                (rmcOptimalPolicy M (γ := 1 / 2) (by norm_num) (by norm_num)).toFun s s'') ∧
      ‖rmcOptimalValue M (γ := 1 / 2) (by norm_num) (by norm_num) -
        mcValue ρ'.toMatrix M.cost (1 / 2)‖ <
      ((1 - (1 / 2 : ℝ)) / (2 * (3 : ℝ) ^ 2)) *
        ‖rmcOptimalValue M (γ := 1 / 2) (by norm_num) (by norm_num) -
          mcValue ρ.toMatrix M.cost (1 / 2)‖ := by
  refine ⟨counterexampleRMC, counterexamplePolicy,
    rmcOptimalPolicy counterexampleRMC (γ := 1 / 2) (by norm_num) (by norm_num), 0, 1, 2,
    ?_, ?_, ?_⟩
  · intro a b c
    have hopt := counterexampleRMC_optVal
    have hrow0 := counterexampleRMC_optPol_row0
    have hval0 : rmcPotentialRaw counterexampleRMC (γ := 1 / 2) (by norm_num) (by norm_num)
        counterexamplePolicy 0 1 2 = 4 := by
      rw [rmcPotentialRaw_apply, hopt, hrow0]; simp [counterexamplePolicy]; norm_num
    rw [hval0]
    have hrow12 : ∀ i : Fin 3, i ≠ 0 →
        (rmcOptimalPolicy counterexampleRMC (γ := 1 / 2) (by norm_num) (by norm_num)).toFun i =
          counterexamplePolicy.toFun i := by
      intro i hi
      have hmem := (rmcOptimalPolicy counterexampleRMC (γ := 1 / 2)
        (by norm_num) (by norm_num)).mem i
      ext t
      have hbox := hmem.2.2.2 t
      fin_cases i
      · exact (hi rfl).elim
      · fin_cases t <;> simp [counterexampleRMC, counterexamplePolicy] at hbox ⊢ <;> linarith
      · fin_cases t <;> simp [counterexampleRMC, counterexamplePolicy] at hbox ⊢ <;> linarith
    have hrow_at : ∀ a b c : Fin 3,
        rmcPotentialRaw counterexampleRMC (γ := 1 / 2) (by norm_num) (by norm_num)
          counterexamplePolicy a b c ≤ 4 := by
      have ha0 : ∀ b c : Fin 3,
          rmcPotentialRaw counterexampleRMC (γ := 1 / 2) (by norm_num) (by norm_num)
            counterexamplePolicy 0 b c ≤ 4 := by
        intro b c; rw [rmcPotentialRaw_apply, hopt, hrow0]
        fin_cases b <;> fin_cases c <;> norm_num [counterexamplePolicy]
      have ha1 : ∀ b c : Fin 3,
          rmcPotentialRaw counterexampleRMC (γ := 1 / 2) (by norm_num) (by norm_num)
            counterexamplePolicy 1 b c ≤ 4 := by
        intro b c; rw [rmcPotentialRaw_apply, hrow12 1 (by decide)]; simp
      have ha2 : ∀ b c : Fin 3,
          rmcPotentialRaw counterexampleRMC (γ := 1 / 2) (by norm_num) (by norm_num)
            counterexamplePolicy 2 b c ≤ 4 := by
        intro b c; rw [rmcPotentialRaw_apply, hrow12 2 (by decide)]; simp
      intro a b c; fin_cases a
      · exact ha0 b c
      · exact ha1 b c
      · exact ha2 b c
    exact hrow_at a b c
  · rw [counterexampleRMC_optPol_row0]
    simp [counterexamplePolicy]; norm_num
  · rw [mcValue_rmcOptimalPolicy, sub_self, norm_zero, counterexampleRMC_optVal,
      counterexamplePolicy_val]
    have hpos : 0 < ‖(![15 / 4, 0, 20] : Fin 3 → ℝ) - ![40 / 17, 0, 20]‖ := by
      have h0 : 0 < ‖((![15 / 4, 0, 20] : Fin 3 → ℝ) - (![40 / 17, 0, 20] : Fin 3 → ℝ)) 0‖ := by
        simp [Real.norm_eq_abs]; norm_num
      exact lt_of_lt_of_le h0 (norm_le_pi_norm _ (0 : Fin 3))
    positivity

/-- **Disproof of literal `prop: Siegel` (`appendix.tex:365-375`) for small `n`**:
For `n = 2`, `N = 1` satisfies `2 * ln 2 ≥ 1 ≥ 2 * ln 2 - 1`, yet the `1 × 2` matrix
`A = !![1, 0]` (with `‖A‖_∞ = 1 ≤ C`) has trivial left kernel `{0}`. -/
theorem rmc_prop_siegel_small_n_counterexample :
    ∃ (n N : ℕ) (C : ℝ) (A : Matrix (Fin N) (Fin n) ℤ),
      0 < n ∧ 1 ≤ C ∧
      (n : ℝ) * Real.log (n : ℝ) - 1 ≤ (N : ℝ) ∧
      (N : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) ∧
      (∀ i j, |(A i j : ℝ)| ≤ C) ∧
      ∀ x : Fin N → ℤ, Aᵀ.mulVec x = 0 → x = 0 := by
  refine ⟨2, 1, 1, Matrix.of ![![1, 0]], by norm_num, le_refl 1, ?_, ?_, ?_, ?_⟩
  · have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    push_cast; linarith
  · have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    push_cast; linarith
  · intro i j; fin_cases i; fin_cases j <;> simp
  · intro x hx
    ext i; fin_cases i
    have h0 := congr_fun hx 0
    simpa [Matrix.mulVec, dotProduct] using h0

/-- Joint non-vacuity witness for `RMC-PI` on a concrete non-degenerate 3-state $L_\infty$ RMC. -/
theorem rmcPI_nonvacuity_witness :
    ∃ (M : LInfRMC (Fin 3)) (ρ₀ : EnvPolicy M) (T : ℕ),
      rmcPIVal M (1 / 2) ρ₀ 0 ≠ rmcOptimalValue M (γ := 1 / 2) (by norm_num) (by norm_num) ∧
      rmcPIVal M (1 / 2) ρ₀ T = rmcOptimalValue M (γ := 1 / 2) (by norm_num) (by norm_num) ∧
      rmcPISeq M (1 / 2) ρ₀ (T + 1) = rmcPISeq M (1 / 2) ρ₀ T := by
  obtain ⟨T, _, hval, hstop⟩ := rmcPI_iterations_bound counterexampleRMC (γ := 1 / 2)
    (by norm_num) (by norm_num) counterexamplePolicy
  refine ⟨counterexampleRMC, counterexamplePolicy, T, ?_, hval, hstop⟩
  rw [rmcPIVal_eq, rmcPISeq_zero, counterexamplePolicy_val, counterexampleRMC_optVal]
  intro heq; have h0 := congr_fun heq 0; norm_num at h0

end Papers.arxiv_2601_23229
