module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura,
"Cutoff on non-negatively curved chains without symmetric support condition",
arXiv:2609.28518 (v1), https://arxiv.org/abs/2609.28518v1.
Original paper copyright (c) 2026 Kazuki Okamura, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_28518.LogGradient

import Papers.arxiv_2609_28518.PoissonMedian

/-!
# Quantitative Cutoff-Window and Directed Diameter Bounds

Quantitative continuous-time mixing-window and directed diameter bounds for finite irreducible
Markov chains without symmetric transition support:

1. **Monotonicity of continuous-time mixing times** (`ctmcMixingTime_le_of_le`): for
   $0 < \varepsilon_1 \le \varepsilon_2$, $t_{\mathrm{mix}}(\varepsilon_2) \le
   t_{\mathrm{mix}}(\varepsilon_1)$ on any nontrivial finite irreducible Markov chain.
2. **Quantitative cutoff-window bound under non-negative Bakry–Émery curvature**
   (`ctmcMixingTime_sub_le_of_bakryEmeryCurvature_nonneg`): bounds
   $t_{\mathrm{mix}}(\varepsilon) - t_{\mathrm{mix}}(1 - \varepsilon)$ in terms of
   $t_{\mathrm{rel}}$, $k_{(\mathcal{X}, P)}$, $\Delta(\kappa)$, and
   $\sqrt{t_{\mathrm{mix}}(1 - \varepsilon)}$ whenever
   $(k_{(\mathcal{X}, P)} + 3)\,t_{\mathrm{mix}}(1 - \varepsilon) \ge \mathrm{diam}(\mathcal{X})$.
3. **Stationary mean distance and directed diameter bounds**
   (`stationaryMean_directedDist_le_of_ctmcMixingTime`, `directedDiam_le_of_ctmcMixingTime`):
   bounds $\mathrm{diam}(\mathcal{X})$ in terms of $t_{\mathrm{mix}}(\varepsilon)$,
   $t_{\mathrm{rel}}$, and $k_{(\mathcal{X}, P)}$ via Poisson tail concentration and the Poincaré
   inequality.

## Main declarations

* `Papers.arxiv_2609_28518.ctmcMixingTime_le_of_le`.
* `Papers.arxiv_2609_28518.ctmcMixingTime_sub_le_of_bakryEmeryCurvature_nonneg`.
* `Papers.arxiv_2609_28518.stationaryMean_directedDist_le_of_ctmcMixingTime`,
  `Papers.arxiv_2609_28518.directedDiam_le_of_ctmcMixingTime`.

## Source correspondence

* `cutoff_asym_arXiv-v1.tex`, Section 2.1
  (`\label{subsec:varentropy}`, lines 465–482):
  * `\label{thm:5.1}`: `ctmcMixingTime_sub_le_of_bakryEmeryCurvature_nonneg`.
* `cutoff_asym_arXiv-v1.tex`, Section 2.2
  (`\label{subsec:diameter}`, lines 483–564):
  * `\label{eq:exp-dist-pi}`: `stationaryMean_directedDist_le_of_ctmcMixingTime`.
  * `\label{prop:6.3}`: `directedDiam_le_of_ctmcMixingTime`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_28518

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Filter Set Finset
open scoped BigOperators ENNReal NNReal Matrix Topology ProbabilityTheory

/-! ### 1. Monotonicity of continuous-time mixing times and quantitative cutoff-window bound -/

section CutoffWindowBound
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
  [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Antitonicity of the continuous-time mixing time in the precision parameter: on any nontrivial
finite irreducible Markov chain with invariant probability measure `π`, if `0 < ε₁` and
`ε₁ ≤ ε₂`, then $t_{\mathrm{mix}}(\varepsilon_2) \le t_{\mathrm{mix}}(\varepsilon_1)$. -/
theorem ctmcMixingTime_le_of_le {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure X} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (h12 : ε₁ ≤ ε₂) :
    (rateOneGenerator κ).ctmcMixingTime (fun x ↦ π.real {x}) ε₂ ≤
      (rateOneGenerator κ).ctmcMixingTime (fun x ↦ π.real {x}) ε₁ := by
  let Q := rateOneGenerator κ
  let πVec : X → ℝ := fun x ↦ π.real {x}
  have hmix₁ := exists_ctmcMaxTvDist_le_of_spectralGap_pos_of_invariant hπ
    (real_singleton_pos_of_isIrreducible hπ) (spectralGap_pos_of_isIrreducible hπ) hε₁
  exact Matrix.ctmcMixingTime_le_of_ctmcMaxTvDist_le (Matrix.ctmcMixingTime_nonneg Q πVec ε₁)
    ((Matrix.ctmcMaxTvDist_ctmcMixingTime_le hmix₁).trans h12)

/-- Quantitative cutoff-window bound under non-negative Bakry–Émery curvature: if
`0 < ε < 1 / 2` and `(k + 3) * t_mix(1 - ε) ≥ diam(X)`, then
$$t_{\mathrm{mix}}(\varepsilon) - t_{\mathrm{mix}}(1 - \varepsilon) \le
  \frac{2\,t_{\mathrm{rel}}}{\varepsilon^2}
  \left(1 + 3\,k_{(\mathcal{X}, P)}^2\,(\log \Delta(\kappa) + 4)\,
    \sqrt{t_{\mathrm{mix}}(1 - \varepsilon)}\right).$$ -/
theorem ctmcMixingTime_sub_le_of_bakryEmeryCurvature_nonneg {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure X} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hBE : 0 ≤ bakryEmeryCurvature κ) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hdiam : (directedDiam κ : ℝ) ≤ ((returnPathBound κ : ℝ) + 3) *
      (rateOneGenerator κ).ctmcMixingTime (fun x ↦ π.real {x}) (1 - ε)) :
    (rateOneGenerator κ).ctmcMixingTime (fun x ↦ π.real {x}) ε -
        (rateOneGenerator κ).ctmcMixingTime (fun x ↦ π.real {x}) (1 - ε) ≤
      (2 * relaxationTime κ π / ε ^ 2) *
        (1 + 3 * (returnPathBound κ : ℝ) ^ 2 * (Real.log (invMinOffDiag κ) + 4) *
          Real.sqrt ((rateOneGenerator κ).ctmcMixingTime (fun x ↦ π.real {x}) (1 - ε))) := by
  let Q := rateOneGenerator κ
  let t₁ := Q.ctmcMixingTime (fun x ↦ π.real {x}) (1 - ε)
  have ht₁_nn : 0 ≤ t₁ := Matrix.ctmcMixingTime_nonneg Q _ _
  have hk3_pos : 0 < (returnPathBound κ : ℝ) + 3 := by
    have : (1 : ℝ) ≤ (returnPathBound κ : ℝ) := by exact_mod_cast one_le_returnPathBound κ
    linarith
  have ht₁_ge : (directedDiam κ : ℝ) / ((returnPathBound κ : ℝ) + 3) ≤ t₁ :=
    (div_le_iff₀ hk3_pos).mpr (by linarith)
  set M : ℝ := 3 * (returnPathBound κ : ℝ) ^ 2 * (Real.log (invMinOffDiag κ) + 4)
  have hM_nn : 0 ≤ M := by
    dsimp only [M]
    have := Real.log_nonneg (one_le_invMinOffDiag κ)
    positivity
  have hV_le : ctmcMaxRelVarentropy Q π t₁ ≤ t₁ * M ^ 2 :=
    ctmcMaxRelVarentropy_le_mul_sq hπ hBE ht₁_ge
  have hsqrt_le : Real.sqrt (ctmcMaxRelVarentropy Q π t₁) ≤ M * Real.sqrt t₁ := by
    refine (Real.sqrt_le_sqrt hV_le).trans_eq ?_
    rw [Real.sqrt_mul ht₁_nn, Real.sqrt_sq hM_nn, mul_comm]
  have hsalez := ctmcMixingTime_sub_le_two_div_sq_relaxationTime hπ hε₀ hε₁
  have htrel_nn : 0 ≤ relaxationTime κ π := (relaxationTime_pos hπ).le
  calc Q.ctmcMixingTime (fun x ↦ π.real {x}) ε - t₁
      ≤ (2 / ε ^ 2) * relaxationTime κ π *
          (1 + Real.sqrt (ctmcMaxRelVarentropy Q π t₁)) := hsalez
    _ ≤ (2 / ε ^ 2) * relaxationTime κ π * (1 + M * Real.sqrt t₁) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (2 * relaxationTime κ π / ε ^ 2) * (1 + M * Real.sqrt t₁) := by ring

end CutoffWindowBound

/-! ### 2. Directed diameter bound in terms of mixing time, relaxation time, and asymmetry -/

section DiameterBound

private lemma hasSum_poisson_centered_sq (t : ℝ) :
    HasSum (fun n : ℕ ↦ Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * ((n : ℝ) - t) ^ 2) t := by
  let p : ℕ → ℝ := fun n ↦ Real.exp (-t) * (t ^ n / (n.factorial : ℝ))
  have hp0 : HasSum p 1 := hasSum_poisson_pmf t
  have hp1 : HasSum (fun n : ℕ ↦ (n : ℝ) * p n) t := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    rw [← mul_one t]
    refine (hp0.mul_left t).congr_fun fun n ↦ ?_
    dsimp only [p]
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_add, Nat.cast_one]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne, Nat.factorial_ne_zero]
  have hp2 : HasSum (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * p n) (t ^ 2) := by
    rw [← hasSum_nat_add_iff' 2]
    have hinit : (∑ i ∈ Finset.range 2, (i : ℝ) * ((i : ℝ) - 1) * p i) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    rw [hinit, sub_zero, ← mul_one (t ^ 2)]
    refine (hp0.mul_left (t ^ 2)).congr_fun fun n ↦ ?_
    dsimp only [p]
    rw [show n + 2 = (n + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_mul, pow_succ, pow_succ]
    push_cast
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp [h1, h2, Nat.factorial_ne_zero]; ring
  have hcomb : HasSum (fun n : ℕ ↦ Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * ((n : ℝ) - t) ^ 2)
      (t ^ 2 + t - 2 * t * t + t ^ 2 * 1) :=
    (((hp2.add hp1).sub (hp1.mul_left (2 * t))).add (hp0.mul_left (t ^ 2))).congr_fun
      fun n ↦ by dsimp only [p]; ring
  rwa [show t ^ 2 + t - 2 * t * t + t ^ 2 * 1 = t by ring] at hcomb

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Upper bound on the stationary mean directed distance $\mathbb{E}_\pi[d_P(o \to \cdot)]$ from any
base state `o : X` on a nontrivial finite irreducible Markov chain (`0 < ε < 1`):
$$\mathbb{E}_\pi[d_P(o \to \cdot)] \le
  t_{\mathrm{mix}}(\varepsilon) + \sqrt{\frac{2\,t_{\mathrm{mix}}(\varepsilon)}{1 - \varepsilon}}
  + k_{(\mathcal{X}, P)} \sqrt{\frac{t_{\mathrm{rel}}}{1 - \varepsilon}}.$$ -/
theorem stationaryMean_directedDist_le_of_ctmcMixingTime [Nontrivial X]
    {κ : Kernel X X} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (o : X) :
    stationaryMean π (fun x ↦ (directedDist κ o x : ℝ)) ≤
      (rateOneGenerator κ).ctmcMixingTime (fun x ↦ π.real {x}) ε +
        Real.sqrt (2 * (rateOneGenerator κ).ctmcMixingTime (fun x ↦ π.real {x}) ε / (1 - ε)) +
        (returnPathBound κ : ℝ) * Real.sqrt (relaxationTime κ π / (1 - ε)) := by
  classical
  let Q := rateOneGenerator κ
  let πVec : X → ℝ := fun x ↦ π.real {x}
  set t := Q.ctmcMixingTime πVec ε
  have ht_nn : 0 ≤ t := Matrix.ctmcMixingTime_nonneg Q πVec ε
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε₁
  have hQ : Q.IsMarkovGenerator := isMarkovGenerator_toMatrix_sub_one κ
  have hπ_pos := real_singleton_pos_of_isIrreducible hπ
  have hγ_pos := spectralGap_pos_of_isIrreducible hπ
  have htrel_pos := relaxationTime_pos hπ
  have hk_ge_raw : (1 : ℝ) ≤ (returnPathBound κ : ℝ) := by exact_mod_cast one_le_returnPathBound κ
  set k : ℝ := (returnPathBound κ : ℝ)
  have hk_ge : 1 ≤ k := hk_ge_raw
  set r : ℝ := t + Real.sqrt (2 * t / (1 - ε))
  set c : ℝ := k * Real.sqrt (relaxationTime κ π / (1 - ε))
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  let P_t := NormedSpace.exp (t • Q)
  have hP_t_stoch : IsStochasticMatrix P_t := Matrix.isStochasticMatrix_exp_smul hQ ht_nn
  have hmix_att : Q.ctmcMaxTvDist πVec t ≤ ε :=
    Matrix.ctmcMaxTvDist_ctmcMixingTime_le
      (exists_ctmcMaxTvDist_le_of_spectralGap_pos_of_invariant hπ hπ_pos hγ_pos hε₀)
  let A : Finset X := Finset.univ.filter (fun x : X ↦ (directedDist κ o x : ℝ) ≤ r)
  have hAc_le : ∑ x ∈ Aᶜ, P_t o x ≤ (1 - ε) / 2 := by
    rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
    · have hr0 : r = 0 := by simp [r, ← ht0]
      have hP0 : P_t = 1 := by dsimp only [P_t]; rw [← ht0, zero_smul, NormedSpace.exp_zero]
      have hsum0 : ∑ x ∈ Aᶜ, P_t o x = 0 := Finset.sum_eq_zero fun x hx ↦ by
        have hnot : ¬ (directedDist κ o x : ℝ) ≤ 0 := by
          simpa only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            hr0] using hx
        have hne : o ≠ x := fun hox ↦ hnot (by subst hox; simp)
        rw [hP0, Matrix.one_apply_ne hne]
      rw [hsum0]; positivity
    · set δ : ℝ := Real.sqrt (2 * t / (1 - ε))
      have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
      have hδ_sq : δ ^ 2 = 2 * t / (1 - ε) := Real.sq_sqrt (by positivity)
      have hAc_hasSum : HasSum (fun n : ℕ ↦
          Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * ∑ x ∈ Aᶜ, ((κ ^ n) o).real {x})
          (∑ x ∈ Aᶜ, P_t o x) := by
        simpa only [Finset.mul_sum] using hasSum_sum fun x (_ : x ∈ Aᶜ) ↦
          hasSum_exp_smul_rateOneGenerator_apply κ t o x
      have hmom := (hasSum_poisson_centered_sq t).mul_left (1 / δ ^ 2)
      have hpt_le : ∀ n : ℕ,
          Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * (∑ x ∈ Aᶜ, ((κ ^ n) o).real {x}) ≤
            (1 / δ ^ 2) *
              (Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * ((n : ℝ) - t) ^ 2) := fun n ↦ by
        by_cases hnr : (n : ℝ) ≤ r
        · have hzero : (∑ x ∈ Aᶜ, ((κ ^ n) o).real {x}) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have hgt : r < (directedDist κ o x : ℝ) := not_le.mp (by
                simpa only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
                  true_and] using hx)
              by_contra hnz
              have hpos := lt_of_le_of_ne measureReal_nonneg (Ne.symm hnz)
              have hle : (directedDist κ o x : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast directedDist_le_of_pow_pos hpos
              linarith
          rw [hzero, mul_zero]; positivity
        · have hgt : t + δ < (n : ℝ) := not_le.mp hnr
          have hsum_le1 : ∑ x ∈ Aᶜ, ((κ ^ n) o).real {x} ≤ 1 :=
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg).trans_eq
              (by rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ])
          have hsq_ge : δ ^ 2 ≤ ((n : ℝ) - t) ^ 2 :=
            pow_le_pow_left₀ hδ_pos.le (by linarith) 2
          have h1_le : 1 ≤ (1 / δ ^ 2) * ((n : ℝ) - t) ^ 2 := by
            rw [one_div, le_inv_mul_iff₀ (sq_pos_of_pos hδ_pos), mul_one]; exact hsq_ge
          have hp_nn : 0 ≤ Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) := by positivity
          calc Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * ∑ x ∈ Aᶜ, ((κ ^ n) o).real {x}
              ≤ Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left hsum_le1 hp_nn
            _ ≤ Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) *
                  ((1 / δ ^ 2) * ((n : ℝ) - t) ^ 2) :=
                mul_le_mul_of_nonneg_left h1_le hp_nn
            _ = (1 / δ ^ 2) *
                  (Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * ((n : ℝ) - t) ^ 2) := by ring
      refine (hasSum_le hpt_le hAc_hasSum hmom).trans_eq ?_
      rw [hδ_sq]; field_simp [ht_pos.ne', h1ε_pos.ne']
  have hPt_A : (1 + ε) / 2 ≤ ∑ x ∈ A, P_t o x := by
    have htot := (Finset.sum_add_sum_compl A (P_t o)).trans (hP_t_stoch.row_sum o)
    linarith
  have htv_o : tvDistVec (P_t o) πVec ≤ ε := by
    have hrow : P_t o = (Pi.single o (1 : ℝ) : X → ℝ) ᵥ* P_t := by
      ext y; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    rw [hrow]
    exact (Matrix.tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q πVec t
      (isProbDist_pi_single o)).trans hmix_att
  have hπ_sum1 : ∑ x : X, πVec x = 1 := by simp [πVec, MeasureTheory.sum_measureReal_singleton]
  have hdiff_A : ∑ x ∈ A, P_t o x - ∑ x ∈ A, π.real {x} ≤ ε := by
    rw [← Finset.sum_sub_distrib]
    exact (le_abs_self _).trans
      ((abs_sum_sub_le_tvDistVec ((hP_t_stoch.row_sum o).trans hπ_sum1.symm) A).trans htv_o)
  have hπ_A : (1 - ε) / 2 ≤ ∑ x ∈ A, π.real {x} := by linarith
  let d_o : X → ℝ := fun x ↦ (directedDist κ o x : ℝ)
  have hlip_do : graphLipNorm κ d_o ≤ k := by
    refine graphLipNorm_le_of_forall_directedDist_eq_one (by positivity) fun u v huv ↦
      abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have htri : (directedDist κ o u : ℝ) ≤
          (directedDist κ o v : ℝ) + (directedDist κ v u : ℝ) := by
        exact_mod_cast directedDist_triangle κ o v u
      have hvu : (directedDist κ v u : ℝ) ≤ k := by
        dsimp only [k]; exact_mod_cast directedDist_symm_le_returnPathBound huv
      dsimp only [d_o]; linarith
    · have htri : (directedDist κ o v : ℝ) ≤ (directedDist κ o u : ℝ) + 1 := by
        have h1 := directedDist_triangle κ o u v; rw [huv] at h1; exact_mod_cast h1
      dsimp only [d_o]; linarith
  have hvar_do : stationaryVar π d_o ≤ (1 / 2 : ℝ) * relaxationTime κ π * k ^ 2 := by
    calc stationaryVar π d_o
        ≤ relaxationTime κ π * κ.dirichletEnergy π d_o :=
          stationaryVar_le_relaxationTime_mul_dirichletEnergy hπ d_o
      _ ≤ relaxationTime κ π * ((1 / 2 : ℝ) * (graphLipNorm κ d_o) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (by linarith [two_mul_dirichletEnergy_le_sq_graphLipNorm hπ d_o]) htrel_pos.le
      _ ≤ relaxationTime κ π * ((1 / 2 : ℝ) * k ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (graphLipNorm_nonneg κ d_o) hlip_do 2) (by norm_num))
            htrel_pos.le
      _ = (1 / 2 : ℝ) * relaxationTime κ π * k ^ 2 := by ring
  by_contra! hgt
  have hA_ne : A.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hπ_A; linarith
  have hstrict : (∑ x ∈ A, π.real {x}) * c ^ 2 < stationaryVar π d_o := by
    rw [Finset.sum_mul, stationaryVar_def]
    refine (Finset.sum_lt_sum_of_nonempty hA_ne fun x hx ↦ ?_).trans_le
      (Finset.sum_le_univ_sum_of_nonneg fun y ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
    have hdo_le : d_o x ≤ r := (Finset.mem_filter.mp hx).2
    have hc_lt : c < stationaryMean π d_o - d_o x := by linarith
    have hsq_lt : c ^ 2 < (d_o x - stationaryMean π d_o) ^ 2 := by
      rw [sub_sq_comm]; exact pow_lt_pow_left₀ hc_lt hc_nn (by norm_num)
    exact mul_lt_mul_of_pos_left hsq_lt (hπ_pos x)
  have hlo_eq : ((1 - ε) / 2) * c ^ 2 = (1 / 2 : ℝ) * relaxationTime κ π * k ^ 2 := by
    dsimp only [c]
    rw [mul_pow, Real.sq_sqrt (div_nonneg htrel_pos.le h1ε_pos.le)]
    field_simp [h1ε_pos.ne']
  have hlo_le : (1 / 2 : ℝ) * relaxationTime κ π * k ^ 2 ≤ (∑ x ∈ A, π.real {x}) * c ^ 2 :=
    hlo_eq ▸ mul_le_mul_of_nonneg_right hπ_A (sq_nonneg c)
  linarith

/-- Directed diameter bound in terms of mixing time, relaxation time, and return-path asymmetry:
for every finite irreducible Markov chain with invariant probability measure `π` and every
`0 < ε < 1`, writing `t_mix := (rateOneGenerator κ).ctmcMixingTime (fun x ↦ π.real {x})`,
$$\mathrm{diam}(\mathcal{X}) \le (1 + k_{(\mathcal{X}, P)})
  \left(t_{\mathrm{mix}}(\varepsilon) +
    \sqrt{\frac{2\,t_{\mathrm{mix}}(\varepsilon)}{1 - \varepsilon}}
    + k_{(\mathcal{X}, P)} \sqrt{\frac{t_{\mathrm{rel}}}{1 - \varepsilon}}\right).$$ -/
theorem directedDiam_le_of_ctmcMixingTime {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure X} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    (directedDiam κ : ℝ) ≤
      (1 + (returnPathBound κ : ℝ)) *
        ((rateOneGenerator κ).ctmcMixingTime (fun x ↦ π.real {x}) ε +
          Real.sqrt (2 * (rateOneGenerator κ).ctmcMixingTime (fun x ↦ π.real {x}) ε / (1 - ε)) +
          (returnPathBound κ : ℝ) * Real.sqrt (relaxationTime κ π / (1 - ε))) := by
  let Q := rateOneGenerator κ
  let πVec : X → ℝ := fun x ↦ π.real {x}
  set t := Q.ctmcMixingTime πVec ε
  have ht_nn : 0 ≤ t := Matrix.ctmcMixingTime_nonneg Q πVec ε
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · have hD0 : directedDiam κ = 0 := (directedDiam_eq_zero_iff_subsingleton κ).mpr hsub
    rw [hD0, Nat.cast_zero]
    exact mul_nonneg (by positivity)
      (add_nonneg (add_nonneg ht_nn (Real.sqrt_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
  · set k : ℝ := (returnPathBound κ : ℝ)
    set r : ℝ := t + Real.sqrt (2 * t / (1 - ε))
    set c : ℝ := k * Real.sqrt (relaxationTime κ π / (1 - ε))
    obtain ⟨o, o', hoo'⟩ := exists_directedDist_eq_directedDiam κ
    rw [← hoo']
    have hpt_tri : ∀ x : X, (directedDist κ o o' : ℝ) ≤
        (directedDist κ o x : ℝ) + k * (directedDist κ o' x : ℝ) := fun x ↦ by
      have h1 := directedDist_triangle κ o x o'
      have h2 := directedDist_le_returnPathBound_mul κ x o'
      have h3 : directedDist κ o o' ≤
          directedDist κ o x + returnPathBound κ * directedDist κ o' x :=
        h1.trans (Nat.add_le_add_left h2 _)
      dsimp only [k]; exact_mod_cast h3
    calc (directedDist κ o o' : ℝ)
        = (∑ x : X, π.real {x}) * (directedDist κ o o' : ℝ) := by
          rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul]
      _ = ∑ x : X, π.real {x} * (directedDist κ o o' : ℝ) := Finset.sum_mul ..
      _ ≤ ∑ x : X, π.real {x} * ((directedDist κ o x : ℝ) + k * (directedDist κ o' x : ℝ)) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt_tri x) measureReal_nonneg
      _ = stationaryMean π (fun x ↦ (directedDist κ o x : ℝ)) +
            k * stationaryMean π (fun x ↦ (directedDist κ o' x : ℝ)) := by
          rw [stationaryMean_def, stationaryMean_def, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (r + c) + k * (r + c) :=
          add_le_add (stationaryMean_directedDist_le_of_ctmcMixingTime hπ hε₀ hε₁ o)
            (mul_le_mul_of_nonneg_left
              (stationaryMean_directedDist_le_of_ctmcMixingTime hπ hε₀ hε₁ o') (by positivity))
      _ = (1 + k) * (r + c) := by ring

end DiameterBound

end Papers.arxiv_2609_28518

end
