module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishakh Bhattacharya, Arijit Chakrabarty,
   Rajat Subhra Hazra, "The Generalized Friendship Paradox for Eigenvectors", arXiv:2607.19549,
   https://arxiv.org/abs/2607.19549. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_19549/README.md.
-/

public import Papers.arxiv_2607_19549.DegreeConcentration
public import Papers.arxiv_2607_19549.SpectralTools

import Mathlib.Probability.StrongLaw

/-!
# Glivenko–Cantelli Order Statistics, Lemma 3.1 (Model B), and Remark 3.1

This module formalizes the sparse random-graph degree concentration and $L^1$ step-degree
convergence estimates of *The Generalized Friendship Paradox for Eigenvectors*
(`arXiv:2607.19549v1`, Section 3) on canonical `SimpleGraph`, `TauCeti.DenseGraphLimits.Graphon`,
`Measure.compProd`, and `gridIdx` carriers:

1. **Glivenko–Cantelli uniform convergence of order statistics**:
   `glivenkoCantelli_orderStat_tendsto` proves that
   $\max_{1 \le i \le n} |X_{(i)} - i/n| \to 0$ in probability as $n \to \infty$ for i.i.d.
   $U(0, 1)$ vertex locations.
2. **Lemma 3.1, Model B**:
   `degMaxDev_modelB` proves that
   $\max_{1 \le i \le n} |d_i / (n\varepsilon_n) - K(i/n)| \to 0$ in probability under
   `IsSparseSequence ε ξ` ($\xi > 4$).
3. **Remark 3.1, Models A and B**:
   `degDevL1_modelA` and `degDevL1_modelB` deduce that
   $\int_0^1 |d_{\lceil nx \rceil} / s_n - K(x)| \, dx \to 0$ in probability with scaling
   $s_n = n$ in Model A and $s_n = n\varepsilon_n$ in Model B.

## Source correspondence

- `EFP_Arxiv1.tex` (`arXiv:2607.19549v1`), Section 3:
  - Lemma 3.1, Model B: `glivenkoCantelli_orderStat_tendsto`,
    `degMaxDev_modelB`.
  - Remark 3.1: `degDevL1_modelA`, `degDevL1_modelB`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2607_19549

open TauCeti.DenseGraphLimits

/-! ### 1. Glivenko–Cantelli Order Statistics and Lemma 3.1 (Model B) -/

section ModelBDegreeConcentration

private def gridPtM (M : ℕ) [NeZero M] (k : Fin (M + 1)) : I :=
  ⟨(k : ℝ) / M, by
    have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hM]
    exact_mod_cast Nat.le_of_lt_succ k.isLt⟩

private lemma coe_gridPtM (M : ℕ) [NeZero M] (k : Fin (M + 1)) :
    (gridPtM M k : ℝ) = (k : ℝ) / M := rfl

private lemma measurableSet_exists_orderStat_ge (n : ℕ) [NeZero n] (δ : ℝ) :
    MeasurableSet {x : Fin n → I | ∃ i : Fin n,
      δ ≤ |(orderStat (α := I) x i : ℝ) - (gridPoint n i : ℝ)|} := by
  have heq : {x : Fin n → I | ∃ i : Fin n,
      δ ≤ |(orderStat (α := I) x i : ℝ) - (gridPoint n i : ℝ)|} =
      ⋃ i : Fin n,
        (fun x : Fin n → I ↦ |(orderStat (α := I) x i : ℝ) - (gridPoint n i : ℝ)|) ⁻¹'
          Set.Ici δ := by
    ext x
    simp
  rw [heq]
  refine MeasurableSet.iUnion fun i ↦ (measurableSet_Ici (a := δ)).preimage ?_
  refine Continuous.measurable (f := fun r : ℝ ↦ |r|) continuous_abs |>.comp ?_
  exact (measurable_subtype_coe.comp (measurable_orderStat i)).sub measurable_const

/-- **Glivenko–Cantelli uniform order-statistic convergence**:
$\max_{1 \le i \le n} |X_{(i)} - i/n| \to 0$ in probability as $n \to \infty$ for i.i.d. $U(0, 1)$
variables. -/
theorem glivenkoCantelli_orderStat_tendsto {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        (Measure.pi (fun _ : Fin n ↦ (volume : Measure I))).real
          {x : Fin n → I | ∃ i : Fin n,
            δ ≤ |(orderStat (α := I) x i : ℝ) - (gridPoint n i : ℝ)|})
      atTop (𝓝 0) := by
  classical
  let P_inf : Measure (ℕ → I) := Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure I))
  let M : ℕ := ⌊4 / δ⌋₊ + 1
  have : NeZero M := ⟨by omega⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have h4M : 4 / (M : ℝ) < δ := by
    have hlt : 4 / δ < (M : ℝ) := by simpa [M] using (Nat.lt_floor_add_one (4 / δ))
    rw [div_lt_iff₀ hM_pos]
    have hmul := (div_lt_iff₀ hδ).mp hlt
    linarith
  have hslln_k (k : Fin (M + 1)) : ∀ᵐ ω ∂P_inf,
      Tendsto (fun n : ℕ ↦
        (∑ m ∈ Finset.range n, if ω m ≤ gridPtM M k then (1 : ℝ) else 0) / (n : ℝ))
        atTop (𝓝 (gridPtM M k : ℝ)) := by
    let fk : I → ℝ := fun y ↦ if y ≤ gridPtM M k then 1 else 0
    have hfk_meas : Measurable fk := measurable_const.ite measurableSet_Iic measurable_const
    let Y : ℕ → (ℕ → I) → ℝ := fun m ω ↦ fk (ω m)
    have hint0 : Integrable (Y 0) P_inf :=
      Integrable.of_bound (hfk_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          dsimp only [Y, fk]
          split_ifs <;> norm_num)
    have hindep : Pairwise ((· ⟂ᵢ[P_inf] ·) on Y) := fun i j hij ↦
      (isIIDUniform_infinitePi.2.1.indepFun hij).comp hfk_meas hfk_meas
    have hident : ∀ m : ℕ, IdentDistrib (Y m) (Y 0) P_inf P_inf := fun m ↦
      { aemeasurable_fst := (hfk_meas.comp (measurable_pi_apply m)).aemeasurable
        aemeasurable_snd := (hfk_meas.comp (measurable_pi_apply 0)).aemeasurable
        map_eq := by
          change P_inf.map (fk ∘ fun ω : ℕ → I ↦ ω m) = P_inf.map (fk ∘ fun ω : ℕ → I ↦ ω 0)
          rw [← Measure.map_map hfk_meas (measurable_pi_apply m),
            ← Measure.map_map hfk_meas (measurable_pi_apply 0),
            isIIDUniform_infinitePi.2.2 m, isIIDUniform_infinitePi.2.2 0] }
    have hexp : ∫ ω, Y 0 ω ∂P_inf = (gridPtM M k : ℝ) := by
      change ∫ ω, fk (ω 0) ∂P_inf = (gridPtM M k : ℝ)
      rw [← integral_map (measurable_pi_apply 0).aemeasurable hfk_meas.aestronglyMeasurable,
        isIIDUniform_infinitePi.2.2 0]
      have hfk_ind : fk = (Set.Iic (gridPtM M k)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext y
        simp [fk, Set.indicator]
      rw [hfk_ind, integral_indicator_const (1 : ℝ) measurableSet_Iic, Measure.real_def,
        unitInterval.volume_Iic, ENNReal.toReal_ofReal (gridPtM M k).2.1, smul_eq_mul, mul_one]
    simpa [Y, fk, hexp] using ProbabilityTheory.strong_law_ae_real Y hint0 hindep hident
  have hae_all : ∀ᵐ ω ∂P_inf, ∀ k : Fin (M + 1),
      Tendsto (fun n : ℕ ↦
        (∑ m ∈ Finset.range n, if ω m ≤ gridPtM M k then (1 : ℝ) else 0) / (n : ℝ))
        atTop (𝓝 (gridPtM M k : ℝ)) :=
    ae_all_iff.mpr hslln_k
  let maxErr : ℕ → (ℕ → I) → ℝ := fun n ω ↦
    if hn : n = 0 then 0 else
      have : NeZero n := ⟨hn⟩
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
        |(orderStat (α := I) (fun j : Fin n ↦ ω j.1) i : ℝ) - (gridPoint n i : ℝ)|
  have hmeas_err (n : ℕ) : Measurable (maxErr n) := by
    by_cases hn : n = 0
    · simp [maxErr, hn]
    · simp only [maxErr, hn, ↓reduceDIte]
      have : NeZero n := ⟨hn⟩
      have h_eq : (fun ω : ℕ → I ↦ Finset.univ.sup' (Finset.univ_nonempty (α := Fin n))
          fun i : Fin n ↦ |(orderStat (α := I) (fun j : Fin n ↦ ω j.1) i : ℝ) -
            (gridPoint n i : ℝ)|) =
          Finset.univ.sup' (Finset.univ_nonempty (α := Fin n))
            fun (i : Fin n) (ω : ℕ → I) ↦
              |(orderStat (α := I) (fun j : Fin n ↦ ω j.1) i : ℝ) - (gridPoint n i : ℝ)| := by
        ext ω
        simp only [Finset.sup'_apply]
      rw [h_eq]
      refine Finset.measurable_sup' (Finset.univ_nonempty (α := Fin n)) fun i _ ↦ ?_
      refine Continuous.measurable (f := fun r : ℝ ↦ |r|) continuous_abs |>.comp ?_
      refine (measurable_subtype_coe.comp ((measurable_orderStat i).comp
        (Measurable.of_eval (f := fun (ω : ℕ → I) (j : Fin n) ↦ ω j.1)
          fun j : Fin n ↦ measurable_pi_apply j.1))).sub measurable_const
  have hae_err : ∀ᵐ ω ∂P_inf, ∀ᶠ n : ℕ in atTop, maxErr n ω < δ := by
    filter_upwards [hae_all] with ω hω
    have hfin : ∀ᶠ n : ℕ in atTop, ∀ k : Fin (M + 1),
        |(∑ m ∈ Finset.range n, if ω m ≤ gridPtM M k then (1 : ℝ) else 0) / (n : ℝ) -
          (gridPtM M k : ℝ)| < 1 / (M : ℝ) := by
      rw [eventually_all]
      intro k
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hω k) (1 / (M : ℝ)) (by positivity)
      exact eventually_atTop.mpr ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩
    filter_upwards [hfin, eventually_ge_atTop 1] with n hn_k hn1
    have hn : n ≠ 0 := by omega
    simp only [maxErr, hn, ↓reduceDIte, Finset.sup'_lt_iff, Finset.mem_univ]
    have : NeZero n := ⟨hn⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    intro i _
    set x : Fin n → I := fun j ↦ ω j.1
    set u : ℝ := (gridPoint n i : ℝ)
    have hu_pos : 0 < u := by
      change 0 < ((i : ℝ) + 1) / n
      positivity
    have hu_le1 : u ≤ 1 := (gridPoint n i).2.2
    have hcard_eq (k : Fin (M + 1)) :
        (∑ m ∈ Finset.range n, if ω m ≤ gridPtM M k then (1 : ℝ) else 0) =
          (#{j : Fin n | x j ≤ gridPtM M k} : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : ω j.1 ≤ gridPtM M k <;> simp [x, h]
    rw [abs_lt]
    constructor
    · by_cases hu_small : u - 3 / (M : ℝ) < 0
      · have h0 : (0 : ℝ) ≤ (orderStat (α := I) x i : ℝ) := (orderStat (α := I) x i).2.1
        simp only [div_eq_mul_inv] at hu_small h4M
        linarith
      · push Not at hu_small
        have huM : 3 ≤ u * (M : ℝ) := by
          have hsub : 3 / (M : ℝ) ≤ u := sub_nonneg.mp hu_small
          exact (div_le_iff₀ hM_pos).mp hsub
        have hfl_ge3 : 3 ≤ ⌊u * (M : ℝ)⌋₊ := Nat.le_floor huM
        have hfl_leM : ⌊u * (M : ℝ)⌋₊ ≤ M := Nat.floor_le_of_le (by nlinarith)
        let k_nat : ℕ := ⌊u * (M : ℝ)⌋₊ - 2
        have hk_le : k_nat ≤ M := by omega
        let k : Fin (M + 1) := ⟨k_nat, Nat.lt_succ_of_le hk_le⟩
        have hk_cast : (k_nat : ℝ) = (⌊u * (M : ℝ)⌋₊ : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
        have hk_lt_u : (gridPtM M k : ℝ) < u - 1 / (M : ℝ) := by
          rw [coe_gridPtM]
          change (k_nat : ℝ) / M < u - 1 / (M : ℝ)
          rw [hk_cast, div_lt_iff₀ hM_pos]
          have hfl_le : (⌊u * (M : ℝ)⌋₊ : ℝ) ≤ u * (M : ℝ) := Nat.floor_le (by positivity)
          have h1 : (1 / (M : ℝ)) * (M : ℝ) = 1 := one_div_mul_cancel hM_pos.ne'
          nlinarith
        have hk_gt_u : u - 3 / (M : ℝ) < (gridPtM M k : ℝ) := by
          rw [coe_gridPtM]
          change u - 3 / (M : ℝ) < (k_nat : ℝ) / M
          rw [hk_cast, lt_div_iff₀ hM_pos]
          have hfl_gt : u * (M : ℝ) < (⌊u * (M : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have h3 : (3 / (M : ℝ)) * (M : ℝ) = 3 := div_mul_cancel₀ 3 hM_pos.ne'
          nlinarith
        have hk_err := hn_k k
        rw [hcard_eq k, abs_lt] at hk_err
        have hcnt_lt : (#{j : Fin n | x j ≤ gridPtM M k} : ℝ) / (n : ℝ) < u := by linarith
        have hcnt_nat_lt : #{j : Fin n | x j ≤ gridPtM M k} < (i : ℕ) + 1 := by
          have hmul : (#{j : Fin n | x j ≤ gridPtM M k} : ℝ) < ((i : ℝ) + 1) := by
            have h1 := (div_lt_iff₀ hn_pos).mp hcnt_lt
            have h2 : u * (n : ℝ) = (i : ℝ) + 1 := by
              change (((i : ℝ) + 1) / n) * n = (i : ℝ) + 1
              exact div_mul_cancel₀ _ hn_pos.ne'
            linarith
          exact_mod_cast hmul
        have hnot_le : ¬ (orderStat x i ≤ gridPtM M k) := by
          rw [orderStat_le_iff_lt_card]
          omega
        have hgt_k : (gridPtM M k : ℝ) < (orderStat (α := I) x i : ℝ) :=
          Subtype.coe_lt_coe.mpr (not_le.mp hnot_le)
        simp only [div_eq_mul_inv] at hk_gt_u h4M
        linarith
    · by_cases hu_large : 1 < u + 3 / (M : ℝ)
      · have h1 : (orderStat (α := I) x i : ℝ) ≤ 1 := (orderStat (α := I) x i).2.2
        simp only [div_eq_mul_inv] at hu_large h4M
        linarith
      · push Not at hu_large
        let k_nat : ℕ := ⌊u * (M : ℝ)⌋₊ + 2
        have hk_le : k_nat ≤ M := by
          have hfl_le : (⌊u * (M : ℝ)⌋₊ : ℝ) ≤ u * (M : ℝ) := Nat.floor_le (by positivity)
          have h3 : (3 / (M : ℝ)) * (M : ℝ) = 3 := div_mul_cancel₀ 3 hM_pos.ne'
          have hle_real : (k_nat : ℝ) ≤ (M : ℝ) := by
            dsimp only [k_nat]
            push_cast
            nlinarith
          exact_mod_cast hle_real
        let k : Fin (M + 1) := ⟨k_nat, Nat.lt_succ_of_le hk_le⟩
        have hk_gt_u : u + 1 / (M : ℝ) < (gridPtM M k : ℝ) := by
          rw [coe_gridPtM]
          dsimp only [k, k_nat]
          push_cast
          rw [lt_div_iff₀ hM_pos]
          have hfl_gt : u * (M : ℝ) < (⌊u * (M : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have h1 : (1 / (M : ℝ)) * (M : ℝ) = 1 := one_div_mul_cancel hM_pos.ne'
          nlinarith
        have hk_lt_u : (gridPtM M k : ℝ) ≤ u + 2 / (M : ℝ) := by
          rw [coe_gridPtM]
          dsimp only [k, k_nat]
          push_cast
          rw [div_le_iff₀ hM_pos]
          have hfl_le : (⌊u * (M : ℝ)⌋₊ : ℝ) ≤ u * (M : ℝ) := Nat.floor_le (by positivity)
          have h2 : (2 / (M : ℝ)) * (M : ℝ) = 2 := div_mul_cancel₀ 2 hM_pos.ne'
          nlinarith
        have hk_err := hn_k k
        rw [hcard_eq k, abs_lt] at hk_err
        have hcnt_gt : u < (#{j : Fin n | x j ≤ gridPtM M k} : ℝ) / (n : ℝ) := by linarith
        have hcnt_nat_gt : (i : ℕ) < #{j : Fin n | x j ≤ gridPtM M k} := by
          have hmul : (i : ℝ) + 1 < (#{j : Fin n | x j ≤ gridPtM M k} : ℝ) := by
            have h1 := (lt_div_iff₀ hn_pos).mp hcnt_gt
            have h2 : u * (n : ℝ) = (i : ℝ) + 1 := by
              change (((i : ℝ) + 1) / n) * n = (i : ℝ) + 1
              exact div_mul_cancel₀ _ hn_pos.ne'
            linarith
          have hlt_succ : (i : ℕ) + 1 < #{j : Fin n | x j ≤ gridPtM M k} := by exact_mod_cast hmul
          omega
        have hle_k : orderStat x i ≤ gridPtM M k :=
          (orderStat_le_iff_lt_card x i (gridPtM M k)).mpr hcnt_nat_gt
        have hle_k' : (orderStat (α := I) x i : ℝ) ≤ (gridPtM M k : ℝ) :=
          Subtype.coe_le_coe.mpr hle_k
        simp only [div_eq_mul_inv] at hk_lt_u h4M
        linarith
  have hlim_inf := tendsto_measureReal_nhds_zero_of_ae_eventually hmeas_err hae_err
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_inf
    (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceDIte]
    have : NeZero n := ⟨hn⟩
    let proj : (ℕ → I) → (Fin n → I) := fun ω i ↦ ω i.1
    have hproj_meas : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
    have hmap : P_inf.map proj = Measure.pi (fun _ : Fin n ↦ (volume : Measure I)) :=
      infinitePi_map_projFin n
    rw [← hmap, Measure.real_def,
      Measure.map_apply hproj_meas (measurableSet_exists_orderStat_ge n δ), ← Measure.real_def]
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω
    obtain ⟨i, hi⟩ := hω
    simp only [maxErr, hn, ↓reduceDIte, Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_univ,
      true_and]
    exact ⟨i, hi⟩

/-- **Lemma 3.1, Model B**: For a continuous graphon `W` and sparse
scaling `ε` (`IsSparseSequence ε ξ` with `4 < ξ`), the maximum normalized degree deviation
$\max_{1 \le i \le n} |d_i / (n\varepsilon_n) - K(i/n)|$ converges to $0$ in probability as
$n \to \infty$. -/
theorem degMaxDev_modelB {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ)))
    {ε : ℕ → I} {ξ : ℝ} (hε : IsSparseSequence ε ξ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        ((Measure.pi (fun _ : Fin n ↦ (volume : Measure I))) ⊗ₘ
          modelBEdgeKernel W n (ε n)).real
          {p : (Fin n → I) × SimpleGraph (Fin n) | by
            classical
            exact η ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
              |(p.2.degree i : ℝ) / ((n : ℝ) * (ε n : ℝ)) - degreeFun W (gridPoint n i)|})
      atTop (𝓝 0) := by
  classical
  have hucK : UniformContinuous (degreeFun W) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_degreeFun hW)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hucK (η / 4) (by positivity)
  have hterm3 := uniform_slln_graphon_degreeFun hW (by positivity : 0 < η / 4)
  have hterm4 := glivenkoCantelli_orderStat_tendsto hδ_pos
  set c : ℝ := (η / 4) ^ 2 / 2 / (1 + (η / 4) / 3)
  have hc : 0 < c := by positivity
  have hterm1 := tendsto_nat_mul_exp_neg_sparse hε hc
  obtain ⟨N_pos, hN_pos⟩ := eventually_atTop.mp hε.2.1
  obtain ⟨N_n, hN_n⟩ := exists_nat_gt (4 / η)
  let b1 : ℕ → ℝ := fun n ↦ 2 * (n : ℝ) * Real.exp (-c * ((n : ℝ) * (ε n : ℝ)))
  let b3 : ℕ → ℝ := fun n ↦
    if hn : n = 0 then 0 else
      have : NeZero n := ⟨hn⟩
      (Measure.pi (fun _ : Fin n ↦ (volume : Measure I))).real
        {x : Fin n → I | ∃ z : I,
          η / 4 ≤ |(1 / (n : ℝ)) * ∑ j : Fin n, W z (orderStat x j) - degreeFun W z|}
  let b4 : ℕ → ℝ := fun n ↦
    if hn : n = 0 then 0 else
      have : NeZero n := ⟨hn⟩
      (Measure.pi (fun _ : Fin n ↦ (volume : Measure I))).real
        {x : Fin n → I | ∃ i : Fin n,
          δ ≤ |(orderStat (α := I) x i : ℝ) - (gridPoint n i : ℝ)|}
  have hsum_tendsto : Tendsto (fun n : ℕ ↦ b1 n + b3 n + b4 n) atTop (𝓝 0) := by
    simpa [b1, b3, b4] using (hterm1.add hterm3).add hterm4
  have hbound : ∀ᶠ n : ℕ in atTop,
      (if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        ((Measure.pi (fun _ : Fin n ↦ (volume : Measure I))) ⊗ₘ
          modelBEdgeKernel W n (ε n)).real
          {p : (Fin n → I) × SimpleGraph (Fin n) |
            η ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
              |(p.2.degree i : ℝ) / ((n : ℝ) * (ε n : ℝ)) - degreeFun W (gridPoint n i)|}) ≤
      b1 n + b3 n + b4 n := by
    filter_upwards [eventually_ge_atTop (max (max N_pos N_n) 1)] with n hn_ge
    have hn : n ≠ 0 := by omega
    simp only [hn, ↓reduceDIte]
    have : NeZero n := ⟨hn⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hε_pos : 0 < (ε n : ℝ) :=
      hN_pos n ((le_max_left N_pos N_n).trans ((le_max_left _ 1).trans hn_ge))
    have h1n : 1 / (n : ℝ) < η / 4 := by
      rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4), one_mul]
      have hlt : 4 / η < (n : ℝ) := hN_n.trans_le
        (Nat.cast_le.mpr ((le_max_right N_pos N_n).trans ((le_max_left _ 1).trans hn_ge)))
      have hmul := (div_lt_iff₀ hη).mp hlt
      linarith
    let μX := Measure.pi (fun _ : Fin n ↦ (volume : Measure I))
    let κ := modelBEdgeKernel W n (ε n)
    let E1 : Set ((Fin n → I) × SimpleGraph (Fin n)) :=
      {p | ∃ i : Fin n, ((n : ℝ) * (ε n : ℝ)) * (η / 4) ≤
        |(p.2.degree i : ℝ) -
          ∑ j : Fin n, if hij : i ≠ j then (modelBProb W n (ε n) p.1 (pairOfNe hij) : ℝ) else 0|}
    let A3 : Set (Fin n → I) := {x : Fin n → I | ∃ z : I,
      η / 4 ≤ |(1 / (n : ℝ)) * ∑ j : Fin n, W z (orderStat x j) - degreeFun W z|}
    let A4 : Set (Fin n → I) := {x : Fin n → I | ∃ i : Fin n,
      δ ≤ |(orderStat (α := I) x i : ℝ) - (gridPoint n i : ℝ)|}
    have hA3_meas : MeasurableSet A3 := measurableSet_sup_riemann_orderStat hW n (η / 4)
    have hA4_meas : MeasurableSet A4 := measurableSet_exists_orderStat_ge n δ
    have hE1_meas : MeasurableSet E1 := by
      dsimp only [E1]
      refine measurableSet_prod_simpleGraph
        (P := fun x G ↦ ∃ i : Fin n, ((n : ℝ) * (ε n : ℝ)) * (η / 4) ≤
          |(G.degree i : ℝ) -
            ∑ j : Fin n, if hij : i ≠ j then
              (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0|) fun G ↦ ?_
      have heq :
          {x : Fin n → I | ∃ i : Fin n, ((n : ℝ) * (ε n : ℝ)) * (η / 4) ≤
            |(G.degree i : ℝ) -
              ∑ j : Fin n, if hij : i ≠ j then
                (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0|} =
          ⋃ i : Fin n,
            (fun x : Fin n → I ↦ |(G.degree i : ℝ) -
              ∑ j : Fin n, if hij : i ≠ j then
                (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0|) ⁻¹'
              Set.Ici (((n : ℝ) * (ε n : ℝ)) * (η / 4)) := by
        ext x
        simp
      rw [heq]
      refine MeasurableSet.iUnion fun i ↦
        (measurableSet_Ici (a := ((n : ℝ) * (ε n : ℝ)) * (η / 4))).preimage
          (f := fun x : Fin n → I ↦ |(G.degree i : ℝ) -
            ∑ j : Fin n, if hij : i ≠ j then
              (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0|) ?_
      refine Continuous.measurable (f := fun r : ℝ ↦ |r|) continuous_abs |>.comp ?_
      refine measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
      by_cases hij : i ≠ j
      · simp only [hij, dite_not, ↓reduceDIte]
        exact measurable_subtype_coe.comp (measurable_modelBProb W n (ε n) (pairOfNe hij))
      · simp [hij]
    have hsub : {p : (Fin n → I) × SimpleGraph (Fin n) |
        η ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
          |(p.2.degree i : ℝ) / ((n : ℝ) * (ε n : ℝ)) - degreeFun W (gridPoint n i)|} ⊆
        E1 ∪ (A3 ×ˢ Set.univ) ∪ (A4 ×ˢ Set.univ) := by
      rintro ⟨x, G⟩ hp
      simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_univ, true_and] at hp
      obtain ⟨i, hi⟩ := hp
      by_cases h1 : ((n : ℝ) * (ε n : ℝ)) * (η / 4) ≤
          |(G.degree i : ℝ) -
            ∑ j : Fin n, if hij : i ≠ j then (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0|
      · exact Or.inl (Or.inl ⟨i, h1⟩)
      · by_cases h3 : ∃ z : I, η / 4 ≤
            |(1 / (n : ℝ)) * ∑ j : Fin n, W z (orderStat x j) - degreeFun W z|
        · exact Or.inl (Or.inr ⟨h3, Set.mem_univ _⟩)
        · right
          refine ⟨⟨i, ?_⟩, Set.mem_univ _⟩
          by_contra! h4_lt
          push Not at h1 h3
          have hK_lt : |degreeFun W (orderStat x i) - degreeFun W (gridPoint n i)| < η / 4 := by
            have hdist : dist (orderStat x i) (gridPoint n i) < δ := by
              rw [Subtype.dist_eq, Real.dist_eq]
              exact h4_lt
            have hw := hδ hdist
            rw [Real.dist_eq] at hw
            exact hw
          have h3_i := h3 (orderStat x i)
          have hscale_pos : 0 < (n : ℝ) * (ε n : ℝ) := mul_pos hn_pos hε_pos
          have hexp_eq :
              (∑ j : Fin n, if hij : i ≠ j then
                (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0) =
              (ε n : ℝ) * ((∑ j : Fin n, W (orderStat x i) (orderStat x j)) -
                W (orderStat x i) (orderStat x i)) := by
            have hpt (j : Fin n) :
                (if hij : i ≠ j then (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0) =
                  (ε n : ℝ) * (W (orderStat x i) (orderStat x j) -
                    if j = i then W (orderStat x i) (orderStat x i) else 0) := by
              by_cases hij : i = j
              · subst hij; simp
              · have hji : j ≠ i := Ne.symm hij
                have hprob : (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) =
                    (ε n : ℝ) * W (orderStat x i) (orderStat x j) := by
                  have heq : pairOfNe hij = ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩ :=
                    Subtype.ext (pairOfNe_val hij)
                  rw [heq, coe_modelBProb_mk W n (ε n) x hij]
                simp [hij, hji, hprob]
            simp only [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte, ← Finset.mul_sum]
          have hrew : (G.degree i : ℝ) / ((n : ℝ) * (ε n : ℝ)) - degreeFun W (gridPoint n i) =
              ((G.degree i : ℝ) -
                ∑ j : Fin n, if hij : i ≠ j then
                  (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0) / ((n : ℝ) * (ε n : ℝ)) -
              W (orderStat x i) (orderStat x i) / (n : ℝ) +
              ((1 / (n : ℝ)) * ∑ j : Fin n, W (orderStat x i) (orderStat x j) -
                degreeFun W (orderStat x i)) +
              (degreeFun W (orderStat x i) - degreeFun W (gridPoint n i)) := by
            rw [hexp_eq]
            field_simp [hn_pos.ne', hε_pos.ne']
            ring
          have hdiag : |W (orderStat x i) (orderStat x i) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
            rw [abs_of_nonneg (div_nonneg (W.nonneg _ _) hn_pos.le)]
            exact div_le_div_of_nonneg_right (W.le_one _ _) hn_pos.le
          have h1_div : |(G.degree i : ℝ) -
              ∑ j : Fin n, if hij : i ≠ j then
                (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0| /
              ((n : ℝ) * (ε n : ℝ)) < η / 4 :=
            (div_lt_iff₀ hscale_pos).mpr (by linarith)
          have habs_sub :
              |((G.degree i : ℝ) -
                  ∑ j : Fin n, if hij : i ≠ j then
                    (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0) /
                  ((n : ℝ) * (ε n : ℝ)) -
                  W (orderStat x i) (orderStat x i) / (n : ℝ)| ≤
                |(G.degree i : ℝ) -
                  ∑ j : Fin n, if hij : i ≠ j then
                    (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0| /
                  ((n : ℝ) * (ε n : ℝ)) +
                |W (orderStat x i) (orderStat x i) / (n : ℝ)| := by
            calc |((G.degree i : ℝ) -
                    ∑ j : Fin n, if hij : i ≠ j then
                      (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0) /
                    ((n : ℝ) * (ε n : ℝ)) -
                    W (orderStat x i) (orderStat x i) / (n : ℝ)|
                = |((G.degree i : ℝ) -
                    ∑ j : Fin n, if hij : i ≠ j then
                      (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0) /
                    ((n : ℝ) * (ε n : ℝ)) +
                    (-(W (orderStat x i) (orderStat x i) / (n : ℝ)))| := by
                      rw [sub_eq_add_neg]
              _ ≤ |((G.degree i : ℝ) -
                    ∑ j : Fin n, if hij : i ≠ j then
                      (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0) /
                    ((n : ℝ) * (ε n : ℝ))| +
                  |-(W (orderStat x i) (orderStat x i) / (n : ℝ))| := abs_add_le _ _
              _ = |(G.degree i : ℝ) -
                    ∑ j : Fin n, if hij : i ≠ j then
                      (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0| /
                    ((n : ℝ) * (ε n : ℝ)) +
                  |W (orderStat x i) (orderStat x i) / (n : ℝ)| := by
                    rw [abs_neg, abs_div, abs_of_pos hscale_pos]
          have htot :
              |(G.degree i : ℝ) / ((n : ℝ) * (ε n : ℝ)) - degreeFun W (gridPoint n i)| < η := by
            calc |(G.degree i : ℝ) / ((n : ℝ) * (ε n : ℝ)) - degreeFun W (gridPoint n i)|
                ≤ |((G.degree i : ℝ) -
                    ∑ j : Fin n, if hij : i ≠ j then
                      (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0) /
                    ((n : ℝ) * (ε n : ℝ)) -
                    W (orderStat x i) (orderStat x i) / (n : ℝ) +
                    ((1 / (n : ℝ)) * ∑ j : Fin n, W (orderStat x i) (orderStat x j) -
                      degreeFun W (orderStat x i))| +
                  |degreeFun W (orderStat x i) - degreeFun W (gridPoint n i)| := by
                    rw [hrew]; exact abs_add_le _ _
              _ ≤ |((G.degree i : ℝ) -
                    ∑ j : Fin n, if hij : i ≠ j then
                      (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0) /
                    ((n : ℝ) * (ε n : ℝ)) -
                    W (orderStat x i) (orderStat x i) / (n : ℝ)| +
                  |(1 / (n : ℝ)) * ∑ j : Fin n, W (orderStat x i) (orderStat x j) -
                    degreeFun W (orderStat x i)| +
                  |degreeFun W (orderStat x i) - degreeFun W (gridPoint n i)| := by
                    gcongr; exact abs_add_le _ _
              _ < η / 4 + 1 / (n : ℝ) + η / 4 + η / 4 := by linarith
              _ < η := by linarith
          linarith
    have hE1_le : (μX ⊗ₘ κ).real E1 ≤ b1 n := by
      refine compProd_real_le_of_forall_kernel_real_le μX κ hE1_meas (by positivity) fun x ↦ ?_
      let Ei (i : Fin n) : Set (SimpleGraph (Fin n)) :=
        {G | ((n : ℝ) * (ε n : ℝ)) * (η / 4) ≤
          |(G.degree i : ℝ) -
            ∑ j : Fin n, if hij : i ≠ j then (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0|}
      have hpre_sub : Prod.mk x ⁻¹' E1 ⊆ ⋃ i : Fin n, Ei i := by
        intro G hG
        simp only [Set.mem_preimage, E1, Set.mem_ofPred_eq] at hG
        obtain ⟨i, hi⟩ := hG
        simp only [Set.mem_iUnion, Ei, Set.mem_ofPred_eq]
        exact ⟨i, hi⟩
      have hEi_le (i : Fin n) : (κ x).real (Ei i) ≤
          2 * Real.exp (-c * ((n : ℝ) * (ε n : ℝ))) := by
        have hv_bound : (∑ j : Fin n, if hij : i ≠ j then
            (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0) ≤ (n : ℝ) * (ε n : ℝ) := by
          calc (∑ j : Fin n, if hij : i ≠ j then
                (modelBProb W n (ε n) x (pairOfNe hij) : ℝ) else 0)
              ≤ ∑ _j : Fin n, (ε n : ℝ) := Finset.sum_le_sum fun j _ ↦ by
                by_cases hij : i ≠ j
                · simp only [hij, dite_not, ↓reduceDIte]
                  exact mul_le_of_le_one_right hε_pos.le (W.le_one _ _)
                · simp [hij, hε_pos.le]
            _ = (n : ℝ) * (ε n : ℝ) := by simp
        have htail := degree_sub_expected_tail (modelBProb W n (ε n) x) i
          (mul_nonneg hn_pos.le hε_pos.le)
          (by positivity : 0 ≤ ((n : ℝ) * (ε n : ℝ)) * (η / 4)) hv_bound
        change (inhomogeneousGraphMeasure (modelBProb W n (ε n) x)).real (Ei i) ≤ _
        refine htail.trans_eq ?_
        congr 2
        dsimp only [c]
        field_simp [hn_pos.ne', hε_pos.ne']
      calc (κ x).real (Prod.mk x ⁻¹' E1)
          ≤ (κ x).real (⋃ i : Fin n, Ei i) := measureReal_mono hpre_sub
        _ ≤ ∑ i : Fin n, (κ x).real (Ei i) :=
            measureReal_iUnion_fintype_le Ei
        _ ≤ ∑ _i : Fin n, 2 * Real.exp (-c * ((n : ℝ) * (ε n : ℝ))) :=
            Finset.sum_le_sum fun i _ ↦ hEi_le i
        _ = b1 n := by simp [b1, mul_assoc, mul_left_comm]
    have hA3_le : (μX ⊗ₘ κ).real (A3 ×ˢ Set.univ) = b3 n := by
      simp only [b3, hn, ↓reduceDIte]
      rw [Measure.real_def, Measure.compProd_apply_prod hA3_meas MeasurableSet.univ]
      simp only [measure_univ, setLIntegral_one, ← Measure.real_def]
      rfl
    have hA4_le : (μX ⊗ₘ κ).real (A4 ×ˢ Set.univ) = b4 n := by
      simp only [b4, hn, ↓reduceDIte]
      rw [Measure.real_def, Measure.compProd_apply_prod hA4_meas MeasurableSet.univ]
      simp only [measure_univ, setLIntegral_one, ← Measure.real_def]
      rfl
    have hunion1 : (μX ⊗ₘ κ).real (E1 ∪ (A3 ×ˢ Set.univ)) ≤
        (μX ⊗ₘ κ).real E1 + (μX ⊗ₘ κ).real (A3 ×ˢ Set.univ) :=
      measureReal_union_le _ _
    calc (μX ⊗ₘ κ).real
          {p | η ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
            |(p.2.degree i : ℝ) / ((n : ℝ) * (ε n : ℝ)) - degreeFun W (gridPoint n i)|}
        ≤ (μX ⊗ₘ κ).real (E1 ∪ (A3 ×ˢ Set.univ) ∪ (A4 ×ˢ Set.univ)) := measureReal_mono hsub
      _ ≤ (μX ⊗ₘ κ).real (E1 ∪ (A3 ×ˢ Set.univ)) + (μX ⊗ₘ κ).real (A4 ×ˢ Set.univ) :=
          measureReal_union_le _ _
      _ ≤ b1 n + b3 n + b4 n := by linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tendsto
    (Eventually.of_forall fun n ↦ by split_ifs <;> positivity) hbound

end ModelBDegreeConcentration

/-! ### 2. Remark 3.1: $L^1$ Convergence of Rescaled Step Degrees -/

section DegreeL1Convergence

private lemma integral_step_degree_sub_degreeFun_le
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ)))
    {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {s : ℝ} (hs : 0 < s)
    {ε : ℝ} (_hε : 0 ≤ ε)
    (hosc : ∀ x y : I, |(x : ℝ) - (y : ℝ)| ≤ 1 / (n : ℝ) → |degreeFun W x - degreeFun W y| ≤ ε) :
    (∫ x : I, |(G.degree (gridIdx n x) : ℝ) / s - degreeFun W x|) ≤
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
        |(G.degree i : ℝ) / s - degreeFun W (gridPoint n i)|) + ε := by
  have hm_deg : Measurable (fun x : I ↦ (G.degree (gridIdx n x) : ℝ) / s) :=
    ((measurable_of_finite (fun i : Fin n ↦ (G.degree i : ℝ))).comp
      (measurable_gridIdx n)).div_const s
  have hint_deg : Integrable (fun x : I ↦ (G.degree (gridIdx n x) : ℝ) / s) volume :=
    Integrable.of_bound hm_deg.aestronglyMeasurable ((n : ℝ) / s)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hs.le)]
        refine div_le_div_of_nonneg_right ?_ hs.le
        exact Nat.cast_le.mpr (by simpa only [Fintype.card_fin] using
          (G.degree_lt_card_verts (gridIdx n x)).le))
  have hint_K : Integrable (degreeFun W) volume :=
    (continuous_degreeFun hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
    |(G.degree i : ℝ) / s - degreeFun W (gridPoint n i)|
  have hpt : ∀ x : I, |(G.degree (gridIdx n x) : ℝ) / s - degreeFun W x| ≤ M + ε := by
    intro x
    have h1 : |(G.degree (gridIdx n x) : ℝ) / s - degreeFun W (gridPoint n (gridIdx n x))| ≤ M :=
      Finset.le_sup' (fun i : Fin n ↦ |(G.degree i : ℝ) / s - degreeFun W (gridPoint n i)|)
        (Finset.mem_univ (gridIdx n x))
    have h2 : |degreeFun W (gridPoint n (gridIdx n x)) - degreeFun W x| ≤ ε := by
      refine hosc (gridPoint n (gridIdx n x)) x ?_
      rw [abs_of_nonneg (sub_le_inv_of_gridIdx x).1]
      exact (sub_le_inv_of_gridIdx x).2.trans_eq (one_div (n : ℝ)).symm
    have htri := abs_sub_le ((G.degree (gridIdx n x) : ℝ) / s)
      (degreeFun W (gridPoint n (gridIdx n x))) (degreeFun W x)
    linarith
  calc (∫ x : I, |(G.degree (gridIdx n x) : ℝ) / s - degreeFun W x|)
      ≤ ∫ _x : I, (M + ε) :=
        integral_mono (hint_deg.sub hint_K).abs (integrable_const _) hpt
    _ = M + ε := by simp

/-- **Remark 3.1, Model A**: For a continuous graphon `W`, the step function
$x \mapsto d_{\lceil nx \rceil} / n$ converges to $K(x)$ in $L^1[0, 1]$ in probability as
$n \to \infty$. -/
theorem degDevL1_modelA {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ))) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        (modelACanonicalMeasure W n).real
          {G : SimpleGraph (Fin n) | by
            classical
            exact η ≤ ∫ x : I, |(G.degree (gridIdx n x) : ℝ) / (n : ℝ) - degreeFun W x|})
      atTop (𝓝 0) := by
  classical
  have hucK : UniformContinuous (degreeFun W) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_degreeFun hW)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hucK (η / 2) (half_pos hη)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hmax := degMaxDev_modelA hW (half_pos hη)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax
    (Eventually.of_forall fun n ↦ by split_ifs <;> positivity) ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn_ge
  have hn : n ≠ 0 := by omega
  simp only [hn, ↓reduceDIte]
  have : NeZero n := ⟨hn⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hinv_lt : 1 / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hn_pos, mul_comm]
    exact (div_lt_iff₀ hδ_pos).mp
      (hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hn_ge)))
  refine measureReal_mono fun G hG ↦ ?_
  simp only [Set.mem_ofPred_eq] at hG ⊢
  have hint_le := integral_step_degree_sub_degreeFun_le hW G hn_pos (half_pos hη).le
    fun x y hxy ↦ by
      have hdist : dist x y < δ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        exact hxy.trans_lt hinv_lt
      have hw := hδ hdist
      rw [Real.dist_eq] at hw
      exact hw.le
  linarith

/-- **Remark 3.1, Model B**: For a continuous graphon `W` and sparse
scaling `ε` (`IsSparseSequence ε ξ` with `4 < ξ`), the step function
$x \mapsto d_{\lceil nx \rceil} / (n\varepsilon_n)$ converges to $K(x)$ in $L^1[0, 1]$ in
probability as $n \to \infty$. -/
theorem degDevL1_modelB {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ)))
    {ε : ℕ → I} {ξ : ℝ} (hε : IsSparseSequence ε ξ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        ((Measure.pi (fun _ : Fin n ↦ (volume : Measure I))) ⊗ₘ
          modelBEdgeKernel W n (ε n)).real
          {p : (Fin n → I) × SimpleGraph (Fin n) | by
            classical
            exact η ≤ ∫ x : I,
              |(p.2.degree (gridIdx n x) : ℝ) / ((n : ℝ) * (ε n : ℝ)) - degreeFun W x|})
      atTop (𝓝 0) := by
  classical
  have hucK : UniformContinuous (degreeFun W) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_degreeFun hW)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hucK (η / 2) (half_pos hη)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  obtain ⟨N_pos, hN_pos⟩ := eventually_atTop.mp hε.2.1
  have hmax := degMaxDev_modelB hW hε (half_pos hη)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax
    (Eventually.of_forall fun n ↦ by split_ifs <;> positivity) ?_
  filter_upwards [eventually_ge_atTop (max (max N N_pos) 1)] with n hn_ge
  have hn : n ≠ 0 := by omega
  simp only [hn, ↓reduceDIte]
  have : NeZero n := ⟨hn⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hε_pos : 0 < (ε n : ℝ) :=
    hN_pos n ((le_max_right N N_pos).trans ((le_max_left _ 1).trans hn_ge))
  have hinv_lt : 1 / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hn_pos, mul_comm]
    exact (div_lt_iff₀ hδ_pos).mp
      (hN.trans_le (Nat.cast_le.mpr ((le_max_left N N_pos).trans ((le_max_left _ 1).trans hn_ge))))
  refine measureReal_mono fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq] at hp ⊢
  have hint_le := integral_step_degree_sub_degreeFun_le hW p.2 (mul_pos hn_pos hε_pos)
    (half_pos hη).le fun x y hxy ↦ by
      have hdist : dist x y < δ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        exact hxy.trans_lt hinv_lt
      have hw := hδ hdist
      rw [Real.dist_eq] at hw
      exact hw.le
  linarith

end DegreeL1Convergence

end Papers.arxiv_2607_19549
