module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikael Møller Høgsgaard,
   Patrick Rebeschini, and Tobias Wegel, "Aggregation with Exponential Weights
   is Optimal in Expectation", arXiv:2607.02247 (v1),
   https://arxiv.org/abs/2607.02247. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_02247/README.md. -/

public import Papers.arxiv_2607_02247.Defs

/-!
# Model Selection Aggregation with Exponential Weights: Lower Bounds

This module formalizes the excess-risk lower bounds for aggregation with exponential weights (AEW)
under squared loss on $[0, 1]$ in the growing-temperature and super-high-temperature regimes from
`arXiv:2607.02247v1` (`EW_main.tex`):

1. **First-order lower-bound factor (`Papers.arxiv_2607_02247.aewLowerBoundFactor`)**:
   the variational constant
   $$\gamma_M = \sup_{\alpha \in (0, 1]} \alpha
     \left(\frac{(M - 1)^{1 - \alpha}}{1 + (M - 1)^{1 - \alpha}}\right)^2,$$
   its uniform enclosure $\gamma_M \in [1/4, 1]$ for $M \ge 2$, attainment of the supremum on
   $(0, 1]$, and asymptotic tightness $\gamma_M \to 1$ as $M \to \infty$.
2. **Suboptimality for growing temperatures**:
   - Deterministic-design Dirac lower bound witnessing probability-one and in-expectation excess
     risk at least $\gamma_M \min\{1, T \log(M - 1) / n\}$ for every $T > 0$, $n \ge 1$, and
     $M \ge 2$ (`Papers.arxiv_2607_02247.exists_dict_prob_aew_excess_risk_ge`), together with the
     existential-$\gamma$ formulation
     (`Papers.arxiv_2607_02247.exists_gamma_aew_suboptimal_growing_temp`).
   - Minimax-rate suboptimality in expectation along any dictionary-size sequence $M_n \ge 3$ with
     $\log(M_n) / n \to 0$ and temperature schedule $T_{n, M_n} \to \infty$
     (`Papers.arxiv_2607_02247.exists_seq_aew_suboptimal_in_expectation`).
   - Convergence of both the lower bound and the expected excess risk to $1$ for any
     $M$-independent schedule $T_n \to \infty$ along a suitably chosen sequence $M_n \ge 3$ with
     $\log(M_n) / n \to 0$ (`Papers.arxiv_2607_02247.exists_seq_aew_lower_bound_tendsto_one`).
3. **Suboptimality for super-high temperatures**:
   for any $c_2 > 0$, $n \ge 2$, and $T \ge c_2 \sqrt{n} / \log n$, existence of a dictionary of
   size $M \le n^{1 / c_2} + 2$ and a distribution on $X \times [0, 1]$ on which AEW incurs excess
   risk at least $1 / (4 \sqrt{n})$ with probability one
   (`Papers.arxiv_2607_02247.exists_dict_prob_aew_suboptimal_super_high_temp`).

## Main declarations

- `Papers.arxiv_2607_02247.aewLowerBoundFactor`,
  `Papers.arxiv_2607_02247.aewLowerBoundFactor_def`,
  `Papers.arxiv_2607_02247.aewLowerBoundFactor_mem_Icc`,
  `Papers.arxiv_2607_02247.exists_mem_Ioc_eq_aewLowerBoundFactor`,
  `Papers.arxiv_2607_02247.tendsto_aewLowerBoundFactor_atTop`.
- `Papers.arxiv_2607_02247.exists_dict_prob_aew_excess_risk_ge`,
  `Papers.arxiv_2607_02247.exists_gamma_aew_suboptimal_growing_temp`,
  `Papers.arxiv_2607_02247.exists_seq_aew_suboptimal_in_expectation`,
  `Papers.arxiv_2607_02247.exists_seq_aew_lower_bound_tendsto_one`.
- `Papers.arxiv_2607_02247.exists_dict_prob_aew_suboptimal_super_high_temp`.

## Source correspondence

- Section 1 & Section 3.1 (`EW_main.tex`, `\label{prop:EW-suboptimal-growing-temperature}`,
  lines 105–114, 367–431):
  - First-order constant $\gamma_M \in [1/4, 1]$ with $\gamma_M \to 1$ and attainment on $(0, 1]$
    (lines 108–112, 396–405): `Papers.arxiv_2607_02247.aewLowerBoundFactor`,
    `Papers.arxiv_2607_02247.aewLowerBoundFactor_mem_Icc`,
    `Papers.arxiv_2607_02247.exists_mem_Ioc_eq_aewLowerBoundFactor`,
    `Papers.arxiv_2607_02247.tendsto_aewLowerBoundFactor_atTop`.
  - Almost-sure and in-expectation excess-risk lower bound for fixed $(T, n, M)$ (lines 107–111,
    370–399): `Papers.arxiv_2607_02247.exists_dict_prob_aew_excess_risk_ge`,
    `Papers.arxiv_2607_02247.exists_gamma_aew_suboptimal_growing_temp`.
  - Minimax-rate suboptimality in expectation when $\log(M_n) / n \to 0$ and
    $T_{n, M_n} \to \infty$ (lines 112–114, 407–420):
    `Papers.arxiv_2607_02247.exists_seq_aew_suboptimal_in_expectation`.
  - Convergence of the lower bound and expected excess risk to $1$ for $M$-independent
    $T_n \to \infty$ (lines 113, 422–431):
    `Papers.arxiv_2607_02247.exists_seq_aew_lower_bound_tendsto_one`.
- Section 1 & Section 3.2 (`EW_main.tex`, `\label{prop:EW-suboptimal-super-high-temperatures}`,
  lines 120–127, 433–467):
  - Polynomial-dictionary almost-sure lower bound $1 / (4 \sqrt{n})$ for
    $T \ge c_2 \sqrt{n} / \log n$:
    `Papers.arxiv_2607_02247.exists_dict_prob_aew_suboptimal_super_high_temp`.
-/

public section

namespace Papers.arxiv_2607_02247

open MeasureTheory

/-! ### 1. First-order lower-bound factor -/

/-- The first-order lower-bound factor
$\gamma_M = \sup_{\alpha \in (0, 1]} \alpha
\left(\frac{(M - 1)^{1 - \alpha}}{1 + (M - 1)^{1 - \alpha}}\right)^2$ governing the excess risk of
aggregation with exponential weights on dictionaries of size $M$. -/
@[expose] noncomputable def aewLowerBoundFactor (M : ℕ) : ℝ :=
  sSup ((fun α : ℝ ↦ α * (((M : ℝ) - 1) ^ (1 - α) / (1 + ((M : ℝ) - 1) ^ (1 - α))) ^ 2) ''
    Set.Ioc 0 1)

/-- Definitional expansion of `Papers.arxiv_2607_02247.aewLowerBoundFactor`. -/
lemma aewLowerBoundFactor_def (M : ℕ) :
    aewLowerBoundFactor M =
      sSup ((fun α : ℝ ↦ α * (((M : ℝ) - 1) ^ (1 - α) / (1 + ((M : ℝ) - 1) ^ (1 - α))) ^ 2) ''
        Set.Ioc 0 1) :=
  rfl

private noncomputable def aewObjective (M : ℕ) (α : ℝ) : ℝ :=
  α * (((M : ℝ) - 1) ^ (1 - α) / (1 + ((M : ℝ) - 1) ^ (1 - α))) ^ 2

private lemma div_one_add_le_div_one_add {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    u / (1 + u) ≤ v / (1 + v) := by
  have hu1 : 0 < 1 + u := by linarith
  have hv1 : 0 < 1 + v := by linarith
  rw [div_le_div_iff₀ hu1 hv1]
  linarith

private lemma aewObjective_le_one {M : ℕ} (hM : 2 ≤ M) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    aewObjective M α ≤ 1 := by
  have hM_cast : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
  have hM1 : 0 < (M : ℝ) - 1 := by linarith
  set u : ℝ := ((M : ℝ) - 1) ^ (1 - α)
  have hu : 0 < u := Real.rpow_pos_of_pos hM1 (1 - α)
  have hdiv_nonneg : 0 ≤ u / (1 + u) := div_nonneg hu.le (by linarith)
  have hdiv_le : u / (1 + u) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hsq_le : (u / (1 + u)) ^ 2 ≤ 1 := by nlinarith
  calc
    aewObjective M α = α * (u / (1 + u)) ^ 2 := rfl
    _ ≤ α * 1 := mul_le_mul_of_nonneg_left hsq_le hα0
    _ ≤ 1 := by linarith

private lemma aewObjective_one (M : ℕ) : aewObjective M 1 = 1 / 4 := by
  simp only [aewObjective, sub_self, Real.rpow_zero]
  norm_num

private lemma bddAbove_aewObjective_image {M : ℕ} (hM : 2 ≤ M) :
    BddAbove (aewObjective M '' Set.Ioc 0 1) :=
  ⟨1, by
    rintro _ ⟨α, hα, rfl⟩
    exact aewObjective_le_one hM hα.1.le hα.2⟩

private lemma le_aewLowerBoundFactor_of_mem_Ioc {M : ℕ} (hM : 2 ≤ M) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    aewObjective M α ≤ aewLowerBoundFactor M := by
  rw [aewLowerBoundFactor_def]
  exact le_csSup (bddAbove_aewObjective_image hM) ⟨α, hα, rfl⟩

/-- For every dictionary size `M ≥ 2`, the lower-bound factor `aewLowerBoundFactor M` lies in
`[1 / 4, 1]`. -/
theorem aewLowerBoundFactor_mem_Icc {M : ℕ} (hM : 2 ≤ M) :
    aewLowerBoundFactor M ∈ Set.Icc (1 / 4 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · calc
      (1 / 4 : ℝ) = aewObjective M 1 := (aewObjective_one M).symm
      _ ≤ aewLowerBoundFactor M :=
        le_aewLowerBoundFactor_of_mem_Ioc hM ⟨zero_lt_one, le_rfl⟩
  · rw [aewLowerBoundFactor_def]
    refine csSup_le ⟨aewObjective M 1, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨α, hα, rfl⟩
    exact aewObjective_le_one hM hα.1.le hα.2

/-- For every `M ≥ 2`, the supremum defining `aewLowerBoundFactor M` is attained at some
`α ∈ Set.Ioc 0 1`. -/
theorem exists_mem_Ioc_eq_aewLowerBoundFactor {M : ℕ} (hM : 2 ≤ M) :
    ∃ α ∈ Set.Ioc (0 : ℝ) 1,
      α * (((M : ℝ) - 1) ^ (1 - α) / (1 + ((M : ℝ) - 1) ^ (1 - α))) ^ 2 =
        aewLowerBoundFactor M := by
  have hM_cast : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
  have hM1 : 0 < (M : ℝ) - 1 := by linarith
  have hcont : Continuous (aewObjective M) := by
    have heq : aewObjective M = fun α : ℝ ↦
        α * (Real.exp (Real.log ((M : ℝ) - 1) * (1 - α)) /
          (1 + Real.exp (Real.log ((M : ℝ) - 1) * (1 - α)))) ^ 2 := by
      ext α
      simp only [aewObjective, Real.rpow_def_of_pos hM1]
    rw [heq]
    refine continuous_id.mul ((Continuous.div ?_ ?_ ?_).pow 2)
    · fun_prop
    · fun_prop
    · intro α
      positivity
  obtain ⟨α₀, hα₀_mem, hα₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ( zero_le_one : (0 : ℝ) ≤ 1))
      hcont.continuousOn
  have hge_quarter : (1 / 4 : ℝ) ≤ aewObjective M α₀ := by
    calc
      (1 / 4 : ℝ) = aewObjective M 1 := (aewObjective_one M).symm
      _ ≤ aewObjective M α₀ := hα₀_max ⟨zero_le_one, le_rfl⟩
  have hα₀_pos : 0 < α₀ := by
    rcases eq_or_lt_of_le hα₀_mem.1 with rfl | hpos
    · simp only [aewObjective, zero_mul] at hge_quarter
      norm_num at hge_quarter
    · exact hpos
  have hα₀_Ioc : α₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hα₀_pos, hα₀_mem.2⟩
  refine ⟨α₀, hα₀_Ioc, le_antisymm ?_ ?_⟩
  · exact le_aewLowerBoundFactor_of_mem_Ioc hM hα₀_Ioc
  · rw [aewLowerBoundFactor_def]
    refine csSup_le ⟨aewObjective M 1, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨α, hα, rfl⟩
    exact hα₀_max ⟨hα.1.le, hα.2⟩

/-- As the dictionary size `M` tends to infinity, `aewLowerBoundFactor M` converges to `1`. -/
theorem tendsto_aewLowerBoundFactor_atTop :
    Filter.Tendsto aewLowerBoundFactor Filter.atTop (nhds 1) := by
  have hsub : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) - 1) Filter.atTop Filter.atTop := by
    simpa only [sub_eq_add_neg] using
      Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have hlog : Filter.Tendsto (fun M : ℕ ↦ Real.log ((M : ℝ) - 1)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hsub
  have hs : Filter.Tendsto (fun M : ℕ ↦ Real.sqrt (Real.log ((M : ℝ) - 1)))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [hlog.eventually_ge_atTop (max 0 b ^ 2)] with M hM
    calc
      b ≤ max 0 b := le_max_right 0 b
      _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
      _ ≤ Real.sqrt (Real.log ((M : ℝ) - 1)) := Real.sqrt_le_sqrt hM
  set s : ℕ → ℝ := fun M ↦ Real.sqrt (Real.log ((M : ℝ) - 1))
  set g : ℕ → ℝ := fun M ↦ (1 - (s M)⁻¹) * (Real.exp (s M) / (1 + Real.exp (s M))) ^ 2
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun M ↦ (s M)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hs
    have h1 : Filter.Tendsto (fun M ↦ 1 - (s M)⁻¹) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    have hexp : Filter.Tendsto (fun M ↦ 1 + Real.exp (s M)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop 1 (Real.tendsto_exp_atTop.comp hs)
    have hfrac_eq : (fun M ↦ Real.exp (s M) / (1 + Real.exp (s M))) =
        fun M ↦ 1 - (1 + Real.exp (s M))⁻¹ := by
      ext M
      have hpos : (0 : ℝ) < 1 + Real.exp (s M) := by positivity
      field_simp [hpos.ne']
      ring
    have hfrac : Filter.Tendsto (fun M ↦ Real.exp (s M) / (1 + Real.exp (s M)))
        Filter.atTop (nhds (1 - 0)) := by
      rw [hfrac_eq]
      exact tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hexp)
    have hprod := h1.mul (hfrac.pow 2)
    simpa only [sub_zero, one_pow, mul_one] using hprod
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2, hlog.eventually_gt_atTop 1,
      hs.eventually_gt_atTop 1] with M hM2 hlog1 hs1
    have hM_cast : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM2
    have hM1 : 0 < (M : ℝ) - 1 := by linarith
    have hs_pos : 0 < s M := by linarith
    have hinv_pos : 0 < (s M)⁻¹ := inv_pos.mpr hs_pos
    have hinv_lt : (s M)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs1
    have hα_mem : 1 - (s M)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hrpow : ((M : ℝ) - 1) ^ (1 - (1 - (s M)⁻¹)) = Real.exp (s M) := by
      rw [sub_sub_cancel, Real.rpow_def_of_pos hM1]
      congr 1
      have hsq : s M * s M = Real.log ((M : ℝ) - 1) :=
        Real.mul_self_sqrt (by linarith : 0 ≤ Real.log ((M : ℝ) - 1))
      calc
        Real.log ((M : ℝ) - 1) * (s M)⁻¹ = (s M * s M) * (s M)⁻¹ := by rw [hsq]
        _ = s M := mul_inv_cancel_right₀ hs_pos.ne' (s M)
    calc
      g M = aewObjective M (1 - (s M)⁻¹) := by simp only [g, aewObjective, hrpow]
      _ ≤ aewLowerBoundFactor M := le_aewLowerBoundFactor_of_mem_Ioc hM2 hα_mem
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM2
    exact (aewLowerBoundFactor_mem_Icc hM2).2

/-! ### 2. Dirac dictionary construction for squared loss -/

private lemma exists_dirac_dict_sqLoss {X : Type*} [MeasurableSpace X] [Nonempty X] (T : ℝ)
    {n M : ℕ} (hn : 1 ≤ n) (hM : 2 ≤ M) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (f : Fin M → X → ℝ) (P : Measure (X × ↥(Set.Icc (0 : ℝ) 1)))
      (_ : IsProbabilityMeasure P) (S₀ : Fin n → X × ↥(Set.Icc (0 : ℝ) 1)),
      (∀ k, Measurable (f k)) ∧
      (∀ k x, f k x ∈ Set.Icc (0 : ℝ) 1) ∧
      sampleLaw P n = Measure.dirac S₀ ∧
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j ↦ expectedRisk P sqLoss (f j)) = 0 ∧
      expectedRisk P sqLoss (aewEstimator sqLoss T f S₀) =
        a ^ 2 *
          (((M : ℝ) - 1) * Real.exp (-(n : ℝ) * a ^ 2 / T) /
            (1 + ((M : ℝ) - 1) * Real.exp (-(n : ℝ) * a ^ 2 / T))) ^ 2 ∧
      ∫ S, expectedRisk P sqLoss (aewEstimator sqLoss T f S) ∂sampleLaw P n =
        expectedRisk P sqLoss (aewEstimator sqLoss T f S₀) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let y₀ : ↥(Set.Icc (0 : ℝ) 1) := ⟨0, le_rfl, zero_le_one⟩
  let P : Measure (X × ↥(Set.Icc (0 : ℝ) 1)) := Measure.dirac (x₀, y₀)
  let k₀ : Fin M := ⟨0, by omega⟩
  let f : Fin M → X → ℝ := fun k _ ↦ if k = k₀ then 0 else a
  let S₀ : Fin n → X × ↥(Set.Icc (0 : ℝ) 1) := fun _ ↦ (x₀, y₀)
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦ measurable_const
  have hf_mem : ∀ k x, f k x ∈ Set.Icc (0 : ℝ) 1 := by
    intro k x
    simp only [f]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ha
  have hrisk_eval (g : X → ℝ) (hg : Measurable g) :
      expectedRisk P sqLoss g = (g x₀) ^ 2 := by
    have hm : Measurable fun z : X × ↥(Set.Icc (0 : ℝ) 1) ↦ sqLoss (g z.1) (z.2 : ℝ) := by
      simp only [sqLoss_apply]
      exact ((hg.comp measurable_fst).sub (measurable_subtype_coe.comp measurable_snd)).pow_const 2
    rw [expectedRisk_dirac_of_measurable x₀ y₀ hm, sqLoss_apply]
    simp only [y₀, sub_zero]
  have hinf :
      (Finset.univ : Finset (Fin M)).inf' ⟨k₀, Finset.mem_univ k₀⟩
        (fun j ↦ expectedRisk P sqLoss (f j)) = 0 := by
    refine le_antisymm ?_ ?_
    · calc
        (Finset.univ : Finset (Fin M)).inf' ⟨k₀, Finset.mem_univ k₀⟩
            (fun j ↦ expectedRisk P sqLoss (f j))
          ≤ expectedRisk P sqLoss (f k₀) := Finset.inf'_le _ (Finset.mem_univ k₀)
        _ = (f k₀ x₀) ^ 2 := hrisk_eval (f k₀) (hf_meas k₀)
        _ = 0 := by simp [f]
    · refine Finset.le_inf' _ _ fun j _ ↦ ?_
      rw [hrisk_eval (f j) (hf_meas j)]
      exact sq_nonneg _
  have hemp_k0 : empiricalRisk sqLoss (f k₀) S₀ = 0 := by
    refine empiricalRisk_eq_const_of_forall hn fun i ↦ ?_
    simp [S₀, y₀, f]
  have hemp_ne {j : Fin M} (hj : j ≠ k₀) : empiricalRisk sqLoss (f j) S₀ = a ^ 2 := by
    refine empiricalRisk_eq_const_of_forall hn fun i ↦ ?_
    simp [S₀, y₀, f, hj]
  set E : ℝ := Real.exp (-(n : ℝ) * a ^ 2 / T)
  have hcard : ((Finset.univ.erase k₀).card : ℝ) = (M : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  have hexp_ne {j : Fin M} (hj : j ≠ k₀) :
      Real.exp (-(n : ℝ) / T * empiricalRisk sqLoss (f j) S₀) = E := by
    rw [hemp_ne hj]
    congr 1
    ring
  have hdenom :
      ∑ j : Fin M, Real.exp (-(n : ℝ) / T * empiricalRisk sqLoss (f j) S₀) =
        1 + ((M : ℝ) - 1) * E := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), hemp_k0, mul_zero,
      Real.exp_zero]
    congr 1
    calc
      ∑ j ∈ Finset.univ.erase k₀, Real.exp (-(n : ℝ) / T * empiricalRisk sqLoss (f j) S₀)
        = ∑ _j ∈ Finset.univ.erase k₀, E :=
          Finset.sum_congr rfl fun j hj ↦ hexp_ne (Finset.ne_of_mem_erase hj)
      _ = ((Finset.univ.erase k₀).card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((M : ℝ) - 1) * E := by rw [hcard]
  have hest_S0 :
      aewEstimator sqLoss T f S₀ x₀ =
        (((M : ℝ) - 1) * E / (1 + ((M : ℝ) - 1) * E)) * a := by
    rw [aewEstimator_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hk0_term : aewWeight sqLoss T f S₀ k₀ * f k₀ x₀ = 0 := by simp [f]
    rw [hk0_term, zero_add]
    calc
      ∑ k ∈ Finset.univ.erase k₀, aewWeight sqLoss T f S₀ k * f k x₀
        = ∑ _k ∈ Finset.univ.erase k₀, (E / (1 + ((M : ℝ) - 1) * E)) * a := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_ne : k ≠ k₀ := Finset.ne_of_mem_erase hk
          rw [aewWeight_apply, hexp_ne hk_ne, hdenom]
          simp [f, hk_ne]
      _ = ((Finset.univ.erase k₀).card : ℝ) * ((E / (1 + ((M : ℝ) - 1) * E)) * a) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = (((M : ℝ) - 1) * E / (1 + ((M : ℝ) - 1) * E)) * a := by
        rw [hcard]
        ring
  have hrisk_S0 :
      expectedRisk P sqLoss (aewEstimator sqLoss T f S₀) =
        a ^ 2 * (((M : ℝ) - 1) * E / (1 + ((M : ℝ) - 1) * E)) ^ 2 := by
    rw [hrisk_eval _ (measurable_aewEstimator_right sqLoss T hf_meas S₀), hest_S0]
    ring
  have hmeas_S :
      Measurable (fun S : Fin n → X × ↥(Set.Icc (0 : ℝ) 1) ↦
        expectedRisk P sqLoss (aewEstimator sqLoss T f S)) := by
    have heq :
        (fun S : Fin n → X × ↥(Set.Icc (0 : ℝ) 1) ↦
          expectedRisk P sqLoss (aewEstimator sqLoss T f S)) =
        fun S ↦ (∑ k : Fin M, aewWeight sqLoss T f S k * f k x₀) ^ 2 := by
      ext S
      rw [hrisk_eval _ (measurable_aewEstimator_right sqLoss T hf_meas S), aewEstimator_apply]
    rw [heq]
    refine (Finset.measurable_sum Finset.univ fun k _ ↦ ?_).pow_const 2
    exact (measurable_aewWeight measurable_sqLoss_subtype T hf_meas hf_mem k).mul_const (f k x₀)
  have hint_eq :
      ∫ S, expectedRisk P sqLoss (aewEstimator sqLoss T f S) ∂sampleLaw P n =
        expectedRisk P sqLoss (aewEstimator sqLoss T f S₀) := by
    rw [sampleLaw_dirac]
    exact integral_dirac' _ S₀ hmeas_S.stronglyMeasurable
  exact ⟨f, P, inferInstance, S₀, hf_meas, hf_mem, sampleLaw_dirac (x₀, y₀) n, hinf,
    hrisk_S0, hint_eq⟩

/-! ### 3. Suboptimality for growing temperatures -/

/-- For every temperature `T > 0`, sample size `n ≥ 1`, and dictionary size `M ≥ 2`, there exist a
dictionary `f` of `M` measurable `[0, 1]`-valued predictors and a probability distribution `P` on
`X × ↥(Set.Icc 0 1)` under which the squared-loss excess risk of `aewEstimator sqLoss T f` is at
least `aewLowerBoundFactor M * min 1 (T * log (M - 1) / n)` both with `sampleLaw P n`-probability
one and in expectation. -/
theorem exists_dict_prob_aew_excess_risk_ge {X : Type*} [MeasurableSpace X] [Nonempty X]
    {T : ℝ} (hT : 0 < T) {n M : ℕ} (hn : 1 ≤ n) (hM : 2 ≤ M) :
    ∃ (f : Fin M → X → ℝ) (P : Measure (X × ↥(Set.Icc (0 : ℝ) 1))) (_ : IsProbabilityMeasure P),
      (∀ k, Measurable (f k)) ∧
      (∀ k x, f k x ∈ Set.Icc (0 : ℝ) 1) ∧
      sampleLaw P n
        {S | (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            (fun j ↦ expectedRisk P sqLoss (f j)) +
          aewLowerBoundFactor M * min 1 (T * Real.log ((M : ℝ) - 1) / (n : ℝ)) ≤
          expectedRisk P sqLoss (aewEstimator sqLoss T f S)} = 1 ∧
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun j ↦ expectedRisk P sqLoss (f j)) +
        aewLowerBoundFactor M * min 1 (T * Real.log ((M : ℝ) - 1) / (n : ℝ)) ≤
        ∫ S, expectedRisk P sqLoss (aewEstimator sqLoss T f S) ∂sampleLaw P n := by
  have hM_cast : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
  have hM1_ge : 1 ≤ (M : ℝ) - 1 := by linarith
  have hM1_pos : 0 < (M : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set r : ℝ := min 1 (T * Real.log ((M : ℝ) - 1) / (n : ℝ))
  have hr_nonneg : 0 ≤ r :=
    le_min zero_le_one (div_nonneg (mul_nonneg hT.le (Real.log_nonneg hM1_ge)) hn_pos.le)
  have hr_le_one : r ≤ 1 := min_le_left _ _
  obtain ⟨α, hα, hα_eq⟩ := exists_mem_Ioc_eq_aewLowerBoundFactor hM
  set a : ℝ := Real.sqrt (α * r)
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ?_⟩
    nlinarith [hα.1, hα.2, hr_nonneg, hr_le_one]
  have ha_sq : a ^ 2 = α * r := Real.sq_sqrt (mul_nonneg hα.1.le hr_nonneg)
  obtain ⟨f, P, hP, S₀, hf_meas, hf_mem, hlaw, hinf, hrisk_S0, hint_eq⟩ :=
    exists_dirac_dict_sqLoss (X := X) T hn hM ha_mem
  have hr_le_div : r ≤ T * Real.log ((M : ℝ) - 1) / (n : ℝ) := min_le_right _ _
  have hnr_le : (n : ℝ) * (α * r) / T ≤ α * Real.log ((M : ℝ) - 1) := by
    have hnr : r * (n : ℝ) ≤ T * Real.log ((M : ℝ) - 1) := (le_div_iff₀ hn_pos).mp hr_le_div
    have hmul : α * (r * (n : ℝ)) ≤ α * (T * Real.log ((M : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hnr hα.1.le
    rw [div_le_iff₀ hT]
    linarith
  set E : ℝ := Real.exp (-(n : ℝ) * a ^ 2 / T)
  have hrpow_le : ((M : ℝ) - 1) ^ (1 - α) ≤ ((M : ℝ) - 1) * E := by
    have hexp_le : Real.exp (-α * Real.log ((M : ℝ) - 1)) ≤ E := by
      simp only [E, ha_sq]
      refine Real.exp_le_exp.mpr ?_
      have hneg : -(n : ℝ) * (α * r) / T = -((n : ℝ) * (α * r) / T) := by ring
      linarith
    calc
      ((M : ℝ) - 1) ^ (1 - α)
        = Real.exp (Real.log ((M : ℝ) - 1) * (1 - α)) := Real.rpow_def_of_pos hM1_pos (1 - α)
      _ = Real.exp (Real.log ((M : ℝ) - 1) + (-α * Real.log ((M : ℝ) - 1))) := by
        congr 1
        ring
      _ = ((M : ℝ) - 1) * Real.exp (-α * Real.log ((M : ℝ) - 1)) := by
        rw [Real.exp_add, Real.exp_log hM1_pos]
      _ ≤ ((M : ℝ) - 1) * E := mul_le_mul_of_nonneg_left hexp_le hM1_pos.le
  have hrpow_pos : 0 < ((M : ℝ) - 1) ^ (1 - α) := Real.rpow_pos_of_pos hM1_pos (1 - α)
  have hfrac_le :
      ((M : ℝ) - 1) ^ (1 - α) / (1 + ((M : ℝ) - 1) ^ (1 - α)) ≤
        ((M : ℝ) - 1) * E / (1 + ((M : ℝ) - 1) * E) :=
    div_one_add_le_div_one_add hrpow_pos.le hrpow_le
  have hsq_le :
      (((M : ℝ) - 1) ^ (1 - α) / (1 + ((M : ℝ) - 1) ^ (1 - α))) ^ 2 ≤
        (((M : ℝ) - 1) * E / (1 + ((M : ℝ) - 1) * E)) ^ 2 := by
    have h0 : 0 ≤ ((M : ℝ) - 1) ^ (1 - α) / (1 + ((M : ℝ) - 1) ^ (1 - α)) :=
      div_nonneg hrpow_pos.le (by linarith)
    exact pow_le_pow_left₀ h0 hfrac_le 2
  have hbound_S0 :
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun j ↦ expectedRisk P sqLoss (f j)) + aewLowerBoundFactor M * r ≤
        expectedRisk P sqLoss (aewEstimator sqLoss T f S₀) := by
    rw [hinf, zero_add, ← hα_eq, hrisk_S0, ha_sq]
    calc
      α * (((M : ℝ) - 1) ^ (1 - α) / (1 + ((M : ℝ) - 1) ^ (1 - α))) ^ 2 * r
        = (α * r) * (((M : ℝ) - 1) ^ (1 - α) / (1 + ((M : ℝ) - 1) ^ (1 - α))) ^ 2 := by ring
      _ ≤ (α * r) * (((M : ℝ) - 1) * E / (1 + ((M : ℝ) - 1) * E)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hα.1.le hr_nonneg)
  refine ⟨f, P, hP, hf_meas, hf_mem, ?_, ?_⟩
  · rw [hlaw]
    exact Measure.dirac_apply_of_mem hbound_S0
  · rw [hint_eq]
    exact hbound_S0

/-- Existential formulation of the growing-temperature lower bound: there exists a sequence
`γ : ℕ → ℝ` taking values in `[1 / 4, 1]` for `M ≥ 2` and converging to `1` as `M → ∞` such that
for every `T > 0`, `n ≥ 1`, and `M ≥ 2`, some dictionary of size `M` and probability distribution
on `X × ↥(Set.Icc 0 1)` force the AEW squared-loss excess risk to be at least
`γ M * min 1 (T * log (M - 1) / n)` with probability one. -/
theorem exists_gamma_aew_suboptimal_growing_temp (X : Type*) [MeasurableSpace X] [Nonempty X] :
    ∃ γ : ℕ → ℝ,
      (∀ ⦃M : ℕ⦄, 2 ≤ M → γ M ∈ Set.Icc (1 / 4 : ℝ) 1) ∧
      Filter.Tendsto γ Filter.atTop (nhds 1) ∧
      ∀ ⦃T : ℝ⦄, 0 < T → ∀ ⦃n M : ℕ⦄, 1 ≤ n → (hM : 2 ≤ M) →
        ∃ (f : Fin M → X → ℝ) (P : Measure (X × ↥(Set.Icc (0 : ℝ) 1)))
          (_ : IsProbabilityMeasure P),
          (∀ k, Measurable (f k)) ∧
          (∀ k x, f k x ∈ Set.Icc (0 : ℝ) 1) ∧
          sampleLaw P n
            {S | (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
                (fun j ↦ expectedRisk P sqLoss (f j)) +
              γ M * min 1 (T * Real.log ((M : ℝ) - 1) / (n : ℝ)) ≤
              expectedRisk P sqLoss (aewEstimator sqLoss T f S)} = 1 := by
  refine ⟨aewLowerBoundFactor, fun M hM ↦ aewLowerBoundFactor_mem_Icc hM,
    tendsto_aewLowerBoundFactor_atTop, fun T hT n M hn hM ↦ ?_⟩
  obtain ⟨f, P, hP, hf_meas, hf_mem, hprob, _⟩ :=
    exists_dict_prob_aew_excess_risk_ge (X := X) hT hn hM
  exact ⟨f, P, hP, hf_meas, hf_mem, hprob⟩

private lemma exists_seq_dict_prob_aew_excess_risk_ge {X : Type*} [MeasurableSpace X]
    [Nonempty X] (τ : ℕ → ℝ) {M : ℕ → ℕ} (hM : ∀ n, 2 ≤ M n) :
    ∃ (f : ∀ n, Fin (M n) → X → ℝ) (P : ℕ → Measure (X × ↥(Set.Icc (0 : ℝ) 1)))
      (_ : ∀ n, IsProbabilityMeasure (P n)),
      (∀ n k, Measurable (f n k)) ∧
      (∀ n k x, f n k x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ n, 1 ≤ n → 0 < τ n →
        (Finset.univ : Finset (Fin (M n))).inf' ⟨⟨0, by have := hM n; omega⟩, Finset.mem_univ _⟩
            (fun j ↦ expectedRisk (P n) sqLoss (f n j)) +
          aewLowerBoundFactor (M n) * min 1 (τ n * Real.log ((M n : ℝ) - 1) / (n : ℝ)) ≤
          ∫ S, expectedRisk (P n) sqLoss (aewEstimator sqLoss (τ n) (f n) S)
            ∂sampleLaw (P n) n := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let y₀ : ↥(Set.Icc (0 : ℝ) 1) := ⟨0, le_rfl, zero_le_one⟩
  have hgood (n : ℕ) (h : 1 ≤ n ∧ 0 < τ n) :=
    exists_dict_prob_aew_excess_risk_ge (X := X) h.2 h.1 (hM n)
  let f : ∀ n, Fin (M n) → X → ℝ := fun n ↦
    if h : 1 ≤ n ∧ 0 < τ n then (hgood n h).choose else fun _ _ ↦ 0
  let P : ℕ → Measure (X × ↥(Set.Icc (0 : ℝ) 1)) := fun n ↦
    if h : 1 ≤ n ∧ 0 < τ n then (hgood n h).choose_spec.choose else Measure.dirac (x₀, y₀)
  refine ⟨f, P, fun n ↦ ?_, fun n k ↦ ?_, fun n k x ↦ ?_, fun n hn1 hτ ↦ ?_⟩
  · simp only [P]
    split_ifs with h
    · exact (hgood n h).choose_spec.choose_spec.choose
    · infer_instance
  · simp only [f]
    split_ifs with h
    · exact (hgood n h).choose_spec.choose_spec.choose_spec.1 k
    · exact measurable_const
  · simp only [f]
    split_ifs with h
    · exact (hgood n h).choose_spec.choose_spec.choose_spec.2.1 k x
    · exact ⟨le_rfl, zero_le_one⟩
  · have hcond : 1 ≤ n ∧ 0 < τ n := ⟨hn1, hτ⟩
    simpa only [f, P, hcond, and_self, ↓reduceDIte] using
      (hgood n hcond).choose_spec.choose_spec.choose_spec.2.2.2

private lemma integral_expectedRisk_aewEstimator_sub_inf'_le_one {X : Type*} [MeasurableSpace X]
    (P : Measure (X × ↥(Set.Icc (0 : ℝ) 1))) [IsProbabilityMeasure P] {M : ℕ} (hM : 1 ≤ M)
    (n : ℕ) (T : ℝ) {f : Fin M → X → ℝ} (hf_meas : ∀ k, Measurable (f k))
    (hf_mem : ∀ k x, f k x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ S, expectedRisk P sqLoss (aewEstimator sqLoss T f S) ∂sampleLaw P n) -
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
        (fun j ↦ expectedRisk P sqLoss (f j)) ≤ 1 := by
  have hsq_reg := isBoundedLipStrongConvexLoss_sqLoss zero_lt_one
  have hinf_nonneg :
      0 ≤ (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
        (fun j ↦ expectedRisk P sqLoss (f j)) :=
    Finset.le_inf' _ _ fun j _ ↦ expectedRisk_nonneg P fun _ _ _ ↦ sqLoss_nonneg _ _
  have hpt_le (S : Fin n → X × ↥(Set.Icc (0 : ℝ) 1)) :
      expectedRisk P sqLoss (aewEstimator sqLoss T f S) ≤ 1 := by
    rw [expectedRisk_apply]
    have hg_meas : Measurable (aewEstimator sqLoss T f S) :=
      measurable_aewEstimator_right sqLoss T hf_meas S
    have hg_mem : ∀ x, aewEstimator sqLoss T f S x ∈ Set.Icc (0 : ℝ) 1 :=
      aewEstimator_mem (convex_Icc 0 1) hM sqLoss T hf_mem S
    have hint_z :
        Integrable (fun z : X × ↥(Set.Icc (0 : ℝ) 1) ↦
          sqLoss (aewEstimator sqLoss T f S z.1) (z.2 : ℝ)) P :=
      integrable_loss_of_mem P measurable_sqLoss_subtype hsq_reg.loss_nonneg
        hsq_reg.loss_le hg_meas hg_mem
    calc
      ∫ z, sqLoss (aewEstimator sqLoss T f S z.1) (z.2 : ℝ) ∂P
        ≤ ∫ _z, (1 : ℝ) ∂P :=
          integral_mono hint_z (integrable_const 1) fun z ↦ by
            simpa only [one_pow] using hsq_reg.loss_le (hg_mem z.1) z.2.2
      _ = 1 := by simp
  have hint_S :
      Integrable (fun S ↦ expectedRisk P sqLoss (aewEstimator sqLoss T f S)) (sampleLaw P n) :=
    integrable_expectedRisk_aewEstimator P n measurable_sqLoss_subtype
      hsq_reg.loss_nonneg hsq_reg.loss_le (convex_Icc 0 1) hM T hf_meas hf_mem
  have hint_le_one :
      ∫ S, expectedRisk P sqLoss (aewEstimator sqLoss T f S) ∂sampleLaw P n ≤ 1 := by
    calc
      ∫ S, expectedRisk P sqLoss (aewEstimator sqLoss T f S) ∂sampleLaw P n
        ≤ ∫ _S, (1 : ℝ) ∂sampleLaw P n := integral_mono hint_S (integrable_const 1) hpt_le
      _ = 1 := by simp
  linarith

/-- Along any sequence of dictionary sizes `M n ≥ 3` satisfying `log (M n) / n → 0` and any
temperature schedule `T` with `T n (M n) → ∞`, there exist measurable `[0, 1]`-valued dictionaries
`f n` of size `M n` and probability distributions `P n` on `X × ↥(Set.Icc 0 1)` along which the
ratio of the expected AEW squared-loss excess risk to the minimax rate `min 1 (log (M n) / n)`
diverges to infinity. -/
theorem exists_seq_aew_suboptimal_in_expectation {X : Type*} [MeasurableSpace X] [Nonempty X]
    (T : ℕ → ℕ → ℝ) {M : ℕ → ℕ} (hM : ∀ n, 3 ≤ M n)
    (hlog : Filter.Tendsto (fun n ↦ Real.log (M n) / (n : ℝ)) Filter.atTop (nhds 0))
    (hT : Filter.Tendsto (fun n ↦ T n (M n)) Filter.atTop Filter.atTop) :
    ∃ (f : ∀ n, Fin (M n) → X → ℝ) (P : ℕ → Measure (X × ↥(Set.Icc (0 : ℝ) 1)))
      (_ : ∀ n, IsProbabilityMeasure (P n)),
      (∀ n k, Measurable (f n k)) ∧
      (∀ n k x, f n k x ∈ Set.Icc (0 : ℝ) 1) ∧
      Filter.Tendsto
        (fun n ↦
          ((∫ S, expectedRisk (P n) sqLoss (aewEstimator sqLoss (T n (M n)) (f n) S)
              ∂sampleLaw (P n) n) -
            (Finset.univ : Finset (Fin (M n))).inf'
              ⟨⟨0, by have := hM n; omega⟩, Finset.mem_univ _⟩
              (fun j ↦ expectedRisk (P n) sqLoss (f n j))) /
            min 1 (Real.log (M n) / (n : ℝ)))
        Filter.atTop Filter.atTop := by
  obtain ⟨f, P, hP, hf_meas, hf_mem, hexcess_all⟩ :=
    exists_seq_dict_prob_aew_excess_risk_ge (X := X) (M := M) (fun n ↦ T n (M n))
      (fun n ↦ by have := hM n; omega)
  refine ⟨f, P, hP, hf_meas, hf_mem, ?_⟩
  rw [Filter.tendsto_atTop]
  intro B
  set C : ℝ := max 1 (4 * B)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 (4 * B))
  have hev_log : ∀ᶠ n in Filter.atTop, Real.log (M n) / (n : ℝ) < C⁻¹ :=
    hlog.eventually (gt_mem_nhds (inv_pos.mpr hC_pos))
  filter_upwards [Filter.eventually_ge_atTop 1, hT.eventually_ge_atTop (2 * C), hev_log]
    with n hn1 hTn hlog_lt
  have hTn_pos : 0 < T n (M n) := by linarith
  have hexcess := hexcess_all n hn1 hTn_pos
  have hMn3 : (3 : ℝ) ≤ (M n : ℝ) := Nat.ofNat_le_cast.mpr (hM n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogM_pos : 0 < Real.log (M n) := Real.log_pos (by linarith)
  set d : ℝ := Real.log (M n) / (n : ℝ)
  have hd_pos : 0 < d := div_pos hlogM_pos hn_pos
  have hd_le_one : d ≤ 1 := by
    have hinv_le : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left 1 (4 * B))
    linarith
  have hmin_d : min 1 d = d := min_eq_right hd_le_one
  have hlog_sub : (1 / 2 : ℝ) * Real.log (M n) ≤ Real.log ((M n : ℝ) - 1) := by
    have hsq : (M n : ℝ) ≤ ((M n : ℝ) - 1) ^ 2 := by nlinarith
    have hle := Real.log_le_log (by linarith) hsq
    rw [Real.log_pow, Nat.cast_ofNat] at hle
    linarith
  have hγ_ge : (1 / 4 : ℝ) ≤ aewLowerBoundFactor (M n) :=
    (aewLowerBoundFactor_mem_Icc (by have := hM n; omega)).1
  have hmin_ge :
      min 1 ((1 / 2 : ℝ) * T n (M n) * d) ≤
        min 1 (T n (M n) * Real.log ((M n : ℝ) - 1) / (n : ℝ)) := by
    refine min_le_min_left 1 ?_
    have hmul : T n (M n) * ((1 / 2 : ℝ) * Real.log (M n)) ≤
        T n (M n) * Real.log ((M n : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hlog_sub hTn_pos.le
    calc
      (1 / 2 : ℝ) * T n (M n) * d
        = T n (M n) * ((1 / 2 : ℝ) * Real.log (M n)) / (n : ℝ) := by
          simp only [d]
          ring
      _ ≤ T n (M n) * Real.log ((M n : ℝ) - 1) / (n : ℝ) :=
        div_le_div_of_nonneg_right hmul hn_pos.le
  have hmin_nonneg : 0 ≤ min 1 ((1 / 2 : ℝ) * T n (M n) * d) :=
    le_min zero_le_one (by positivity)
  have hdiff_ge :
      (1 / 4 : ℝ) * min 1 ((1 / 2 : ℝ) * T n (M n) * d) ≤
        (∫ S, expectedRisk (P n) sqLoss (aewEstimator sqLoss (T n (M n)) (f n) S)
            ∂sampleLaw (P n) n) -
          (Finset.univ : Finset (Fin (M n))).inf'
            ⟨⟨0, by have := hM n; omega⟩, Finset.mem_univ _⟩
            (fun j ↦ expectedRisk (P n) sqLoss (f n j)) := by
    have hprod :
        (1 / 4 : ℝ) * min 1 ((1 / 2 : ℝ) * T n (M n) * d) ≤
          aewLowerBoundFactor (M n) *
            min 1 (T n (M n) * Real.log ((M n : ℝ) - 1) / (n : ℝ)) :=
      mul_le_mul hγ_ge hmin_ge hmin_nonneg (by linarith)
    linarith
  have hC_le_quot : C ≤ min 1 ((1 / 2 : ℝ) * T n (M n) * d) / d := by
    rw [le_div_iff₀ hd_pos]
    refine le_min ?_ ?_
    · calc
        C * d ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left hlog_lt.le hC_pos.le
        _ = 1 := mul_inv_cancel₀ hC_pos.ne'
    · exact mul_le_mul_of_nonneg_right (by linarith) hd_pos.le
  rw [hmin_d]
  have hquot_ge :
      (1 / 4 : ℝ) * (min 1 ((1 / 2 : ℝ) * T n (M n) * d) / d) ≤
        ((∫ S, expectedRisk (P n) sqLoss (aewEstimator sqLoss (T n (M n)) (f n) S)
            ∂sampleLaw (P n) n) -
          (Finset.univ : Finset (Fin (M n))).inf'
            ⟨⟨0, by have := hM n; omega⟩, Finset.mem_univ _⟩
            (fun j ↦ expectedRisk (P n) sqLoss (f n j))) / d := by
    calc
      (1 / 4 : ℝ) * (min 1 ((1 / 2 : ℝ) * T n (M n) * d) / d)
        = ((1 / 4 : ℝ) * min 1 ((1 / 2 : ℝ) * T n (M n) * d)) / d := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hdiff_ge hd_pos.le
  have hB_le : B ≤ (1 / 4 : ℝ) * C := by
    have : 4 * B ≤ C := le_max_right 1 (4 * B)
    linarith
  linarith

/-- For any temperature schedule `T : ℕ → ℝ` independent of the dictionary size satisfying
`T n → ∞`, there exist dictionary sizes `M n ≥ 3` with `log (M n) / n → 0`, measurable
`[0, 1]`-valued dictionaries `f n`, and probability distributions `P n` on `X × ↥(Set.Icc 0 1)`
such that both the lower-bound expression
`aewLowerBoundFactor (M n) * min 1 (T n * log (M n - 1) / n)` and the expected AEW squared-loss
excess risk converge to `1` as `n → ∞`. -/
theorem exists_seq_aew_lower_bound_tendsto_one {X : Type*} [MeasurableSpace X] [Nonempty X]
    {T : ℕ → ℝ} (hT : Filter.Tendsto T Filter.atTop Filter.atTop) :
    ∃ (M : ℕ → ℕ) (hM : ∀ n, 3 ≤ M n) (f : ∀ n, Fin (M n) → X → ℝ)
      (P : ℕ → Measure (X × ↥(Set.Icc (0 : ℝ) 1))) (_ : ∀ n, IsProbabilityMeasure (P n)),
      Filter.Tendsto (fun n ↦ Real.log (M n) / (n : ℝ)) Filter.atTop (nhds 0) ∧
      (∀ n k, Measurable (f n k)) ∧
      (∀ n k x, f n k x ∈ Set.Icc (0 : ℝ) 1) ∧
      Filter.Tendsto
        (fun n ↦ aewLowerBoundFactor (M n) * min 1 (T n * Real.log ((M n : ℝ) - 1) / (n : ℝ)))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun n ↦
          (∫ S, expectedRisk (P n) sqLoss (aewEstimator sqLoss (T n) (f n) S)
              ∂sampleLaw (P n) n) -
            (Finset.univ : Finset (Fin (M n))).inf'
              ⟨⟨0, by have := hM n; omega⟩, Finset.mem_univ _⟩
              (fun j ↦ expectedRisk (P n) sqLoss (f n j)))
        Filter.atTop (nhds 1) := by
  let u : ℕ → ℝ := fun n ↦ max ((n : ℝ) / T n) (Real.sqrt n)
  let M : ℕ → ℕ := fun n ↦ max 3 (Nat.ceil (Real.exp (u n)) + 1)
  have hM (n : ℕ) : 3 ≤ M n := le_max_left 3 _
  have hM_eq_of_ge_one {n : ℕ} (hn : 1 ≤ n) : M n = Nat.ceil (Real.exp (u n)) + 1 := by
    have hn_cast : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn_cast
    have hu_pos : 0 < u n := lt_of_lt_of_le zero_lt_one (le_trans hsqrt_ge (le_max_right _ _))
    have hexp_gt : (1 : ℝ) < Real.exp (u n) := Real.one_lt_exp_iff.mpr hu_pos
    have hceil_ge : 2 ≤ Nat.ceil (Real.exp (u n)) := by
      exact_mod_cast (Nat.lt_ceil.mpr (by exact_mod_cast hexp_gt : ((1 : ℕ) : ℝ) < Real.exp (u n)))
    exact max_eq_right (by omega)
  have hsqrt_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt n) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 0 b ^ 2)] with n hn
    calc
      b ≤ max 0 b := le_max_right 0 b
      _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hn
  have hM_atTop : Filter.Tendsto M Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [(Real.tendsto_exp_atTop.comp hsqrt_atTop).eventually_ge_atTop (b : ℝ)]
      with n hn
    dsimp only [Function.comp_apply] at hn
    have h1 : Real.exp (Real.sqrt n) ≤ Real.exp (u n) :=
      Real.exp_le_exp.mpr (le_max_right _ _)
    have h2 : Real.exp (u n) ≤ (Nat.ceil (Real.exp (u n)) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (Real.exp (u n)) : ℝ) ≤ (M n : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 3 _)
    exact Nat.cast_le (α := ℝ) |>.mp (by linarith)
  have hlog_zero : Filter.Tendsto (fun n ↦ Real.log (M n) / (n : ℝ)) Filter.atTop (nhds 0) := by
    set upper : ℕ → ℝ := fun n ↦ Real.log 3 * (n : ℝ)⁻¹ + (T n)⁻¹ + (Real.sqrt (n : ℝ))⁻¹
    have hupper : Filter.Tendsto upper Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.log 3 * (n : ℝ)⁻¹) Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, mul_zero] using
          (tendsto_const_nhds (x := Real.log 3)).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have h2 : Filter.Tendsto (fun n ↦ (T n)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hT
      have h3 : Filter.Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt_atTop
      simpa only [add_zero] using (h1.add h2).add h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n _
      have hMn1 : (1 : ℝ) ≤ (M n : ℝ) := by
        have : (3 : ℝ) ≤ (M n : ℝ) := Nat.ofNat_le_cast.mpr (hM n)
        linarith
      exact div_nonneg (Real.log_nonneg hMn1) (Nat.cast_nonneg n)
    · filter_upwards [Filter.eventually_ge_atTop 1, hT.eventually_gt_atTop 0] with n hn1 hTn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hu_nonneg : 0 ≤ u n := le_trans hsqrt_pos.le (le_max_right _ _)
      have hexp_ge_one : (1 : ℝ) ≤ Real.exp (u n) := Real.one_le_exp hu_nonneg
      have hM_le : (M n : ℝ) ≤ 3 * Real.exp (u n) := by
        rw [hM_eq_of_ge_one hn1]
        have hceil : (Nat.ceil (Real.exp (u n)) : ℝ) ≤ Real.exp (u n) + 1 :=
          (Nat.ceil_lt_add_one (Real.exp_nonneg _)).le
        push_cast
        linarith
      have hMn_pos : (0 : ℝ) < (M n : ℝ) := by
        have : (3 : ℝ) ≤ (M n : ℝ) := Nat.ofNat_le_cast.mpr (hM n)
        linarith
      have hlog_le : Real.log (M n) ≤ Real.log 3 + u n := by
        calc
          Real.log (M n) ≤ Real.log (3 * Real.exp (u n)) := Real.log_le_log hMn_pos hM_le
          _ = Real.log 3 + Real.log (Real.exp (u n)) :=
            Real.log_mul (by norm_num) (Real.exp_pos _).ne'
          _ = Real.log 3 + u n := by rw [Real.log_exp]
      have hu_le : u n ≤ (n : ℝ) / T n + Real.sqrt n :=
        max_le_iff.mpr
          ⟨le_add_of_nonneg_right hsqrt_pos.le, le_add_of_nonneg_left (div_nonneg hn_pos.le hTn.le)⟩
      have hdiv_eq :
          (Real.log 3 + ((n : ℝ) / T n + Real.sqrt n)) / (n : ℝ) = upper n := by
        have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        simp only [upper]
        field_simp [hn_pos.ne', hTn.ne', hsqrt_pos.ne']
        nlinarith [hsq]
      calc
        Real.log (M n) / (n : ℝ)
          ≤ (Real.log 3 + ((n : ℝ) / T n + Real.sqrt n)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hn_pos.le
        _ = upper n := hdiv_eq
  have hlb_tendsto :
      Filter.Tendsto
        (fun n ↦ aewLowerBoundFactor (M n) * min 1 (T n * Real.log ((M n : ℝ) - 1) / (n : ℝ)))
        Filter.atTop (nhds 1) := by
    have hγ : Filter.Tendsto (fun n ↦ aewLowerBoundFactor (M n)) Filter.atTop (nhds 1) :=
      tendsto_aewLowerBoundFactor_atTop.comp hM_atTop
    refine hγ.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hT.eventually_gt_atTop 0] with n hn1 hTn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub_ge : Real.exp ((n : ℝ) / T n) ≤ (M n : ℝ) - 1 := by
      rw [hM_eq_of_ge_one hn1]
      push_cast
      rw [add_sub_cancel_right]
      exact le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) (Nat.le_ceil _)
    have hlog_ge : (n : ℝ) / T n ≤ Real.log ((M n : ℝ) - 1) := by
      calc
        (n : ℝ) / T n = Real.log (Real.exp ((n : ℝ) / T n)) := (Real.log_exp _).symm
        _ ≤ Real.log ((M n : ℝ) - 1) := Real.log_le_log (Real.exp_pos _) hsub_ge
    have hquot_ge : 1 ≤ T n * Real.log ((M n : ℝ) - 1) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos, one_mul]
      calc
        (n : ℝ) = T n * ((n : ℝ) / T n) := by field_simp [hTn.ne']
        _ ≤ T n * Real.log ((M n : ℝ) - 1) := mul_le_mul_of_nonneg_left hlog_ge hTn.le
    rw [min_eq_left hquot_ge, mul_one]
  obtain ⟨f, P, hP, hf_meas, hf_mem, hexcess_all⟩ :=
    exists_seq_dict_prob_aew_excess_risk_ge (X := X) (M := M) T (fun n ↦ by have := hM n; omega)
  refine ⟨M, hM, f, P, hP, hlog_zero, hf_meas, hf_mem, hlb_tendsto, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1, hT.eventually_gt_atTop 0] with n hn1 hTn
    have hexcess := hexcess_all n hn1 hTn
    linarith
  · filter_upwards with n
    have hPn : IsProbabilityMeasure (P n) := hP n
    exact integral_expectedRisk_aewEstimator_sub_inf'_le_one (P n) (by have := hM n; omega) n
      (T n) (hf_meas n) (hf_mem n)

/-! ### 4. Suboptimality for super-high temperatures -/

/-- For every `c₂ > 0`, sample size `n ≥ 2`, and temperature `T ≥ c₂ * √n / log n`, there exist a
dictionary size `M ≥ 1` bounded by `n ^ (1 / c₂) + 2`, a dictionary `f` of `M` measurable
`[0, 1]`-valued predictors, and a probability distribution `P` on `X × ↥(Set.Icc 0 1)` under which
the AEW squared-loss excess risk is at least `1 / (4 * √n)` with `sampleLaw P n`-probability
one. -/
theorem exists_dict_prob_aew_suboptimal_super_high_temp {X : Type*} [MeasurableSpace X]
    [Nonempty X] {c₂ : ℝ} (hc₂ : 0 < c₂) {n : ℕ} (hn : 2 ≤ n) {T : ℝ}
    (hT : c₂ * Real.sqrt n / Real.log n ≤ T) :
    ∃ (M : ℕ) (hM : 1 ≤ M) (f : Fin M → X → ℝ)
      (P : Measure (X × ↥(Set.Icc (0 : ℝ) 1))) (_ : IsProbabilityMeasure P),
      (M : ℝ) ≤ (n : ℝ) ^ (1 / c₂) + 2 ∧
      (∀ k, Measurable (f k)) ∧
      (∀ k x, f k x ∈ Set.Icc (0 : ℝ) 1) ∧
      sampleLaw P n
        {S | (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
            (fun j ↦ expectedRisk P sqLoss (f j)) + 1 / (4 * Real.sqrt n) ≤
          expectedRisk P sqLoss (aewEstimator sqLoss T f S)} = 1 := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_ge_one : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by linarith)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT
  let m : ℕ := Nat.ceil (Real.exp (Real.sqrt n / T))
  let M : ℕ := m + 1
  have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hM2 : 2 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hM_le : (M : ℝ) ≤ (n : ℝ) ^ (1 / c₂) + 2 := by
    have hc2_le : c₂ * Real.sqrt n ≤ T * Real.log n := (div_le_iff₀ hlog_pos).mp hT
    have hdiv_le : Real.sqrt n / T ≤ Real.log n / c₂ := by
      rw [div_le_div_iff₀ hT_pos hc₂]
      linarith
    have hexp_le : Real.exp (Real.sqrt n / T) ≤ (n : ℝ) ^ (1 / c₂) := by
      rw [Real.rpow_def_of_pos hn_pos (1 / c₂)]
      refine Real.exp_le_exp.mpr ?_
      linarith [show Real.log n * (1 / c₂) = Real.log n / c₂ by ring]
    have hm_le : (m : ℝ) ≤ Real.exp (Real.sqrt n / T) + 1 :=
      (Nat.ceil_lt_add_one (Real.exp_nonneg _)).le
    have hM_eq : (M : ℝ) = (m : ℝ) + 1 := by simp [M]
    linarith
  set a : ℝ := Real.sqrt (1 / Real.sqrt n)
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ?_⟩
    exact (div_le_one hsqrt_pos).mpr hsqrt_ge_one
  have ha_sq : a ^ 2 = 1 / Real.sqrt n := Real.sq_sqrt (by positivity)
  obtain ⟨f, P, hP, S₀, hf_meas, hf_mem, hlaw, hinf, hrisk_S0, _⟩ :=
    exists_dirac_dict_sqLoss (X := X) T (by omega : 1 ≤ n) hM2 ha_mem
  set E : ℝ := Real.exp (-(n : ℝ) * a ^ 2 / T)
  have hE_eq : E = Real.exp (-Real.sqrt n / T) := by
    simp only [E, ha_sq]
    congr 1
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    field_simp [hsqrt_pos.ne', hT_pos.ne']
    linarith
  have hME_ge_one : 1 ≤ ((M : ℝ) - 1) * E := by
    have hM_sub : (M : ℝ) - 1 = (m : ℝ) := by simp [M]
    have hm_ge : Real.exp (Real.sqrt n / T) ≤ (m : ℝ) := Nat.le_ceil _
    rw [hM_sub, hE_eq]
    calc
      (1 : ℝ) = Real.exp (Real.sqrt n / T + (-Real.sqrt n / T)) := by
        have : Real.sqrt n / T + (-Real.sqrt n / T) = 0 := by ring
        rw [this, Real.exp_zero]
      _ = Real.exp (Real.sqrt n / T) * Real.exp (-Real.sqrt n / T) := Real.exp_add _ _
      _ ≤ (m : ℝ) * Real.exp (-Real.sqrt n / T) :=
        mul_le_mul_of_nonneg_right hm_ge (Real.exp_nonneg _)
  have hfrac_ge : (1 / 2 : ℝ) ≤ ((M : ℝ) - 1) * E / (1 + ((M : ℝ) - 1) * E) := by
    have h := div_one_add_le_div_one_add zero_le_one hME_ge_one
    norm_num at h
    exact h
  have hsq_ge : (1 / 4 : ℝ) ≤ (((M : ℝ) - 1) * E / (1 + ((M : ℝ) - 1) * E)) ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hfrac_ge 2
    norm_num at h
    exact h
  have hbound_S0 :
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM1⟩, Finset.mem_univ _⟩
          (fun j ↦ expectedRisk P sqLoss (f j)) + 1 / (4 * Real.sqrt n) ≤
        expectedRisk P sqLoss (aewEstimator sqLoss T f S₀) := by
    rw [hinf, zero_add, hrisk_S0, ha_sq]
    calc
      1 / (4 * Real.sqrt n) = (1 / Real.sqrt n) * (1 / 4 : ℝ) := by ring
      _ ≤ (1 / Real.sqrt n) * (((M : ℝ) - 1) * E / (1 + ((M : ℝ) - 1) * E)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_ge (by positivity)
  refine ⟨M, hM1, f, P, hP, hM_le, hf_meas, hf_mem, ?_⟩
  rw [hlaw]
  exact Measure.dirac_apply_of_mem hbound_S0

end Papers.arxiv_2607_02247
