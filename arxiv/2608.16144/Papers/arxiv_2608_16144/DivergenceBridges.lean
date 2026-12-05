module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Fu, Jiange Li, "Central limit theorem
   in Rényi divergence for lattice random variables", arXiv:2608.16144,
   https://arxiv.org/abs/2608.16144. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_16144/README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.InformationTheory.Renyi.Monotonicity
public import Papers.arxiv_2608_16144.Basic

/-!
# Rényi Divergence Bridges, Subcritical Order Equivalence, and Relative Tsallis Entropy

This module connects `InformationTheory.renyiDiv` and `InformationTheory.maxDiv` against the
quantized Gaussian measure $Z_n$ to the lattice functionals $A_{n,\alpha}$ and $\Gamma_n$, and
formalizes the Section 2.1 comparisons with relative Tsallis entropy $T_\alpha$ from Zhen Fu and
Jiange Li, *"Central limit theorem in Rényi divergence for lattice random variables"*
(`arXiv:2608.16144`):

## Main declarations

* `Papers.arxiv_2608_16144.latticeLaw_absolutelyContinuous_quantizedGaussianMeasure`: absolute
  continuity of any matching-lattice law with respect to $Z_n$.
* `Papers.arxiv_2608_16144.renyiDiv_lt_top_iff_summable`,
  `Papers.arxiv_2608_16144.renyiDiv_eq_ofReal_log_latticeRenyiSumA`,
* `Papers.arxiv_2608_16144.renyiDiv_normalizedSumLaw_eq`: exact evaluation of
  $D_\alpha(S_n \Vert Z_n)$ for $\alpha > 1$ via $A_{n,\alpha}$ and $Q_n$.
* `Papers.arxiv_2608_16144.maxDiv_lattice_le_ofReal_iff`,
  `Papers.arxiv_2608_16144.maxDiv_lattice_eq_ofReal_log_supRatio`: domination and exact
  evaluation of $D_\infty(\nu \Vert Z_n)$ via $\Gamma_n(\nu)$ and $Q_n$.
* `Papers.arxiv_2608_16144.renyiDiv_ofReal_subcritical_equiv`: repaired subcritical Rényi
  order equivalence for $0 < \alpha < \beta < 1$.
* `Papers.arxiv_2608_16144.tsallisRelEntropy`,
  `Papers.arxiv_2608_16144.renyiDiv_le_tsallisRelEntropy`,
  `Papers.arxiv_2608_16144.tsallisRelEntropy_le_renyiDiv`,
  `Papers.arxiv_2608_16144.tendsto_tsallisRelEntropy_zero_iff`: relative Tsallis entropy
  $T_\alpha$, comparison inequalities, and equivalence of convergence to zero for $\alpha > 0$.

## Source correspondence

* Section 1.3 (`sec:1.3`) and Section 2.1 (`sec:2.1`) of
  `Renyi_CLT.tex` (`arXiv:2608.16144`).

## Formalization Notes

* Section 2.1 (`Renyi_CLT.tex` line 608 of `arXiv:2608.16144`): states the lower-bound factor
  `((α / (1 - α)) * ((1 - β) / (1 - α)))`, which fails when `1 - α < β < 1`;
  `renyiDiv_ofReal_subcritical_equiv` proves the sharp bound with `((α / (1 - α)) * ((1 - β) / β))`.
* Section 2.1 (`Renyi_CLT.tex` line 630 of `arXiv:2608.16144`): states `D_α ≤ T_α` for all orders
  after defining `T_0, T_1, T_∞`, whereas `T_α ≤ D_α` holds for `0 ≤ α ≤ 1` (proved in
  `tsallisRelEntropy_le_renyiDiv`; counterexample for `α = 1/2` in `ErrataCounterexamples.lean`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_16144

/-! ### 1. Bridges between `renyiDiv` / `maxDiv` and `A_{n,α}` / `Γ_n` -/

/-- Any lattice law `ν` on `(n * a / √n) + ℤ * δ_n` is absolutely continuous with respect to
`quantizedGaussianMeasure a h n`. -/
theorem latticeLaw_absolutelyContinuous_quantizedGaussianMeasure {ν : Measure ℝ} {a h : ℝ}
    (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (hν : IsLatticeLaw ν ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n)) :
    ν ≪ quantizedGaussianMeasure a h n := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hZs ↦ ?_
  have hs_sub : s ⊆ (Set.range (latticePoint a h n))ᶜ := by
    rintro x hxs ⟨k, rfl⟩
    have hle : quantizedGaussianMeasure a h n {latticePoint a h n k} ≤
        quantizedGaussianMeasure a h n s := measure_mono (Set.singleton_subset_iff.mpr hxs)
    rw [hZs, nonpos_iff_eq_zero] at hle
    exact quantizedGaussianMeasure_singleton_ne_zero hh hn k hle
  have hrange_eq : (Set.range fun k : ℤ ↦
      ((n : ℝ) * a / Real.sqrt n) + (k : ℝ) * latticeSpanN h n) =
      Set.range (latticePoint a h n) := by
    ext x; simp [latticePoint_eq_add]
  refine measure_mono_null hs_sub ?_
  rw [← hrange_eq]
  exact ((isLatticeLaw_iff _ _ _).mp hν).2

private lemma quantizedGaussianMeasure_tsum_singleton {a h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂quantizedGaussianMeasure a h n =
      ∑' k : ℤ, f (latticePoint a h n k) *
        quantizedGaussianMeasure a h n {latticePoint a h n k} := by
  have : IsProbabilityMeasure (quantizedGaussianMeasure a h n) :=
    isProbabilityMeasure_quantizedGaussianMeasure hh hn
  have hZ : IsLatticeLaw (quantizedGaussianMeasure a h n)
      ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n) :=
    isLatticeLaw_quantizedGaussianMeasure hh hn
  let g : ℤ → ℝ := latticePoint a h n
  have hinj : Function.Injective g := latticePoint_injective hh hn
  have hdisj : Pairwise fun k₁ k₂ ↦ Disjoint ({g k₁} : Set ℝ) ({g k₂} : Set ℝ) :=
    fun _ _ hne ↦ Set.disjoint_singleton.mpr (hinj.ne hne)
  have hr_meas : MeasurableSet (Set.range g) := (Set.countable_range g).measurableSet
  have hrange_eq : (Set.range fun k : ℤ ↦
      ((n : ℝ) * a / Real.sqrt n) + (k : ℝ) * latticeSpanN h n) =
      Set.range g := by
    ext x; simp [g, latticePoint_eq_add]
  have hnull : quantizedGaussianMeasure a h n (Set.range g)ᶜ = 0 := by
    rw [← hrange_eq]; exact ((isLatticeLaw_iff _ _ _).mp hZ).2
  have hcompl : ∫⁻ x in (Set.range g)ᶜ, f x ∂quantizedGaussianMeasure a h n = 0 := by
    simp [Measure.restrict_eq_zero.mpr hnull]
  have hadd := lintegral_add_compl f hr_meas (μ := quantizedGaussianMeasure a h n)
  rw [hcompl, add_zero] at hadd
  rw [← hadd, Set.range_eq_iUnion,
    lintegral_iUnion (fun _ ↦ measurableSet_singleton _) hdisj]
  exact tsum_congr fun k ↦ by rw [lintegral_singleton]

private lemma hellingerIntegral_lattice_quantized {ν : Measure ℝ} [IsFiniteMeasure ν]
    {a h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (hν : IsLatticeLaw ν ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n))
    {α : ℝ} (hα : 0 < α) :
    hellingerIntegral α ν (quantizedGaussianMeasure a h n) =
      ENNReal.ofReal (quantizedGaussianMassSum a h n) ^ (α - 1) *
        ∑' k : ℤ, ENNReal.ofReal
          ((ν.real {latticePoint a h n k}) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1)) := by
  have : IsProbabilityMeasure (quantizedGaussianMeasure a h n) :=
    isProbabilityMeasure_quantizedGaussianMeasure hh hn
  have hνZ := latticeLaw_absolutelyContinuous_quantizedGaussianMeasure hh hn hν
  rw [hellingerIntegral_of_pos_of_ac hα hνZ, quantizedGaussianMeasure_tsum_singleton hh hn]
  have hQ_pos : 0 < quantizedGaussianMassSum a h n := quantizedGaussianMassSum_pos hh hn
  have hQ_ne0 : ENNReal.ofReal (quantizedGaussianMassSum a h n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hQ_pos).ne'
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hZk_ne0 := quantizedGaussianMeasure_singleton_ne_zero (a := a) hh hn k
  have hZk_top : quantizedGaussianMeasure a h n {latticePoint a h n k} ≠ ⊤ := measure_ne_top _ _
  have hqk_pos : 0 < quantizedGaussianWeight a h n k := quantizedGaussianWeight_pos hh hn k
  have hν_eq : ν {latticePoint a h n k} = ENNReal.ofReal (ν.real {latticePoint a h n k}) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hqQ_pos : 0 < quantizedGaussianWeight a h n k / quantizedGaussianMassSum a h n :=
    div_pos hqk_pos hQ_pos
  have hpq_nn : 0 ≤ ν.real {latticePoint a h n k} /
      (quantizedGaussianWeight a h n k / quantizedGaussianMassSum a h n) :=
    div_nonneg measureReal_nonneg hqQ_pos.le
  rw [Measure.rnDeriv_eq_measure_singleton_div hZk_ne0 hZk_top,
    quantizedGaussianMeasure_singleton hh hn k, hν_eq,
    ← ENNReal.ofReal_div_of_pos hqQ_pos,
    ENNReal.ofReal_rpow_of_nonneg hpq_nn hα.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hpq_nn _),
    ENNReal.ofReal_rpow_of_pos hQ_pos,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hQ_pos.le _)]
  congr 1
  rw [Real.div_rpow measureReal_nonneg hqQ_pos.le, Real.div_rpow hqk_pos.le hQ_pos.le]
  have hq_simp : (quantizedGaussianWeight a h n k) ^ α =
      (quantizedGaussianWeight a h n k) ^ (α - 1) * quantizedGaussianWeight a h n k := by
    conv_lhs => rw [show α = (α - 1) + 1 by ring]
    rw [Real.rpow_add hqk_pos, Real.rpow_one]
  have hQ_simp : (quantizedGaussianMassSum a h n) ^ α =
      (quantizedGaussianMassSum a h n) ^ (α - 1) * quantizedGaussianMassSum a h n := by
    conv_lhs => rw [show α = (α - 1) + 1 by ring]
    rw [Real.rpow_add hQ_pos, Real.rpow_one]
  rw [hq_simp, hQ_simp]
  field_simp [(Real.rpow_pos_of_pos hqk_pos (α - 1)).ne',
    (Real.rpow_pos_of_pos hQ_pos (α - 1)).ne', hqk_pos.ne', hQ_pos.ne']

/-- Characterization of finiteness of `D_α(ν || Z_n)` for `1 < α` via summability of
`k ↦ (ν.real {x_{n,k}})^α / q_{n,k}^{α-1}`. -/
theorem renyiDiv_lt_top_iff_summable {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {a h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (hν : IsLatticeLaw ν ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n))
    {α : ℝ} (hα : 1 < α) :
    renyiDiv (ENNReal.ofReal α) ν (quantizedGaussianMeasure a h n) < ⊤ ↔
      Summable fun k : ℤ ↦
        (ν.real {latticePoint a h n k}) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1) := by
  have : IsProbabilityMeasure (quantizedGaussianMeasure a h n) :=
    isProbabilityMeasure_quantizedGaussianMeasure hh hn
  have hQ_pos : 0 < quantizedGaussianMassSum a h n := quantizedGaussianMassSum_pos hh hn
  have hH_eq := hellingerIntegral_lattice_quantized hh hn hν (zero_lt_one.trans hα)
  have hlt_iff : hellingerIntegral α ν (quantizedGaussianMeasure a h n) < ⊤ ↔
      Summable fun k : ℤ ↦
        (ν.real {latticePoint a h n k}) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1) := by
    rw [hH_eq]
    have hQp : (0 : ℝ≥0∞) < ENNReal.ofReal (quantizedGaussianMassSum a h n) ^ (α - 1) :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hQ_pos) ENNReal.ofReal_ne_top
    have hQt : ENNReal.ofReal (quantizedGaussianMassSum a h n) ^ (α - 1) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (sub_pos.mpr hα).le ENNReal.ofReal_ne_top
    rw [ENNReal.mul_lt_top_iff]
    constructor
    · rintro (⟨-, h2⟩ | h0 | h0)
      · have hne : (∑' k : ℤ, ENNReal.ofReal
            ((ν.real {latticePoint a h n k}) ^ α /
              (quantizedGaussianWeight a h n k) ^ (α - 1))) ≠ ⊤ := h2.ne
        exact (ENNReal.summable_toReal hne).congr fun k ↦ ENNReal.toReal_ofReal
          (div_nonneg (Real.rpow_nonneg measureReal_nonneg _)
            (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn k) _).le)
      · exact False.elim (hQp.ne' h0)
      · exact summable_zero.congr fun k ↦ (by
          have hk0 : ENNReal.ofReal ((ν.real {latticePoint a h n k}) ^ α /
              (quantizedGaussianWeight a h n k) ^ (α - 1)) = 0 :=
            tsum_eq_zero_iff.mp h0 k
          exact (ENNReal.toReal_eq_zero_iff _).mpr (Or.inl hk0) |>.symm.trans
            (ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg measureReal_nonneg _)
              (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn k) _).le)))
    · intro hs
      left
      refine ⟨hQt, ?_⟩
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ div_nonneg (Real.rpow_nonneg measureReal_nonneg _)
          (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn k) _).le) hs]
      exact ENNReal.ofReal_lt_top
  rw [← hlt_iff, renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne']
  have h1_le := one_le_hellingerIntegral (μ := ν) (ν := quantizedGaussianMeasure a h n) hα
  have hα_pos : 0 < (α - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hα)
  constructor
  · intro hD
    by_contra hH
    rw [top_le_iff.mp (not_lt.mp hH)] at hD
    simp [ENNReal.log_top, EReal.coe_mul_top_of_pos hα_pos] at hD
  · intro hH
    rw [ENNReal.log_pos_real (zero_lt_one.trans_le h1_le).ne' hH.ne, ← EReal.coe_mul,
      EReal.real_coe_toENNReal]
    exact ENNReal.ofReal_lt_top

/-- Exact formula `D_α(ν || Z_n) = ENNReal.ofReal ((α - 1)⁻¹ * log A_{n,α}(ν) + log Q_n)` when
`1 < α` and `renyiDiv (ENNReal.ofReal α) ν Z_n < ⊤`. -/
theorem renyiDiv_eq_ofReal_log_latticeRenyiSumA {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {a h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (hν : IsLatticeLaw ν ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n))
    {α : ℝ} (hα : 1 < α)
    (hs : Summable fun k : ℤ ↦
      (ν.real {latticePoint a h n k}) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1)) :
    renyiDiv (ENNReal.ofReal α) ν (quantizedGaussianMeasure a h n) =
      ENNReal.ofReal ((α - 1)⁻¹ * Real.log (latticeRenyiSumA ν a h n α) +
        Real.log (quantizedGaussianMassSum a h n)) := by
  have : IsProbabilityMeasure (quantizedGaussianMeasure a h n) :=
    isProbabilityMeasure_quantizedGaussianMeasure hh hn
  have hQ_pos : 0 < quantizedGaussianMassSum a h n := quantizedGaussianMassSum_pos hh hn
  have hH_eq := hellingerIntegral_lattice_quantized hh hn hν (zero_lt_one.trans hα)
  have hsum_ofReal : (∑' k : ℤ, ENNReal.ofReal
      ((ν.real {latticePoint a h n k}) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1))) =
      ENNReal.ofReal (latticeRenyiSumA ν a h n α) := by
    rw [latticeRenyiSumA_def, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ div_nonneg
      (Real.rpow_nonneg measureReal_nonneg _)
      (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn k) _).le) hs]
  have hH_ofReal : hellingerIntegral α ν (quantizedGaussianMeasure a h n) =
      ENNReal.ofReal (quantizedGaussianMassSum a h n ^ (α - 1) * latticeRenyiSumA ν a h n α) := by
    rw [hH_eq, hsum_ofReal, ENNReal.ofReal_rpow_of_pos hQ_pos,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hQ_pos.le _)]
  have h1_le := one_le_hellingerIntegral (μ := ν) (ν := quantizedGaussianMeasure a h n) hα
  rw [hH_ofReal] at h1_le
  have hprod_ge1 : 1 ≤ quantizedGaussianMassSum a h n ^ (α - 1) * latticeRenyiSumA ν a h n α := by
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hQ_pos.le _) ?_)).mp
      (by simpa using h1_le)
    rw [latticeRenyiSumA_def]
    exact tsum_nonneg fun k ↦ div_nonneg (Real.rpow_nonneg measureReal_nonneg _)
      (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn k) _).le
  have hprod_pos : 0 < quantizedGaussianMassSum a h n ^ (α - 1) * latticeRenyiSumA ν a h n α :=
    lt_of_lt_of_le zero_lt_one hprod_ge1
  have hA_pos : 0 < latticeRenyiSumA ν a h n α :=
    pos_of_mul_pos_right hprod_pos (Real.rpow_pos_of_pos hQ_pos _).le
  rw [renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne', hH_ofReal,
    ENNReal.log_ofReal_of_pos hprod_pos, ← EReal.coe_mul, EReal.real_coe_toENNReal,
    Real.log_mul (Real.rpow_pos_of_pos hQ_pos _).ne' hA_pos.ne', Real.log_rpow hQ_pos]
  congr 1
  field_simp [(sub_pos.mpr hα).ne']
  ring

/-- `latticeRenyiSumA` positivity when `renyiDiv < ⊤`. -/
theorem latticeRenyiSumA_pos_of_summable {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {a h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (hν : IsLatticeLaw ν ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n))
    {α : ℝ} (hα : 1 < α)
    (hs : Summable fun k : ℤ ↦
      (ν.real {latticePoint a h n k}) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1)) :
    0 < latticeRenyiSumA ν a h n α := by
  have : IsProbabilityMeasure (quantizedGaussianMeasure a h n) :=
    isProbabilityMeasure_quantizedGaussianMeasure hh hn
  have h1_le := one_le_hellingerIntegral (μ := ν) (ν := quantizedGaussianMeasure a h n) hα
  have hH := hellingerIntegral_lattice_quantized hh hn hν (zero_lt_one.trans hα)
  rw [latticeRenyiSumA_def, ← ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ div_nonneg
    (Real.rpow_nonneg measureReal_nonneg _)
    (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn k) _).le)]
  refine ENNReal.toReal_pos ?_ ENNReal.ofReal_ne_top
  intro h0
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ div_nonneg
    (Real.rpow_nonneg measureReal_nonneg _)
    (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn k) _).le) hs] at h0
  rw [h0, mul_zero] at hH
  rw [hH] at h1_le
  exact (zero_lt_one.trans_le h1_le).ne' rfl

/-- Measure-domination characterization `D_∞(ν || Z_n) ≤ c` via `ν.real {x_{n,k}} / q_{n,k}`. -/
theorem maxDiv_lattice_le_ofReal_iff {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {a h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (hν : IsLatticeLaw ν ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n))
    {c : ℝ} (hc : 0 ≤ c) :
    maxDiv ν (quantizedGaussianMeasure a h n) ≤ ENNReal.ofReal c ↔
      ∀ k : ℤ, ν.real {latticePoint a h n k} / quantizedGaussianWeight a h n k ≤
        Real.exp c / quantizedGaussianMassSum a h n := by
  have : IsProbabilityMeasure (quantizedGaussianMeasure a h n) :=
    isProbabilityMeasure_quantizedGaussianMeasure hh hn
  have hQ_pos : 0 < quantizedGaussianMassSum a h n := quantizedGaussianMassSum_pos hh hn
  rw [maxDiv_le_ofReal_iff hc]
  constructor
  · intro hdom k
    have hsing := hdom {latticePoint a h n k}
    rw [smul_apply, smul_eq_mul, quantizedGaussianMeasure_singleton hh hn k,
      ← ENNReal.ofReal_mul (Real.exp_pos c).le] at hsing
    have hν_sing : ν {latticePoint a h n k} = ENNReal.ofReal (ν.real {latticePoint a h n k}) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hν_sing, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos c).le
      (div_nonneg (quantizedGaussianWeight_pos hh hn k).le hQ_pos.le))] at hsing
    rw [← mul_div_assoc] at hsing
    exact (div_le_div_iff₀ (quantizedGaussianWeight_pos hh hn k) hQ_pos).mpr
      (by linarith [(le_div_iff₀ hQ_pos).mp hsing])
  · intro hbd
    rw [Measure.le_iff]
    intro s hs
    let R : Set ℝ := Set.range (latticePoint a h n)
    have hR_meas : MeasurableSet R := (Set.countable_range _).measurableSet
    have hdisj : Pairwise fun k₁ k₂ ↦ Disjoint ({latticePoint a h n k₁} : Set ℝ)
        ({latticePoint a h n k₂} : Set ℝ) :=
      fun _ _ hne ↦ Set.disjoint_singleton.mpr ((latticePoint_injective hh hn).ne hne)
    have hrange_eq : (Set.range fun k : ℤ ↦
        ((n : ℝ) * a / Real.sqrt n) + (k : ℝ) * latticeSpanN h n) = R := by
      ext x; simp [R, latticePoint_eq_add]
    have hνR : ν (s ∩ Rᶜ) = 0 := by
      refine measure_mono_null Set.inter_subset_right ?_
      rw [← hrange_eq]; exact ((isLatticeLaw_iff _ _ _).mp hν).2
    have hZR : quantizedGaussianMeasure a h n (s ∩ Rᶜ) = 0 := by
      refine measure_mono_null Set.inter_subset_right ?_
      rw [← hrange_eq]
      exact ((isLatticeLaw_iff _ _ _).mp (isLatticeLaw_quantizedGaussianMeasure hh hn)).2
    have hsplit_ν : ν s = ν (s ∩ R) := by
      rw [← measure_inter_add_sdiff s hR_meas, Set.sdiff_eq, hνR, add_zero]
    have hsplit_Z : quantizedGaussianMeasure a h n s = quantizedGaussianMeasure a h n (s ∩ R) := by
      rw [← measure_inter_add_sdiff s hR_meas, Set.sdiff_eq, hZR, add_zero]
    rw [hsplit_ν, smul_apply, smul_eq_mul, hsplit_Z]
    have hs_union : s ∩ R = ⋃ k : ℤ, s ∩ {latticePoint a h n k} := by
      ext x
      simp only [R, Set.mem_inter_iff, Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff]
      exact ⟨fun ⟨hxs, k, hk⟩ ↦ ⟨k, hxs, hk.symm⟩, fun ⟨k, hxs, hk⟩ ↦ ⟨hxs, k, hk.symm⟩⟩
    have hdisj_s : Pairwise fun k₁ k₂ ↦ Disjoint (s ∩ {latticePoint a h n k₁})
        (s ∩ {latticePoint a h n k₂}) :=
      fun _ _ hne ↦ (hdisj hne).mono Set.inter_subset_right Set.inter_subset_right
    rw [hs_union, measure_iUnion hdisj_s (fun _ ↦ hs.inter (measurableSet_singleton _)),
      measure_iUnion hdisj_s (fun _ ↦ hs.inter (measurableSet_singleton _)),
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ ?_
    by_cases hkx : latticePoint a h n k ∈ s
    · have hinter : s ∩ {latticePoint a h n k} = {latticePoint a h n k} :=
        Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hkx)
      rw [hinter, quantizedGaussianMeasure_singleton hh hn k,
        ← ENNReal.ofReal_mul (Real.exp_pos c).le,
        show ν {latticePoint a h n k} = ENNReal.ofReal (ν.real {latticePoint a h n k}) by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)],
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos c).le
          (div_nonneg (quantizedGaussianWeight_pos hh hn k).le hQ_pos.le))]
      have hbd_k := (div_le_div_iff₀ (quantizedGaussianWeight_pos hh hn k) hQ_pos).mp (hbd k)
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hQ_pos).mpr hbd_k
    · have hinter : s ∩ {latticePoint a h n k} = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        rintro hxs rfl; exact hkx hxs
      simp [hinter]

/-- Exact evaluation `maxDiv ν Z_n = ENNReal.ofReal (log (latticeSupRatio ν a h n) + log Q_n)`
whenever `k ↦ ν.real {x_{n,k}} / q_{n,k}` is bounded above. -/
theorem maxDiv_lattice_eq_ofReal_log_supRatio {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {a h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (hν : IsLatticeLaw ν ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n))
    (hbdd : BddAbove (Set.range fun k : ℤ ↦
      ν.real {latticePoint a h n k} / quantizedGaussianWeight a h n k)) :
    maxDiv ν (quantizedGaussianMeasure a h n) =
      ENNReal.ofReal (Real.log (latticeSupRatio ν a h n) +
        Real.log (quantizedGaussianMassSum a h n)) := by
  have hQ_pos := quantizedGaussianMassSum_pos (a := a) hh hn
  have hΓ_ge : (quantizedGaussianMassSum a h n)⁻¹ ≤ latticeSupRatio ν a h n := by
    have hsum1 : ∑' k : ℤ, ν.real {latticePoint a h n k} = 1 := by
      have h1 := hν.tsum_measureReal_singleton_eq_one
      simpa only [latticePoint_eq_add] using h1
    have hle : ∀ k : ℤ, ν.real {latticePoint a h n k} ≤
        latticeSupRatio ν a h n * quantizedGaussianWeight a h n k := fun k ↦ by
      have hk := le_ciSup hbdd k
      rw [← latticeSupRatio_def] at hk
      exact (div_le_iff₀ (quantizedGaussianWeight_pos hh hn k)).mp hk
    have hs1 : Summable fun k : ℤ ↦ ν.real {latticePoint a h n k} := by
      simpa only [latticePoint_eq_add] using hν.hasSum_measureReal_singleton.summable
    have hs2 : Summable fun k : ℤ ↦ latticeSupRatio ν a h n * quantizedGaussianWeight a h n k :=
      (summable_quantizedGaussianWeight hh hn).mul_left _
    have hsum_le := hs1.tsum_le_tsum hle hs2
    rw [hsum1, tsum_mul_left, ← quantizedGaussianMassSum_def, mul_comm] at hsum_le
    exact (inv_le_iff_one_le_mul₀' hQ_pos).mpr hsum_le
  have hΓ_pos : 0 < latticeSupRatio ν a h n := lt_of_lt_of_le (inv_pos.mpr hQ_pos) hΓ_ge
  have hprod_ge1 : 1 ≤ latticeSupRatio ν a h n * quantizedGaussianMassSum a h n := by
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀' hQ_pos).mp hΓ_ge
  have hlog_nn : 0 ≤ Real.log (latticeSupRatio ν a h n) +
      Real.log (quantizedGaussianMassSum a h n) := by
    rw [← Real.log_mul hΓ_pos.ne' hQ_pos.ne']
    exact Real.log_nonneg hprod_ge1
  have hle_ofReal : maxDiv ν (quantizedGaussianMeasure a h n) ≤
      ENNReal.ofReal (Real.log (latticeSupRatio ν a h n) +
        Real.log (quantizedGaussianMassSum a h n)) := by
    rw [maxDiv_lattice_le_ofReal_iff hh hn hν hlog_nn,
      ← Real.log_mul hΓ_pos.ne' hQ_pos.ne', Real.exp_log (by positivity),
      mul_div_cancel_right₀ _ hQ_pos.ne', latticeSupRatio_def]
    exact fun k ↦ le_ciSup hbdd k
  have hne_top : maxDiv ν (quantizedGaussianMeasure a h n) ≠ ⊤ :=
    (hle_ofReal.trans_lt ENNReal.ofReal_lt_top).ne
  have htoReal_le : ENNReal.ofReal (Real.log (latticeSupRatio ν a h n) +
      Real.log (quantizedGaussianMassSum a h n)) ≤ maxDiv ν (quantizedGaussianMeasure a h n) := by
    rw [← ENNReal.ofReal_toReal hne_top, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
    have hbd := (maxDiv_lattice_le_ofReal_iff hh hn hν ENNReal.toReal_nonneg).mp (by
      rw [ENNReal.ofReal_toReal hne_top])
    have hsup_le : latticeSupRatio ν a h n ≤
        Real.exp (maxDiv ν (quantizedGaussianMeasure a h n)).toReal /
          quantizedGaussianMassSum a h n := by
      rw [latticeSupRatio_def]
      exact ciSup_le hbd
    have hprod_le : latticeSupRatio ν a h n * quantizedGaussianMassSum a h n ≤
        Real.exp (maxDiv ν (quantizedGaussianMeasure a h n)).toReal :=
      (le_div_iff₀ hQ_pos).mp hsup_le
    rw [← Real.log_mul hΓ_pos.ne' hQ_pos.ne']
    exact (Real.log_le_log (by positivity) hprod_le).trans_eq (Real.log_exp _)
  exact le_antisymm hle_ofReal htoReal_le

/-- Exact evaluation of `renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n) (Z n)` via
`renyiSumA`. -/
theorem renyiDiv_normalizedSumLaw_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) {a h : ℝ} (hlat : IsLatticeLaw μ a h)
    {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 1 < α)
    (hs : Summable fun k : ℤ ↦
      (sumMass P X a h n k) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1)) :
    renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n) =
      ENNReal.ofReal ((α - 1)⁻¹ * Real.log (renyiSumA P X a h n α) +
        Real.log (quantizedGaussianMassSum a h n)) := by
  have : IsProbabilityMeasure (normalizedSumLaw P X n) :=
    isProbabilityMeasure_normalizedSumLaw hX n
  exact renyiDiv_eq_ofReal_log_latticeRenyiSumA hlat.pos_span hn
    (isLatticeLaw_normalizedSumLaw hX h_law hlat hn) hα hs

/-! ### 2. Section 2.1 Rényi Order Equivalence and Relative Tsallis Entropy -/

/-- **Repaired Section 2.1 subcritical Rényi equivalence** (`0 < α < β < 1`):
`(α / (1 - α)) * ((1 - β) / β) * D_β(P || Q) ≤ D_α(P || Q) ≤ D_β(P || Q)`.
(The source equation at L608 printed `(1 - α)` in the second denominator instead of `β`.) -/
theorem renyiDiv_ofReal_subcritical_equiv {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α β : ℝ} (hα₀ : 0 < α) (hαβ : α < β) (hβ₁ : β < 1) :
    ENNReal.ofReal ((α / (1 - α)) * ((1 - β) / β)) *
        renyiDiv (ENNReal.ofReal β) P Q ≤ renyiDiv (ENNReal.ofReal α) P Q ∧
      renyiDiv (ENNReal.ofReal α) P Q ≤ renyiDiv (ENNReal.ofReal β) P Q := by
  have hmono : renyiDiv (ENNReal.ofReal α) P Q ≤ renyiDiv (ENNReal.ofReal β) P Q :=
    renyiDiv_mono (ENNReal.ofReal_le_ofReal hαβ.le)
  refine ⟨?_, hmono⟩
  have hup := renyiDiv_ofReal_le_mul_renyiDiv_ofReal (μ := P) (ν := Q) hα₀ hαβ.le hβ₁
  have h1α : 0 < 1 - α := sub_pos.mpr (hαβ.trans hβ₁)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hβ₀ : 0 < β := hα₀.trans hαβ
  have hmul : ENNReal.ofReal ((α / (1 - α)) * ((1 - β) / β)) *
      ENNReal.ofReal (β * (1 - α) / (α * (1 - β))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    have hid : (α / (1 - α)) * ((1 - β) / β) * (β * (1 - α) / (α * (1 - β))) = 1 := by
      field_simp [hα₀.ne', h1α.ne', hβ₀.ne', h1β.ne']
    rw [hid, ENNReal.ofReal_one]
  calc ENNReal.ofReal ((α / (1 - α)) * ((1 - β) / β)) * renyiDiv (ENNReal.ofReal β) P Q
      ≤ ENNReal.ofReal ((α / (1 - α)) * ((1 - β) / β)) *
          (ENNReal.ofReal (β * (1 - α) / (α * (1 - β))) * renyiDiv (ENNReal.ofReal α) P Q) :=
        mul_le_mul_of_nonneg_left hup zero_le
    _ = renyiDiv (ENNReal.ofReal α) P Q := by rw [← mul_assoc, hmul, one_mul]

/-- **Relative Tsallis entropy** $T_\alpha(\mu \Vert \nu)$ of extended order
$\alpha \in [0, \infty]$, unifying $1 - H_0(\mu \Vert \nu)$ at $\alpha = 0$, Kullback–Leibler
divergence at $\alpha = 1$, $\exp(D_\infty(\mu \Vert \nu)) - 1$ at $\alpha = \infty$, and
$((\alpha - 1)^{-1} (H_\alpha(\mu \Vert \nu) - 1))^+$ for $\alpha \in (0, 1) \cup (1, \infty)$. -/
def tsallisRelEntropy {X : Type*} [MeasurableSpace X] (α : ℝ≥0∞) (μ ν : Measure X) : ℝ≥0∞ :=
  if α = 0 then 1 - hellingerIntegral 0 μ ν
  else if α = 1 then klDiv μ ν
  else if α = ∞ then EReal.exp (maxDiv μ ν : EReal) - 1
  else ((((α.toReal - 1)⁻¹ : ℝ) : EReal) *
    ((hellingerIntegral α.toReal μ ν : EReal) - 1)).toENNReal

/-- Definitional unfolding of `tsallisRelEntropy`. -/
theorem tsallisRelEntropy_def {X : Type*} [MeasurableSpace X]
    (α : ℝ≥0∞) (μ ν : Measure X) :
    tsallisRelEntropy α μ ν =
      if α = 0 then 1 - hellingerIntegral 0 μ ν
      else if α = 1 then klDiv μ ν
      else if α = ∞ then EReal.exp (maxDiv μ ν : EReal) - 1
      else ((((α.toReal - 1)⁻¹ : ℝ) : EReal) *
        ((hellingerIntegral α.toReal μ ν : EReal) - 1)).toENNReal := rfl

/-- At `α = 0`, `tsallisRelEntropy 0 μ ν = 1 - hellingerIntegral 0 μ ν`. -/
@[simp] theorem tsallisRelEntropy_zero {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    tsallisRelEntropy 0 μ ν = 1 - hellingerIntegral 0 μ ν := by simp [tsallisRelEntropy_def]

/-- At `α = 1`, `tsallisRelEntropy 1 μ ν = klDiv μ ν`. -/
@[simp] theorem tsallisRelEntropy_one {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    tsallisRelEntropy 1 μ ν = klDiv μ ν := by simp [tsallisRelEntropy_def]

/-- At `α = ∞`, `tsallisRelEntropy ∞ μ ν = EReal.exp (maxDiv μ ν) - 1`. -/
@[simp] theorem tsallisRelEntropy_top {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    tsallisRelEntropy ∞ μ ν = EReal.exp (maxDiv μ ν : EReal) - 1 := by
  simp [tsallisRelEntropy_def]

/-- For `α ∈ (0, 1) ∪ (1, ∞)`, `T_α(μ || ν) = (α - 1)⁻¹ (exp((α - 1) D_α(μ || ν)) - 1)`. -/
theorem tsallisRelEntropy_of_ne {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ≥0∞} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (hαtop : α ≠ ∞) :
    tsallisRelEntropy α μ ν =
      ((((α.toReal - 1)⁻¹ : ℝ) : EReal) *
        (((EReal.exp (((α.toReal - 1 : ℝ) : EReal) * (renyiDiv α μ ν : EReal)) : ℝ≥0∞) : EReal) -
          1)).toENNReal := by
  rw [tsallisRelEntropy_def, ite_eq_right hα₀, ite_eq_right hα₁, ite_eq_right hαtop,
    exp_mul_renyiDiv hα₀ hα₁ hαtop]

private lemma real_le_exp_sub_one_div {c x : ℝ} (hc : 0 < c) :
    x ≤ c⁻¹ * (Real.exp (c * x) - 1) := by
  have h1 : c * x + 1 ≤ Real.exp (c * x) := Real.add_one_le_exp (c * x)
  calc x = c⁻¹ * (c * x) := by field_simp [hc.ne']
    _ ≤ c⁻¹ * (Real.exp (c * x) - 1) := mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hc).le

private lemma exp_sub_one_div_le_real {r x : ℝ} (hr : 0 < r) :
    r⁻¹ * (1 - Real.exp (-r * x)) ≤ x := by
  have h1 : -r * x + 1 ≤ Real.exp (-r * x) := Real.add_one_le_exp (-r * x)
  calc r⁻¹ * (1 - Real.exp (-r * x)) ≤ r⁻¹ * (r * x) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hr).le
    _ = x := by field_simp [hr.ne']

/-- For supercritical orders `1 ≤ α ≤ ∞`, `D_α(μ || ν) ≤ T_α(μ || ν)`. -/
theorem renyiDiv_le_tsallisRelEntropy {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ≥0∞} (hα : 1 ≤ α) :
    renyiDiv α μ ν ≤ tsallisRelEntropy α μ ν := by
  rcases eq_or_lt_of_le hα with rfl | h1lt
  · simp
  by_cases htop : α = ∞
  · subst htop
    rw [renyiDiv_top, tsallisRelEntropy_top]
    by_cases hM : maxDiv μ ν = ⊤
    · rw [hM]; simp [EReal.exp_top]
    have hM_nn : 0 ≤ (maxDiv μ ν).toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal hM, EReal.coe_ennreal_ofReal, max_eq_left hM_nn, EReal.exp_coe,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by simpa using real_le_exp_sub_one_div one_pos)
  have hα₀ : α ≠ 0 := (zero_lt_one.trans h1lt).ne'
  have hc : 0 < α.toReal - 1 :=
    sub_pos.mpr (by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).2 h1lt)
  rw [tsallisRelEntropy_of_ne μ ν hα₀ h1lt.ne' htop]
  by_cases hD : renyiDiv α μ ν = ⊤
  · rw [hD, EReal.coe_ennreal_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hc), EReal.exp_top,
      EReal.coe_ennreal_top]
    have hex : (⊤ : EReal) - 1 = ⊤ := rfl
    rw [hex, EReal.coe_mul_top_of_pos (inv_pos.mpr hc), EReal.toENNReal_top]
  have hD_nn : 0 ≤ (renyiDiv α μ ν).toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hD, EReal.coe_ennreal_ofReal, max_eq_left hD_nn, ← EReal.coe_mul,
    EReal.exp_coe, EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_pos _).le, ← EReal.coe_one,
    ← EReal.coe_sub, ← EReal.coe_mul, EReal.real_coe_toENNReal]
  exact ENNReal.ofReal_le_ofReal (real_le_exp_sub_one_div hc)

/-- For subcritical orders `0 ≤ α ≤ 1`, `T_α(μ || ν) ≤ D_α(μ || ν)`. -/
theorem tsallisRelEntropy_le_renyiDiv {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ≥0∞} (hα : α ≤ 1) :
    tsallisRelEntropy α μ ν ≤ renyiDiv α μ ν := by
  rcases eq_or_lt_of_le hα with rfl | hlt1
  · simp
  rcases eq_or_lt_of_le (zero_le : 0 ≤ α) with rfl | h0lt
  · rw [tsallisRelEntropy_zero, renyiDiv_zero]
    by_cases hH : hellingerIntegral 0 μ ν = 0
    · rw [hH]; simp
    have hH_le : hellingerIntegral 0 μ ν ≤ 1 := hellingerIntegral_le_one zero_le_one
    have hH_top := (hH_le.trans_lt ENNReal.one_lt_top).ne
    have hH_pos := ENNReal.toReal_pos hH hH_top
    have hH_le_r : (hellingerIntegral 0 μ ν).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hH_le
    rw [← ENNReal.ofReal_toReal hH_top, ENNReal.log_ofReal_of_pos hH_pos, ← EReal.coe_neg,
      EReal.real_coe_toENNReal, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_le_ofReal_iff
        (neg_nonneg.mpr (Real.log_nonpos hH_pos.le hH_le_r))]
    have h1 := Real.add_one_le_exp (Real.log (hellingerIntegral 0 μ ν).toReal)
    rw [Real.exp_log hH_pos] at h1
    linarith
  have htop : α ≠ ∞ := (hlt1.trans ENNReal.one_lt_top).ne
  have hr : 0 < 1 - α.toReal :=
    sub_pos.mpr (by simpa using (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).2 hlt1)
  rw [tsallisRelEntropy_of_ne μ ν h0lt.ne' hlt1.ne htop]
  by_cases hD : renyiDiv α μ ν = ⊤
  · rw [hD]; exact le_top
  have hD_nn : 0 ≤ (renyiDiv α μ ν).toReal := ENNReal.toReal_nonneg
  have hinv : ((α.toReal - 1)⁻¹ : ℝ) = -((1 - α.toReal)⁻¹ : ℝ) := by
    rw [← inv_neg, neg_sub]
  rw [← ENNReal.ofReal_toReal hD, EReal.coe_ennreal_ofReal, max_eq_left hD_nn,
    show ((α.toReal - 1 : ℝ) : EReal) * ((renyiDiv α μ ν).toReal : EReal) =
      ((-(1 - α.toReal) * (renyiDiv α μ ν).toReal : ℝ) : EReal) by
        rw [← EReal.coe_mul]; congr 1; ring,
    EReal.exp_coe, EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_pos _).le, ← EReal.coe_one,
    ← EReal.coe_sub, hinv, EReal.coe_neg, neg_mul, ← mul_neg, ← EReal.coe_neg, ← EReal.coe_mul,
    EReal.real_coe_toENNReal]
  exact ENNReal.ofReal_le_ofReal (by
    simpa [neg_sub] using exp_sub_one_div_le_real hr (x := (renyiDiv α μ ν).toReal))

/-- Equivalence of vanishing `T_α(μ_n || ν_n) → 0 ↔ D_α(μ_n || ν_n) → 0` for `α > 0`. -/
theorem tendsto_tsallisRelEntropy_zero_iff {X : Type*} [MeasurableSpace X]
    (μ ν : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)]
    [∀ n, IsProbabilityMeasure (ν n)] {α : ℝ≥0∞} (hα : 0 < α) :
    Tendsto (fun n ↦ tsallisRelEntropy α (μ n) (ν n)) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ renyiDiv α (μ n) (ν n)) atTop (𝓝 0) := by
  by_cases h1 : α = 1
  · subst h1; simp
  by_cases htop : α = ∞
  · subst htop
    simp_rw [tsallisRelEntropy_top, renyiDiv_top]
    constructor
    · intro hT
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
        (fun _ ↦ zero_le) (fun n ↦ by
          simpa using renyiDiv_le_tsallisRelEntropy (μ n) (ν n) (α := ∞) le_top)
    · intro hD
      have hev : ∀ᶠ n in atTop, maxDiv (μ n) (ν n) ≤ ENNReal.ofReal 1 :=
        hD.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr zero_lt_one)) |>.mono
          fun _ h ↦ h.le
      have hreal : Tendsto (fun n ↦ (maxDiv (μ n) (ν n)).toReal) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hD
      have hexp : Tendsto (fun n ↦ Real.exp (maxDiv (μ n) (ν n)).toReal - 1) atTop (𝓝 0) := by
        simpa using ((Real.continuous_exp.tendsto 0).comp hreal).sub_const 1
      rw [← ENNReal.ofReal_zero]
      refine ((ENNReal.continuous_ofReal.tendsto 0).comp hexp).congr' ?_
      filter_upwards [hev] with n hn
      dsimp only [Function.comp_apply]
      have hfin : maxDiv (μ n) (ν n) ≠ ⊤ := (hn.trans_lt ENNReal.ofReal_lt_top).ne
      rw [← ENNReal.ofReal_toReal hfin, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
        EReal.exp_coe, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one,
        ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  rcases lt_or_gt_of_ne h1 with hlt1 | h1lt
  · constructor
    · intro hT
      have hev : ∀ᶠ n in atTop, tsallisRelEntropy α (μ n) (ν n) <
          ENNReal.ofReal ((1 - α.toReal)⁻¹ * (1 / 2)) :=
        hT.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr
          (sub_pos.mpr (by simpa using (ENNReal.toReal_lt_toReal
            (hlt1.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).2 hlt1))) (by norm_num))))
      have hhr : 0 < 1 - α.toReal :=
        sub_pos.mpr (by simpa using (ENNReal.toReal_lt_toReal
          (hlt1.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).2 hlt1)
      have hH_lim : Tendsto (fun n ↦ (hellingerIntegral α.toReal (μ n) (ν n)).toReal)
          atTop (𝓝 1) := by
        have hT_r : Tendsto (fun n ↦ (tsallisRelEntropy α (μ n) (ν n)).toReal) atTop (𝓝 0) := by
          simpa only [Function.comp_def, ENNReal.toReal_zero] using
            (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hT
        have h1_sub : Tendsto (fun n ↦ 1 - (1 - α.toReal) *
            (tsallisRelEntropy α (μ n) (ν n)).toReal) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub (hT_r.const_mul (1 - α.toReal))
        refine h1_sub.congr' ?_
        filter_upwards [hev] with n hn
        have hH_le : hellingerIntegral α.toReal (μ n) (ν n) ≤ 1 :=
          hellingerIntegral_le_one (by linarith)
        have hH_top := (hH_le.trans_lt ENNReal.one_lt_top).ne
        have hH_nn : 0 ≤ (hellingerIntegral α.toReal (μ n) (ν n)).toReal := ENNReal.toReal_nonneg
        have hinv : ((α.toReal - 1)⁻¹ : ℝ) = -((1 - α.toReal)⁻¹ : ℝ) := by
          rw [← inv_neg, neg_sub]
        have hT_eq : tsallisRelEntropy α (μ n) (ν n) =
            ENNReal.ofReal ((1 - α.toReal)⁻¹ *
              (1 - (hellingerIntegral α.toReal (μ n) (ν n)).toReal)) := by
          rw [tsallisRelEntropy_def, ite_eq_right hα.ne', ite_eq_right hlt1.ne,
            ite_eq_right (hlt1.trans ENNReal.one_lt_top).ne]
          nth_rw 1 [← ENNReal.ofReal_toReal hH_top]
          rw [EReal.coe_ennreal_ofReal, max_eq_left hH_nn, ← EReal.coe_one, ← EReal.coe_sub,
            ← EReal.coe_mul, EReal.real_coe_toENNReal]
          congr 1
          rw [hinv]; ring
        have hH_le1 : (hellingerIntegral α.toReal (μ n) (ν n)).toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top hH_le
        rw [hT_eq, ENNReal.toReal_ofReal (mul_nonneg (inv_pos.mpr hhr).le (sub_nonneg.mpr hH_le1))]
        field_simp [hhr.ne']; ring
      have hD_lim : Tendsto (fun n ↦ (1 - α.toReal)⁻¹ *
          (-Real.log (hellingerIntegral α.toReal (μ n) (ν n)).toReal)) atTop (𝓝 0) := by
        simpa using ((hH_lim.log one_ne_zero).neg.const_mul (1 - α.toReal)⁻¹)
      rw [← ENNReal.ofReal_zero]
      refine ((ENNReal.continuous_ofReal.tendsto 0).comp hD_lim).congr' ?_
      filter_upwards [hH_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn
      dsimp only [Function.comp_apply]
      have hH_pos : 0 < (hellingerIntegral α.toReal (μ n) (ν n)).toReal := by linarith
      have hH_le : hellingerIntegral α.toReal (μ n) (ν n) ≤ 1 :=
        hellingerIntegral_le_one (by linarith)
      have hH_top := (hH_le.trans_lt ENNReal.one_lt_top).ne
      have hinv : ((α.toReal - 1)⁻¹ : ℝ) = -((1 - α.toReal)⁻¹ : ℝ) := by
        rw [← inv_neg, neg_sub]
      rw [renyiDiv_of_ne hα.ne' hlt1.ne (hlt1.trans ENNReal.one_lt_top).ne]
      nth_rw 2 [← ENNReal.ofReal_toReal hH_top]
      rw [ENNReal.log_ofReal_of_pos hH_pos, hinv, EReal.coe_neg, neg_mul, ← EReal.coe_mul,
        ← EReal.coe_neg, EReal.real_coe_toENNReal]
      congr 1; ring
    · intro hD
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD (fun _ ↦ zero_le)
        (fun n ↦ tsallisRelEntropy_le_renyiDiv (μ n) (ν n) hlt1.le)
  · constructor
    · intro hT
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ ↦ zero_le)
        (fun n ↦ renyiDiv_le_tsallisRelEntropy (μ n) (ν n) h1lt.le)
    · intro hD
      have hev : ∀ᶠ n in atTop, renyiDiv α (μ n) (ν n) ≤ ENNReal.ofReal 1 :=
        hD.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr zero_lt_one)) |>.mono fun _ h ↦ h.le
      have hreal : Tendsto (fun n ↦ (renyiDiv α (μ n) (ν n)).toReal) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hD
      have hc : 0 < α.toReal - 1 :=
        sub_pos.mpr (by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).2 h1lt)
      have hlim : Tendsto (fun n ↦ (α.toReal - 1)⁻¹ *
          (Real.exp ((α.toReal - 1) * (renyiDiv α (μ n) (ν n)).toReal) - 1)) atTop (𝓝 0) := by
        have hmul : Tendsto (fun n ↦ (α.toReal - 1) * (renyiDiv α (μ n) (ν n)).toReal)
            atTop (𝓝 0) := by
          simpa using hreal.const_mul (α.toReal - 1)
        simpa using ((((Real.continuous_exp.tendsto 0).comp hmul).sub_const 1).const_mul
          (α.toReal - 1)⁻¹)
      rw [← ENNReal.ofReal_zero]
      refine ((ENNReal.continuous_ofReal.tendsto 0).comp hlim).congr' ?_
      filter_upwards [hev] with n hn
      dsimp only [Function.comp_apply]
      have hfin : renyiDiv α (μ n) (ν n) ≠ ⊤ := (hn.trans_lt ENNReal.ofReal_lt_top).ne
      rw [tsallisRelEntropy_of_ne (μ n) (ν n) hα.ne' h1lt.ne' htop]
      nth_rw 2 [← ENNReal.ofReal_toReal hfin]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
        ← EReal.coe_mul, EReal.exp_coe, EReal.coe_ennreal_ofReal,
        max_eq_left (Real.exp_pos _).le, ← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_mul,
        EReal.real_coe_toENNReal]

end Papers.arxiv_2608_16144
