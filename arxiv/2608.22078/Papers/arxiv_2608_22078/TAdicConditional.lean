module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dzmitry Badziahin, Volodymyr Pavlenkov,
   and Evgeniy Zorin, "Positive Logarithmic Hausdorff Measures of Exceptional Sets for the
   $p$-adic and $t$-adic Littlewood Conjectures", arXiv:2608.22078 (v1),
   https://arxiv.org/abs/2608.22078v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.LogarithmicHausdorff.Basic
public import Papers.arxiv_2608_22078.TAdicSpace

import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic

/-!
# Conditional Logarithmic Hausdorff Measure of the $t$-adic Littlewood Exceptional Set

Formalizes the dynamical Frostman estimate on shift orbit closures $K(\Theta)$, similarity
invariance of logarithmic Hausdorff measures under word-iterated inverse shift branches $S_w$,
finite-branch measure amplification, and the conditional infinite logarithmic Hausdorff measure,
logarithmic Hausdorff dimension, and continuum cardinality of the $t$-adic Littlewood exceptional
set $E_q^{(t)}$ over any finite field $\mathbb{F}_q$ from Section 3.1 of Badziahin, Pavlenkov, and
Zorin (`arXiv:2608.22078v1`).

## Main declarations

- `LaurentSeries.tAdicEmpiricalMeasure`,
  `LaurentSeries.isProbabilityMeasure_tAdicEmpiricalMeasure`,
  `LaurentSeries.tAdicEmpiricalMeasure_compl_tAdicOrbitClosure`,
  `LaurentSeries.exists_invariant_probMeasure_tAdicOrbitClosure`
- `LaurentSeries.measure_tAdicCylinder_le_add_one`,
  `LaurentSeries.measure_tAdicCylinder_le`,
  `LaurentSeries.exists_frostman_bound_tAdicOrbitClosure`
- `LaurentSeries.gaugeHausdorffMeasure_logGauge_image_tAdicWordBranch`,
  `LaurentSeries.mul_gaugeHausdorffMeasure_logGauge_le_tAdicExceptionalSet`,
  `LaurentSeries.gaugeHausdorffMeasure_logGauge_eq_top_of_subset_tAdicExceptionalSet`
- `LaurentSeries.tAdicOrbitClosure_subset_tAdicExceptionalSet`,
  `LaurentSeries.gaugeHausdorffMeasure_logGauge_one_tAdicOrbitClosure_pos`,
  `LaurentSeries.one_le_logHausdorffDim_tAdicOrbitClosure`,
  `LaurentSeries.cardinal_tAdicOrbitClosure_eq_continuum`,
  `LaurentSeries.gaugeHausdorffMeasure_logGauge_one_tAdicExceptionalSet_eq_top`,
  `LaurentSeries.one_le_logHausdorffDim_tAdicExceptionalSet`,
  `LaurentSeries.cardinal_tAdicExceptionalSet_eq_continuum`,
  `LaurentSeries.tAdicExceptionalSet_infinite_dim_continuum_of_nonempty`

## Source correspondence

In `log_hausdorff_measure_Final.tex` (Section 3.1):
- Empirical measures $\mu_N$ and Krylov--Bogolyubov invariant measure on $K(\Theta)$
  (lines 708--714): `LaurentSeries.tAdicEmpiricalMeasure`,
  `LaurentSeries.isProbabilityMeasure_tAdicEmpiricalMeasure`,
  `LaurentSeries.tAdicEmpiricalMeasure_compl_tAdicOrbitClosure`,
  `LaurentSeries.exists_invariant_probMeasure_tAdicOrbitClosure`.
- `\eqref{eq:t-cylinder-measure}`, `\eqref{eq:t-frostman}`:
  `LaurentSeries.measure_tAdicCylinder_le_add_one`,
  `LaurentSeries.measure_tAdicCylinder_le`,
  `LaurentSeries.exists_frostman_bound_tAdicOrbitClosure`.
- `\eqref{eq:slow-variation-h1}` and finite-branch measure amplification (lines 758--768):
  `LaurentSeries.gaugeHausdorffMeasure_logGauge_image_tAdicWordBranch`,
  `LaurentSeries.mul_gaugeHausdorffMeasure_logGauge_le_tAdicExceptionalSet`,
  `LaurentSeries.gaugeHausdorffMeasure_logGauge_eq_top_of_subset_tAdicExceptionalSet`.
- `\label{thm:t-conditional}` (`\eqref{eq:t-orbit-positive}`, `\eqref{eq:t-exceptional-infinite}`):
  `LaurentSeries.gaugeHausdorffMeasure_logGauge_one_tAdicOrbitClosure_pos`,
  `LaurentSeries.one_le_logHausdorffDim_tAdicOrbitClosure`,
  `LaurentSeries.cardinal_tAdicOrbitClosure_eq_continuum`,
  `LaurentSeries.gaugeHausdorffMeasure_logGauge_one_tAdicExceptionalSet_eq_top`,
  `LaurentSeries.one_le_logHausdorffDim_tAdicExceptionalSet`,
  `LaurentSeries.cardinal_tAdicExceptionalSet_eq_continuum`,
  `LaurentSeries.tAdicExceptionalSet_infinite_dim_continuum_of_nonempty`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib Set
open scoped Cardinal ENNReal NNReal

namespace LaurentSeries

/-! ### Empirical measures and shift-invariant probability measures on $K(\Theta)$ -/

/-- The normalized empirical counting measure
$\mu_N = \frac{1}{N} \sum_{j=0}^{N-1} \delta_{T^j \Theta}$ along the forward shift orbit of
$\Theta \in \mathbb{I}_q$. -/
noncomputable def tAdicEmpiricalMeasure (Fq : Type*) [Field Fq] [Fintype Fq]
    (Θ : TAdicUnitBall Fq) (N : ℕ) : MeasureTheory.Measure (TAdicUnitBall Fq) :=
  (N : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range N, MeasureTheory.Measure.dirac ((tAdicShift Fq)^[j] Θ)

section EmpiricalAndInvariantMeasure

variable {Fq : Type*} [Field Fq] [Fintype Fq]

lemma tAdicEmpiricalMeasure_def (Θ : TAdicUnitBall Fq) (N : ℕ) :
    tAdicEmpiricalMeasure Fq Θ N =
      (N : ℝ≥0∞)⁻¹ •
        ∑ j ∈ Finset.range N, MeasureTheory.Measure.dirac ((tAdicShift Fq)^[j] Θ) :=
  rfl

@[simp, grind =]
theorem tAdicEmpiricalMeasure_zero (Θ : TAdicUnitBall Fq) :
    tAdicEmpiricalMeasure Fq Θ 0 = 0 := by
  simp [tAdicEmpiricalMeasure_def]

/-- For every positive sample size $N \ge 1$, `tAdicEmpiricalMeasure Fq Θ N` is a Borel probability
measure on $\mathbb{I}_q$. -/
theorem isProbabilityMeasure_tAdicEmpiricalMeasure {Θ : TAdicUnitBall Fq} {N : ℕ} (hN : 0 < N) :
    MeasureTheory.IsProbabilityMeasure (tAdicEmpiricalMeasure Fq Θ N) := by
  refine ⟨?_⟩
  rw [tAdicEmpiricalMeasure_def, smul_apply, sum_apply]
  have hsum : (∑ j ∈ Finset.range N,
      MeasureTheory.Measure.dirac ((tAdicShift Fq)^[j] Θ) Set.univ) = (N : ℝ≥0∞) := by
    simp
  rw [hsum, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)

/-- Every empirical measure `tAdicEmpiricalMeasure Fq Θ N` assigns measure zero to the complement of
the orbit closure $K(\Theta)$. -/
theorem tAdicEmpiricalMeasure_compl_tAdicOrbitClosure (Θ : TAdicUnitBall Fq) (N : ℕ) :
    tAdicEmpiricalMeasure Fq Θ N (tAdicOrbitClosure Fq Θ)ᶜ = 0 := by
  have hm : MeasurableSet (tAdicOrbitClosure Fq Θ)ᶜ :=
    (isClosed_tAdicOrbitClosure Θ).isOpen_compl.measurableSet
  rw [tAdicEmpiricalMeasure_def, smul_apply, sum_apply]
  have hzero : ∀ j ∈ Finset.range N,
      MeasureTheory.Measure.dirac ((tAdicShift Fq)^[j] Θ) (tAdicOrbitClosure Fq Θ)ᶜ = 0 := by
    intro j _
    rw [MeasureTheory.Measure.dirac_apply' _ hm, Set.indicator_of_notMem]
    exact not_not_intro (tAdicShift_iterate_mem_tAdicOrbitClosure j Θ)
  rw [Finset.sum_eq_zero hzero, smul_zero]

/-- **Krylov--Bogolyubov invariant measure on $K(\Theta)$**: for every $\Theta \in \mathbb{I}_q$,
there exists a Borel probability measure $\mu$ on $\mathbb{I}_q$ that is invariant under the left
shift `tAdicShift Fq` and supported on the orbit closure `tAdicOrbitClosure Fq Θ`
($\mu(K(\Theta)^{\mathrm{c}}) = 0$). -/
theorem exists_invariant_probMeasure_tAdicOrbitClosure (Θ : TAdicUnitBall Fq) :
    ∃ μ : MeasureTheory.Measure (TAdicUnitBall Fq),
      MeasureTheory.IsProbabilityMeasure μ ∧
      MeasureTheory.MeasurePreserving (tAdicShift Fq) μ μ ∧
      μ (tAdicOrbitClosure Fq Θ)ᶜ = 0 := by
  let K : Set (TAdicUnitBall Fq) := tAdicOrbitClosure Fq Θ
  have _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp (isCompact_tAdicOrbitClosure Θ)
  have _ : Nonempty ↥K := (nonempty_tAdicOrbitClosure Θ).to_subtype
  let TK : ↥K → ↥K := (mapsTo_tAdicShift_tAdicOrbitClosure Θ).restrict (tAdicShift Fq) K K
  have hTK_cont : Continuous TK :=
    continuous_tAdicShift.restrict (mapsTo_tAdicShift_tAdicOrbitClosure Θ)
  obtain ⟨ν₀, hν₀_inv⟩ := Dynamics.nonempty_invariantProbMeasures hTK_cont
  rw [Dynamics.mem_invariantProbMeasures_iff] at hν₀_inv
  have hval_meas : Measurable (Subtype.val : ↥K → TAdicUnitBall Fq) :=
    continuous_subtype_val.measurable
  let μ : MeasureTheory.Measure (TAdicUnitBall Fq) :=
    (ν₀ : MeasureTheory.Measure ↥K).map Subtype.val
  have hμ_prob : MeasureTheory.IsProbabilityMeasure μ :=
    (MeasureTheory.Measure.isProbabilityMeasure_map_iff hval_meas.aemeasurable).mpr inferInstance
  have hcomm : (tAdicShift Fq) ∘ (Subtype.val : ↥K → TAdicUnitBall Fq) = Subtype.val ∘ TK := rfl
  have hμ_inv : MeasureTheory.MeasurePreserving (tAdicShift Fq) μ μ := by
    refine ⟨continuous_tAdicShift.measurable, ?_⟩
    calc
      μ.map (tAdicShift Fq)
          = (ν₀ : MeasureTheory.Measure ↥K).map ((tAdicShift Fq) ∘ Subtype.val) :=
            MeasureTheory.Measure.map_map continuous_tAdicShift.measurable hval_meas
      _ = (ν₀ : MeasureTheory.Measure ↥K).map (Subtype.val ∘ TK) := by rw [hcomm]
      _ = ((ν₀ : MeasureTheory.Measure ↥K).map TK).map Subtype.val :=
            (MeasureTheory.Measure.map_map hval_meas hTK_cont.measurable).symm
      _ = μ := by rw [hν₀_inv.map_eq]
  have hμ_supp : μ Kᶜ = 0 := by
    rw [MeasureTheory.Measure.map_apply hval_meas
      (isClosed_tAdicOrbitClosure Θ).isOpen_compl.measurableSet]
    have hempty : (Subtype.val : ↥K → TAdicUnitBall Fq) ⁻¹' Kᶜ = ∅ := by
      ext x; simp
    rw [hempty, MeasureTheory.measure_empty]
  exact ⟨μ, hμ_prob, hμ_inv, hμ_supp⟩

end EmpiricalAndInvariantMeasure

/-! ### Cylinder measure bounds and ultrametric Frostman estimate on $K(\Theta)$ -/

section CylinderAndFrostman

variable {Fq : Type*} [Field Fq] [Fintype Fq]

private lemma one_lt_card_real' : (1 : ℝ) < (Fintype.card Fq : ℝ) := by
  exact_mod_cast Fintype.one_lt_card

private lemma zero_lt_card_real' : (0 : ℝ) < (Fintype.card Fq : ℝ) :=
  zero_lt_one.trans one_lt_card_real'

/-- Sharpened cylinder measure bound on $K(\Theta)$: if $m_t(\Theta) > 0$, $n > C(\Theta)$, and
$\mu$ is a shift-invariant Borel probability measure with $\mu(K(\Theta)^{\mathrm{c}}) = 0$, then
$\mu([w]) \le 1 / (n - C(\Theta) + 1)$ for every length-$n$ word $w$. -/
theorem measure_tAdicCylinder_le_add_one {Θ : TAdicUnitBall Fq} (hΘ : 0 < tAdicMark Fq Θ)
    {n : ℕ} (hn : tAdicReturnConst Fq Θ < n) (w : Fin n → Fq)
    {μ : MeasureTheory.Measure (TAdicUnitBall Fq)} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ_inv : MeasureTheory.MeasurePreserving (tAdicShift Fq) μ μ)
    (hμ_supp : μ (tAdicOrbitClosure Fq Θ)ᶜ = 0) :
    μ (tAdicCylinder Fq w) ≤ 1 / ((n - tAdicReturnConst Fq Θ + 1 : ℕ) : ℝ≥0∞) := by
  let K := tAdicOrbitClosure Fq Θ
  let m := n - tAdicReturnConst Fq Θ
  let A : ℕ → Set (TAdicUnitBall Fq) :=
    fun i ↦ K ∩ (tAdicShift Fq)^[i] ⁻¹' tAdicCylinder Fq w
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
    (isClosed_tAdicOrbitClosure Θ).measurableSet.inter
      ((continuous_tAdicShift.iterate i).measurable (measurableSet_tAdicCylinder w))
  have hA_le : ∀ i, μ (tAdicCylinder Fq w) ≤ μ (A i) := fun i ↦ by
    have hpre : μ ((tAdicShift Fq)^[i] ⁻¹' tAdicCylinder Fq w) = μ (tAdicCylinder Fq w) :=
      (hμ_inv.iterate i).measure_preimage (measurableSet_tAdicCylinder w).nullMeasurableSet
    rw [← hpre]
    have hsub : (tAdicShift Fq)^[i] ⁻¹' tAdicCylinder Fq w ⊆ A i ∪ Kᶜ := fun x hx ↦ by
      by_cases hxK : x ∈ K
      · exact Or.inl ⟨hxK, hx⟩
      · exact Or.inr hxK
    calc
      μ ((tAdicShift Fq)^[i] ⁻¹' tAdicCylinder Fq w)
          ≤ μ (A i ∪ Kᶜ) := MeasureTheory.measure_mono hsub
      _ ≤ μ (A i) + μ Kᶜ := MeasureTheory.measure_union_le (A i) Kᶜ
      _ = μ (A i) := by rw [hμ_supp, add_zero]
  have hdisj : ((Finset.Iic m : Finset ℕ) : Set ℕ).PairwiseDisjoint A := by
    rw [Finset.coe_Iic]
    exact pairwiseDisjoint_preimage_tAdicCylinder hΘ hn w
  have hmul : ((m + 1 : ℕ) : ℝ≥0∞) * μ (tAdicCylinder Fq w) ≤ 1 := by
    calc
      ((m + 1 : ℕ) : ℝ≥0∞) * μ (tAdicCylinder Fq w)
          = ∑ _i ∈ Finset.Iic m, μ (tAdicCylinder Fq w) := by
            rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.Iic m, μ (A i) := Finset.sum_le_sum fun i _ ↦ hA_le i
      _ = μ (⋃ i ∈ Finset.Iic m, A i) :=
            (MeasureTheory.measure_biUnion_finset hdisj fun i _ ↦ hA_meas i).symm
      _ ≤ μ Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
      _ = 1 := MeasureTheory.measure_univ
  have hne0 : ((m + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hnetop : ((m + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (m + 1)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop), mul_comm]
  exact hmul

/-- Cylinder measure bound on $K(\Theta)$: if $m_t(\Theta) > 0$, $n > C(\Theta)$, and $\mu$ is a
shift-invariant Borel probability measure with $\mu(K(\Theta)^{\mathrm{c}}) = 0$, then
$\mu([w]) \le 1 / (n - C(\Theta))$ for every length-$n$ word $w$. -/
theorem measure_tAdicCylinder_le {Θ : TAdicUnitBall Fq} (hΘ : 0 < tAdicMark Fq Θ)
    {n : ℕ} (hn : tAdicReturnConst Fq Θ < n) (w : Fin n → Fq)
    {μ : MeasureTheory.Measure (TAdicUnitBall Fq)} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ_inv : MeasureTheory.MeasurePreserving (tAdicShift Fq) μ μ)
    (hμ_supp : μ (tAdicOrbitClosure Fq Θ)ᶜ = 0) :
    μ (tAdicCylinder Fq w) ≤ 1 / ((n - tAdicReturnConst Fq Θ : ℕ) : ℝ≥0∞) := by
  refine (measure_tAdicCylinder_le_add_one hΘ hn w hμ_inv hμ_supp).trans ?_
  rw [one_div, one_div, ENNReal.inv_le_inv]
  exact_mod_cast Nat.le_succ (n - tAdicReturnConst Fq Θ)

/-- **Ultrametric logarithmic Frostman bound on $K(\Theta)$**: for every
$\Theta \in E_q^{(t)}$, there exist constants $c > 0$, $r_0 > 0$, and a Borel probability measure
$\mu$ on $\mathbb{I}_q$ supported on $K(\Theta)$ ($\mu(K(\Theta)^{\mathrm{c}}) = 0$) such that
$\mu(U) \le c \, h_1(\mathrm{diam}(U))$ for every subset $U \subseteq \mathbb{I}_q$ with
$\mathrm{diam}(U) \le r_0$. -/
theorem exists_frostman_bound_tAdicOrbitClosure {Θ : TAdicUnitBall Fq}
    (hΘ : Θ ∈ tAdicExceptionalSet Fq) :
    ∃ (c r₀ : ℝ) (μ : MeasureTheory.Measure (TAdicUnitBall Fq)),
      0 < c ∧ 0 < r₀ ∧ MeasureTheory.IsProbabilityMeasure μ ∧
      μ (tAdicOrbitClosure Fq Θ)ᶜ = 0 ∧
      ∀ U : Set (TAdicUnitBall Fq), Metric.diam U ≤ r₀ →
        μ U ≤ ENNReal.ofReal (c * MeasureTheory.logGauge 1 (Metric.diam U)) := by
  rw [mem_tAdicExceptionalSet_iff] at hΘ
  obtain ⟨μ, hμ_prob, hμ_inv, hμ_supp⟩ := exists_invariant_probMeasure_tAdicOrbitClosure Θ
  let _ : MeasureTheory.IsProbabilityMeasure μ := hμ_prob
  let q : ℝ := (Fintype.card Fq : ℝ)
  have hq1 : 1 < q := one_lt_card_real'
  have hq0 : 0 < q := zero_lt_card_real'
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  let C : ℕ := tAdicReturnConst Fq Θ
  let c : ℝ := 2 * Real.log q
  let r₀ : ℝ := min (Real.exp (-1) / 2) (q ^ (-(2 * (C : ℤ) + 3)))
  have hc : 0 < c := mul_pos two_pos hlogq
  have hr₀ : 0 < r₀ := lt_min (half_pos (Real.exp_pos (-1))) (zpow_pos hq0 _)
  refine ⟨c, r₀, μ, hc, hr₀, hμ_prob, hμ_supp, fun U hdiam ↦ ?_⟩
  rcases eq_or_lt_of_le (Metric.diam_nonneg (s := U)) with hd0 | hd_pos
  · have hμU_zero : μ U = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hne
      have hk0 : 0 < k := by
        rcases eq_or_ne k 0 with rfl | hk_ne
        · simp at hk
        · exact Nat.pos_of_ne_zero hk_ne
      let n : ℕ := C + k
      have hn : C < n := by omega
      have hU_le : Metric.diam U ≤ q ^ (-(n : ℤ) - 1) := by
        rw [← hd0]; exact zpow_nonneg hq0.le _
      obtain ⟨w, hw⟩ := exists_subset_tAdicCylinder_of_diam_le hU_le
      have hmeas_le : μ U ≤ (k : ℝ≥0∞)⁻¹ := by
        calc
          μ U ≤ μ (tAdicCylinder Fq w) := MeasureTheory.measure_mono hw
          _ ≤ 1 / ((n - C : ℕ) : ℝ≥0∞) := measure_tAdicCylinder_le hΘ hn w hμ_inv hμ_supp
          _ = (k : ℝ≥0∞)⁻¹ := by
            rw [one_div, show n - C = k by omega]
      exact hk.not_ge hmeas_le
    rw [hμU_zero]
    exact zero_le
  · set d := Metric.diam U
    have hd_exp : d < Real.exp (-1) :=
      (hdiam.trans (min_le_left _ _)).trans_lt (half_lt_self (Real.exp_pos (-1)))
    have hd_zpow : d ≤ q ^ (-(2 * (C : ℤ) + 3)) := hdiam.trans (min_le_right _ _)
    let L : ℝ := Real.logb q (1 / d)
    have hL_ge : (2 * C + 3 : ℝ) ≤ L := by
      have hinv : q ^ ((2 * (C : ℤ) + 3 : ℤ)) ≤ 1 / d := by
        have h1 := one_div_le_one_div_of_le hd_pos hd_zpow
        rwa [one_div, ← zpow_neg, neg_neg] at h1
      have hlog := Real.logb_le_logb_of_le hq1 (zpow_pos hq0 _) hinv
      rw [← Real.rpow_intCast, Real.logb_rpow hq0 hq1.ne'] at hlog
      exact_mod_cast hlog
    have hL_nonneg : 0 ≤ L := (by positivity : (0 : ℝ) ≤ 2 * C + 3).trans hL_ge
    let m : ℕ := ⌊L⌋₊
    have hm_ge : 2 * C + 3 ≤ m := Nat.le_floor (by exact_mod_cast hL_ge)
    let n : ℕ := m - 1
    have hn_gt : C < n := by omega
    have hdiam_cyl : d ≤ q ^ (-(n : ℤ) - 1) := by
      have hm_le : (m : ℝ) ≤ L := Nat.floor_le hL_nonneg
      have hrpow : q ^ (m : ℝ) ≤ 1 / d := by
        calc
          q ^ (m : ℝ) ≤ q ^ L := Real.rpow_le_rpow_left_iff hq1 |>.mpr hm_le
          _ = 1 / d := Real.rpow_logb hq0 hq1.ne' (one_div_pos.mpr hd_pos)
      have hzpow_inv : d ≤ (q ^ (m : ℝ))⁻¹ := by
        have h1 := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hq0 (m : ℝ)) hrpow
        simpa [one_div] using h1
      have hm_eq : (-(n : ℤ) - 1) = -(m : ℤ) := by omega
      rw [hm_eq, zpow_neg, ← Real.rpow_intCast, Int.cast_natCast]
      exact hzpow_inv
    obtain ⟨w, hw⟩ := exists_subset_tAdicCylinder_of_diam_le hdiam_cyl
    have hL_lt : L < 2 * ((n - C : ℕ) : ℝ) := by
      have hlt1 : L < (m : ℝ) + 1 := Nat.lt_floor_add_one L
      have hnat : m + 1 ≤ 2 * (n - C) := by omega
      exact hlt1.trans_le (by exact_mod_cast hnat)
    have hlog_pos : 0 < Real.log (1 / d) := by
      have h1 : 1 < 1 / d := (one_lt_div hd_pos).mpr
        (hd_exp.trans (Real.exp_lt_one_iff.mpr (by norm_num)))
      exact Real.log_pos h1
    have hlog_le : Real.log (1 / d) ≤ c * ((n - C : ℕ) : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hL_lt hlogq
      have hL_eq : L * Real.log q = Real.log (1 / d) := by
        dsimp only [L, Real.logb]
        exact div_mul_cancel₀ _ hlogq.ne'
      rw [hL_eq] at hmul
      linarith [hmul.le]
    have hk_pos : (0 : ℝ) < ((n - C : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn_gt
    have hreal_bound : (((n - C : ℕ) : ℝ))⁻¹ ≤ c * MeasureTheory.logGauge 1 d := by
      rw [MeasureTheory.logGauge_one_of_lt_exp_neg_one hd_pos hd_exp, mul_one_div,
        inv_eq_one_div, div_le_div_iff₀ hk_pos hlog_pos, one_mul]
      exact hlog_le
    calc
      μ U ≤ μ (tAdicCylinder Fq w) := MeasureTheory.measure_mono hw
      _ ≤ 1 / ((n - C : ℕ) : ℝ≥0∞) := measure_tAdicCylinder_le hΘ hn_gt w hμ_inv hμ_supp
      _ = ENNReal.ofReal ((((n - C : ℕ) : ℝ))⁻¹) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos hk_pos, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (c * MeasureTheory.logGauge 1 d) := ENNReal.ofReal_le_ofReal hreal_bound

end CylinderAndFrostman

/-! ### Similarity invariance under $S_w$ and finite-branch measure amplification -/

section SimilarityAndAmplification

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- **Similarity invariance of logarithmic Hausdorff measure under $S_w$**: for every $s > 0$,
word length $m \in \mathbb{N}$, word `w : Fin m → Fq`, and subset $E \subseteq \mathbb{I}_q$, the
word-iterated inverse shift branch `tAdicWordBranch Fq w` preserves
$\mathcal{H}^{h_s}$-measure. -/
theorem gaugeHausdorffMeasure_logGauge_image_tAdicWordBranch {s : ℝ} (hs : 0 < s) {m : ℕ}
    (w : Fin m → Fq) (E : Set (TAdicUnitBall Fq)) :
    MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge s) (tAdicWordBranch Fq w '' E) =
      MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge s) E :=
  MeasureTheory.gaugeHausdorffMeasure_logGauge_image_eq_of_dist_eq_mul
    (zpow_pos zero_lt_card_real' (-(m : ℤ))) hs (dist_tAdicWordBranch w) E

/-- **Finite-branch amplification inequality**: for every $s > 0$, word length $m \in \mathbb{N}$,
and subset $K \subseteq E_q^{(t)}$, the $q^m$ prefixed copies $S_w(K)$ inside distinct length-$m$
cylinders yield $q^m \mathcal{H}^{h_s}(K) \le \mathcal{H}^{h_s}(E_q^{(t)})$. -/
theorem mul_gaugeHausdorffMeasure_logGauge_le_tAdicExceptionalSet {s : ℝ} (hs : 0 < s)
    (m : ℕ) {K : Set (TAdicUnitBall Fq)} (hK : K ⊆ tAdicExceptionalSet Fq) :
    ((Fintype.card Fq : ℝ≥0∞) ^ m) *
        MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge s) K ≤
      MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge s) (tAdicExceptionalSet Fq) := by
  let μ : MeasureTheory.Measure (TAdicUnitBall Fq) :=
    MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge s)
  let ν := μ.restrict (tAdicExceptionalSet Fq)
  have hpiece : ∀ w : Fin m → Fq, μ K ≤ ν (tAdicCylinder Fq w) := fun w ↦ by
    have hsub : tAdicWordBranch Fq w '' K ⊆ tAdicCylinder Fq w ∩ tAdicExceptionalSet Fq := by
      rintro _ ⟨Φ, hΦ, rfl⟩
      exact ⟨tAdicWordBranch_mem_tAdicCylinder w Φ,
        image_tAdicWordBranch_subset_tAdicExceptionalSet w hK ⟨Φ, hΦ, rfl⟩⟩
    calc
      μ K = μ (tAdicWordBranch Fq w '' K) :=
            (gaugeHausdorffMeasure_logGauge_image_tAdicWordBranch hs w K).symm
      _ ≤ μ (tAdicCylinder Fq w ∩ tAdicExceptionalSet Fq) := MeasureTheory.measure_mono hsub
      _ = ν (tAdicCylinder Fq w) :=
            (MeasureTheory.Measure.restrict_apply (measurableSet_tAdicCylinder w)).symm
  have hdisj : ((Finset.univ : Finset (Fin m → Fq)) : Set (Fin m → Fq)).PairwiseDisjoint
      (fun w ↦ tAdicCylinder Fq w) :=
    fun _ _ _ _ hne ↦ disjoint_tAdicCylinder_of_ne hne
  have hcard : ((Finset.univ : Finset (Fin m → Fq)).card : ℝ≥0∞) =
      (Fintype.card Fq : ℝ≥0∞) ^ m := by
    simp
  calc
    ((Fintype.card Fq : ℝ≥0∞) ^ m) * μ K
        = ∑ _w ∈ (Finset.univ : Finset (Fin m → Fq)), μ K := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ ∑ w ∈ (Finset.univ : Finset (Fin m → Fq)), ν (tAdicCylinder Fq w) :=
          Finset.sum_le_sum fun w _ ↦ hpiece w
    _ = ν (⋃ w ∈ (Finset.univ : Finset (Fin m → Fq)), tAdicCylinder Fq w) :=
          (MeasureTheory.measure_biUnion_finset hdisj
            fun w _ ↦ measurableSet_tAdicCylinder w).symm
    _ ≤ ν Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
    _ = μ (tAdicExceptionalSet Fq) := MeasureTheory.Measure.restrict_apply_univ _

/-- **Finite-branch amplification to $\infty$**: for every $s > 0$ and subset
$K \subseteq E_q^{(t)}$ with $\mathcal{H}^{h_s}(K) > 0$, one has
$\mathcal{H}^{h_s}(E_q^{(t)}) = \infty$. -/
theorem gaugeHausdorffMeasure_logGauge_eq_top_of_subset_tAdicExceptionalSet {s : ℝ} (hs : 0 < s)
    {K : Set (TAdicUnitBall Fq)} (hK : K ⊆ tAdicExceptionalSet Fq)
    (hpos : 0 < MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge s) K) :
    MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge s)
      (tAdicExceptionalSet Fq) = ⊤ := by
  let μ : MeasureTheory.Measure (TAdicUnitBall Fq) :=
    MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge s)
  by_cases hK_top : μ K = ⊤
  · refine top_unique ?_
    simpa [μ, hK_top] using mul_gaugeHausdorffMeasure_logGauge_le_tAdicExceptionalSet hs 0 hK
  · by_contra hE_top
    have hK_real_pos : 0 < (μ K).toReal := ENNReal.toReal_pos hpos.ne' hK_top
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt
      ((μ (tAdicExceptionalSet Fq)).toReal / (μ K).toReal) (one_lt_card_real' (Fq := Fq))
    have hle := mul_gaugeHausdorffMeasure_logGauge_le_tAdicExceptionalSet hs m hK
    have hreal_le : (((Fintype.card Fq : ℝ≥0∞) ^ m) * μ K).toReal ≤
        (μ (tAdicExceptionalSet Fq)).toReal :=
      ENNReal.toReal_mono hE_top hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at hreal_le
    have hgt : (μ (tAdicExceptionalSet Fq)).toReal <
        (Fintype.card Fq : ℝ) ^ m * (μ K).toReal :=
      (div_lt_iff₀ hK_real_pos).mp hm
    exact hgt.not_ge hreal_le

end SimilarityAndAmplification

/-! ### Conditional logarithmic Hausdorff measure, dimension, and cardinality of $E_q^{(t)}$ -/

section ConditionalTheorem

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- If $\Theta \in E_q^{(t)}$, then the entire shift orbit closure $K(\Theta)$ is contained in
$E_q^{(t)}$. -/
theorem tAdicOrbitClosure_subset_tAdicExceptionalSet {Θ : TAdicUnitBall Fq}
    (hΘ : Θ ∈ tAdicExceptionalSet Fq) :
    tAdicOrbitClosure Fq Θ ⊆ tAdicExceptionalSet Fq := fun _ hΦ ↦
  mem_tAdicExceptionalSet_iff.mpr <|
    (mem_tAdicExceptionalSet_iff.mp hΘ).trans_le
      (tAdicOrbitClosure_subset_setOf_le_tAdicMark Θ hΦ)

/-- For any $\Theta \in E_q^{(t)}$, the shift orbit closure $K(\Theta)$ has strictly positive
logarithmic Hausdorff measure $\mathcal{H}^{h_1}(K(\Theta)) > 0$. -/
theorem gaugeHausdorffMeasure_logGauge_one_tAdicOrbitClosure_pos {Θ : TAdicUnitBall Fq}
    (hΘ : Θ ∈ tAdicExceptionalSet Fq) :
    0 < MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge 1)
      (tAdicOrbitClosure Fq Θ) := by
  obtain ⟨c, r₀, μ, hc, hr₀, hprob, hsupp, hU⟩ := exists_frostman_bound_tAdicOrbitClosure hΘ
  let _ : MeasureTheory.IsProbabilityMeasure μ := hprob
  exact MeasureTheory.gaugeHausdorffMeasure_pos_of_forall_measurableSet_diam_le
    (MeasureTheory.logGauge_zero 1) hsupp hc hr₀ fun U _ _ hdiam ↦ hU U hdiam

/-- For any $\Theta \in E_q^{(t)}$, the shift orbit closure $K(\Theta)$ satisfies
$1 \le \dim_{\log}(K(\Theta))$. -/
theorem one_le_logHausdorffDim_tAdicOrbitClosure {Θ : TAdicUnitBall Fq}
    (hΘ : Θ ∈ tAdicExceptionalSet Fq) :
    1 ≤ MeasureTheory.logHausdorffDim (tAdicOrbitClosure Fq Θ) :=
  MeasureTheory.one_le_logHausdorffDim_of_ne_zero
    (gaugeHausdorffMeasure_logGauge_one_tAdicOrbitClosure_pos hΘ).ne'

/-- For any $\Theta \in E_q^{(t)}$, the shift orbit closure $K(\Theta)$ has the cardinality of the
continuum. -/
theorem cardinal_tAdicOrbitClosure_eq_continuum {Θ : TAdicUnitBall Fq}
    (hΘ : Θ ∈ tAdicExceptionalSet Fq) :
    Cardinal.mk (tAdicOrbitClosure Fq Θ) = Cardinal.continuum := by
  have _ : PolishSpace (TAdicUnitBall Fq) := polishSpace_tAdicUnitBall
  exact MeasureTheory.cardinal_eq_continuum_of_isClosed_subset_of_gaugeHausdorffMeasure_pos
    (cardinal_tAdicUnitBall_eq_continuum (Fq := Fq)).le Subset.rfl
    (isClosed_tAdicOrbitClosure Θ)
    (gaugeHausdorffMeasure_logGauge_one_tAdicOrbitClosure_pos hΘ)

/-- If the $t$-adic Littlewood exceptional set $E_q^{(t)}$ is nonempty, then its logarithmic
Hausdorff measure for $h_1(r) = 1 / \log(1 / r)$ is infinite:
$\mathcal{H}^{h_1}(E_q^{(t)}) = \infty$. -/
theorem gaugeHausdorffMeasure_logGauge_one_tAdicExceptionalSet_eq_top
    (hne : (tAdicExceptionalSet Fq).Nonempty) :
    MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge 1)
      (tAdicExceptionalSet Fq) = ⊤ := by
  obtain ⟨Θ, hΘ⟩ := hne
  exact gaugeHausdorffMeasure_logGauge_eq_top_of_subset_tAdicExceptionalSet zero_lt_one
    (tAdicOrbitClosure_subset_tAdicExceptionalSet hΘ)
    (gaugeHausdorffMeasure_logGauge_one_tAdicOrbitClosure_pos hΘ)

/-- If the $t$-adic Littlewood exceptional set $E_q^{(t)}$ is nonempty, then
$1 \le \dim_{\log}(E_q^{(t)})$. -/
theorem one_le_logHausdorffDim_tAdicExceptionalSet (hne : (tAdicExceptionalSet Fq).Nonempty) :
    1 ≤ MeasureTheory.logHausdorffDim (tAdicExceptionalSet Fq) := by
  refine MeasureTheory.one_le_logHausdorffDim_of_ne_zero ?_
  rw [gaugeHausdorffMeasure_logGauge_one_tAdicExceptionalSet_eq_top hne]
  exact ENNReal.top_ne_zero

/-- If the $t$-adic Littlewood exceptional set $E_q^{(t)}$ is nonempty, then $E_q^{(t)}$ has the
cardinality of the continuum. -/
theorem cardinal_tAdicExceptionalSet_eq_continuum (hne : (tAdicExceptionalSet Fq).Nonempty) :
    Cardinal.mk (tAdicExceptionalSet Fq) = Cardinal.continuum := by
  obtain ⟨Θ, hΘ⟩ := hne
  have _ : PolishSpace (TAdicUnitBall Fq) := polishSpace_tAdicUnitBall
  exact MeasureTheory.cardinal_eq_continuum_of_isClosed_subset_of_gaugeHausdorffMeasure_pos
    (cardinal_tAdicUnitBall_eq_continuum (Fq := Fq)).le
    (tAdicOrbitClosure_subset_tAdicExceptionalSet hΘ)
    (isClosed_tAdicOrbitClosure Θ)
    (gaugeHausdorffMeasure_logGauge_one_tAdicOrbitClosure_pos hΘ)

/-- **Conditional logarithmic Hausdorff size of $E_q^{(t)}$**: over any finite field
$\mathbb{F}_q$, if the exceptional set $E_q^{(t)}$ is nonempty, then
$\mathcal{H}^{h_1}(E_q^{(t)}) = \infty$, $1 \le \dim_{\log}(E_q^{(t)})$, and
$|E_q^{(t)}| = \mathfrak{c}$. -/
theorem tAdicExceptionalSet_infinite_dim_continuum_of_nonempty
    (hne : (tAdicExceptionalSet Fq).Nonempty) :
    MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge 1) (tAdicExceptionalSet Fq) = ⊤ ∧
      1 ≤ MeasureTheory.logHausdorffDim (tAdicExceptionalSet Fq) ∧
      Cardinal.mk (tAdicExceptionalSet Fq) = Cardinal.continuum :=
  ⟨gaugeHausdorffMeasure_logGauge_one_tAdicExceptionalSet_eq_top hne,
    one_le_logHausdorffDim_tAdicExceptionalSet hne,
    cardinal_tAdicExceptionalSet_eq_continuum hne⟩

end ConditionalTheorem

/-! ### Concrete finite-field sanity witnesses -/

section Witnesses

/-- Over $\mathbb{F}_2$, the first empirical measure along the zero orbit equals the Dirac mass at
$0 \in \mathbb{I}_2$ and assigns measure $1$ to $\mathbb{I}_2$. -/
theorem tAdicEmpiricalMeasure_one_zero_zmod2 :
    tAdicEmpiricalMeasure (ZMod 2) 0 1 = MeasureTheory.Measure.dirac 0 ∧
      tAdicEmpiricalMeasure (ZMod 2) 0 1 Set.univ = 1 := by
  have _ : MeasureTheory.IsProbabilityMeasure (tAdicEmpiricalMeasure (ZMod 2) 0 1) :=
    isProbabilityMeasure_tAdicEmpiricalMeasure zero_lt_one
  refine ⟨?_, MeasureTheory.measure_univ⟩
  rw [tAdicEmpiricalMeasure_def, Nat.cast_one, inv_one, one_smul, Finset.sum_range_one,
    Function.iterate_zero_apply]

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Over $\mathbb{F}_3$, any length-$2$ word similarity branch preserves
$\mathcal{H}^{h_1}$-measure on $\mathbb{I}_3$. -/
theorem gaugeHausdorffMeasure_logGauge_one_image_length_two_zmod3 (w : Fin 2 → ZMod 3)
    (E : Set (TAdicUnitBall (ZMod 3))) :
    MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge 1)
        (tAdicWordBranch (ZMod 3) w '' E) =
      MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge 1) E :=
  gaugeHausdorffMeasure_logGauge_image_tAdicWordBranch zero_lt_one w E

end Witnesses

end LaurentSeries
