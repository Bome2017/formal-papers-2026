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
public import Papers.arxiv_2608_22078.PadicOrbit

import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic
import Mathlib.Analysis.Real.Cardinality

/-!
# Positive Logarithmic Hausdorff Measures for the $p$-adic Littlewood Conjecture

Proves that for every prime $p$ and every counterexample $x \in \mathbb{R}/\mathbb{Z}$ to the
$p$-adic Littlewood conjecture ($m_p(x) > 0$), the `circleMulMap p` orbit closure $F_p(x)$ has
strictly positive logarithmic Hausdorff measure $\mathcal{H}^{h_1}(F_p(x)) > 0$, continuum
cardinality, and logarithmic Hausdorff dimension at least $1$, together with general gauge
comparison statements, conditional consequences for a nonempty exceptional set $E_p$, and the
symbolic linear return-time and uniform Diophantine criteria for arbitrary base $p \ge 2$,
following Badziahin, Pavlenkov, and Zorin (`arXiv:2608.22078v1`).

## Main declarations

- `AddCircle.padicEmpiricalMeasure`, `AddCircle.isProbabilityMeasure_padicEmpiricalMeasure`,
  `AddCircle.padicEmpiricalMeasure_compl_padicOrbitClosure`,
  `AddCircle.map_padicEmpiricalMeasure_add_dirac`,
  `AddCircle.integral_circleMulMap_sub_padicEmpiricalMeasure`,
  `AddCircle.exists_invariant_probMeasure_padicOrbitClosure`.
- `AddCircle.measure_orbitBasePCylinder_le`, `AddCircle.exists_frostman_bound_padicOrbitClosure`.
- `AddCircle.gaugeHausdorffMeasure_logGauge_one_padicOrbitClosure_pos`,
  `AddCircle.ereal_liminf_mul_log_inv_pos_iff`,
  `AddCircle.gaugeHausdorffMeasure_padicOrbitClosure_pos_of_liminf_pos`,
  `AddCircle.gaugeHausdorffMeasure_padicOrbitClosure_eq_top_of_tendsto_atTop`.
- `AddCircle.gaugeHausdorffMeasure_logGauge_one_padicExceptionalSet_pos`,
  `AddCircle.cardinal_unitAddCircle_eq_continuum`,
  `AddCircle.cardinal_padicOrbitClosure_eq_continuum`,
  `AddCircle.cardinal_padicExceptionalSet_eq_continuum`,
  `AddCircle.padicExceptionalSet_pos_and_continuum_of_nonempty`,
  `AddCircle.one_le_logHausdorffDim_padicOrbitClosure`,
  `AddCircle.one_le_logHausdorffDim_padicExceptionalSet`.
- `AddCircle.gaugeHausdorffMeasure_logGauge_one_padicOrbitClosure_pos_of_return_bound`,
  `AddCircle.gaugeHausdorffMeasure_logGauge_one_padicOrbitClosure_pos_of_uniform_bound`.

## Source correspondence

In `log_hausdorff_measure_Final.tex`:
- `\label{proof1}`, `\eqref{eq:empirical-measures}`, `\eqref{eq:asymptotic-invariance}`:
  `AddCircle.padicEmpiricalMeasure`, `AddCircle.isProbabilityMeasure_padicEmpiricalMeasure`,
  `AddCircle.padicEmpiricalMeasure_compl_padicOrbitClosure`,
  `AddCircle.map_padicEmpiricalMeasure_add_dirac`,
  `AddCircle.integral_circleMulMap_sub_padicEmpiricalMeasure`,
  `AddCircle.exists_invariant_probMeasure_padicOrbitClosure`.
- `\eqref{eq:cylinder-sum}`–`\eqref{eq:frostman-bound}`:
  `AddCircle.measure_orbitBasePCylinder_le`, `AddCircle.exists_frostman_bound_padicOrbitClosure`.
- `\label{mainTHM1}`, `\eqref{eq:main-conclusion}`–`\eqref{eq:infinite-conclusion}`:
  `AddCircle.gaugeHausdorffMeasure_logGauge_one_padicOrbitClosure_pos`,
  `AddCircle.ereal_liminf_mul_log_inv_pos_iff`,
  `AddCircle.gaugeHausdorffMeasure_padicOrbitClosure_pos_of_liminf_pos`,
  `AddCircle.gaugeHausdorffMeasure_padicOrbitClosure_eq_top_of_tendsto_atTop`.
- `\label{cor_cardinal_cont}`, `\eqref{eq:exceptional-positive}`:
  `AddCircle.gaugeHausdorffMeasure_logGauge_one_padicExceptionalSet_pos`,
  `AddCircle.cardinal_unitAddCircle_eq_continuum`,
  `AddCircle.cardinal_padicOrbitClosure_eq_continuum`,
  `AddCircle.cardinal_padicExceptionalSet_eq_continuum`,
  `AddCircle.padicExceptionalSet_pos_and_continuum_of_nonempty`.
- `\label{cor_dimlog_bound}`, `\eqref{eq:log-dimension-bound}`:
  `AddCircle.one_le_logHausdorffDim_padicOrbitClosure`,
  `AddCircle.one_le_logHausdorffDim_padicExceptionalSet`.
- Section 2.4 concluding remark on uniform Diophantine and linear return-time estimates:
  `AddCircle.gaugeHausdorffMeasure_logGauge_one_padicOrbitClosure_pos_of_return_bound`,
  `AddCircle.gaugeHausdorffMeasure_logGauge_one_padicOrbitClosure_pos_of_uniform_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter PaperLib Set
open scoped Cardinal ENNReal NNReal Topology

namespace AddCircle

/-! ### Empirical orbital measures and invariant probability measure on the orbit closure -/

/-- The empirical orbital measure $\mu_N = N^{-1} \sum_{k = 0}^{N - 1} \delta_{T_p^k x}$ on
`UnitAddCircle` along the forward `circleMulMap p` orbit of `x`. -/
noncomputable def padicEmpiricalMeasure (p : ℕ) (x : UnitAddCircle) (N : ℕ) :
    MeasureTheory.Measure UnitAddCircle :=
  (N : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range N, MeasureTheory.Measure.dirac ((circleMulMap p)^[k] x)

lemma padicEmpiricalMeasure_def (p : ℕ) (x : UnitAddCircle) (N : ℕ) :
    padicEmpiricalMeasure p x N =
      (N : ℝ≥0∞)⁻¹ •
        ∑ k ∈ Finset.range N, MeasureTheory.Measure.dirac ((circleMulMap p)^[k] x) := rfl

/-- For `1 ≤ N`, the empirical orbital measure `padicEmpiricalMeasure p x N` is a probability
measure on `UnitAddCircle`. -/
theorem isProbabilityMeasure_padicEmpiricalMeasure (p : ℕ) (x : UnitAddCircle) {N : ℕ}
    (hN : 1 ≤ N) :
    MeasureTheory.IsProbabilityMeasure (padicEmpiricalMeasure p x N) := by
  refine ⟨?_⟩
  rw [padicEmpiricalMeasure_def, smul_apply, sum_apply, smul_eq_mul]
  have hsum : (∑ k ∈ Finset.range N,
      MeasureTheory.Measure.dirac ((circleMulMap p)^[k] x) Set.univ) = (N : ℝ≥0∞) := by
    simp
  rw [hsum]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top N)

/-- Every empirical orbital measure `padicEmpiricalMeasure p x N` assigns zero mass to the
complement of `padicOrbitClosure p x`. -/
theorem padicEmpiricalMeasure_compl_padicOrbitClosure (p : ℕ) (x : UnitAddCircle) (N : ℕ) :
    padicEmpiricalMeasure p x N (padicOrbitClosure p x)ᶜ = 0 := by
  rw [padicEmpiricalMeasure_def, smul_apply, sum_apply, smul_eq_mul]
  have hmeas : MeasurableSet (padicOrbitClosure p x)ᶜ :=
    (isClosed_padicOrbitClosure p x).measurableSet.compl
  have hzero : ∀ k ∈ Finset.range N,
      MeasureTheory.Measure.dirac ((circleMulMap p)^[k] x) (padicOrbitClosure p x)ᶜ = 0 := by
    intro k _
    rw [MeasureTheory.Measure.dirac_apply' _ hmeas]
    exact Set.indicator_of_notMem
      (Set.notMem_compl_iff.mpr (orbit_mem_padicOrbitClosure p k x)) 1
  rw [Finset.sum_eq_zero hzero, mul_zero]

/-- Unsigned measure form of the telescoping identity
$(T_p)_* \mu_N + N^{-1} \delta_x = \mu_N + N^{-1} \delta_{T_p^N x}$ for
`padicEmpiricalMeasure p x N`. -/
theorem map_padicEmpiricalMeasure_add_dirac (p : ℕ) (x : UnitAddCircle) (N : ℕ) :
    (padicEmpiricalMeasure p x N).map (circleMulMap p) +
        (N : ℝ≥0∞)⁻¹ • MeasureTheory.Measure.dirac x =
      padicEmpiricalMeasure p x N +
        (N : ℝ≥0∞)⁻¹ • MeasureTheory.Measure.dirac ((circleMulMap p)^[N] x) := by
  have hmeas_T : Measurable (circleMulMap p) := (continuous_circleMulMap p).measurable
  ext s hs
  simp only [padicEmpiricalMeasure_def, add_apply,
    MeasureTheory.Measure.map_apply hmeas_T hs, smul_apply,
    sum_apply, smul_eq_mul, ← mul_add]
  congr 1
  have hpre : ∀ k : ℕ, MeasureTheory.Measure.dirac ((circleMulMap p)^[k] x)
      (circleMulMap p ⁻¹' s) =
      MeasureTheory.Measure.dirac ((circleMulMap p)^[k + 1] x) s := fun k ↦ by
    rw [MeasureTheory.Measure.dirac_apply' _ (hmeas_T hs),
      MeasureTheory.Measure.dirac_apply' _ hs, Function.iterate_succ_apply']
    by_cases hk : circleMulMap p ((circleMulMap p)^[k] x) ∈ s
    · rw [Set.indicator_of_mem (show (circleMulMap p)^[k] x ∈ circleMulMap p ⁻¹' s from hk),
        Set.indicator_of_mem hk]; rfl
    · rw [Set.indicator_of_notMem (show (circleMulMap p)^[k] x ∉ circleMulMap p ⁻¹' s from hk),
        Set.indicator_of_notMem hk]
  simp_rw [hpre]
  have h0 : MeasureTheory.Measure.dirac x s =
      MeasureTheory.Measure.dirac ((circleMulMap p)^[0] x) s := rfl
  rw [h0, ← Finset.sum_range_succ'
    (fun k ↦ MeasureTheory.Measure.dirac ((circleMulMap p)^[k] x) s) N, Finset.sum_range_succ]

/-- Asymptotic invariance telescoping identity for `padicEmpiricalMeasure`: for `1 ≤ N` and any
continuous observable `g : UnitAddCircle → ℝ`, the difference between the orbital averages of
`g ∘ circleMulMap p` and `g` equals `(g ((circleMulMap p)^[N] x) - g x) / N`. -/
theorem integral_circleMulMap_sub_padicEmpiricalMeasure (p : ℕ) (x : UnitAddCircle) {N : ℕ}
    (hN : 1 ≤ N) {g : UnitAddCircle → ℝ} (hg : Continuous g) :
    (∫ y, g (circleMulMap p y) ∂padicEmpiricalMeasure p x N) -
        (∫ y, g y ∂padicEmpiricalMeasure p x N) =
      (g ((circleMulMap p)^[N] x) - g x) / (N : ℝ) := by
  have : MeasureTheory.IsProbabilityMeasure (padicEmpiricalMeasure p x N) :=
    isProbabilityMeasure_padicEmpiricalMeasure p x hN
  have hN_ne0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinv_ne_top : (N : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hN_ne0
  have hmeas_T : Measurable (circleMulMap p) := (continuous_circleMulMap p).measurable
  have hint_emp : MeasureTheory.Integrable g (padicEmpiricalMeasure p x N) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hint_map : MeasureTheory.Integrable g
      ((padicEmpiricalMeasure p x N).map (circleMulMap p)) :=
    (MeasureTheory.integrable_map_measure hg.aestronglyMeasurable hmeas_T.aemeasurable).mpr
      ((hg.comp (continuous_circleMulMap p)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have hint_dx : MeasureTheory.Integrable g
      ((N : ℝ≥0∞)⁻¹ • MeasureTheory.Measure.dirac x) :=
    (MeasureTheory.integrable_dirac (by simp)).smul_measure hinv_ne_top
  have hint_dN : MeasureTheory.Integrable g
      ((N : ℝ≥0∞)⁻¹ • MeasureTheory.Measure.dirac ((circleMulMap p)^[N] x)) :=
    (MeasureTheory.integrable_dirac (by simp)).smul_measure hinv_ne_top
  have heq := congrArg (fun ν : MeasureTheory.Measure UnitAddCircle ↦ ∫ y, g y ∂ν)
    (map_padicEmpiricalMeasure_add_dirac p x N)
  rw [MeasureTheory.integral_add_measure hint_map hint_dx,
    MeasureTheory.integral_add_measure hint_emp hint_dN,
    MeasureTheory.integral_map hmeas_T.aemeasurable hg.aestronglyMeasurable,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, smul_eq_mul] at heq
  rw [inv_mul_eq_div, inv_mul_eq_div] at heq
  rw [sub_div]
  linarith

/-- Krylov–Bogolyubov invariant probability measure on the orbit closure: for every `p : ℕ` and
`x : UnitAddCircle`, `padicOrbitClosure p x` supports a `circleMulMap p`-invariant Borel
probability measure on `UnitAddCircle`. -/
theorem exists_invariant_probMeasure_padicOrbitClosure (p : ℕ) (x : UnitAddCircle) :
    ∃ μ : MeasureTheory.Measure UnitAddCircle,
      MeasureTheory.IsProbabilityMeasure μ ∧
      MeasureTheory.MeasurePreserving (circleMulMap p) μ μ ∧
      μ (padicOrbitClosure p x)ᶜ = 0 := by
  let F : Set UnitAddCircle := padicOrbitClosure p x
  have : CompactSpace F := isCompact_iff_compactSpace.mp (isCompact_padicOrbitClosure p x)
  have : Nonempty F := (nonempty_padicOrbitClosure p x).to_subtype
  let T_F : F → F := (mapsTo_circleMulMap_padicOrbitClosure p x).restrict (circleMulMap p) F F
  have hT_F : Continuous T_F :=
    ((continuous_circleMulMap p).comp continuous_subtype_val).subtype_mk
      fun y ↦ mapsTo_circleMulMap_padicOrbitClosure p x y.2
  obtain ⟨ν, hν⟩ := Dynamics.nonempty_invariantProbMeasures hT_F
  rw [Dynamics.mem_invariantProbMeasures_iff] at hν
  let μ : MeasureTheory.Measure UnitAddCircle := (ν : MeasureTheory.Measure F).map Subtype.val
  have hprob : MeasureTheory.IsProbabilityMeasure μ :=
    (MeasureTheory.Measure.isProbabilityMeasure_map_iff
      measurable_subtype_coe.aemeasurable).mpr inferInstance
  have hmeas_T : Measurable (circleMulMap p) := (continuous_circleMulMap p).measurable
  have hcomm : circleMulMap p ∘ (Subtype.val : F → UnitAddCircle) = Subtype.val ∘ T_F := rfl
  have hpres : MeasureTheory.MeasurePreserving (circleMulMap p) μ μ := by
    refine ⟨hmeas_T, ?_⟩
    calc μ.map (circleMulMap p)
        = (ν : MeasureTheory.Measure F).map (circleMulMap p ∘ Subtype.val) :=
          MeasureTheory.Measure.map_map hmeas_T measurable_subtype_coe
      _ = (ν : MeasureTheory.Measure F).map (Subtype.val ∘ T_F) := by rw [hcomm]
      _ = ((ν : MeasureTheory.Measure F).map T_F).map Subtype.val :=
          (MeasureTheory.Measure.map_map measurable_subtype_coe hT_F.measurable).symm
      _ = μ := by rw [hν.map_eq]
  have hsupp : μ Fᶜ = 0 := by
    rw [MeasureTheory.Measure.map_apply measurable_subtype_coe
      (isClosed_padicOrbitClosure p x).measurableSet.compl]
    have hempty : (Subtype.val : F → UnitAddCircle) ⁻¹' Fᶜ = ∅ := by
      ext y; exact ⟨fun hy ↦ hy y.2, False.elim⟩
    rw [hempty, MeasureTheory.measure_empty]
  exact ⟨μ, hprob, hpres, hsupp⟩

/-! ### Cylinder measure and Frostman bounds -/

private lemma measure_inter_padicOrbitClosure_eq {p : ℕ} {x : UnitAddCircle}
    {μ : MeasureTheory.Measure UnitAddCircle} (hsupp : μ (padicOrbitClosure p x)ᶜ = 0)
    (s : Set UnitAddCircle) :
    μ (s ∩ padicOrbitClosure p x) = μ s := by
  refine le_antisymm (MeasureTheory.measure_mono Set.inter_subset_left) ?_
  calc μ s
      ≤ μ (s ∩ padicOrbitClosure p x ∪ s ∩ (padicOrbitClosure p x)ᶜ) :=
        MeasureTheory.measure_mono fun y hy ↦ by
          by_cases hyF : y ∈ padicOrbitClosure p x
          · exact Or.inl ⟨hy, hyF⟩
          · exact Or.inr ⟨hy, hyF⟩
    _ ≤ μ (s ∩ padicOrbitClosure p x) + μ (s ∩ (padicOrbitClosure p x)ᶜ) :=
        MeasureTheory.measure_union_le _ _
    _ ≤ μ (s ∩ padicOrbitClosure p x) + μ (padicOrbitClosure p x)ᶜ :=
        add_le_add le_rfl (MeasureTheory.measure_mono Set.inter_subset_right)
    _ = μ (s ∩ padicOrbitClosure p x) := by rw [hsupp, add_zero]

private lemma measure_orbitBasePCylinder_le_of_pairwiseDisjoint {p C n : ℕ} {x : UnitAddCircle}
    {μ : MeasureTheory.Measure UnitAddCircle} [MeasureTheory.IsProbabilityMeasure μ]
    (hpres : MeasureTheory.MeasurePreserving (circleMulMap p) μ μ)
    (hsupp : μ (padicOrbitClosure p x)ᶜ = 0) {w : Fin n → Fin p}
    (hdisj : (Set.Iic (n - C)).PairwiseDisjoint
      (fun i : ℕ ↦ (circleMulMap p)^[i] ⁻¹' orbitBasePCylinder p x w ∩ padicOrbitClosure p x)) :
    μ (orbitBasePCylinder p x w) ≤ 1 / ((n - C + 1 : ℕ) : ℝ≥0∞) := by
  let A : ℕ → Set UnitAddCircle :=
    fun i ↦ (circleMulMap p)^[i] ⁻¹' orbitBasePCylinder p x w ∩ padicOrbitClosure p x
  have hA_meas : ∀ i : ℕ, MeasurableSet (A i) := fun i ↦
    (((continuous_circleMulMap p).iterate i).measurable
      (measurableSet_orbitBasePCylinder p x w)).inter
      (isClosed_padicOrbitClosure p x).measurableSet
  have hA_eq : ∀ i : ℕ, μ (A i) = μ (orbitBasePCylinder p x w) := fun i ↦ by
    dsimp only [A]
    rw [measure_inter_padicOrbitClosure_eq hsupp,
      (hpres.iterate i).measure_preimage
        (measurableSet_orbitBasePCylinder p x w).nullMeasurableSet]
  have hdisj_fin : (Finset.range (n - C + 1) : Set ℕ).PairwiseDisjoint A :=
    hdisj.subset fun i hi ↦
      Set.mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hi)))
  have hsum_le : ((n - C + 1 : ℕ) : ℝ≥0∞) * μ (orbitBasePCylinder p x w) ≤ 1 := by
    calc ((n - C + 1 : ℕ) : ℝ≥0∞) * μ (orbitBasePCylinder p x w)
        = ∑ i ∈ Finset.range (n - C + 1), μ (A i) := by
          simp_rw [hA_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = μ (⋃ i ∈ Finset.range (n - C + 1), A i) :=
          (MeasureTheory.measure_biUnion_finset hdisj_fin fun i _ ↦ hA_meas i).symm
      _ ≤ μ Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
      _ = 1 := MeasureTheory.measure_univ
  have hne0 : ((n - C + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnetop : ((n - C + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  exact (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop)).mpr
    (by rwa [mul_comm])

/-- Cylinder measure upper bound: if $p$ is prime, $m_p(x) > 0$, and $\mu$ is a
`circleMulMap p`-invariant Borel probability measure supported on $F_p(x)$, then every relative
base-$p$ cylinder `[w]` of order `n > padicReturnConst p x` has measure at most
`1 / (n - padicReturnConst p x + 1)`. -/
theorem measure_orbitBasePCylinder_le {p n : ℕ} (hp : p.Prime) {x : UnitAddCircle}
    (hx : 0 < padicLittlewoodLiminf p x) {μ : MeasureTheory.Measure UnitAddCircle}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hpres : MeasureTheory.MeasurePreserving (circleMulMap p) μ μ)
    (hsupp : μ (padicOrbitClosure p x)ᶜ = 0)
    (hn : padicReturnConst p x < n) (w : Fin n → Fin p) :
    μ (orbitBasePCylinder p x w) ≤ 1 / ((n - padicReturnConst p x + 1 : ℕ) : ℝ≥0∞) :=
  measure_orbitBasePCylinder_le_of_pairwiseDisjoint hpres hsupp
    (pairwiseDisjoint_preimage_orbitBasePCylinder hp hx hn w)

private lemma abs_coe_equivIco_sub_eq_norm_of_mem_Icc {β : ℝ} (hβ : 0 < β)
    {y₁ y₂ : UnitAddCircle}
    (hy₁ : (AddCircle.equivIco 1 0 y₁ : ℝ) ∈ Set.Icc β (1 - β))
    (hy₂ : (AddCircle.equivIco 1 0 y₂ : ℝ) ∈ Set.Icc β (1 - β))
    (hnorm : ‖y₁ - y₂‖ ≤ β / 2) :
    |(AddCircle.equivIco 1 0 y₁ : ℝ) - (AddCircle.equivIco 1 0 y₂ : ℝ)| = ‖y₁ - y₂‖ := by
  set t₁ : ℝ := (AddCircle.equivIco 1 0 y₁ : ℝ)
  set t₂ : ℝ := (AddCircle.equivIco 1 0 y₂ : ℝ)
  have hy_sub : y₁ - y₂ = ((t₁ - t₂ : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, AddCircle.coe_equivIco, AddCircle.coe_equivIco]
  have hnorm_eq : ‖y₁ - y₂‖ = |(t₁ - t₂) - (round (t₁ - t₂) : ℝ)| := by
    rw [hy_sub, UnitAddCircle.norm_eq]
  have hdiff : |t₁ - t₂| ≤ 1 - 2 * β :=
    abs_le.mpr ⟨by linarith [hy₁.1, hy₂.2], by linarith [hy₁.2, hy₂.1]⟩
  have hk0 : round (t₁ - t₂) = 0 := by
    by_contra hk
    have hk1 : (1 : ℝ) ≤ |(round (t₁ - t₂) : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have htri : |(round (t₁ - t₂) : ℝ)| ≤ |(t₁ - t₂) - (round (t₁ - t₂) : ℝ)| + |t₁ - t₂| := by
      have h := abs_sub_le (round (t₁ - t₂) : ℝ) (t₁ - t₂) 0
      rwa [sub_zero, sub_zero, abs_sub_comm] at h
    linarith
  simpa [hk0] using hnorm_eq.symm

private lemma eq_zero_of_forall_le_inv_nat_add_two {a : ℝ≥0∞}
    (ha : ∀ m : ℕ, a ≤ 1 / ((m + 2 : ℕ) : ℝ≥0∞)) : a = 0 := by
  by_contra ha0
  have hinv_top : a⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr ha0
  obtain ⟨m, hm⟩ := exists_nat_gt a⁻¹.toReal
  have hlt : a⁻¹ < ((m + 2 : ℕ) : ℝ≥0∞) := by
    calc a⁻¹ = ENNReal.ofReal a⁻¹.toReal := (ENNReal.ofReal_toReal hinv_top).symm
      _ ≤ ENNReal.ofReal (m : ℝ) := ENNReal.ofReal_le_ofReal hm.le
      _ = (m : ℝ≥0∞) := ENNReal.ofReal_natCast m
      _ < ((m + 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : m < m + 2)
  have hle := ha m
  rw [one_div] at hle
  have hlt_inv : ((m + 2 : ℕ) : ℝ≥0∞)⁻¹ < (a⁻¹)⁻¹ :=
    ENNReal.inv_lt_inv.mpr hlt
  rw [inv_inv] at hlt_inv
  exact hlt_inv.not_ge hle

private lemma exists_frostman_bound_of_cylinder_le {p C : ℕ} (hp : 2 ≤ p) {x : UnitAddCircle}
    {β : ℝ} (hβ : 0 < β) {μ : MeasureTheory.Measure UnitAddCircle}
    (hsupp : μ (padicOrbitClosure p x)ᶜ = 0)
    (hIcc : ∀ y ∈ padicOrbitClosure p x,
      (AddCircle.equivIco 1 0 y : ℝ) ∈ Set.Icc β (1 - β))
    (hcyl : ∀ {n : ℕ}, C < n → ∀ w : Fin n → Fin p,
      μ (orbitBasePCylinder p x w) ≤ 1 / ((n - C + 1 : ℕ) : ℝ≥0∞)) :
    ∃ c > 0, ∃ r₀ > 0, ∀ U : Set UnitAddCircle, MeasurableSet U → Metric.diam U ≤ r₀ →
      μ U ≤ ENNReal.ofReal (c * MeasureTheory.logGauge 1 (Metric.diam U)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hp_pos : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp1
  let c : ℝ := 6 * Real.log p
  have hc_pos : 0 < c := by positivity
  let r₀ : ℝ := min (β / 2) (min (Real.exp (-1) / 2) (1 / (p : ℝ) ^ (2 * C + 2)))
  have hr₀_pos : 0 < r₀ :=
    lt_min (half_pos hβ)
      (lt_min (half_pos (Real.exp_pos (-1))) (one_div_pos.mpr (pow_pos hp_pos _)))
  refine ⟨c, hc_pos, r₀, hr₀_pos, fun U _ hdiam ↦ ?_⟩
  let F : Set UnitAddCircle := padicOrbitClosure p x
  let V : Set UnitAddCircle := U ∩ F
  have hμV : μ U = μ V := (measure_inter_padicOrbitClosure_eq hsupp U).symm
  rcases V.eq_empty_or_nonempty with hV_empty | hV_ne
  · rw [hμV, hV_empty, MeasureTheory.measure_empty]
    exact zero_le
  have hU_bdd : Bornology.IsBounded U := isCompact_univ.isBounded.subset (Set.subset_univ U)
  set r : ℝ := Metric.diam U
  have hr_nonneg : 0 ≤ r := Metric.diam_nonneg
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · obtain ⟨y₀, hy₀U, hy₀F⟩ := hV_ne
    have hV_sub : V ⊆ {y₀} := fun y ⟨hyU, _⟩ ↦ by
      have hd : dist y y₀ ≤ r := Metric.dist_le_diam_of_mem hU_bdd hyU hy₀U
      exact Set.mem_singleton_iff.mpr (dist_le_zero.mp (hd.trans_eq hr0.symm))
    have hμ0 : μ U = 0 := eq_zero_of_forall_le_inv_nat_add_two fun m ↦ by
      let n : ℕ := C + m + 1
      have hnC : C < n := by omega
      have hy₀_mem : y₀ ∈ ⋃ w : Fin n → Fin p, orbitBasePCylinder p x w := by
        rw [iUnion_orbitBasePCylinder_eq hp x]; exact hy₀F
      obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hy₀_mem
      have hsub_w : V ⊆ orbitBasePCylinder p x w :=
        hV_sub.trans (Set.singleton_subset_iff.mpr hw)
      have hsub_eq : n - C + 1 = m + 2 := by omega
      calc μ U = μ V := hμV
        _ ≤ μ (orbitBasePCylinder p x w) := MeasureTheory.measure_mono hsub_w
        _ ≤ 1 / ((n - C + 1 : ℕ) : ℝ≥0∞) := hcyl hnC w
        _ = 1 / ((m + 2 : ℕ) : ℝ≥0∞) := by rw [hsub_eq]
    rw [hμ0]; exact zero_le
  · have hr_β : r ≤ β / 2 := hdiam.trans (min_le_left _ _)
    have hr_exp : r < Real.exp (-1) :=
      (hdiam.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
        (half_lt_self (Real.exp_pos (-1)))
    have hr_pow : r ≤ 1 / (p : ℝ) ^ (2 * C + 2) :=
      hdiam.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpow_le_inv : (p : ℝ) ^ (2 * C + 2) ≤ 1 / r :=
      (le_div_iff₀ hr_pos).mpr
        ((mul_le_mul_of_nonneg_left hr_pow (pow_pos hp_pos _).le).trans_eq
          (mul_one_div_cancel (pow_pos hp_pos _).ne'))
    have hlogb_ge : ((2 * C + 2 : ℕ) : ℝ) ≤ Real.logb p (1 / r) := by
      have h := Real.logb_le_logb_of_le hp1 (pow_pos hp_pos _) hpow_le_inv
      rwa [Real.logb_pow, Real.logb_self_eq_one hp1, mul_one] at h
    have hlogb_nonneg : 0 ≤ Real.logb p (1 / r) := (Nat.cast_nonneg _).trans hlogb_ge
    let n : ℕ := ⌊Real.logb p (1 / r)⌋₊
    have hn_ge : 2 * C + 2 ≤ n := (Nat.le_floor_iff hlogb_nonneg).mpr hlogb_ge
    have hnC : C < n := by omega
    have hn_le_logb : (n : ℝ) ≤ Real.logb p (1 / r) := Nat.floor_le hlogb_nonneg
    have hlogb_lt : Real.logb p (1 / r) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hr_le_pn : r ≤ 1 / (p : ℝ) ^ n := by
      have hrpow : (p : ℝ) ^ (n : ℝ) ≤ (p : ℝ) ^ Real.logb p (1 / r) :=
        Real.rpow_le_rpow_of_exponent_le hp1.le hn_le_logb
      rw [Real.rpow_natCast, Real.rpow_logb hp_pos hp1.ne' (one_div_pos.mpr hr_pos)] at hrpow
      exact (le_div_iff₀ (pow_pos hp_pos n)).mpr
        ((mul_comm r ((p : ℝ) ^ n)).trans_le ((le_div_iff₀ hr_pos).mp hrpow))
    let T_set : Set ℝ := (fun y : UnitAddCircle ↦ (AddCircle.equivIco 1 0 y : ℝ)) '' V
    have hT_ne : T_set.Nonempty := hV_ne.image _
    have hT_bdd : BddBelow T_set := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, _, rfl⟩
      exact (AddCircle.equivIco 1 0 y).2.1
    let a : ℝ := sInf T_set
    have hV_Icc : ∀ y ∈ V, (AddCircle.equivIco 1 0 y : ℝ) ∈ Set.Icc a (a + r) := by
      intro y₁ hy₁
      refine ⟨csInf_le hT_bdd ⟨y₁, hy₁, rfl⟩, ?_⟩
      suffices (AddCircle.equivIco 1 0 y₁ : ℝ) - r ≤ a by linarith
      refine le_csInf hT_ne ?_
      rintro _ ⟨y₂, hy₂, rfl⟩
      have hd : ‖y₁ - y₂‖ ≤ r := by
        simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hU_bdd hy₁.1 hy₂.1
      have habs : |(AddCircle.equivIco 1 0 y₁ : ℝ) - (AddCircle.equivIco 1 0 y₂ : ℝ)| =
          ‖y₁ - y₂‖ :=
        abs_coe_equivIco_sub_eq_norm_of_mem_Icc hβ (hIcc y₁ hy₁.2) (hIcc y₂ hy₂.2)
          (hd.trans hr_β)
      have hsub_le : (AddCircle.equivIco 1 0 y₁ : ℝ) - (AddCircle.equivIco 1 0 y₂ : ℝ) ≤ r :=
        (le_abs_self _).trans (habs.le.trans hd)
      linarith
    classical
    let S : Finset (Fin n → Fin p) := Finset.univ.filter fun w : Fin n → Fin p ↦
      (Set.Ico (basePVal p w) (basePVal p w + 1 / (p : ℝ) ^ n) ∩ Set.Icc a (a + r)).Nonempty
    have hS_card : S.card ≤ 3 :=
      card_basePCylinder_inter_Icc_le_three hp n (by linarith [hr_le_pn])
    have hV_cov : V ⊆ ⋃ w ∈ S, orbitBasePCylinder p x w := by
      intro y hy
      have hy_union : y ∈ ⋃ w : Fin n → Fin p, orbitBasePCylinder p x w := by
        rw [iUnion_orbitBasePCylinder_eq hp x]; exact hy.2
      obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hy_union
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩) hw
      exact ⟨(AddCircle.equivIco 1 0 y : ℝ),
        mem_basePCylinderSet_iff.mp (mem_orbitBasePCylinder_iff.mp hw).1, hV_Icc y hy⟩
    have hlog_pos : 0 < Real.log (1 / r) :=
      Real.log_pos ((one_lt_div hr_pos).mpr
        (hr_exp.trans (Real.exp_lt_one_iff.mpr (by norm_num))))
    have hden_pos : (0 : ℝ) < ((n - C + 1 : ℕ) : ℝ) := by positivity
    have hreal_bound : 3 / ((n - C + 1 : ℕ) : ℝ) ≤ c * MeasureTheory.logGauge 1 r := by
      rw [MeasureTheory.logGauge_one_of_lt_exp_neg_one hr_pos hr_exp]
      have h2n : (n : ℝ) + 1 ≤ 2 * ((n - C + 1 : ℕ) : ℝ) := by
        have hnat : n + 1 ≤ 2 * (n - C + 1) := by omega
        exact_mod_cast hnat
      have hlog_lt : Real.log (1 / r) < 2 * ((n - C + 1 : ℕ) : ℝ) * Real.log p := by
        have hdiv : Real.log (1 / r) / Real.log p < 2 * ((n - C + 1 : ℕ) : ℝ) := by
          rw [← Real.logb]; exact hlogb_lt.trans_le h2n
        exact (div_lt_iff₀ hlogp_pos).mp hdiv
      rw [div_le_iff₀ hden_pos]
      have hmul : 3 * Real.log (1 / r) ≤
          (6 * Real.log p) * ((n - C + 1 : ℕ) : ℝ) := by linarith
      calc (3 : ℝ) ≤ (6 * Real.log p) * ((n - C + 1 : ℕ) : ℝ) / Real.log (1 / r) :=
            (le_div_iff₀ hlog_pos).mpr hmul
        _ = c * (1 / Real.log (1 / r)) * ((n - C + 1 : ℕ) : ℝ) := by
            dsimp only [c]; ring
    calc μ U = μ V := hμV
      _ ≤ μ (⋃ w ∈ S, orbitBasePCylinder p x w) := MeasureTheory.measure_mono hV_cov
      _ ≤ ∑ w ∈ S, μ (orbitBasePCylinder p x w) := MeasureTheory.measure_biUnion_finset_le S _
      _ ≤ ∑ _w ∈ S, (1 / ((n - C + 1 : ℕ) : ℝ≥0∞)) :=
          Finset.sum_le_sum fun w _ ↦ hcyl hnC w
      _ = (S.card : ℝ≥0∞) * (1 / ((n - C + 1 : ℕ) : ℝ≥0∞)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (1 / ((n - C + 1 : ℕ) : ℝ≥0∞)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card) zero_le
      _ = ENNReal.ofReal (3 / ((n - C + 1 : ℕ) : ℝ)) := by
          rw [ENNReal.ofReal_div_of_pos hden_pos, ENNReal.ofReal_ofNat,
            ENNReal.ofReal_natCast, mul_one_div]
      _ ≤ ENNReal.ofReal (c * MeasureTheory.logGauge 1 r) :=
          ENNReal.ofReal_le_ofReal hreal_bound

/-- Frostman upper bound on the orbit closure: if $p$ is prime, $m_p(x) > 0$, and $\mu$ is a
`circleMulMap p`-invariant Borel probability measure supported on $F_p(x)$, then there exist
constants $c > 0$ and $r_0 > 0$ such that $\mu(U) \le c \, h_1(\mathrm{diam}\, U)$ for every Borel
set $U \subseteq \mathbb{T}$ with $\mathrm{diam}\, U \le r_0$. -/
theorem exists_frostman_bound_padicOrbitClosure {p : ℕ} (hp : p.Prime) {x : UnitAddCircle}
    (hx : 0 < padicLittlewoodLiminf p x) {μ : MeasureTheory.Measure UnitAddCircle}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hpres : MeasureTheory.MeasurePreserving (circleMulMap p) μ μ)
    (hsupp : μ (padicOrbitClosure p x)ᶜ = 0) :
    ∃ c > 0, ∃ r₀ > 0, ∀ U : Set UnitAddCircle, MeasurableSet U → Metric.diam U ≤ r₀ →
      μ U ≤ ENNReal.ofReal (c * MeasureTheory.logGauge 1 (Metric.diam U)) :=
  exists_frostman_bound_of_cylinder_le hp.two_le (padicOrbitInf_pos hp hx) hsupp
    (fun _ hy ↦ coe_equivIco_mem_Icc_of_mem_padicOrbitClosure hp hx hy)
    (fun hn w ↦ measure_orbitBasePCylinder_le hp hx hpres hsupp hn w)

/-! ### Main logarithmic Hausdorff measure results on the orbit closure -/

/-- For every prime $p$ and every $x \in \mathbb{T}$ with $m_p(x) > 0$, the orbit closure
$F_p(x)$ has strictly positive $h_1$-Hausdorff measure $\mathcal{H}^{h_1}(F_p(x)) > 0$. -/
theorem gaugeHausdorffMeasure_logGauge_one_padicOrbitClosure_pos {p : ℕ} (hp : p.Prime)
    {x : UnitAddCircle} (hx : 0 < padicLittlewoodLiminf p x) :
    0 < MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge 1) (padicOrbitClosure p x) := by
  obtain ⟨μ, hprob, hpres, hsupp⟩ := exists_invariant_probMeasure_padicOrbitClosure p x
  obtain ⟨c, hc, r₀, hr₀, hU⟩ := exists_frostman_bound_padicOrbitClosure hp hx hpres hsupp
  exact MeasureTheory.gaugeHausdorffMeasure_pos_of_forall_measurableSet_diam_le
    (MeasureTheory.logGauge_zero 1) hsupp hc hr₀ fun U hUm _ hdiam ↦ hU U hUm hdiam

/-- Extended-real characterization of $\liminf_{r \to 0^+} h(r) \log(1 / r) > 0$: the `EReal`
lower limit at $0^+$ is strictly positive if and only if $h(r) \log(1 / r)$ is eventually bounded
below by a positive real constant on $(0, \infty)$ near $0$. -/
theorem ereal_liminf_mul_log_inv_pos_iff {h : ℝ → ℝ} :
    0 < Filter.liminf (fun r : ℝ ↦ ((h r * Real.log (1 / r) : ℝ) : EReal)) (𝓝[>] 0) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] 0, c ≤ h r * Real.log (1 / r) := by
  refine ⟨fun hlim ↦ ?_, fun ⟨c, hc, hev⟩ ↦ ?_⟩
  · have hex : ∃ c : ℝ, 0 < c ∧
        (c : EReal) < Filter.liminf (fun r : ℝ ↦ ((h r * Real.log (1 / r) : ℝ) : EReal))
          (𝓝[>] 0) := by
      generalize hL :
        Filter.liminf (fun r : ℝ ↦ ((h r * Real.log (1 / r) : ℝ) : EReal)) (𝓝[>] 0) = L at hlim
      induction L using EReal.rec with
      | bot => exact absurd hlim (not_lt_of_ge bot_le)
      | coe a =>
        have ha : 0 < a := EReal.coe_pos.mp hlim
        exact ⟨a / 2, half_pos ha, EReal.coe_lt_coe_iff.mpr (half_lt_self ha)⟩
      | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
    obtain ⟨c, hc, hcL⟩ := hex
    refine ⟨c, hc, ?_⟩
    filter_upwards [Filter.eventually_lt_of_lt_liminf hcL] with r hr
    exact (EReal.coe_lt_coe_iff.mp hr).le
  · have hc0 : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc
    refine hc0.trans_le (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
    filter_upwards [hev] with r hr using EReal.coe_le_coe_iff.mpr hr

/-- General gauge positivity on the orbit closure: if $p$ is prime, $m_p(x) > 0$, and
$\liminf_{r \to 0^+} h(r) \log(1 / r) > 0$ in `EReal`, then $\mathcal{H}^h(F_p(x)) > 0$. -/
theorem gaugeHausdorffMeasure_padicOrbitClosure_pos_of_liminf_pos {p : ℕ} (hp : p.Prime)
    {x : UnitAddCircle} (hx : 0 < padicLittlewoodLiminf p x) {h : ℝ → ℝ}
    (hlim : 0 < Filter.liminf (fun r : ℝ ↦ ((h r * Real.log (1 / r) : ℝ) : EReal)) (𝓝[>] 0)) :
    0 < MeasureTheory.gaugeHausdorffMeasure h (padicOrbitClosure p x) := by
  obtain ⟨c, hc, hev⟩ := ereal_liminf_mul_log_inv_pos_iff.mp hlim
  have hdom : ∀ᶠ r in 𝓝[>] 0, MeasureTheory.logGauge 1 r ≤ c⁻¹ * h r := by
    filter_upwards [hev, Ioo_mem_nhdsGT (Real.exp_pos (-1))] with r hr hmem
    have hlog_pos : 0 < Real.log (1 / r) :=
      Real.log_pos ((one_lt_div hmem.1).mpr
        (hmem.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))))
    rw [MeasureTheory.logGauge_one_of_lt_exp_neg_one hmem.1 hmem.2, one_div]
    have h1 : c * (Real.log (1 / r))⁻¹ ≤ h r := by
      have := mul_le_mul_of_nonneg_right hr (inv_pos.mpr hlog_pos).le
      rwa [mul_assoc, mul_inv_cancel₀ hlog_pos.ne', mul_one] at this
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc).le
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
  have hle := MeasureTheory.Measure.le_iff'.mp
    (MeasureTheory.gaugeHausdorffMeasure_le_smul_of_eventually_le (X := UnitAddCircle)
      (inv_pos.mpr hc) hdom) (padicOrbitClosure p x)
  rw [smul_apply, smul_eq_mul] at hle
  have hpos := (gaugeHausdorffMeasure_logGauge_one_padicOrbitClosure_pos hp hx).trans_le hle
  exact pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hpos

/-- Infinite gauge Hausdorff measure on the orbit closure: if $p$ is prime, $m_p(x) > 0$, and
$h(r) \log(1 / r) \to +\infty$ as $r \to 0^+$, then $\mathcal{H}^h(F_p(x)) = \infty$. -/
theorem gaugeHausdorffMeasure_padicOrbitClosure_eq_top_of_tendsto_atTop {p : ℕ} (hp : p.Prime)
    {x : UnitAddCircle} (hx : 0 < padicLittlewoodLiminf p x) {h : ℝ → ℝ}
    (htend : Filter.Tendsto (fun r : ℝ ↦ h r * Real.log (1 / r)) (𝓝[>] 0) Filter.atTop) :
    MeasureTheory.gaugeHausdorffMeasure h (padicOrbitClosure p x) = ⊤ := by
  refine MeasureTheory.gaugeHausdorffMeasure_eq_top_of_tendsto_div_atTop
    (g := MeasureTheory.logGauge 1) ?_ ?_
    (gaugeHausdorffMeasure_logGauge_one_padicOrbitClosure_pos hp hx)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (MeasureTheory.isDimensionFunction_logGauge zero_lt_one).pos hr
  · refine htend.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with r hr
    rw [MeasureTheory.logGauge_one_of_lt_exp_neg_one hr.1 hr.2]
    simp only [one_div, div_inv_eq_mul]

/-! ### Exceptional set measure, continuum cardinality, and logarithmic Hausdorff dimension -/

/-- If the $p$-adic Littlewood exceptional set $E_p$ is nonempty for a prime $p$, then its
$h_1$-Hausdorff measure is strictly positive: $\mathcal{H}^{h_1}(E_p) > 0$. -/
theorem gaugeHausdorffMeasure_logGauge_one_padicExceptionalSet_pos {p : ℕ} (hp : p.Prime)
    (hne : (padicExceptionalSet p).Nonempty) :
    0 < MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge 1) (padicExceptionalSet p) := by
  obtain ⟨x, hx⟩ := hne
  exact (gaugeHausdorffMeasure_logGauge_one_padicOrbitClosure_pos hp
    (mem_padicExceptionalSet_iff.mp hx)).trans_le
    (MeasureTheory.measure_mono (padicOrbitClosure_subset_padicExceptionalSet hp hx))

/-- The additive unit circle `UnitAddCircle` has cardinality equal to the continuum
$\mathfrak{c}$. -/
theorem cardinal_unitAddCircle_eq_continuum :
    Cardinal.mk UnitAddCircle = Cardinal.continuum := by
  rw [Cardinal.mk_congr (AddCircle.equivIco 1 0)]
  exact Cardinal.mk_Ico_real (by norm_num)

/-- For every prime $p$ and every $x \in \mathbb{T}$ with $m_p(x) > 0$, the orbit closure
$F_p(x)$ has cardinality continuum. -/
theorem cardinal_padicOrbitClosure_eq_continuum {p : ℕ} (hp : p.Prime) {x : UnitAddCircle}
    (hx : 0 < padicLittlewoodLiminf p x) :
    Cardinal.mk (padicOrbitClosure p x) = Cardinal.continuum :=
  MeasureTheory.cardinal_eq_continuum_of_isClosed_subset_of_gaugeHausdorffMeasure_pos
    cardinal_unitAddCircle_eq_continuum.le Subset.rfl (isClosed_padicOrbitClosure p x)
    (gaugeHausdorffMeasure_logGauge_one_padicOrbitClosure_pos hp hx)

/-- If the $p$-adic Littlewood exceptional set $E_p$ is nonempty for a prime $p$, then $E_p$ has
cardinality continuum. -/
theorem cardinal_padicExceptionalSet_eq_continuum {p : ℕ} (hp : p.Prime)
    (hne : (padicExceptionalSet p).Nonempty) :
    Cardinal.mk (padicExceptionalSet p) = Cardinal.continuum := by
  obtain ⟨x, hx⟩ := hne
  exact MeasureTheory.cardinal_eq_continuum_of_isClosed_subset_of_gaugeHausdorffMeasure_pos
    cardinal_unitAddCircle_eq_continuum.le (padicOrbitClosure_subset_padicExceptionalSet hp hx)
    (isClosed_padicOrbitClosure p x)
    (gaugeHausdorffMeasure_logGauge_one_padicOrbitClosure_pos hp
      (mem_padicExceptionalSet_iff.mp hx))

/-- Combined measure and cardinality consequence for a nonempty $p$-adic Littlewood exceptional set
$E_p$ ($p$ prime): $\mathcal{H}^{h_1}(E_p) > 0$ and $|E_p| = \mathfrak{c}$. -/
theorem padicExceptionalSet_pos_and_continuum_of_nonempty {p : ℕ} (hp : p.Prime)
    (hne : (padicExceptionalSet p).Nonempty) :
    0 < MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge 1) (padicExceptionalSet p) ∧
      Cardinal.mk (padicExceptionalSet p) = Cardinal.continuum :=
  ⟨gaugeHausdorffMeasure_logGauge_one_padicExceptionalSet_pos hp hne,
    cardinal_padicExceptionalSet_eq_continuum hp hne⟩

/-- For every prime $p$ and every $x \in \mathbb{T}$ with $m_p(x) > 0$, the logarithmic Hausdorff
dimension of the orbit closure $F_p(x)$ is at least $1$: $\dim_{\log} F_p(x) \ge 1$. -/
theorem one_le_logHausdorffDim_padicOrbitClosure {p : ℕ} (hp : p.Prime) {x : UnitAddCircle}
    (hx : 0 < padicLittlewoodLiminf p x) :
    1 ≤ MeasureTheory.logHausdorffDim (padicOrbitClosure p x) :=
  MeasureTheory.one_le_logHausdorffDim_of_ne_zero
    (gaugeHausdorffMeasure_logGauge_one_padicOrbitClosure_pos hp hx).ne'

/-- If the $p$-adic Littlewood exceptional set $E_p$ is nonempty for a prime $p$, then its
logarithmic Hausdorff dimension satisfies $\dim_{\log} E_p \ge 1$. -/
theorem one_le_logHausdorffDim_padicExceptionalSet {p : ℕ} (hp : p.Prime)
    (hne : (padicExceptionalSet p).Nonempty) :
    1 ≤ MeasureTheory.logHausdorffDim (padicExceptionalSet p) :=
  MeasureTheory.one_le_logHausdorffDim_of_ne_zero
    (gaugeHausdorffMeasure_logGauge_one_padicExceptionalSet_pos hp hne).ne'

/-! ### Abstract linear return-time separation and uniform Diophantine criteria (`2 ≤ p`) -/

private lemma exists_pos_mem_Icc_of_zero_notMem_padicOrbitClosure {p : ℕ} {x : UnitAddCircle}
    (h0 : (0 : UnitAddCircle) ∉ padicOrbitClosure p x) :
    ∃ β > 0, ∀ y ∈ padicOrbitClosure p x,
      (AddCircle.equivIco 1 0 y : ℝ) ∈ Set.Icc β (1 - β) := by
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_padicOrbitClosure p x).exists_isMinOn
    (nonempty_padicOrbitClosure p x) continuous_norm.continuousOn
  have hy₀_ne : y₀ ≠ 0 := fun h ↦ h0 (h ▸ hy₀)
  have hβ : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀_ne
  refine ⟨‖y₀‖, hβ, fun y hy ↦ ?_⟩
  set t : ℝ := (AddCircle.equivIco 1 0 y : ℝ)
  have ht_mem : t ∈ Set.Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco 1 0 y).2
  have ht1 : t < 1 := by linarith [ht_mem.2]
  have hy_eq : (t : UnitAddCircle) = y := AddCircle.coe_equivIco
  have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1 fun h ↦ by
    apply h0
    have hy_zero : y = 0 := by rw [← hy_eq, ← h, QuotientAddGroup.mk_zero]
    rwa [← hy_zero]
  have hle : ‖y₀‖ ≤ |t - round t| := by
    have hnorm : ‖y₀‖ ≤ ‖y‖ := hmin hy
    rwa [← hy_eq, UnitAddCircle.norm_eq] at hnorm
  have hle0 : |t - round t| ≤ t := by simpa [abs_of_pos ht_pos] using round_le t 0
  have hle1 : |t - round t| ≤ 1 - t := by
    have hsub : |t - (1 : ℝ)| = 1 - t := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    simpa [hsub] using round_le t 1
  exact ⟨hle.trans hle0, by linarith [hle.trans hle1]⟩

/-- Symbolic linear return-time separation criterion for arbitrary base $p \ge 2$: if
$0 \notin F_p(x)$ and there exists an offset $C \in \mathbb{N}$ such that every return time
$d \ge 1$ of a point $y \in [w]$ to the same order-$n$ cylinder $[w]$ ($n > C$) satisfies
$n < d + C$, then $\mathcal{H}^{h_1}(F_p(x)) > 0$. -/
theorem gaugeHausdorffMeasure_logGauge_one_padicOrbitClosure_pos_of_return_bound
    {p : ℕ} (hp : 2 ≤ p) {x : UnitAddCircle} (h0 : (0 : UnitAddCircle) ∉ padicOrbitClosure p x)
    {C : ℕ} (hret : ∀ {n d : ℕ}, C < n → 1 ≤ d → ∀ (w : Fin n → Fin p)
      {y : UnitAddCircle}, y ∈ orbitBasePCylinder p x w →
      (circleMulMap p)^[d] y ∈ orbitBasePCylinder p x w → n < d + C) :
    0 < MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge 1) (padicOrbitClosure p x) := by
  obtain ⟨β, hβ, hIcc⟩ := exists_pos_mem_Icc_of_zero_notMem_padicOrbitClosure h0
  obtain ⟨μ, hprob, hpres, hsupp⟩ := exists_invariant_probMeasure_padicOrbitClosure p x
  have hdisj : ∀ {n : ℕ}, C < n → ∀ w : Fin n → Fin p,
      (Set.Iic (n - C)).PairwiseDisjoint
        (fun i : ℕ ↦ (circleMulMap p)^[i] ⁻¹' orbitBasePCylinder p x w ∩
          padicOrbitClosure p x) := by
    intro n hn w
    suffices ∀ {i j : ℕ}, i ≤ n - C → j ≤ n - C → i < j →
        Disjoint
          ((circleMulMap p)^[i] ⁻¹' orbitBasePCylinder p x w ∩ padicOrbitClosure p x)
          ((circleMulMap p)^[j] ⁻¹' orbitBasePCylinder p x w ∩ padicOrbitClosure p x) by
      intro i hi j hj hij
      exact (lt_or_gt_of_ne hij).elim (fun h ↦ this hi hj h) (fun h ↦ (this hj hi h).symm)
    intro i j _ hj hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    let d : ℕ := j - i
    have hd : 1 ≤ d := by omega
    have hdi : d + i = j := Nat.sub_add_cancel hij.le
    have hdy : (circleMulMap p)^[d] ((circleMulMap p)^[i] z) ∈ orbitBasePCylinder p x w := by
      rw [← Function.iterate_add_apply, hdi]; exact hzj.1
    have hlt := hret hn hd w hzi.1 hdy
    omega
  obtain ⟨c, hc, r₀, hr₀, hU⟩ := exists_frostman_bound_of_cylinder_le hp hβ hsupp hIcc
    fun hn w ↦ measure_orbitBasePCylinder_le_of_pairwiseDisjoint hpres hsupp (hdisj hn w)
  exact MeasureTheory.gaugeHausdorffMeasure_pos_of_forall_measurableSet_diam_le
    (MeasureTheory.logGauge_zero 1) hsupp hc hr₀ fun U hUm _ hdiam ↦ hU U hUm hdiam

/-- Uniform Diophantine lower-bound criterion for arbitrary base $p \ge 2$ (without requiring $p$
to be prime): if $\beta > 0$ satisfies $\beta \le q \, p^{-v_p(q)} \|q y\|$ for every $q \ge 1$ and
every $y \in F_p(x)$, then $\mathcal{H}^{h_1}(F_p(x)) > 0$. -/
theorem gaugeHausdorffMeasure_logGauge_one_padicOrbitClosure_pos_of_uniform_bound
    {p : ℕ} (hp : 2 ≤ p) {x : UnitAddCircle} {β : ℝ} (hβ : 0 < β)
    (hunif : ∀ q : ℕ, 1 ≤ q → ∀ y ∈ padicOrbitClosure p x,
      β ≤ (q : ℝ) * (p : ℝ) ^ (-(padicValNat p q : ℤ)) * ‖q • y‖) :
    0 < MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge 1) (padicOrbitClosure p x) := by
  have h0 : (0 : UnitAddCircle) ∉ padicOrbitClosure p x := fun hmem ↦ by
    have hle := hunif 1 le_rfl 0 hmem
    simp only [Nat.cast_one, one_mul, one_smul, norm_zero, mul_zero] at hle
    exact hβ.not_ge hle
  let C : ℕ := Nat.ceil (Real.logb p (1 / β))
  refine gaugeHausdorffMeasure_logGauge_one_padicOrbitClosure_pos_of_return_bound hp h0
    (C := C) fun {n d} _ hd w {y} hyw hdyw ↦ ?_
  have hy : y ∈ padicOrbitClosure p x := (mem_orbitBasePCylinder_iff.mp hyw).2
  have hpd_ge_two : 2 ≤ p ^ d :=
    (Nat.pow_le_pow_right (by omega) hd).trans (Nat.pow_le_pow_left hp d)
  let q : ℕ := p ^ d - 1
  have hq1 : 1 ≤ q := by omega
  have hq_add : q + 1 = p ^ d := Nat.sub_add_cancel (by omega)
  have hnot_dvd : ¬ p ∣ q := fun hdvd ↦ by
    have hdvd_pd : p ∣ p ^ d := dvd_pow_self p (by omega)
    rw [← hq_add] at hdvd_pd
    have hdvd_one : p ∣ 1 := (Nat.dvd_add_right hdvd).mp hdvd_pd
    exact absurd (Nat.le_of_dvd zero_lt_one hdvd_one) (by omega)
  have hval : padicValNat p q = 0 := by simp [padicValNat, Nat.maxPowDvdDiv_of_not_dvd hnot_dvd]
  have hqy : q • y = (circleMulMap p)^[d] y - y :=
    eq_sub_of_add_eq (by rw [← succ_nsmul, hq_add, circleMulMap_iterate])
  have hβ_le : β ≤ ((p : ℝ) ^ d - 1) * ‖(circleMulMap p)^[d] y - y‖ := by
    have h := hunif q hq1 y hy
    have h1 : 1 ≤ p ^ d := by omega
    have hq_cast : (q : ℝ) = (p : ℝ) ^ d - 1 := by simp [q, Nat.cast_sub h1]
    simpa [hval, hqy, hq_cast] using h
  have hdist : ‖(circleMulMap p)^[d] y - y‖ ≤ 1 / (p : ℝ) ^ n :=
    norm_sub_le_of_mem_basePCylinderSet hp (mem_orbitBasePCylinder_iff.mp hdyw).1
      (mem_orbitBasePCylinder_iff.mp hyw).1
  have hp_pos : (0 : ℝ) < p := by positivity
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos n
  have hpd_sub_nonneg : 0 ≤ (p : ℝ) ^ d - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ d := by exact_mod_cast (show 1 ≤ p ^ d by omega)
    linarith
  have hβ_lt : β < (p : ℝ) ^ d * (1 / (p : ℝ) ^ n) :=
    (hβ_le.trans (mul_le_mul_of_nonneg_left hdist hpd_sub_nonneg)).trans_lt
      (mul_lt_mul_of_pos_right (by linarith) (one_div_pos.mpr hpn_pos))
  have hpow_lt : (p : ℝ) ^ n < (p : ℝ) ^ d * (1 / β) := by
    rw [mul_one_div, lt_div_iff₀ hβ]; rw [mul_one_div] at hβ_lt
    linarith [(lt_div_iff₀ hpn_pos).mp hβ_lt]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hlog := Real.logb_lt_logb hp1 hpn_pos hpow_lt
  have hpd_ne : (p : ℝ) ^ d ≠ 0 := (pow_pos hp_pos d).ne'
  have hinv_ne : 1 / β ≠ 0 := (one_div_pos.mpr hβ).ne'
  rw [Real.logb_pow, Real.logb_self_eq_one hp1, mul_one,
    Real.logb_mul hpd_ne hinv_ne, Real.logb_pow, Real.logb_self_eq_one hp1, mul_one] at hlog
  have hceil : Real.logb p (1 / β) ≤ (C : ℝ) := Nat.le_ceil _
  have hn_lt : (n : ℝ) < ((d + C : ℕ) : ℝ) := by push_cast; linarith
  exact Nat.cast_lt.mp hn_lt

end AddCircle
