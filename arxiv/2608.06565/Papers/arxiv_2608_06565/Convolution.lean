module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "Smoothness of the
   survival probability in models with a random environment: the annuity and mixed cases",
   arXiv:2608.06565, https://arxiv.org/abs/2608.06565. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity and Non-Differentiability of the Jump Convolution Term

This module formalizes Section 3 (`lem:convolution` and `rem:nodiff`) and the atom-splitting
decomposition used in Section 6 (`prop:counterexample`) of Platon Promyslov's paper on smoothness
of survival probabilities under Markovian regime switching. All results are proved under standard
Lean axioms without assuming global measurability of `Φ` beyond continuity on `(0, ∞)`.

## Main Results

- `jumpConvolutionTerm`: the jump integral `u ↦ ∫ z, Φ (u + z) * 1_{u + z > 0} ∂F(z)`.
- `continuousAt_jumpConvolutionTerm_of_support_pos`: case (i) when `F` is concentrated on `(0, ∞)`.
- `continuousAt_jumpConvolutionTerm_of_no_atom`: case (ii) when `F {-u} = 0`.
- `continuousAt_jumpConvolutionTerm_of_tendsto_zero`: case (iii) when `Φ(0+) = 0`.
- `continuousAt_jumpConvolutionTerm`: combined statement of `lem:convolution`.
- `jumpConvolutionTerm_decompose_atom`, `tendsto_jumpConvolutionTerm_nhdsGT`,
  `tendsto_jumpConvolutionTerm_nhdsLT`, `jumpAtomTerm_jump_formula`: atom decomposition and
  one-sided limits at an isolated negative atom `-b < 0`.
- `remark_nodiff_dirac`, `remark_nodiff_atomless`, `remark_nodiff_counterexample`: witnesses
  for `rem:nodiff` showing failure of differentiation under the integral sign both at a Dirac
  atom (jump discontinuity) and for a smooth atomless probability density (`1 ≠ 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_06565

open MeasureTheory Filter Set
open scoped Topology ContDiff

/-! ### Definition and Basic Integrability -/

/-- Jump convolution integral `I(u) = ∫_ℝ Φ(u + z) 1_{u + z > 0} F(dz)`. -/
def jumpConvolutionTerm (Φ : ℝ → ℝ) (F : Measure ℝ) (u : ℝ) : ℝ :=
  ∫ z, Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ Φ (u + z)) z ∂F

/-- Unapplied definitional equation for `jumpConvolutionTerm`. -/
theorem jumpConvolutionTerm_def (Φ : ℝ → ℝ) (F : Measure ℝ) :
    jumpConvolutionTerm Φ F =
      fun u ↦ ∫ z, Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ Φ (u + z)) z ∂F := by
  rfl

/-- Applied definitional equation for `jumpConvolutionTerm`. -/
@[simp]
theorem jumpConvolutionTerm_apply (Φ : ℝ → ℝ) (F : Measure ℝ) (u : ℝ) :
    jumpConvolutionTerm Φ F u =
      ∫ z, Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ Φ (u + z)) z ∂F := by
  rfl

private theorem setOf_zero_lt_add_eq_Ioi (u : ℝ) :
    {z : ℝ | 0 < u + z} = Set.Ioi (-u) := by
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem nonneg_of_abs_le_on_Ioi {Φ : ℝ → ℝ} {M : ℝ}
    (hΦ_bdd : ∀ x ∈ Set.Ioi (0 : ℝ), |Φ x| ≤ M) : 0 ≤ M :=
  (abs_nonneg (Φ 1)).trans (hΦ_bdd 1 (by norm_num))

/-- Continuity of `Φ` on `(0, ∞)` ensures `AEStronglyMeasurable` of the jump integrand with
respect to any measure `F`, without requiring a global measurability hypothesis on `Φ`. -/
theorem aestronglyMeasurable_jumpIntegrand {Φ : ℝ → ℝ} (hΦ_cont : ContinuousOn Φ (Set.Ioi 0))
    (F : Measure ℝ) (u : ℝ) :
    AEStronglyMeasurable
      (fun z ↦ Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ Φ (u + z)) z) F := by
  rw [setOf_zero_lt_add_eq_Ioi]
  have hcont : ContinuousOn (fun z : ℝ ↦ Φ (u + z)) (Set.Ioi (-u)) :=
    hΦ_cont.comp (continuous_const.add continuous_id).continuousOn
      fun z hz ↦ by simp only [Set.mem_Ioi] at hz ⊢; linarith
  exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
    (hcont.aestronglyMeasurable measurableSet_Ioi)

/-- Uniform boundedness and continuity of `Φ` on `(0, ∞)` give Bochner integrability of the
jump integrand against any finite measure `F`. -/
theorem integrable_jumpIntegrand {Φ : ℝ → ℝ} (hΦ_cont : ContinuousOn Φ (Set.Ioi 0))
    (hΦ_bdd : ∃ M, ∀ x ∈ Set.Ioi (0 : ℝ), |Φ x| ≤ M)
    (F : Measure ℝ) [IsFiniteMeasure F] (u : ℝ) :
    Integrable (fun z ↦ Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ Φ (u + z)) z) F := by
  rcases hΦ_bdd with ⟨M, hM⟩
  have hM0 : 0 ≤ M := nonneg_of_abs_le_on_Ioi hM
  refine Integrable.of_bound (aestronglyMeasurable_jumpIntegrand hΦ_cont F u) M
    (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases hz : 0 < u + z
  · rw [Set.indicator_of_mem (show z ∈ {z : ℝ | 0 < u + z} from hz), Real.norm_eq_abs]
    exact hM (u + z) hz
  · rw [Set.indicator_of_notMem (show z ∉ {z : ℝ | 0 < u + z} from hz), norm_zero]
    exact hM0

/-- Expression of `jumpConvolutionTerm` as a set integral over `(-u, ∞)`. -/
theorem jumpConvolutionTerm_eq_setIntegral (Φ : ℝ → ℝ) (F : Measure ℝ) (u : ℝ) :
    jumpConvolutionTerm Φ F u = ∫ z in Set.Ioi (-u), Φ (u + z) ∂F := by
  rw [jumpConvolutionTerm_apply, setOf_zero_lt_add_eq_Ioi]
  exact integral_indicator measurableSet_Ioi

/-- Nonnegativity of `jumpConvolutionTerm` when `Φ ≥ 0` on `(0, ∞)`. -/
theorem jumpConvolutionTerm_nonneg {Φ : ℝ → ℝ}
    (hΦ_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ Φ x) (F : Measure ℝ) (u : ℝ) :
    0 ≤ jumpConvolutionTerm Φ F u := by
  rw [jumpConvolutionTerm_apply]
  exact integral_nonneg (Set.indicator_nonneg fun z hz ↦ hΦ_nonneg (u + z) hz)

/-- Upper bound on `jumpConvolutionTerm` for bounded `Φ` and a finite measure `F`. -/
theorem jumpConvolutionTerm_le {Φ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hΦ_le : ∀ x ∈ Set.Ioi (0 : ℝ), Φ x ≤ M) (F : Measure ℝ) [IsFiniteMeasure F] (u : ℝ) :
    jumpConvolutionTerm Φ F u ≤ M * F.real Set.univ := by
  rw [jumpConvolutionTerm_apply]
  by_cases hint :
      Integrable (fun z ↦ Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ Φ (u + z)) z) F
  · have hle : ∀ z, Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ Φ (u + z)) z ≤ M := fun z ↦ by
      by_cases hz : 0 < u + z
      · rw [Set.indicator_of_mem hz]; exact hΦ_le (u + z) hz
      · rw [Set.indicator_of_notMem hz]; exact hM
    calc
      ∫ z, Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ Φ (u + z)) z ∂F
          ≤ ∫ _, M ∂F := integral_mono hint (integrable_const M) hle
      _ = M * F.real Set.univ := by simp [MeasureTheory.integral_const, mul_comm]
  · rw [integral_undef hint]; exact mul_nonneg hM measureReal_nonneg

/-- For `Φ ≤ 1` on `(0, ∞)` and a probability measure `F`, `jumpConvolutionTerm Φ F u ≤ 1`. -/
theorem jumpConvolutionTerm_le_one {Φ : ℝ → ℝ}
    (hΦ_le : ∀ x ∈ Set.Ioi (0 : ℝ), Φ x ≤ 1)
    (F : Measure ℝ) [IsProbabilityMeasure F] (u : ℝ) :
    jumpConvolutionTerm Φ F u ≤ 1 := by
  simpa using jumpConvolutionTerm_le zero_le_one hΦ_le F u

/-- For `0 ≤ Φ ≤ 1` on `(0, ∞)` and a probability measure `F`,
`jumpConvolutionTerm Φ F u ∈ [0, 1]`. -/
theorem jumpConvolutionTerm_mem_Icc {Φ : ℝ → ℝ}
    (hΦ_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ Φ x)
    (hΦ_le : ∀ x ∈ Set.Ioi (0 : ℝ), Φ x ≤ 1)
    (F : Measure ℝ) [IsProbabilityMeasure F] (u : ℝ) :
    jumpConvolutionTerm Φ F u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨jumpConvolutionTerm_nonneg hΦ_nonneg F u, jumpConvolutionTerm_le_one hΦ_le F u⟩

/-- Evaluation of `jumpConvolutionTerm` on a Dirac measure. -/
theorem jumpConvolutionTerm_dirac (Φ : ℝ → ℝ) (z₀ u : ℝ) :
    jumpConvolutionTerm Φ (Measure.dirac z₀) u =
      if 0 < u + z₀ then Φ (u + z₀) else 0 := by
  rw [jumpConvolutionTerm_apply, integral_dirac]; rfl

/-- Additivity of `jumpConvolutionTerm` in the finite measure argument. -/
theorem jumpConvolutionTerm_add_measure {Φ : ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ (Set.Ioi 0))
    (hΦ_bdd : ∃ M, ∀ x ∈ Set.Ioi (0 : ℝ), |Φ x| ≤ M)
    (F₁ F₂ : Measure ℝ) [IsFiniteMeasure F₁] [IsFiniteMeasure F₂] (u : ℝ) :
    jumpConvolutionTerm Φ (F₁ + F₂) u =
      jumpConvolutionTerm Φ F₁ u + jumpConvolutionTerm Φ F₂ u := by
  simp only [jumpConvolutionTerm_apply]
  exact integral_add_measure
    (integrable_jumpIntegrand hΦ_cont hΦ_bdd F₁ u)
    (integrable_jumpIntegrand hΦ_cont hΦ_bdd F₂ u)

/-- Positive homogeneity of `jumpConvolutionTerm` under scaling the measure. -/
theorem jumpConvolutionTerm_smul_measure (Φ : ℝ → ℝ) (c : ENNReal) (F : Measure ℝ) (u : ℝ) :
    jumpConvolutionTerm Φ (c • F) u = c.toReal * jumpConvolutionTerm Φ F u := by
  simp only [jumpConvolutionTerm_apply]; exact integral_smul_measure _ c

/-! ### Continuity of the Integral Term (`lem:convolution`) -/

private theorem tendsto_jumpIntegrand_of_ne {Φ : ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ (Set.Ioi 0)) {u z : ℝ} (hz : z ≠ -u) :
    Filter.Tendsto
      (fun v ↦ Set.indicator {w : ℝ | 0 < v + w} (fun w ↦ Φ (v + w)) z)
      (𝓝 u)
      (𝓝 (Set.indicator {w : ℝ | 0 < u + w} (fun w ↦ Φ (u + w)) z)) := by
  have hadd : Filter.Tendsto (fun v : ℝ ↦ v + z) (𝓝 u) (𝓝 (u + z)) :=
    continuousAt_id.add continuousAt_const
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have hev : ∀ᶠ v in 𝓝 u, v + z < 0 :=
      hadd.eventually (isOpen_Iio.mem_nhds (show u + z < 0 by linarith))
    have hzero :
        (fun v ↦ Set.indicator {w : ℝ | 0 < v + w} (fun w ↦ Φ (v + w)) z) =ᶠ[𝓝 u]
          fun _ ↦ 0 :=
      hev.mono fun v hv ↦
        Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, not_lt]; linarith) _
    rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, not_lt]; linarith)]
    exact tendsto_const_nhds.congr' hzero.symm
  · have hpos : 0 < u + z := by linarith
    have hev : ∀ᶠ v in 𝓝 u, 0 < v + z := hadd.eventually (isOpen_Ioi.mem_nhds hpos)
    have hval :
        (fun v ↦ Set.indicator {w : ℝ | 0 < v + w} (fun w ↦ Φ (v + w)) z) =ᶠ[𝓝 u]
          fun v ↦ Φ (v + z) :=
      hev.mono fun v hv ↦ Set.indicator_of_mem (show z ∈ {w : ℝ | 0 < v + w} from hv) _
    have hlim : Filter.Tendsto (fun v ↦ Φ (v + z)) (𝓝 u) (𝓝 (Φ (u + z))) :=
      (hΦ_cont.continuousAt (isOpen_Ioi.mem_nhds hpos)).tendsto.comp hadd
    rw [Set.indicator_of_mem (show z ∈ {w : ℝ | 0 < u + w} from hpos)]
    exact hlim.congr' hval.symm

private theorem tendsto_jumpIntegrand_at_neg_of_tendsto_zero {Φ : ℝ → ℝ}
    (hΦ_zero : Filter.Tendsto Φ (𝓝[>] (0 : ℝ)) (𝓝 0)) (u : ℝ) :
    Filter.Tendsto
      (fun v ↦ Set.indicator {w : ℝ | 0 < v + w} (fun w ↦ Φ (v + w)) (-u))
      (𝓝 u)
      (𝓝 (Set.indicator {w : ℝ | 0 < u + w} (fun w ↦ Φ (u + w)) (-u))) := by
  have hnotu : (-u) ∉ {w : ℝ | 0 < u + w} := by
    simp only [Set.mem_ofPred_eq, add_neg_cancel, lt_self_iff_false, not_false_eq_true]
  rw [Set.indicator_of_notMem hnotu, Metric.tendsto_nhds]
  intro ε hε
  have hmem : ∀ᶠ x in 𝓝[>] (0 : ℝ), |Φ x| < ε := by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hΦ_zero ε hε
  rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hmem
  rcases hmem with ⟨δ, hδ, hsub⟩
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨Metric.ball u δ, Metric.ball_mem_nhds u hδ, fun v hv ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hv
  rw [Real.dist_eq, sub_zero]
  by_cases hpos : 0 < v + (-u)
  · rw [Set.indicator_of_mem hpos]
    exact hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, ← sub_eq_add_neg]; exact hv, hpos⟩
  · rw [Set.indicator_of_notMem hpos, abs_zero]; exact hε

private theorem tendsto_jumpConvolutionTerm_of_ae_lim {Φ : ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ (Set.Ioi 0))
    (hΦ_bdd : ∃ M, ∀ x ∈ Set.Ioi (0 : ℝ), |Φ x| ≤ M)
    {F : Measure ℝ} [IsFiniteMeasure F] {u : ℝ}
    (hlim : ∀ᵐ z ∂F, Filter.Tendsto
      (fun v ↦ Set.indicator {w : ℝ | 0 < v + w} (fun w ↦ Φ (v + w)) z)
      (𝓝 u)
      (𝓝 (Set.indicator {w : ℝ | 0 < u + w} (fun w ↦ Φ (u + w)) z))) :
    ContinuousAt (jumpConvolutionTerm Φ F) u := by
  rcases hΦ_bdd with ⟨M, hM⟩
  have hM0 : 0 ≤ M := nonneg_of_abs_le_on_Ioi hM
  rw [ContinuousAt, jumpConvolutionTerm_apply]
  refine MeasureTheory.tendsto_integral_filter_of_norm_le_const (μ := F)
    (Filter.Eventually.of_forall fun v ↦ aestronglyMeasurable_jumpIntegrand hΦ_cont F v)
    ⟨M, Filter.Eventually.of_forall fun v ↦ Filter.Eventually.of_forall fun z ↦ ?_⟩ hlim
  by_cases hz : 0 < v + z
  · rw [Set.indicator_of_mem hz, Real.norm_eq_abs]; exact hM (v + z) hz
  · rw [Set.indicator_of_notMem hz, norm_zero]; exact hM0

/-- Case (ii) of `lem:convolution`: continuity of `jumpConvolutionTerm Φ F` at `u` when
`F {-u} = 0`. -/
theorem continuousAt_jumpConvolutionTerm_of_no_atom {Φ : ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ (Set.Ioi 0))
    (hΦ_bdd : ∃ M, ∀ x ∈ Set.Ioi (0 : ℝ), |Φ x| ≤ M)
    {F : Measure ℝ} [IsFiniteMeasure F] {u : ℝ} (hF_atom : F {-u} = 0) :
    ContinuousAt (jumpConvolutionTerm Φ F) u := by
  refine tendsto_jumpConvolutionTerm_of_ae_lim hΦ_cont hΦ_bdd ?_
  have hne : ∀ᵐ z ∂F, z ≠ -u :=
    ae_iff.mpr (by simpa only [ne_eq, not_not, Set.ofPred_eq_eq_singleton] using hF_atom)
  exact hne.mono fun z hz ↦ tendsto_jumpIntegrand_of_ne hΦ_cont hz

/-- Case (i) of `lem:convolution`: continuity of `jumpConvolutionTerm Φ F` at every `u > 0`
when `F` is concentrated on `(0, ∞)` (`F (Set.Iic 0) = 0`). -/
theorem continuousAt_jumpConvolutionTerm_of_support_pos {Φ : ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ (Set.Ioi 0))
    (hΦ_bdd : ∃ M, ∀ x ∈ Set.Ioi (0 : ℝ), |Φ x| ≤ M)
    {F : Measure ℝ} [IsFiniteMeasure F] (hF_supp : F (Set.Iic 0) = 0)
    {u : ℝ} (hu : 0 < u) :
    ContinuousAt (jumpConvolutionTerm Φ F) u := by
  have hsub : ({-u} : Set ℝ) ⊆ Set.Iic 0 := fun z hz ↦ by
    rw [Set.mem_singleton_iff] at hz; rw [Set.mem_Iic, hz]; linarith
  exact continuousAt_jumpConvolutionTerm_of_no_atom hΦ_cont hΦ_bdd (measure_mono_null hsub hF_supp)

/-- Case (iii) of `lem:convolution`: continuity of `jumpConvolutionTerm Φ F` when
`Φ(0+) = 0`. -/
theorem continuousAt_jumpConvolutionTerm_of_tendsto_zero {Φ : ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ (Set.Ioi 0))
    (hΦ_bdd : ∃ M, ∀ x ∈ Set.Ioi (0 : ℝ), |Φ x| ≤ M)
    (hΦ_zero : Filter.Tendsto Φ (𝓝[>] (0 : ℝ)) (𝓝 0))
    (F : Measure ℝ) [IsFiniteMeasure F] (u : ℝ) :
    ContinuousAt (jumpConvolutionTerm Φ F) u := by
  refine tendsto_jumpConvolutionTerm_of_ae_lim hΦ_cont hΦ_bdd
    (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z = -u
  · subst hz; exact tendsto_jumpIntegrand_at_neg_of_tendsto_zero hΦ_zero u
  · exact tendsto_jumpIntegrand_of_ne hΦ_cont hz

/-- Combined statement of Lemma `lem:convolution`: for bounded `Φ` continuous on `(0, ∞)` and
finite measure `F`, `jumpConvolutionTerm Φ F` is continuous at `u > 0` whenever either
(i) `F (Iic 0) = 0`, (ii) `F {-u} = 0`, or (iii) `Φ(0+) = 0`. -/
theorem continuousAt_jumpConvolutionTerm {Φ : ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ (Set.Ioi 0))
    (hΦ_bdd : ∃ M, ∀ x ∈ Set.Ioi (0 : ℝ), |Φ x| ≤ M)
    {F : Measure ℝ} [IsFiniteMeasure F] {u : ℝ} (hu : 0 < u)
    (hcond : F (Set.Iic 0) = 0 ∨ F {-u} = 0 ∨
      Filter.Tendsto Φ (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ContinuousAt (jumpConvolutionTerm Φ F) u := by
  rcases hcond with hsupp | hatom | hzero
  · exact continuousAt_jumpConvolutionTerm_of_support_pos hΦ_cont hΦ_bdd hsupp hu
  · exact continuousAt_jumpConvolutionTerm_of_no_atom hΦ_cont hΦ_bdd hatom
  · exact continuousAt_jumpConvolutionTerm_of_tendsto_zero hΦ_cont hΦ_bdd hzero F u

/-! ### Atom Splitting and One-Sided Limits at an Isolated Atom -/

/-- Decomposition of a measure `F` on `ℝ` into its restriction away from `x` plus the point
mass `F {x} • dirac x`. -/
theorem measure_eq_restrict_compl_add_dirac (F : Measure ℝ) (x : ℝ) :
    F = F.restrict ({x}ᶜ) + F {x} • Measure.dirac x := by
  rw [← Measure.restrict_singleton, add_comm]
  exact (Measure.restrict_add_restrict_compl (measurableSet_singleton x)).symm

private lemma isFiniteMeasure_smul_dirac (F : Measure ℝ) [IsFiniteMeasure F] (x : ℝ) :
    IsFiniteMeasure (F {x} • Measure.dirac x) :=
  ⟨by simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact measure_lt_top F {x}⟩

/-- Splitting `jumpConvolutionTerm Φ F` at a point `-b`: it equals the jump convolution of
`F.restrict ({-b}ᶜ)` plus the atom contribution `F.real {-b} * if b < u then Φ (u - b) else 0`. -/
theorem jumpConvolutionTerm_decompose_atom {Φ : ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ (Set.Ioi 0)) (hΦ_bdd : ∃ M, ∀ x ∈ Set.Ioi (0 : ℝ), |Φ x| ≤ M)
    (F : Measure ℝ) [IsFiniteMeasure F] (b u : ℝ) :
    jumpConvolutionTerm Φ F u =
      jumpConvolutionTerm Φ (F.restrict ({-b}ᶜ)) u +
        F.real {-b} * (if b < u then Φ (u - b) else 0) := by
  have : IsFiniteMeasure (F {-b} • Measure.dirac (-b)) := isFiniteMeasure_smul_dirac F (-b)
  conv_lhs => rw [measure_eq_restrict_compl_add_dirac F (-b)]
  rw [jumpConvolutionTerm_add_measure hΦ_cont hΦ_bdd,
    jumpConvolutionTerm_smul_measure, jumpConvolutionTerm_dirac]
  simp only [← sub_eq_add_neg, sub_pos, measureReal_def]

/-- The atom-removed part `jumpConvolutionTerm Φ (F.restrict ({-b}ᶜ))` is always continuous
at `b`. -/
theorem continuousAt_jumpConvolutionTerm_restrict_compl {Φ : ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ (Set.Ioi 0)) (hΦ_bdd : ∃ M, ∀ x ∈ Set.Ioi (0 : ℝ), |Φ x| ≤ M)
    (F : Measure ℝ) [IsFiniteMeasure F] (b : ℝ) :
    ContinuousAt (jumpConvolutionTerm Φ (F.restrict ({-b}ᶜ))) b := by
  refine continuousAt_jumpConvolutionTerm_of_no_atom hΦ_cont hΦ_bdd ?_
  rw [Measure.restrict_apply (measurableSet_singleton (-b))]; simp

/-- If `F` has no other atoms in a punctured neighborhood of `-b`, then the atom-removed
convolution term is continuous on a full neighborhood of `b`. -/
theorem eventually_continuousAt_jumpConvolutionTerm_restrict_compl {Φ : ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ (Set.Ioi 0)) (hΦ_bdd : ∃ M, ∀ x ∈ Set.Ioi (0 : ℝ), |Φ x| ≤ M)
    (F : Measure ℝ) [IsFiniteMeasure F] {b : ℝ} (hF_noAtoms : ∀ᶠ z in 𝓝[≠] (-b), F {z} = 0) :
    ∀ᶠ u in 𝓝 b, ContinuousAt (jumpConvolutionTerm Φ (F.restrict ({-b}ᶜ))) u := by
  rw [eventually_nhdsWithin_iff] at hF_noAtoms
  refine (continuous_neg.continuousAt.tendsto.eventually hF_noAtoms).mono fun u hu ↦
    continuousAt_jumpConvolutionTerm_of_no_atom hΦ_cont hΦ_bdd ?_
  by_cases hub : u = b
  · subst hub; rw [Measure.restrict_apply (measurableSet_singleton (-u))]; simp
  · have hFz : F {-u} = 0 :=
      hu (by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using fun h ↦ hub (neg_inj.mp h))
    rw [Measure.restrict_apply (measurableSet_singleton (-u))]
    exact measure_mono_null Set.inter_subset_left hFz

/-- If `F` has no other atoms in a punctured neighborhood of `-b`, then `jumpConvolutionTerm Φ F`
is continuous in a punctured neighborhood of `b`. -/
theorem eventually_continuousAt_jumpConvolutionTerm_punctured {Φ : ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ (Set.Ioi 0)) (hΦ_bdd : ∃ M, ∀ x ∈ Set.Ioi (0 : ℝ), |Φ x| ≤ M)
    (F : Measure ℝ) [IsFiniteMeasure F] {b : ℝ} (hF_noAtoms : ∀ᶠ z in 𝓝[≠] (-b), F {z} = 0) :
    ∀ᶠ u in 𝓝[≠] b, ContinuousAt (jumpConvolutionTerm Φ F) u := by
  have hrem : ∀ᶠ u in 𝓝[≠] b, ContinuousAt (jumpConvolutionTerm Φ (F.restrict ({-b}ᶜ))) u :=
    (eventually_continuousAt_jumpConvolutionTerm_restrict_compl
      hΦ_cont hΦ_bdd F hF_noAtoms).filter_mono nhdsWithin_le_nhds
  refine (hrem.and (self_mem_nhdsWithin : ∀ᶠ u in 𝓝[≠] b, u ≠ b)).mono fun u ⟨hu_rem, hu_ne⟩ ↦ ?_
  have hsum_cont : ContinuousAt
      (fun x ↦ jumpConvolutionTerm Φ (F.restrict ({-b}ᶜ)) x +
        F.real {-b} * (if b < x then Φ (x - b) else 0)) u := by
    refine hu_rem.add (continuousAt_const.mul ?_)
    rcases lt_or_gt_of_ne hu_ne with hlt | hgt
    · exact continuousAt_const.congr <| Filter.EventuallyEq.symm <|
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun x hx ↦
          ite_eq_right_iff.mpr fun h ↦ False.elim (lt_asymm h hx)
    · have hcont : ContinuousAt (fun x ↦ Φ (x - b)) u :=
        ContinuousAt.comp (f := fun x : ℝ ↦ x - b)
          (hΦ_cont.continuousAt (isOpen_Ioi.mem_nhds (sub_pos.mpr hgt)))
          (continuous_sub_right b).continuousAt
      exact hcont.congr <| Filter.EventuallyEq.symm <|
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun x (hx : b < x) ↦
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)
  rwa [funext fun x ↦ jumpConvolutionTerm_decompose_atom hΦ_cont hΦ_bdd F b x]

/-- Right-hand limit of `jumpConvolutionTerm Φ F` at `b` when `Φ(0+) = L₀`. -/
theorem tendsto_jumpConvolutionTerm_nhdsGT {Φ : ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ (Set.Ioi 0)) (hΦ_bdd : ∃ M, ∀ x ∈ Set.Ioi (0 : ℝ), |Φ x| ≤ M)
    {L₀ : ℝ} (hΦ_lim : Filter.Tendsto Φ (𝓝[>] (0 : ℝ)) (𝓝 L₀))
    (F : Measure ℝ) [IsFiniteMeasure F] (b : ℝ) :
    Filter.Tendsto (jumpConvolutionTerm Φ F) (𝓝[>] b)
      (𝓝 (jumpConvolutionTerm Φ (F.restrict ({-b}ᶜ)) b + F.real {-b} * L₀)) := by
  have hrem : Filter.Tendsto (jumpConvolutionTerm Φ (F.restrict ({-b}ᶜ))) (𝓝[>] b)
      (𝓝 (jumpConvolutionTerm Φ (F.restrict ({-b}ᶜ)) b)) :=
    (continuousAt_jumpConvolutionTerm_restrict_compl hΦ_cont hΦ_bdd F b).continuousWithinAt
  have hsub : Filter.Tendsto (fun u : ℝ ↦ u - b) (𝓝[>] b) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun u hu ↦ sub_pos.mpr hu⟩
    have h := ((continuous_sub_right b).continuousAt (x := b)).tendsto
    rw [sub_self] at h; exact h.mono_left nhdsWithin_le_nhds
  refine (hrem.add (tendsto_const_nhds.mul (hΦ_lim.comp hsub))).congr'
    (eventually_mem_nhdsWithin.mono fun u (hu : b < u) ↦ ?_)
  rw [jumpConvolutionTerm_decompose_atom hΦ_cont hΦ_bdd F b u,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hu)]
  rfl

/-- Left-hand limit of `jumpConvolutionTerm Φ F` at `b`. -/
theorem tendsto_jumpConvolutionTerm_nhdsLT {Φ : ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ (Set.Ioi 0)) (hΦ_bdd : ∃ M, ∀ x ∈ Set.Ioi (0 : ℝ), |Φ x| ≤ M)
    (F : Measure ℝ) [IsFiniteMeasure F] (b : ℝ) :
    Filter.Tendsto (jumpConvolutionTerm Φ F) (𝓝[<] b)
      (𝓝 (jumpConvolutionTerm Φ (F.restrict ({-b}ᶜ)) b)) := by
  refine (continuousAt_jumpConvolutionTerm_restrict_compl hΦ_cont hΦ_bdd F b
    |>.continuousWithinAt).congr' (eventually_mem_nhdsWithin.mono fun u (hu : u < b) ↦ ?_)
  rw [jumpConvolutionTerm_decompose_atom hΦ_cont hΦ_bdd F b u,
    ite_eq_right_iff.mpr fun h ↦ False.elim (lt_asymm h hu), mul_zero, add_zero]

/-- Combined jump formula at an isolated atom `-b < 0` for `prop:counterexample`: gives the
atom-removed continuity, punctured-neighborhood continuity, right limit `L_right`, left limit
`L_left`, and jump size `L_right - L_left = F.real {-b} * L₀`. -/
theorem jumpAtomTerm_jump_formula {Φ : ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ (Set.Ioi 0))
    (hΦ_bdd : ∃ M, ∀ x ∈ Set.Ioi (0 : ℝ), |Φ x| ≤ M)
    {L₀ : ℝ} (hΦ_lim : Filter.Tendsto Φ (𝓝[>] (0 : ℝ)) (𝓝 L₀))
    (F : Measure ℝ) [IsFiniteMeasure F] {b : ℝ}
    (hF_noAtoms : ∀ᶠ z in 𝓝[≠] (-b), F {z} = 0) :
    let I_rem := jumpConvolutionTerm Φ (F.restrict ({-b}ᶜ))
    let L_left := I_rem b
    let L_right := I_rem b + F.real {-b} * L₀
    ContinuousAt I_rem b ∧
      (∀ᶠ u in 𝓝[≠] b, ContinuousAt (jumpConvolutionTerm Φ F) u) ∧
      Filter.Tendsto (jumpConvolutionTerm Φ F) (𝓝[>] b) (𝓝 L_right) ∧
      Filter.Tendsto (jumpConvolutionTerm Φ F) (𝓝[<] b) (𝓝 L_left) ∧
      L_right - L_left = F.real {-b} * L₀ :=
  ⟨continuousAt_jumpConvolutionTerm_restrict_compl hΦ_cont hΦ_bdd F b,
    eventually_continuousAt_jumpConvolutionTerm_punctured hΦ_cont hΦ_bdd F hF_noAtoms,
    tendsto_jumpConvolutionTerm_nhdsGT hΦ_cont hΦ_bdd hΦ_lim F b,
    tendsto_jumpConvolutionTerm_nhdsLT hΦ_cont hΦ_bdd F b, by ring⟩

/-! ### Non-Differentiability Counterexamples (`rem:nodiff`) -/

private theorem not_continuousAt_jumpConvolutionTerm_dirac :
    ¬ ContinuousAt (jumpConvolutionTerm (fun _ : ℝ ↦ (1 : ℝ)) (Measure.dirac (-1))) 1 := by
  intro hcont
  let Φ : ℝ → ℝ := fun _ ↦ 1
  have hfun : ∀ u : ℝ,
      jumpConvolutionTerm Φ (Measure.dirac (-1)) u = if 1 < u then 1 else 0 := fun u ↦ by
    rw [jumpConvolutionTerm_dirac]
    simp only [Φ, show (0 < u + (-1 : ℝ)) ↔ 1 < u from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  have h1 : jumpConvolutionTerm Φ (Measure.dirac (-1)) 1 = 0 := by
    rw [hfun 1, ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl 1 h)]
  have hmem :
      {x : ℝ | dist (jumpConvolutionTerm Φ (Measure.dirac (-1)) x)
        (jumpConvolutionTerm Φ (Measure.dirac (-1)) 1) < 1 / 2} ∈ 𝓝 1 :=
    Metric.tendsto_nhds.mp hcont.tendsto (1 / 2) (by norm_num)
  rcases Metric.mem_nhds_iff.mp hmem with ⟨δ, hδ, hball⟩
  have hu_mem : 1 + δ / 2 ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith
  have hdist := hball hu_mem
  simp only [Set.mem_ofPred_eq, Real.dist_eq, h1, sub_zero, hfun (1 + δ / 2)] at hdist
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (by linarith)), abs_one] at hdist
  norm_num at hdist

private theorem jumpConvolutionTerm_uniform_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (1 : ℝ) 2) :
    jumpConvolutionTerm (fun _ : ℝ ↦ (1 : ℝ))
        (volume.restrict (Set.Ioo (-2 : ℝ) (-1))) u = u - 1 := by
  rw [jumpConvolutionTerm_eq_setIntegral, Measure.restrict_restrict measurableSet_Ioi]
  have hinter : Set.Ioi (-u) ∩ Set.Ioo (-2 : ℝ) (-1) = Set.Ioo (-u) (-1) := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
    exact ⟨fun ⟨hz1, _, hz2⟩ ↦ ⟨hz1, hz2⟩, fun ⟨hz1, hz2⟩ ↦ ⟨hz1, by linarith [hu.2], hz2⟩⟩
  rw [hinter, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioo_of_le (by linarith [hu.1])]
  ring

/-- Dirac-atom formulation of Remark `rem:nodiff`: for `Φ ≡ 1` and `F = dirac (-1)`,
`jumpConvolutionTerm Φ F` has a jump discontinuity at `u = 1` and fails to be differentiable. -/
theorem remark_nodiff_dirac :
    ∃ (Φ : ℝ → ℝ) (F : Measure ℝ) (u : ℝ),
      0 < u ∧ ContDiff ℝ ∞ Φ ∧ Monotone Φ ∧ (∀ x, 0 ≤ Φ x ∧ Φ x ≤ 1) ∧
        IsProbabilityMeasure F ∧ F {0} = 0 ∧
        ¬ DifferentiableAt ℝ (jumpConvolutionTerm Φ F) u ∧
        ¬ HasDerivAt (jumpConvolutionTerm Φ F)
          (∫ z, Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ deriv Φ (u + z)) z ∂F) u := by
  have hnd : ¬ DifferentiableAt ℝ
      (jumpConvolutionTerm (fun _ : ℝ ↦ (1 : ℝ)) (Measure.dirac (-1))) 1 :=
    fun h ↦ not_continuousAt_jumpConvolutionTerm_dirac h.continuousAt
  refine ⟨fun _ ↦ 1, Measure.dirac (-1), 1, zero_lt_one, contDiff_const, monotone_const,
    fun _ ↦ ⟨zero_le_one, le_rfl⟩, Measure.dirac.isProbabilityMeasure, ?_, hnd,
    fun h ↦ hnd h.differentiableAt⟩
  rw [Measure.dirac_apply' _ (measurableSet_singleton 0)]; simp

/-- Smooth atomless-density formulation of Remark `rem:nodiff`: for `Φ ≡ 1` and
`F = volume.restrict (Ioo (-2) (-1))` (an atomless probability measure on `ℝ \ {0}`), at every
`u ∈ (1, 2)` one has `deriv (jumpConvolutionTerm Φ F) u = 1 ≠ 0 = ∫ deriv Φ (u + z) ... dF(z)`. -/
theorem remark_nodiff_atomless :
    ∃ (Φ : ℝ → ℝ) (F : Measure ℝ),
      ContDiff ℝ ∞ Φ ∧ Monotone Φ ∧ (∀ x, 0 ≤ Φ x ∧ Φ x ≤ 1) ∧
        IsProbabilityMeasure F ∧ NullSingletonClass F ∧ F {0} = 0 ∧
        ∀ u ∈ Set.Ioo (1 : ℝ) 2,
          DifferentiableAt ℝ (jumpConvolutionTerm Φ F) u ∧
            deriv (jumpConvolutionTerm Φ F) u = 1 ∧
            (∫ z, Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ deriv Φ (u + z)) z ∂F) = 0 ∧
            deriv (jumpConvolutionTerm Φ F) u ≠
              ∫ z, Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ deriv Φ (u + z)) z ∂F := by
  let Φ : ℝ → ℝ := fun _ ↦ 1
  let F : Measure ℝ := volume.restrict (Set.Ioo (-2 : ℝ) (-1))
  have hprob : IsProbabilityMeasure F := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  refine ⟨Φ, F, contDiff_const, monotone_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩, hprob,
    inferInstance, measure_singleton 0, fun u hu ↦ ?_⟩
  have hev : jumpConvolutionTerm Φ F =ᶠ[𝓝 u] fun x : ℝ ↦ x - 1 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun _ hx ↦ jumpConvolutionTerm_uniform_Ioo hx
  have hhas : HasDerivAt (jumpConvolutionTerm Φ F) 1 u :=
    HasDerivAt.congr_of_eventuallyEq ((hasDerivAt_id' u).sub_const 1) hev
  have hint : (∫ z, Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ deriv Φ (u + z)) z ∂F) = 0 := by
    simp [Φ, deriv_const']
  exact ⟨hhas.differentiableAt, hhas.deriv, hint, by rw [hhas.deriv, hint]; exact one_ne_zero⟩

/-- Combined counterexample theorem for Remark `rem:nodiff`: differentiation under the integral
sign fails both because of jump discontinuities at atoms (`remark_nodiff_dirac`) and because
of the moving boundary `u + z = 0` even for smooth atomless densities (`remark_nodiff_atomless`).
-/
theorem remark_nodiff_counterexample :
    (∃ (Φ : ℝ → ℝ) (F : Measure ℝ) (u : ℝ),
      0 < u ∧ ContDiff ℝ ∞ Φ ∧ Monotone Φ ∧ (∀ x, 0 ≤ Φ x ∧ Φ x ≤ 1) ∧
        IsProbabilityMeasure F ∧ F {0} = 0 ∧
        ¬ DifferentiableAt ℝ (jumpConvolutionTerm Φ F) u) ∧
    (∃ (Φ : ℝ → ℝ) (F : Measure ℝ),
      ContDiff ℝ ∞ Φ ∧ Monotone Φ ∧ (∀ x, 0 ≤ Φ x ∧ Φ x ≤ 1) ∧
        IsProbabilityMeasure F ∧ NullSingletonClass F ∧ F {0} = 0 ∧
        ∀ u ∈ Set.Ioo (1 : ℝ) 2,
          DifferentiableAt ℝ (jumpConvolutionTerm Φ F) u ∧
            deriv (jumpConvolutionTerm Φ F) u ≠
              ∫ z, Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ deriv Φ (u + z)) z ∂F) := by
  rcases remark_nodiff_dirac with ⟨Φ₁, F₁, u₁, hu₁, hC₁, hM₁, hB₁, hP₁, hZ₁, hND₁, _⟩
  rcases remark_nodiff_atomless with ⟨Φ₂, F₂, hC₂, hM₂, hB₂, hP₂, hN₂, hZ₂, hD₂⟩
  exact ⟨⟨Φ₁, F₁, u₁, hu₁, hC₁, hM₁, hB₁, hP₁, hZ₁, hND₁⟩,
    ⟨Φ₂, F₂, hC₂, hM₂, hB₂, hP₂, hN₂, hZ₂, fun u hu ↦ ⟨(hD₂ u hu).1, (hD₂ u hu).2.2.2⟩⟩⟩

end Papers.arxiv_2608_06565
