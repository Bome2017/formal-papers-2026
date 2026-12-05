module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Vincent Lubenia, Taposh Banerjee,
   "Robust Quickest Change Detection with Cost-Efficient Experiment Design and Unknown
   Post-Change Model", arXiv:2610.16055 (v1), https://arxiv.org/abs/2610.16055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Papers.arxiv_2610_16055.Specializations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3.4 Gaussian Three-Experiment Example, Joint Non-Vacuity, and Step 2(c) Counterexample

This module formalizes the concrete three-experiment Gaussian example from Section 3.4
(`\label{sec:example}`, Figure 1 `\label{fig:3e-rcusum}`) of Lubenia and Banerjee, *Robust
Quickest Change Detection with Cost-Efficient Experiment Design and Unknown Post-Change Model*
(`arXiv:2610.16055v1`), together with a joint non-vacuity witness for `RobustQCDModel` and a
formal counterexample to the literal Step 2(c) wording in Algorithms 1 and 2, under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2610.16055».gaussianExampleF`,
  `Papers.«arxiv-2610.16055».gaussianExampleFamily`,
  `Papers.«arxiv-2610.16055».gaussianExampleLFL`,
  `Papers.«arxiv-2610.16055».gaussianExampleTrueLaw` — the three-experiment unit-variance
  Gaussian model (`\label{sec:example}`).
* `Papers.«arxiv-2610.16055».gaussianExample_true_kl_strictAnti`,
  `Papers.«arxiv-2610.16055».gaussianExample_lfl_kl_strictMono` — reversal of Kullback–Leibler
  quality ordering between the true post-change laws (`\eqref{eq:org_KLOrder}`) and the least
  favorable laws (`\eqref{eq:new_KLOrder}`).
* `Papers.«arxiv-2610.16055».gaussianExample_hasLeastFavorableLaw`,
  `Papers.«arxiv-2610.16055».gaussianExampleModel`,
  `Papers.«arxiv-2610.16055».exists_nontrivial_robustQCDModel` — verification of stochastic
  dominance for each LFL and joint non-vacuity of all standing assumptions on `ℝ`.
* `Papers.«arxiv-2610.16055».gaussianExampleParams`,
  `Papers.«arxiv-2610.16055».gaussianExampleParams_sojournBound` — Figure 1 (`3E_RCUSUM.png`)
  parameter instantiation (`a = (1, 1, 1)`, `N = (4, 3, 2)`, `μ = 0.1`, `A = log 1000`) and
  exact sub-zero excursion budget `K_2 = 32`.
* `Papers.«arxiv-2610.16055».literalStepTwoCStat`,
  `Papers.«arxiv-2610.16055».literalStepTwoCStopTime`,
  `Papers.«arxiv-2610.16055».literalStepTwoC_counterexample`,
  `Papers.«arxiv-2610.16055».literalStepTwoC_start_exceeds_exit_of_lt_one` — formalization of
  the literal Step 2(c) wording in Algorithms 1 and 2 (`\label{alg:2e-rcusum}`,
  `\label{alg:trunc-2e-rcusum}`), proving both the absorbing no-experiment linear drift loop
  (`main.tex:859, 901`) and the unshifted `a_X U_X > a_Y U_Y` threshold exceedance when
  `0 < a_X < 1` (`main.tex:857, 899`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace Papers.arxiv_2610_16055

/-! ### Section 3.4 Three-Experiment Gaussian Setup (`\label{sec:example}`) -/

section GaussianSetup

/-- Pre-change distributions `f_1 = f_2 = f_3 = 𝒩(0, 1)` for the three-experiment Gaussian example
(`\label{sec:example}`). -/
noncomputable def gaussianExampleF : Fin 3 → Measure ℝ :=
  fun _ ↦ ProbabilityTheory.gaussianReal 0 1

theorem gaussianExampleF_def :
    gaussianExampleF = fun _ : Fin 3 ↦ ProbabilityTheory.gaussianReal 0 1 := by
  rfl

@[simp]
theorem gaussianExampleF_apply (i : Fin 3) :
    gaussianExampleF i = ProbabilityTheory.gaussianReal 0 1 := by
  rw [gaussianExampleF_def]

instance instIsProbabilityMeasureGaussianExampleF (i : Fin 3) :
    IsProbabilityMeasure (gaussianExampleF i) := by
  rw [gaussianExampleF_apply]
  infer_instance

/-- Lower endpoints `(0.5, 0.75, 1)` of the post-change mean confidence intervals in Section 3.4. -/
noncomputable def gaussianExampleMinMean : Fin 3 → ℝ :=
  ![1 / 2, 3 / 4, 1]

theorem gaussianExampleMinMean_def :
    gaussianExampleMinMean = ![1 / 2, 3 / 4, 1] := by
  rfl

@[simp]
theorem gaussianExampleMinMean_zero : gaussianExampleMinMean 0 = 1 / 2 := by
  rw [gaussianExampleMinMean_def]; rfl

@[simp]
theorem gaussianExampleMinMean_one : gaussianExampleMinMean 1 = 3 / 4 := by
  rw [gaussianExampleMinMean_def]; rfl

@[simp]
theorem gaussianExampleMinMean_two : gaussianExampleMinMean 2 = 1 := by
  rw [gaussianExampleMinMean_def]; rfl

theorem gaussianExampleMinMean_pos (i : Fin 3) : 0 < gaussianExampleMinMean i := by
  fin_cases i <;> simp

/-- Upper endpoints `(4.5, 3.75, 3)` of the post-change mean confidence intervals in Section 3.4. -/
noncomputable def gaussianExampleMaxMean : Fin 3 → ℝ :=
  ![9 / 2, 15 / 4, 3]

theorem gaussianExampleMaxMean_def :
    gaussianExampleMaxMean = ![9 / 2, 15 / 4, 3] := by
  rfl

@[simp]
theorem gaussianExampleMaxMean_zero : gaussianExampleMaxMean 0 = 9 / 2 := by
  rw [gaussianExampleMaxMean_def]; rfl

@[simp]
theorem gaussianExampleMaxMean_one : gaussianExampleMaxMean 1 = 15 / 4 := by
  rw [gaussianExampleMaxMean_def]; rfl

@[simp]
theorem gaussianExampleMaxMean_two : gaussianExampleMaxMean 2 = 3 := by
  rw [gaussianExampleMaxMean_def]; rfl

theorem gaussianExampleMinMean_le_maxMean (i : Fin 3) :
    gaussianExampleMinMean i ≤ gaussianExampleMaxMean i := by
  fin_cases i <;> simp <;> norm_num

/-- Post-change uncertainty family `𝒢_i = {𝒩(θ, 1) : θ ∈ [μ_{min, i}, μ_{max, i}]}` for
experiment `i : Fin 3`. -/
noncomputable def gaussianExampleFamily (i : Fin 3) : Set (Measure ℝ) :=
  {ProbabilityTheory.gaussianReal θ 1 |
    θ ∈ Set.Icc (gaussianExampleMinMean i) (gaussianExampleMaxMean i)}

theorem gaussianExampleFamily_def (i : Fin 3) :
    gaussianExampleFamily i =
      {ProbabilityTheory.gaussianReal θ 1 |
        θ ∈ Set.Icc (gaussianExampleMinMean i) (gaussianExampleMaxMean i)} := by
  rw [gaussianExampleFamily]

@[simp]
theorem mem_gaussianExampleFamily_iff (i : Fin 3) (P : Measure ℝ) :
    P ∈ gaussianExampleFamily i ↔
      ∃ θ ∈ Set.Icc (gaussianExampleMinMean i) (gaussianExampleMaxMean i),
        ProbabilityTheory.gaussianReal θ 1 = P := by
  rw [gaussianExampleFamily_def, Set.mem_ofPred_eq]

/-- Least favorable laws `ḡ_1 = 𝒩(0.5, 1)`, `ḡ_2 = 𝒩(0.75, 1)`, `ḡ_3 = 𝒩(1, 1)` for the
three-experiment Gaussian example. -/
noncomputable def gaussianExampleLFL : Fin 3 → Measure ℝ :=
  fun i ↦ ProbabilityTheory.gaussianReal (gaussianExampleMinMean i) 1

theorem gaussianExampleLFL_def :
    gaussianExampleLFL =
      fun i : Fin 3 ↦ ProbabilityTheory.gaussianReal (gaussianExampleMinMean i) 1 := by
  rfl

@[simp]
theorem gaussianExampleLFL_apply (i : Fin 3) :
    gaussianExampleLFL i = ProbabilityTheory.gaussianReal (gaussianExampleMinMean i) 1 := by
  rw [gaussianExampleLFL_def]

instance instIsProbabilityMeasureGaussianExampleLFL (i : Fin 3) :
    IsProbabilityMeasure (gaussianExampleLFL i) := by
  rw [gaussianExampleLFL_apply]
  infer_instance

theorem gaussianExampleLFL_mem_family (i : Fin 3) :
    gaussianExampleLFL i ∈ gaussianExampleFamily i := by
  rw [mem_gaussianExampleFamily_iff, gaussianExampleLFL_apply]
  exact ⟨gaussianExampleMinMean i, ⟨le_rfl, gaussianExampleMinMean_le_maxMean i⟩, rfl⟩

/-- True unknown post-change means `(μ_1, μ_2, μ_3) = (2.5, 2.25, 2)` in Section 3.4. -/
noncomputable def gaussianExampleTrueMean : Fin 3 → ℝ :=
  ![5 / 2, 9 / 4, 2]

theorem gaussianExampleTrueMean_def :
    gaussianExampleTrueMean = ![5 / 2, 9 / 4, 2] := by
  rfl

@[simp]
theorem gaussianExampleTrueMean_zero : gaussianExampleTrueMean 0 = 5 / 2 := by
  rw [gaussianExampleTrueMean_def]; rfl

@[simp]
theorem gaussianExampleTrueMean_one : gaussianExampleTrueMean 1 = 9 / 4 := by
  rw [gaussianExampleTrueMean_def]; rfl

@[simp]
theorem gaussianExampleTrueMean_two : gaussianExampleTrueMean 2 = 2 := by
  rw [gaussianExampleTrueMean_def]; rfl

theorem gaussianExampleTrueMean_mem_Icc (i : Fin 3) :
    gaussianExampleTrueMean i ∈ Set.Icc (gaussianExampleMinMean i) (gaussianExampleMaxMean i) := by
  fin_cases i <;> simp [Set.mem_Icc] <;> norm_num

/-- True post-change laws `g_1 = 𝒩(2.5, 1)`, `g_2 = 𝒩(2.25, 1)`, `g_3 = 𝒩(2, 1)` in Section 3.4. -/
noncomputable def gaussianExampleTrueLaw : Fin 3 → Measure ℝ :=
  fun i ↦ ProbabilityTheory.gaussianReal (gaussianExampleTrueMean i) 1

theorem gaussianExampleTrueLaw_def :
    gaussianExampleTrueLaw =
      fun i : Fin 3 ↦ ProbabilityTheory.gaussianReal (gaussianExampleTrueMean i) 1 := by
  rfl

@[simp]
theorem gaussianExampleTrueLaw_apply (i : Fin 3) :
    gaussianExampleTrueLaw i = ProbabilityTheory.gaussianReal (gaussianExampleTrueMean i) 1 := by
  rw [gaussianExampleTrueLaw_def]

instance instIsProbabilityMeasureGaussianExampleTrueLaw (i : Fin 3) :
    IsProbabilityMeasure (gaussianExampleTrueLaw i) := by
  rw [gaussianExampleTrueLaw_apply]
  infer_instance

theorem gaussianExampleTrueLaw_mem_family (i : Fin 3) :
    gaussianExampleTrueLaw i ∈ gaussianExampleFamily i := by
  rw [mem_gaussianExampleFamily_iff, gaussianExampleTrueLaw_apply]
  exact ⟨gaussianExampleTrueMean i, gaussianExampleTrueMean_mem_Icc i, rfl⟩

end GaussianSetup

/-! ### Kullback–Leibler Order Reversal and Least Favorable Law Dominance -/

section KLOrderingAndDominance

theorem klDiv_gaussianExampleTrueLaw_zero :
    InformationTheory.klDiv (gaussianExampleTrueLaw 0) (gaussianExampleF 0) =
      ENNReal.ofReal (25 / 8) := by
  rw [gaussianExampleTrueLaw_apply, gaussianExampleF_apply,
    InformationTheory.klDiv_gaussianReal_same_var _ _ one_ne_zero]
  simp only [gaussianExampleTrueMean_zero, NNReal.coe_one]
  congr 1; norm_num

theorem klDiv_gaussianExampleTrueLaw_one :
    InformationTheory.klDiv (gaussianExampleTrueLaw 1) (gaussianExampleF 1) =
      ENNReal.ofReal (81 / 32) := by
  rw [gaussianExampleTrueLaw_apply, gaussianExampleF_apply,
    InformationTheory.klDiv_gaussianReal_same_var _ _ one_ne_zero]
  simp only [gaussianExampleTrueMean_one, NNReal.coe_one]
  congr 1; norm_num

theorem klDiv_gaussianExampleTrueLaw_two :
    InformationTheory.klDiv (gaussianExampleTrueLaw 2) (gaussianExampleF 2) =
      ENNReal.ofReal 2 := by
  rw [gaussianExampleTrueLaw_apply, gaussianExampleF_apply,
    InformationTheory.klDiv_gaussianReal_same_var _ _ one_ne_zero]
  simp only [gaussianExampleTrueMean_two, NNReal.coe_one]
  congr 1; norm_num

/-- Equation `\eqref{eq:org_KLOrder}`: under the true post-change means `(2.5, 2.25, 2)`,
`D(g_3 ‖ f_3) < D(g_2 ‖ f_2) < D(g_1 ‖ f_1)` (`2 < 81/32 < 25/8`), so Experiment 1 has the
highest true quality. -/
theorem gaussianExample_true_kl_chain :
    InformationTheory.klDiv (gaussianExampleTrueLaw 2) (gaussianExampleF 2) <
        InformationTheory.klDiv (gaussianExampleTrueLaw 1) (gaussianExampleF 1) ∧
      InformationTheory.klDiv (gaussianExampleTrueLaw 1) (gaussianExampleF 1) <
        InformationTheory.klDiv (gaussianExampleTrueLaw 0) (gaussianExampleF 0) := by
  rw [klDiv_gaussianExampleTrueLaw_zero, klDiv_gaussianExampleTrueLaw_one,
    klDiv_gaussianExampleTrueLaw_two]
  constructor
  · exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  · exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

/-- Strict anti-monotonicity `i < j → D(g_j ‖ f_j) < D(g_i ‖ f_i)` of the true post-change KL
divergences (`\eqref{eq:org_KLOrder}`). -/
theorem gaussianExample_true_kl_strictAnti :
    StrictAnti (fun i : Fin 3 ↦
      InformationTheory.klDiv (gaussianExampleTrueLaw i) (gaussianExampleF i)) := by
  rcases gaussianExample_true_kl_chain with ⟨h21, h10⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact h10
  · exact h21.trans h10
  · exact h21

theorem klDiv_gaussianExampleLFL_zero :
    InformationTheory.klDiv (gaussianExampleLFL 0) (gaussianExampleF 0) =
      ENNReal.ofReal (1 / 8) := by
  rw [gaussianExampleLFL_apply, gaussianExampleF_apply,
    InformationTheory.klDiv_gaussianReal_same_var _ _ one_ne_zero]
  simp only [gaussianExampleMinMean_zero, NNReal.coe_one]
  congr 1; norm_num

theorem klDiv_gaussianExampleLFL_one :
    InformationTheory.klDiv (gaussianExampleLFL 1) (gaussianExampleF 1) =
      ENNReal.ofReal (9 / 32) := by
  rw [gaussianExampleLFL_apply, gaussianExampleF_apply,
    InformationTheory.klDiv_gaussianReal_same_var _ _ one_ne_zero]
  simp only [gaussianExampleMinMean_one, NNReal.coe_one]
  congr 1; norm_num

theorem klDiv_gaussianExampleLFL_two :
    InformationTheory.klDiv (gaussianExampleLFL 2) (gaussianExampleF 2) =
      ENNReal.ofReal (1 / 2) := by
  rw [gaussianExampleLFL_apply, gaussianExampleF_apply,
    InformationTheory.klDiv_gaussianReal_same_var _ _ one_ne_zero]
  simp only [gaussianExampleMinMean_two, NNReal.coe_one]
  congr 1; norm_num

/-- Equation `\eqref{eq:new_KLOrder}`: under the least favorable laws `(𝒩(0.5, 1), 𝒩(0.75, 1),
𝒩(1, 1))`, `0 < D(ḡ_1 ‖ f_1) < D(ḡ_2 ‖ f_2) < D(ḡ_3 ‖ f_3)` (`0 < 1/8 < 9/32 < 1/2`),
reversing the true KL order `\eqref{eq:org_KLOrder}`. -/
theorem gaussianExample_lfl_kl_chain :
    0 < InformationTheory.klDiv (gaussianExampleLFL 0) (gaussianExampleF 0) ∧
      InformationTheory.klDiv (gaussianExampleLFL 0) (gaussianExampleF 0) <
        InformationTheory.klDiv (gaussianExampleLFL 1) (gaussianExampleF 1) ∧
      InformationTheory.klDiv (gaussianExampleLFL 1) (gaussianExampleF 1) <
        InformationTheory.klDiv (gaussianExampleLFL 2) (gaussianExampleF 2) := by
  rw [klDiv_gaussianExampleLFL_zero, klDiv_gaussianExampleLFL_one,
    klDiv_gaussianExampleLFL_two]
  refine ⟨ENNReal.ofReal_pos.mpr (by norm_num), ?_, ?_⟩
  · exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  · exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

/-- Strict monotonicity `i < j → D(ḡ_i ‖ f_i) < D(ḡ_j ‖ f_j)` of the LFL KL divergences
(`\eqref{eq:new_KLOrder}`). -/
theorem gaussianExample_lfl_kl_strictMono :
    StrictMono (fun i : Fin 3 ↦
      InformationTheory.klDiv (gaussianExampleLFL i) (gaussianExampleF i)) := by
  rcases gaussianExample_lfl_kl_chain with ⟨_, h01, h12⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact h01
  · exact h01.trans h12
  · exact h12

/-- Combined KL quality-order reversal between `\eqref{eq:org_KLOrder}` and
`\eqref{eq:new_KLOrder}`. -/
theorem gaussianExample_kl_order_reversal :
    StrictAnti (fun i : Fin 3 ↦
        InformationTheory.klDiv (gaussianExampleTrueLaw i) (gaussianExampleF i)) ∧
      StrictMono (fun i : Fin 3 ↦
        InformationTheory.klDiv (gaussianExampleLFL i) (gaussianExampleF i)) :=
  ⟨gaussianExample_true_kl_strictAnti, gaussianExample_lfl_kl_strictMono⟩

private lemma llr_gaussianReal_unit_ae_volume (θ₀ : ℝ) :
    MeasureTheory.llr (ProbabilityTheory.gaussianReal θ₀ 1)
        (ProbabilityTheory.gaussianReal 0 1) =ᵐ[volume]
      fun x ↦ θ₀ * x - θ₀ ^ 2 / 2 := by
  filter_upwards [InformationTheory.llr_gaussianReal_ae_volume θ₀ 0 one_ne_zero one_ne_zero]
    with x hx
  rw [hx]
  simp only [NNReal.coe_one, div_one, Real.log_one, mul_zero, sub_zero]
  ring

private lemma isStochasticallyDominated_map_llr_gaussianReal {θ₀ θ : ℝ}
    (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ) :
    ProbabilityTheory.IsStochasticallyDominated
      ((ProbabilityTheory.gaussianReal θ₀ 1).map
        (MeasureTheory.llr (ProbabilityTheory.gaussianReal θ₀ 1)
          (ProbabilityTheory.gaussianReal 0 1)))
      ((ProbabilityTheory.gaussianReal θ 1).map
        (MeasureTheory.llr (ProbabilityTheory.gaussianReal θ₀ 1)
          (ProbabilityTheory.gaussianReal 0 1))) := by
  rw [ProbabilityTheory.isStochasticallyDominated_iff_Ici_le]
  intro t
  let φ := MeasureTheory.llr (ProbabilityTheory.gaussianReal θ₀ 1)
    (ProbabilityTheory.gaussianReal 0 1)
  have hφ : Measurable φ := MeasureTheory.measurable_llr _ _
  rw [Measure.map_apply hφ measurableSet_Ici, Measure.map_apply hφ measurableSet_Ici]
  have hae₁ : (φ ⁻¹' Set.Ici t : Set ℝ) =ᵐ[ProbabilityTheory.gaussianReal θ₀ 1]
      {y : ℝ | t ≤ θ₀ * y - θ₀ ^ 2 / 2} := by
    filter_upwards [(gaussianReal_absolutelyContinuous θ₀ one_ne_zero).ae_le
      (llr_gaussianReal_unit_ae_volume θ₀)] with x hx
    have hφx : φ x = θ₀ * x - θ₀ ^ 2 / 2 := hx
    rw [Set.mem_preimage, Set.mem_Ici, hφx]
  have hae₂ : (φ ⁻¹' Set.Ici t : Set ℝ) =ᵐ[ProbabilityTheory.gaussianReal θ 1]
      {y : ℝ | t ≤ θ₀ * y - θ₀ ^ 2 / 2} := by
    filter_upwards [(gaussianReal_absolutelyContinuous θ one_ne_zero).ae_le
      (llr_gaussianReal_unit_ae_volume θ₀)] with x hx
    have hφx : φ x = θ₀ * x - θ₀ ^ 2 / 2 := hx
    rw [Set.mem_preimage, Set.mem_Ici, hφx]
  rw [measure_congr hae₁, measure_congr hae₂]
  have hshift : ProbabilityTheory.gaussianReal θ 1 =
      (ProbabilityTheory.gaussianReal θ₀ 1).map (fun x ↦ x + (θ - θ₀)) := by
    rw [gaussianReal_map_add_const, add_sub_cancel]
  have hmeas_set : MeasurableSet {y : ℝ | t ≤ θ₀ * y - θ₀ ^ 2 / 2} :=
    measurableSet_le measurable_const ((measurable_const.mul measurable_id).sub measurable_const)
  rw [hshift, Measure.map_apply (measurable_add_const (θ - θ₀)) hmeas_set]
  refine measure_mono fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hx ⊢
  nlinarith

/-- Assumption 1 verification: for every experiment `i : Fin 3`, `ḡ_i = 𝒩(μ_{min, i}, 1)` is a
least favorable law for `𝒢_i` with respect to `llr ḡ_i f_i`. -/
theorem gaussianExample_hasLeastFavorableLaw (i : Fin 3) :
    HasLeastFavorableLaw (gaussianExampleFamily i) (gaussianExampleLFL i)
      (MeasureTheory.llr (gaussianExampleLFL i) (gaussianExampleF i)) := by
  refine (hasLeastFavorableLaw_iff _ _ _).mpr
    ⟨gaussianExampleLFL_mem_family i, inferInstance, ?_, ?_⟩
  · rintro _ ⟨θ, _, rfl⟩
    infer_instance
  · rintro _ ⟨θ, hθ, rfl⟩
    rw [gaussianExampleLFL_apply, gaussianExampleF_apply]
    exact isStochasticallyDominated_map_llr_gaussianReal (gaussianExampleMinMean_pos i) hθ.1

end KLOrderingAndDominance

/-! ### Joint Non-Vacuity Witness and Figure 1 Parameter Instantiation -/

section NonVacuityAndFigureOne

private lemma integrable_pos_llr_sq_gaussianReal (θ₀ : ℝ) :
    Integrable
      (fun x ↦ (max (MeasureTheory.llr (ProbabilityTheory.gaussianReal θ₀ 1)
        (ProbabilityTheory.gaussianReal 0 1) x) 0) ^ 2)
      (ProbabilityTheory.gaussianReal θ₀ 1) := by
  let P := ProbabilityTheory.gaussianReal θ₀ 1
  let Z := MeasureTheory.llr P (ProbabilityTheory.gaussianReal 0 1)
  have hZ_meas : Measurable Z := MeasureTheory.measurable_llr _ _
  have hquad : Integrable (fun x : ℝ ↦ θ₀ ^ 2 * (x - θ₀ / 2) ^ 2) P :=
    (InformationTheory.integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) (θ₀ / 2)).const_mul
      (θ₀ ^ 2)
  have hae : Z =ᵐ[P] fun x ↦ θ₀ * x - θ₀ ^ 2 / 2 :=
    (gaussianReal_absolutelyContinuous θ₀ one_ne_zero).ae_le (llr_gaussianReal_unit_ae_volume θ₀)
  have hZsq : Integrable (fun x ↦ (Z x) ^ 2) P := by
    refine (integrable_congr ?_).mpr hquad
    filter_upwards [hae] with x hx
    rw [hx]
    ring
  refine hZsq.mono' ((hZ_meas.max measurable_const).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx : 0 ≤ Z x
  · rw [max_eq_left hx]
  · push Not at hx
    rw [max_eq_right hx.le]
    nlinarith [sq_nonneg (Z x)]

/-- Joint non-vacuity witness inhabiting every field of `RobustQCDModel 3 (fun _ : Fin 3 ↦ ℝ)`
via the three-experiment unit-variance Gaussian model of Section 3.4. -/
noncomputable def gaussianExampleModel : RobustQCDModel 3 (fun _ : Fin 3 ↦ ℝ) where
  F := gaussianExampleF
  isProb_F := fun _ ↦ inferInstance
  𝒢 := gaussianExampleFamily
  Gbar := gaussianExampleLFL
  isProb_Gbar := fun _ ↦ inferInstance
  hm := by decide
  hasLFL := gaussianExample_hasLeastFavorableLaw
  ac_pre := fun i ↦ by
    rw [gaussianExampleF_apply, gaussianExampleLFL_apply]
    exact InformationTheory.gaussianReal_absolutelyContinuous_gaussianReal 0 _ one_ne_zero
      one_ne_zero
  ac_lfl := fun i ↦ by
    rw [gaussianExampleF_apply, gaussianExampleLFL_apply]
    exact InformationTheory.gaussianReal_absolutelyContinuous_gaussianReal _ 0 one_ne_zero
      one_ne_zero
  kl_pos := fun i ↦ by
    rcases gaussianExample_lfl_kl_chain with ⟨h0, h01, h12⟩
    fin_cases i
    · exact h0
    · exact h0.trans h01
    · exact h0.trans (h01.trans h12)
  kl_lt_top := fun i ↦ by
    rw [gaussianExampleF_apply, gaussianExampleLFL_apply]
    exact InformationTheory.klDiv_gaussianReal_ne_top one_ne_zero one_ne_zero
  kl_mono := gaussianExample_lfl_kl_strictMono.monotone
  posSecondMoment := fun i ↦ by
    rw [gaussianExampleF_apply, gaussianExampleLFL_apply]
    exact integrable_pos_llr_sq_gaussianReal (gaussianExampleMinMean i)

@[simp]
theorem gaussianExampleModel_F : gaussianExampleModel.F = gaussianExampleF := by rfl

@[simp]
theorem gaussianExampleModel_𝒢 : gaussianExampleModel.𝒢 = gaussianExampleFamily := by rfl

@[simp]
theorem gaussianExampleModel_Gbar : gaussianExampleModel.Gbar = gaussianExampleLFL := by rfl

/-- Joint non-vacuity theorem: there exists a `RobustQCDModel` on `ℝ` (`m = 3`) with strictly
increasing LFL KL divergences, nonempty post-change uncertainty families, and reversed true-law
KL ordering (`\eqref{eq:org_KLOrder}`, `\eqref{eq:new_KLOrder}`). -/
theorem exists_nontrivial_robustQCDModel :
    ∃ M : RobustQCDModel 3 (fun _ : Fin 3 ↦ ℝ),
      StrictMono (fun i ↦ InformationTheory.klDiv (M.Gbar i) (M.F i)) ∧
      (∀ i : Fin 3, (M.𝒢 i).Nonempty) ∧
      (∀ i : Fin 3, gaussianExampleTrueLaw i ∈ M.𝒢 i) ∧
      StrictAnti (fun i : Fin 3 ↦
        InformationTheory.klDiv (gaussianExampleTrueLaw i) (M.F i)) :=
  ⟨gaussianExampleModel, gaussianExample_lfl_kl_strictMono,
    fun i ↦ ⟨gaussianExampleLFL i, gaussianExampleLFL_mem_family i⟩,
    gaussianExampleTrueLaw_mem_family, gaussianExample_true_kl_strictAnti⟩

/-- Figure 1 (`\label{fig:3e-rcusum}`, `3E_RCUSUM.png`) parameter instantiation for the
three-experiment Gaussian example: `a_1 = a_2 = a_3 = 1`, `N_0 = 4`, `N_1 = 3`, `N_2 = 2`,
`μ = 0.1`, and `A = log 1000` (`γ = 1000`). -/
noncomputable def gaussianExampleParams : MERCUSUMParams 3 where
  A := Real.log 1000
  hA := Real.log_pos (by norm_num)
  a := ![1, 1, 1]
  ha := fun i ↦ by fin_cases i <;> simp
  N := ![4, 3, 2]
  hN := fun j ↦ by fin_cases j <;> simp
  μ := 1 / 10
  hμ := by norm_num

@[simp] theorem gaussianExampleParams_A : gaussianExampleParams.A = Real.log 1000 := by rfl
@[simp] theorem gaussianExampleParams_μ : gaussianExampleParams.μ = 1 / 10 := by rfl
@[simp] theorem gaussianExampleParams_a (i : Fin 3) : gaussianExampleParams.a i = 1 := by
  fin_cases i <;> rfl
@[simp] theorem gaussianExampleParams_N_zero : gaussianExampleParams.N 0 = 4 := by rfl
@[simp] theorem gaussianExampleParams_N_one : gaussianExampleParams.N 1 = 3 := by rfl
@[simp] theorem gaussianExampleParams_N_two : gaussianExampleParams.N 2 = 2 := by rfl

/-- For the Figure 1 truncation parameters `N = (4, 3, 2)`, the maximum sub-zero excursion duration
is `K_2 = N_2 (1 + N_1 (1 + N_0)) = 2 * (1 + 3 * (1 + 4)) = 32`. -/
theorem gaussianExampleParams_sojournBound :
    sojournBound gaussianExampleParams.N 2 = 32 := by
  rw [sojournBound_succ _ 1 (by decide), sojournBound_succ _ 0 (by decide),
    sojournBound_zero _ (by decide)]
  simp

/-- Causal `Policy 3 (fun _ : Fin 3 ↦ ℝ)` instantiating `3E-RCUSUM` on `gaussianExampleModel`
with `gaussianExampleParams` (Figure 1). -/
noncomputable def gaussianExamplePolicy : Policy 3 (fun _ : Fin 3 ↦ ℝ) :=
  mercPolicyOfModel gaussianExampleModel gaussianExampleParams

end NonVacuityAndFigureOne

/-! ### Compiled Prose Discrepancy Counterexamples (`main.tex:857, 859, 899, 901`) -/

section LiteralStepTwoCCounterexample

/-- State of the literal Step 2(c) variant of `2E-RCUSUM` (`\label{alg:2e-rcusum}`), where
`stuckStepC = true` records that Step 2(c) has reset `D_n` to `a_Y U_Y` and continues updating
deterministically as `D_{n+1} = D_n + μ` without performing any experiment. -/
structure LiteralStepTwoCState where
  /-- Underlying `2E-RCUSUM` state before/at entry into literal Step 2(c). -/
  base : MERCUSUMState 2
  /-- Whether literal Step 2(c) has already reset `D_n := a_Y U_Y` and trapped the run. -/
  stuckStepC : Bool

@[ext]
theorem LiteralStepTwoCState.ext {s₁ s₂ : LiteralStepTwoCState}
    (hbase : s₁.base = s₂.base) (hstuck : s₁.stuckStepC = s₂.stuckStepC) : s₁ = s₂ := by
  cases s₁; cases s₂; cases hbase; cases hstuck; rfl

/-- Initial state of the literal Step 2(c) variant at time `0`. -/
def literalStepTwoCInitState : LiteralStepTwoCState :=
  { base := mercInitState 2, stuckStepC := false }

/-- Experiment-selection rule for `LiteralStepTwoCState`: once `stuckStepC = true`, no experiment
is ever performed (`none`). -/
def literalStepTwoCStateAction (st : LiteralStepTwoCState) : ExpAction 2 :=
  if st.stuckStepC then none else stateAction le_rfl st.base

/-- Single-step transition of the literal Step 2(c) variant: agrees with `2E-RCUSUM` until
Step 2(c) finishes its first deterministic block (`lvl = 0` and either `zeroLvl 1 ≤ stat + μ` or
`rem 0 - 1 = 0`), at which point it resets `stat` to `zeroLvl 1 = a_Y U_Y` and stays in Step 2(c)
(`D_{n+1} = D_n + μ`, `stuckStepC = true`). -/
noncomputable def literalStepTwoCStep {𝓧 : Fin 2 → Type*} (p : MERCUSUMParams 2)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (st : LiteralStepTwoCState)
    (obs : Option ((i : Fin 2) × 𝓧 i)) : LiteralStepTwoCState :=
  if st.stuckStepC then
    let b₁ : MERCUSUMState 2 :=
      { stat := st.base.stat + p.μ, lvl := 0, zeroLvl := st.base.zeroLvl, rem := st.base.rem }
    { base := b₁, stuckStepC := true }
  else if st.base.lvl = 0 ∧
      (st.base.zeroLvl 1 ≤ st.base.stat + p.μ ∨ st.base.rem 0 - 1 = 0) then
    let b₂ : MERCUSUMState 2 :=
      { stat := st.base.zeroLvl 1, lvl := 0, zeroLvl := st.base.zeroLvl,
        rem := Function.update st.base.rem 0 (st.base.rem 0 - 1) }
    { base := b₂, stuckStepC := true }
  else
    { base := stepState le_rfl p llrFn st.base obs, stuckStepC := false }

/-- Sample-path state sequence of the literal Step 2(c) variant. -/
noncomputable def literalStepTwoCStateSeq {𝓧 : Fin 2 → Type*} (p : MERCUSUMParams 2)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (ω : ExpSample 2 𝓧) : ℕ → LiteralStepTwoCState
  | 0 => literalStepTwoCInitState
  | n + 1 =>
    let st := literalStepTwoCStateSeq p llrFn ω n
    literalStepTwoCStep p llrFn st (stepObs (literalStepTwoCStateAction st) (ω n))

/-- Test statistic `D_n` of the literal Step 2(c) variant at step `n`. -/
noncomputable def literalStepTwoCStat {𝓧 : Fin 2 → Type*} (p : MERCUSUMParams 2)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (n : ℕ) (ω : ExpSample 2 𝓧) : ℝ :=
  (literalStepTwoCStateSeq p llrFn ω n).base.stat

/-- Experiment-selection control law of the literal Step 2(c) variant at step `k`. -/
noncomputable def literalStepTwoCAct {𝓧 : Fin 2 → Type*} (p : MERCUSUMParams 2)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (k : ℕ) (ω : ExpSample 2 𝓧) : ExpAction 2 :=
  literalStepTwoCStateAction (literalStepTwoCStateSeq p llrFn ω k)

/-- Alarm stopping time `inf { n ≥ 1 : D_n ≥ A }` of the literal Step 2(c) variant. -/
noncomputable def literalStepTwoCStopTime {𝓧 : Fin 2 → Type*} (p : MERCUSUMParams 2)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (ω : ExpSample 2 𝓧) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) ''
    {n : ℕ | 1 ≤ n ∧ p.A ≤ literalStepTwoCStat p llrFn n ω})

@[simp]
theorem literalStepTwoCStateSeq_zero {𝓧 : Fin 2 → Type*} (p : MERCUSUMParams 2)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (ω : ExpSample 2 𝓧) :
    literalStepTwoCStateSeq p llrFn ω 0 = literalStepTwoCInitState := by
  rw [literalStepTwoCStateSeq]

@[simp]
theorem literalStepTwoCStateSeq_succ {𝓧 : Fin 2 → Type*} (p : MERCUSUMParams 2)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (ω : ExpSample 2 𝓧) (n : ℕ) :
    literalStepTwoCStateSeq p llrFn ω (n + 1) =
      let st := literalStepTwoCStateSeq p llrFn ω n
      literalStepTwoCStep p llrFn st (stepObs (literalStepTwoCStateAction st) (ω n)) := by
  rw [literalStepTwoCStateSeq]

theorem literalStepTwoCStat_def {𝓧 : Fin 2 → Type*} (p : MERCUSUMParams 2)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (n : ℕ) (ω : ExpSample 2 𝓧) :
    literalStepTwoCStat p llrFn n ω = (literalStepTwoCStateSeq p llrFn ω n).base.stat := by
  rw [literalStepTwoCStat]

theorem literalStepTwoCAct_def {𝓧 : Fin 2 → Type*} (p : MERCUSUMParams 2)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (k : ℕ) (ω : ExpSample 2 𝓧) :
    literalStepTwoCAct p llrFn k ω =
      literalStepTwoCStateAction (literalStepTwoCStateSeq p llrFn ω k) := by
  rw [literalStepTwoCAct]

theorem literalStepTwoCStopTime_def {𝓧 : Fin 2 → Type*} (p : MERCUSUMParams 2)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (ω : ExpSample 2 𝓧) :
    literalStepTwoCStopTime p llrFn ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {n : ℕ | 1 ≤ n ∧ p.A ≤ literalStepTwoCStat p llrFn n ω}) := by
  rw [literalStepTwoCStopTime]

private lemma literalStepTwoC_step_one {𝓧 : Fin 2 → Type*} (p : MERCUSUMParams 2)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (ω : ExpSample 2 𝓧)
    (hUY : llrFn 1 (ω 0 1) < 0) :
    let st₁ := literalStepTwoCStateSeq p llrFn ω 1
    st₁.stuckStepC = false ∧ st₁.base.lvl = 1 ∧
      st₁.base.stat = p.a 1 * llrFn 1 (ω 0 1) ∧
      st₁.base.zeroLvl 1 = p.a 1 * llrFn 1 (ω 0 1) ∧
      st₁.base.zeroLvl 2 = 0 ∧ st₁.base.rem 1 = p.N 1 := by
  have hact0 : literalStepTwoCStateAction literalStepTwoCInitState = some 1 := by
    simp [literalStepTwoCStateAction, literalStepTwoCInitState]
  have hd0 : (mercInitState 2).stat +
      obsInc llrFn ⟨2 - 1, by omega⟩ (stepObs (some 1) (ω 0)) < 0 := by
    simpa [obsInc_some_self] using hUY
  have hstep : literalStepTwoCStateSeq p llrFn ω 1 =
      { base := stepState le_rfl p llrFn (mercInitState 2) (stepObs (some 1) (ω 0)),
        stuckStepC := false } := by
    rw [literalStepTwoCStateSeq_succ, literalStepTwoCStateSeq_zero]
    dsimp only
    rw [hact0, literalStepTwoCStep]
    simp [literalStepTwoCInitState]
  rw [hstep, stepState_top_neg le_rfl p llrFn (mercInitState_lvl 2) hd0]
  simp [obsInc_some_self]

private lemma literalStepTwoC_step_two {𝓧 : Fin 2 → Type*} (p : MERCUSUMParams 2)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (ω : ExpSample 2 𝓧)
    (hUY : llrFn 1 (ω 0 1) < 0) (hUX : llrFn 0 (ω 1 0) < 0) :
    let st₂ := literalStepTwoCStateSeq p llrFn ω 2
    st₂.stuckStepC = false ∧ st₂.base.lvl = 0 ∧
      st₂.base.stat = p.a 1 * llrFn 1 (ω 0 1) + p.a 0 * llrFn 0 (ω 1 0) ∧
      st₂.base.zeroLvl 1 = p.a 1 * llrFn 1 (ω 0 1) ∧
      st₂.base.rem 0 = p.N 0 ∧ st₂.base.rem 1 = p.N 1 - 1 := by
  rcases literalStepTwoC_step_one p llrFn ω hUY with
    ⟨hstuck1, hlvl1, hstat1, hz1, hz2, hrem1⟩
  set st₁ := literalStepTwoCStateSeq p llrFn ω 1
  have hact1 : literalStepTwoCStateAction st₁ = some 0 := by
    simp [literalStepTwoCStateAction, hstuck1, hlvl1]
  have hstep2 : literalStepTwoCStateSeq p llrFn ω 2 =
      { base := stepState le_rfl p llrFn st₁.base (stepObs (some 0) (ω 1)),
        stuckStepC := false } := by
    conv_lhs => rw [show (2 : ℕ) = 1 + 1 from rfl, literalStepTwoCStateSeq_succ]
    change literalStepTwoCStep p llrFn st₁ (stepObs (literalStepTwoCStateAction st₁) (ω 1)) = _
    rw [hact1, literalStepTwoCStep, ite_eq_right_iff.mpr (by simp [hstuck1]),
      ite_eq_right_iff.mpr (by simp [hlvl1])]
  rw [hstep2, stepState_def, hlvl1, stepAtLevel_def]
  have ha1_neg : p.a 1 * llrFn 1 (ω 0 1) < 0 := mul_neg_of_pos_of_neg (p.ha 1) hUY
  have hlt1 : ¬ (st₁.base.zeroLvl 2 ≤ st₁.base.stat + llrFn 0 (ω 1 0) ∨
      st₁.base.rem 1 - 1 = 0 ∧ st₁.base.zeroLvl 1 ≤ st₁.base.stat + llrFn 0 (ω 1 0)) := by
    rw [hz2, hstat1, hz1]
    push Not
    exact ⟨by linarith, fun _ ↦ by linarith⟩
  have hlt2 : ¬ (st₁.base.zeroLvl 1 ≤ st₁.base.stat + llrFn 0 (ω 1 0)) := by
    rw [hz1, hstat1]; linarith
  have hi0 : (⟨min (1 - 1) (2 - 1), by omega⟩ : Fin 2) = 0 := by ext; simp
  have h12 : (1 : ℕ) ≠ 2 := by decide
  have h1ge : 1 ≤ (1 : ℕ) := by decide
  rw [stepObs_some]
  simp only [hi0, obsInc_some_self, h12, ↓reduceIte, h1ge]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt1,
    ite_eq_right_iff.mpr fun h ↦ absurd h hlt2]
  simp only [Nat.sub_self, true_and, and_true, hstat1, hz1, hrem1,
    Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 0)]
  ring

private lemma literalStepTwoC_enters_stuck {𝓧 : Fin 2 → Type*} (p : MERCUSUMParams 2)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (ω : ExpSample 2 𝓧)
    (hUY : llrFn 1 (ω 0 1) < 0) (hUX : llrFn 0 (ω 1 0) < 0) :
    ∃ n₁ : ℕ, 3 ≤ n₁ ∧ n₁ ≤ 2 + p.N 0 ∧
      (literalStepTwoCStateSeq p llrFn ω n₁).stuckStepC = true ∧
      (literalStepTwoCStateSeq p llrFn ω n₁).base.stat = p.a 1 * llrFn 1 (ω 0 1) := by
  rcases literalStepTwoC_step_two p llrFn ω hUY hUX with
    ⟨hstuck2, hlvl2, _, hz1_2, hrem2, _⟩
  have hinv : ∀ k : ℕ,
      (∃ m ≤ k, 1 ≤ m ∧
        (literalStepTwoCStateSeq p llrFn ω (2 + m)).stuckStepC = true ∧
        (literalStepTwoCStateSeq p llrFn ω (2 + m)).base.stat = p.a 1 * llrFn 1 (ω 0 1)) ∨
      ((literalStepTwoCStateSeq p llrFn ω (2 + k)).stuckStepC = false ∧
        (literalStepTwoCStateSeq p llrFn ω (2 + k)).base.lvl = 0 ∧
        (literalStepTwoCStateSeq p llrFn ω (2 + k)).base.zeroLvl 1 = p.a 1 * llrFn 1 (ω 0 1) ∧
        1 ≤ (literalStepTwoCStateSeq p llrFn ω (2 + k)).base.rem 0 ∧
        (literalStepTwoCStateSeq p llrFn ω (2 + k)).base.rem 0 + k = p.N 0) := by
    intro k
    induction k with
    | zero =>
      exact Or.inr ⟨hstuck2, hlvl2, hz1_2, hrem2 ▸ p.hN 0, by simpa using hrem2⟩
    | succ k ih =>
      rcases ih with ⟨m, hmk, hm1, hm_stuck, hm_stat⟩ | ⟨hst, hl, hz, hrem_pos, hrem⟩
      · exact Or.inl ⟨m, by omega, hm1, hm_stuck, hm_stat⟩
      · set st := literalStepTwoCStateSeq p llrFn ω (2 + k)
        have hsucc : literalStepTwoCStateSeq p llrFn ω (2 + (k + 1)) =
            literalStepTwoCStep p llrFn st
              (stepObs (literalStepTwoCStateAction st) (ω (2 + k))) := by
          have heq : 2 + (k + 1) = (2 + k) + 1 := by omega
          rw [heq, literalStepTwoCStateSeq_succ]
        by_cases hcond : st.base.zeroLvl 1 ≤ st.base.stat + p.μ ∨ st.base.rem 0 - 1 = 0
        · refine Or.inl ⟨k + 1, le_rfl, by omega, ?_, ?_⟩
          · rw [hsucc, literalStepTwoCStep]; simp [hst, hl, hcond]
          · rw [hsucc, literalStepTwoCStep,
              ite_eq_right_iff.mpr (by simp [hst]),
              ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hl, hcond⟩ h)]
            exact hz
        · have hnot : ¬ (st.base.zeroLvl 1 ≤ st.base.stat + p.μ ∨ st.base.rem 0 - 1 = 0) :=
            hcond
          have hstep_stay : literalStepTwoCStateSeq p llrFn ω (2 + (k + 1)) =
              { base :=
                  { stat := st.base.stat + p.μ, lvl := 0, zeroLvl := st.base.zeroLvl,
                    rem := Function.update st.base.rem 0 (st.base.rem 0 - 1) },
                stuckStepC := false } := by
            rw [hsucc, literalStepTwoCStep,
              ite_eq_right_iff.mpr (by simp [hst]),
              ite_eq_right_iff.mpr (by simp [hl, hnot]),
              stepState_zero le_rfl p llrFn hl]
            dsimp only
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
          refine Or.inr ⟨by rw [hstep_stay], by rw [hstep_stay],
            by rw [hstep_stay]; exact hz, ?_, ?_⟩
          · rw [hstep_stay]; simp; omega
          · rw [hstep_stay]; simp; omega
  rcases hinv (p.N 0) with ⟨m, hmN, hm1, hm_stuck, hm_stat⟩ | ⟨_, _, _, hrem_pos, hremN⟩
  · exact ⟨2 + m, by omega, by omega, hm_stuck, hm_stat⟩
  · omega

private lemma literalStepTwoC_rem1_eq {𝓧 : Fin 2 → Type*} (p : MERCUSUMParams 2)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (ω : ExpSample 2 𝓧)
    (hUY : llrFn 1 (ω 0 1) < 0) (hUX : llrFn 0 (ω 1 0) < 0) :
    ∀ j : ℕ, (literalStepTwoCStateSeq p llrFn ω (2 + j)).stuckStepC = false →
      (literalStepTwoCStateSeq p llrFn ω (2 + j)).base.lvl = 0 ∧
        (literalStepTwoCStateSeq p llrFn ω (2 + j)).base.zeroLvl 1 = p.a 1 * llrFn 1 (ω 0 1) ∧
        (literalStepTwoCStateSeq p llrFn ω (2 + j)).base.rem 1 = p.N 1 - 1
  | 0, _ => by
    rcases literalStepTwoC_step_two p llrFn ω hUY hUX with ⟨_, hlvl2, _, hz1_2, _, hrem2⟩
    exact ⟨hlvl2, hz1_2, hrem2⟩
  | j + 1, hst_succ => by
    set st := literalStepTwoCStateSeq p llrFn ω (2 + j)
    have hsucc : literalStepTwoCStateSeq p llrFn ω (2 + (j + 1)) =
        literalStepTwoCStep p llrFn st
          (stepObs (literalStepTwoCStateAction st) (ω (2 + j))) := by
      have heq : 2 + (j + 1) = (2 + j) + 1 := by omega
      rw [heq, literalStepTwoCStateSeq_succ]
    rw [hsucc, literalStepTwoCStep] at hst_succ
    by_cases h1 : st.stuckStepC = true
    · simp [h1] at hst_succ
    · by_cases h2 : st.base.lvl = 0 ∧
          (st.base.zeroLvl 1 ≤ st.base.stat + p.μ ∨ st.base.rem 0 - 1 = 0)
      · simp [h1, h2] at hst_succ
      · have hst_j : st.stuckStepC = false := Bool.eq_false_iff.mpr h1
        rcases literalStepTwoC_rem1_eq p llrFn ω hUY hUX j hst_j with ⟨hl_j, hz_j, hrem_j⟩
        have hnot : ¬ (st.base.zeroLvl 1 ≤ st.base.stat + p.μ ∨ st.base.rem 0 - 1 = 0) :=
          fun h ↦ h2 ⟨hl_j, h⟩
        have h1ne0 : (1 : ℕ) ≠ 0 := by decide
        have hstep_j : literalStepTwoCStateSeq p llrFn ω (2 + (j + 1)) =
            { base :=
                { stat := st.base.stat + p.μ, lvl := 0, zeroLvl := st.base.zeroLvl,
                  rem := Function.update st.base.rem 0 (st.base.rem 0 - 1) },
              stuckStepC := false } := by
          rw [hsucc, literalStepTwoCStep, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2, stepState_zero le_rfl p llrFn hl_j]
          dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        rw [hstep_j]
        exact ⟨rfl, hz_j, by dsimp only; rw [Function.update_of_ne h1ne0]; exact hrem_j⟩

private lemma literalStepTwoC_after_stuck {𝓧 : Fin 2 → Type*} (p : MERCUSUMParams 2)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (ω : ExpSample 2 𝓧) {n₁ : ℕ}
    (hstuck : (literalStepTwoCStateSeq p llrFn ω n₁).stuckStepC = true)
    (hstat : (literalStepTwoCStateSeq p llrFn ω n₁).base.stat = p.a 1 * llrFn 1 (ω 0 1)) :
    ∀ j : ℕ,
      (literalStepTwoCStateSeq p llrFn ω (n₁ + j)).stuckStepC = true ∧
      literalStepTwoCAct p llrFn (n₁ + j) ω = none ∧
      literalStepTwoCStat p llrFn (n₁ + j) ω = p.a 1 * llrFn 1 (ω 0 1) + (j : ℝ) * p.μ := by
  intro j
  induction j with
  | zero =>
    refine ⟨by simpa using hstuck, ?_, ?_⟩
    · rw [literalStepTwoCAct_def, literalStepTwoCStateAction]; simp [hstuck]
    · rw [literalStepTwoCStat_def]; simpa using hstat
  | succ j ih =>
    rcases ih with ⟨hst_j, _, hstat_j⟩
    rw [literalStepTwoCStat_def] at hstat_j
    have hsucc : literalStepTwoCStateSeq p llrFn ω (n₁ + (j + 1)) =
        literalStepTwoCStep p llrFn (literalStepTwoCStateSeq p llrFn ω (n₁ + j))
          (stepObs (literalStepTwoCStateAction (literalStepTwoCStateSeq p llrFn ω (n₁ + j)))
            (ω (n₁ + j))) := by
      have heq : n₁ + (j + 1) = (n₁ + j) + 1 := by omega
      rw [heq, literalStepTwoCStateSeq_succ]
    have hst_succ : (literalStepTwoCStateSeq p llrFn ω (n₁ + (j + 1))).stuckStepC = true := by
      rw [hsucc, literalStepTwoCStep]; simp [hst_j]
    refine ⟨hst_succ, ?_, ?_⟩
    · rw [literalStepTwoCAct_def, literalStepTwoCStateAction]; simp [hst_succ]
    · rw [literalStepTwoCStat_def, hsucc, literalStepTwoCStep]
      simp only [hst_j, ↓reduceIte, hstat_j, Nat.cast_add, Nat.cast_one]
      ring

/-- Sample-path trap of the literal Step 2(c) wording (`main.tex:859` & `main.tex:901`): whenever
step 1 undershoots (`U_Y = llrFn 1 (ω 0 1) < 0`) and step 2(b) undershoots (`llrFn 0 (ω 1 0) < 0`),
the literal "continue updating `D_n` as in Step c" rule never samples any experiment again from
step `2 + N_0` onward (`literalStepTwoCAct p llrFn n ω = none`) and deterministically crosses `A`
within at most `2 + N_0 + ⌈(A - a_Y U_Y) / μ⌉` steps. -/
theorem literalStepTwoC_trapped_of_undershoot {𝓧 : Fin 2 → Type*} (p : MERCUSUMParams 2)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (ω : ExpSample 2 𝓧)
    (hUY : llrFn 1 (ω 0 1) < 0) (hUX : llrFn 0 (ω 1 0) < 0) :
    (∀ n : ℕ, 2 + p.N 0 ≤ n → literalStepTwoCAct p llrFn n ω = none) ∧
      literalStepTwoCStopTime p llrFn ω ≤
        ((2 + p.N 0 + Nat.ceil ((p.A - p.a 1 * llrFn 1 (ω 0 1)) / p.μ) : ℕ) : WithTop ℕ) := by
  rcases literalStepTwoC_enters_stuck p llrFn ω hUY hUX with ⟨n₁, hn₁_ge, hn₁_le, hstuck, hstat⟩
  have hafter := literalStepTwoC_after_stuck p llrFn ω hstuck hstat
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · have hdecomp : n = n₁ + (n - n₁) := by omega
    rw [hdecomp]
    exact (hafter (n - n₁)).2.1
  · let j := Nat.ceil ((p.A - p.a 1 * llrFn 1 (ω 0 1)) / p.μ)
    have hj_ge : (p.A - p.a 1 * llrFn 1 (ω 0 1)) / p.μ ≤ (j : ℝ) := Nat.le_ceil _
    have hstat_ge : p.A ≤ literalStepTwoCStat p llrFn (n₁ + j) ω := by
      rw [(hafter j).2.2]
      have hmul := (div_le_iff₀ p.hμ).mp hj_ge
      linarith
    rw [literalStepTwoCStopTime_def, withTop_nat_sInf_image_le_iff]
    exact ⟨n₁ + j, ⟨by omega, hstat_ge⟩, by omega⟩

/-- Contrast with the corrected `twoERCUSUMPolicy`: on the exact same trajectory where Step 2(c)
completes at step `n₁ ≤ 2 + N_0`, the corrected `2E-RCUSUM` algorithm exits Step 2(c) (`lvl = 0`)
with remaining level-1 budget `N_X - 1`, so at step `n₁` it resumes Step 2(b) (`some 0`, experiment
`X`) when `2 ≤ N_X` and unwinds to Step 1 (`some 1`, experiment `Y`) when `N_X = 1`. -/
theorem twoERCUSUMPolicy_exits_stepTwoC {𝓧 : Fin 2 → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (A aX aY : ℝ) (N0 NX : ℕ) (μ : ℝ)
    (hA : 0 < A) (haX : 0 < aX) (haY : 0 < aY) (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX) (hμ : 0 < μ)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (hllr : ∀ i : Fin 2, Measurable (llrFn i))
    (ω : ExpSample 2 𝓧) (hUY : llrFn 1 (ω 0 1) < 0) (hUX : llrFn 0 (ω 1 0) < 0) :
    ∃ n₁ : ℕ, 3 ≤ n₁ ∧ n₁ ≤ 2 + N0 ∧
      (twoERCUSUMPolicy A aX aY N0 NX μ hA haX haY hN0 hNX hμ llrFn hllr).act n₁ ω =
        if 2 ≤ NX then some 0 else some 1 := by
  let p := twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ
  rcases literalStepTwoC_enters_stuck p llrFn ω hUY hUX with ⟨n₁, hn₁_ge, hn₁_le, hstuck, hstat⟩
  have hagree : ∀ k ≤ n₁,
      (literalStepTwoCStateSeq p llrFn ω k).stuckStepC = false →
      (literalStepTwoCStateSeq p llrFn ω k).base = mercStateSeq le_rfl p llrFn ω k := by
    intro k
    induction k with
    | zero =>
      intro _ _
      rw [literalStepTwoCStateSeq_zero, mercStateSeq_zero]
      rfl
    | succ k ih =>
      intro hk hst_succ
      rw [literalStepTwoCStateSeq_succ] at hst_succ
      dsimp only at hst_succ
      rw [literalStepTwoCStep] at hst_succ
      by_cases h1 : (literalStepTwoCStateSeq p llrFn ω k).stuckStepC = true
      · simp [h1] at hst_succ
      · by_cases h2 : (literalStepTwoCStateSeq p llrFn ω k).base.lvl = 0 ∧
            ((literalStepTwoCStateSeq p llrFn ω k).base.zeroLvl 1 ≤
                (literalStepTwoCStateSeq p llrFn ω k).base.stat + p.μ ∨
              (literalStepTwoCStateSeq p llrFn ω k).base.rem 0 - 1 = 0)
        · simp [h1, h2] at hst_succ
        · have hst_k : (literalStepTwoCStateSeq p llrFn ω k).stuckStepC = false :=
            Bool.eq_false_iff.mpr h1
          have hbase_k := ih (by omega) hst_k
          have hact_k : literalStepTwoCStateAction (literalStepTwoCStateSeq p llrFn ω k) =
              mercAct le_rfl p llrFn k ω := by
            rw [literalStepTwoCStateAction, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              hbase_k, mercAct_apply]
          rw [literalStepTwoCStateSeq_succ]
          dsimp only
          rw [literalStepTwoCStep, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2, hbase_k, hact_k, mercStateSeq_succ,
            obsAt_eq_stepObs]
  have hfirst_stuck : ∀ k ≤ n₁,
      (literalStepTwoCStateSeq p llrFn ω k).stuckStepC = true →
      p.a 1 * llrFn 1 (ω 0 1) ≤ (literalStepTwoCStateSeq p llrFn ω k).base.stat := by
    intro k
    induction k with
    | zero => simp [literalStepTwoCInitState]
    | succ k ih =>
      intro hk hst_succ
      rw [literalStepTwoCStateSeq_succ] at hst_succ ⊢
      dsimp only at hst_succ ⊢
      rw [literalStepTwoCStep] at hst_succ ⊢
      by_cases h1 : (literalStepTwoCStateSeq p llrFn ω k).stuckStepC = true
      · simp only [h1, ↓reduceIte] at hst_succ ⊢
        have ih_k := ih (by omega) h1
        have hμ_pos := p.hμ
        linarith
      · by_cases h2 : (literalStepTwoCStateSeq p llrFn ω k).base.lvl = 0 ∧
            ((literalStepTwoCStateSeq p llrFn ω k).base.zeroLvl 1 ≤
                (literalStepTwoCStateSeq p llrFn ω k).base.stat + p.μ ∨
              (literalStepTwoCStateSeq p llrFn ω k).base.rem 0 - 1 = 0)
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, and_self]
          have hst_k : (literalStepTwoCStateSeq p llrFn ω k).stuckStepC = false :=
            Bool.eq_false_iff.mpr h1
          have h2k : 2 ≤ k := by
            rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
            · have hk_zero : k = 0 := by omega
              subst hk_zero
              have hl0 : (literalStepTwoCStateSeq p llrFn ω 0).base.lvl = 2 := by
                simp [literalStepTwoCInitState]
              omega
            · have hstep1 := literalStepTwoC_step_one p llrFn ω hUY
              omega
            · omega
          have heq_k : k = 2 + (k - 2) := by omega
          have hrem1_k :=
            literalStepTwoC_rem1_eq p llrFn ω hUY hUX (k - 2) (heq_k ▸ hst_k)
          rw [← heq_k] at hrem1_k
          rw [hrem1_k.2.1]
        · simp [h1, h2] at hst_succ
  have hprev_false : (literalStepTwoCStateSeq p llrFn ω (n₁ - 1)).stuckStepC = false := by
    by_contra htrue
    have htrue' : (literalStepTwoCStateSeq p llrFn ω (n₁ - 1)).stuckStepC = true := by
      cases h : (literalStepTwoCStateSeq p llrFn ω (n₁ - 1)).stuckStepC <;> simp_all
    have hge_prev := hfirst_stuck (n₁ - 1) (by omega) htrue'
    have hstep_n₁ : literalStepTwoCStateSeq p llrFn ω n₁ =
        literalStepTwoCStep p llrFn (literalStepTwoCStateSeq p llrFn ω (n₁ - 1))
          (stepObs (literalStepTwoCStateAction (literalStepTwoCStateSeq p llrFn ω (n₁ - 1)))
            (ω (n₁ - 1))) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n₁), literalStepTwoCStateSeq_succ]
    rw [hstep_n₁, literalStepTwoCStep] at hstat
    simp only [htrue', ↓reduceIte] at hstat
    have hμ_pos := p.hμ
    linarith
  have hprev_eq : (literalStepTwoCStateSeq p llrFn ω (n₁ - 1)).base =
      mercStateSeq le_rfl p llrFn ω (n₁ - 1) :=
    hagree (n₁ - 1) (by omega) hprev_false
  have hrem1_prev : (literalStepTwoCStateSeq p llrFn ω (n₁ - 1)).base.rem 1 = p.N 1 - 1 := by
    have heq : n₁ - 1 = 2 + (n₁ - 3) := by omega
    rw [heq]
    exact (literalStepTwoC_rem1_eq p llrFn ω hUY hUX (n₁ - 3) (heq ▸ hprev_false)).2.2
  have hstep_n₁ : literalStepTwoCStateSeq p llrFn ω n₁ =
      literalStepTwoCStep p llrFn (literalStepTwoCStateSeq p llrFn ω (n₁ - 1))
        (stepObs (literalStepTwoCStateAction (literalStepTwoCStateSeq p llrFn ω (n₁ - 1)))
          (ω (n₁ - 1))) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n₁), literalStepTwoCStateSeq_succ]
  have hstep_cond :
      (literalStepTwoCStateSeq p llrFn ω (n₁ - 1)).base.lvl = 0 ∧
        ((literalStepTwoCStateSeq p llrFn ω (n₁ - 1)).base.zeroLvl 1 ≤
            (literalStepTwoCStateSeq p llrFn ω (n₁ - 1)).base.stat + p.μ ∨
          (literalStepTwoCStateSeq p llrFn ω (n₁ - 1)).base.rem 0 - 1 = 0) := by
    rw [hstep_n₁, literalStepTwoCStep] at hstuck
    by_cases h1 : (literalStepTwoCStateSeq p llrFn ω (n₁ - 1)).stuckStepC = true
    · exact False.elim (Bool.eq_false_iff.mp hprev_false h1)
    · by_cases h2 : (literalStepTwoCStateSeq p llrFn ω (n₁ - 1)).base.lvl = 0 ∧
          ((literalStepTwoCStateSeq p llrFn ω (n₁ - 1)).base.zeroLvl 1 ≤
              (literalStepTwoCStateSeq p llrFn ω (n₁ - 1)).base.stat + p.μ ∨
            (literalStepTwoCStateSeq p llrFn ω (n₁ - 1)).base.rem 0 - 1 = 0)
      · exact h2
      · simp [h1, h2] at hstuck
  rcases hstep_cond with ⟨hl_prev, hcond_prev⟩
  have hmerc_seq : mercStateSeq le_rfl p llrFn ω n₁ =
      unwind (literalStepTwoCStateSeq p llrFn ω (n₁ - 1)).base.zeroLvl
        (Function.update (literalStepTwoCStateSeq p llrFn ω (n₁ - 1)).base.rem 0
          ((literalStepTwoCStateSeq p llrFn ω (n₁ - 1)).base.rem 0 - 1)) 1 := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n₁), mercStateSeq_succ]
    rw [← hprev_eq, stepState_def, hl_prev, stepAtLevel_def]
    have h02 : (0 : ℕ) ≠ 2 := by decide
    have h10 : ¬ (1 ≤ (0 : ℕ)) := by decide
    simp [h02, h10, hcond_prev]
  have hn₁_le' : n₁ ≤ 2 + N0 := by simpa [p] using hn₁_le
  refine ⟨n₁, hn₁_ge, hn₁_le', ?_⟩
  by_cases hNX2 : 2 ≤ NX
  · have hrem_pos : 0 < (literalStepTwoCStateSeq p llrFn ω (n₁ - 1)).base.rem 1 := by
      rw [hrem1_prev, twoERCUSUMParams_N_one]
      omega
    have hlvl : (mercStateSeq le_rfl p llrFn ω n₁).lvl = 1 := by
      rw [hmerc_seq, unwind_succ]
      simp [hrem_pos]
    simp only [hNX2, ↓reduceIte, twoERCUSUMPolicy_def, mercPolicy_act, mercAct_apply]
    rw [stateAction_of_lvl_sub le_rfl (by omega : 1 ≤ (mercStateSeq le_rfl p llrFn ω n₁).lvl)
      (by omega : (mercStateSeq le_rfl p llrFn ω n₁).lvl < 2)]
    simp [hlvl]
  · have hrem_zero : ¬ (0 < (literalStepTwoCStateSeq p llrFn ω (n₁ - 1)).base.rem 1) := by
      rw [hrem1_prev, twoERCUSUMParams_N_one]
      omega
    have hlvl : (mercStateSeq le_rfl p llrFn ω n₁).lvl = 2 := by
      rw [hmerc_seq, unwind_succ]
      simp [hrem_zero]
    simp only [hNX2, ↓reduceIte, twoERCUSUMPolicy_def, mercPolicy_act, mercAct_apply]
    rw [stateAction_of_lvl_eq_top le_rfl hlvl]
    rfl

/-- Contrast with `twoERCUSUMPolicy` when `2 ≤ N_X`: on the exact same trajectory where Step 2(c)
completes at step `n₁ ≤ 2 + N_0`, the corrected `2E-RCUSUM` algorithm resets `D_{n₁}` to `a_Y U_Y`
and returns to Step 2(b), sampling experiment `X` (`some 0`) at step `n₁`. -/
theorem twoERCUSUMPolicy_returns_to_expX_after_stepTwoC {𝓧 : Fin 2 → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (A aX aY : ℝ) (N0 NX : ℕ) (μ : ℝ)
    (hA : 0 < A) (haX : 0 < aX) (haY : 0 < aY) (hN0 : 1 ≤ N0) (hNX : 2 ≤ NX) (hμ : 0 < μ)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (hllr : ∀ i : Fin 2, Measurable (llrFn i))
    (ω : ExpSample 2 𝓧) (hUY : llrFn 1 (ω 0 1) < 0) (hUX : llrFn 0 (ω 1 0) < 0) :
    ∃ n₁ : ℕ, 3 ≤ n₁ ∧ n₁ ≤ 2 + N0 ∧
      (twoERCUSUMPolicy A aX aY N0 NX μ hA haX haY hN0 (by omega : 1 ≤ NX) hμ llrFn hllr).act
        n₁ ω = some 0 := by
  rcases twoERCUSUMPolicy_exits_stepTwoC A aX aY N0 NX μ hA haX haY hN0
    (by omega : 1 ≤ NX) hμ llrFn hllr ω hUY hUX with ⟨n₁, hn₁, hn₁_le, hact⟩
  refine ⟨n₁, hn₁, hn₁_le, ?_⟩
  simpa [hNX] using hact

/-- Pre-change distributions `(𝒩(0, 1), 𝒩(0, 1))` of Experiments 1 and 2 from `gaussianExampleModel`
used in the two-experiment Gaussian counterexample. -/
noncomputable def twoExpGaussianF : Fin 2 → Measure ℝ :=
  fun i ↦ gaussianExampleF i.castSucc

/-- Least favorable laws `(𝒩(0.5, 1), 𝒩(0.75, 1))` of Experiments 1 and 2 from
`gaussianExampleModel`. -/
noncomputable def twoExpGaussianLFL : Fin 2 → Measure ℝ :=
  fun i ↦ gaussianExampleLFL i.castSucc

/-- Log-likelihood ratios `llr (twoExpGaussianLFL i) (twoExpGaussianF i)` for `i : Fin 2`. -/
noncomputable def twoExpGaussianLLR : Fin 2 → ℝ → ℝ :=
  fun i ↦ MeasureTheory.llr (twoExpGaussianLFL i) (twoExpGaussianF i)

@[simp]
theorem twoExpGaussianLLR_apply (i : Fin 2) :
    twoExpGaussianLLR i = MeasureTheory.llr (twoExpGaussianLFL i) (twoExpGaussianF i) := by
  rw [twoExpGaussianLLR]

theorem measurable_twoExpGaussianLLR (i : Fin 2) : Measurable (twoExpGaussianLLR i) := by
  rw [twoExpGaussianLLR_apply]
  exact MeasureTheory.measurable_llr _ _

private lemma twoExpGaussianF_eval (i : Fin 2) :
    twoExpGaussianF i = ProbabilityTheory.gaussianReal 0 1 := by
  rw [twoExpGaussianF, gaussianExampleF_apply]

private lemma preLaw_twoExpGaussianF_cyl_pos_of {s₁ s₀ : Set ℝ}
    (hs₁ : MeasurableSet s₁) (hs₀ : MeasurableSet s₀)
    (hvol₁ : volume s₁ ≠ 0) (hvol₀ : volume s₀ ≠ 0) :
    0 < preLaw twoExpGaussianF
      {ω : ExpSample 2 (fun _ : Fin 2 ↦ ℝ) | ω 0 1 ∈ s₁ ∧ ω 1 0 ∈ s₀} := by
  let t : ℕ → Set (Fin 2 → ℝ) := fun k ↦
    if k = 0 then {x : Fin 2 → ℝ | x 1 ∈ s₁} else {x : Fin 2 → ℝ | x 0 ∈ s₀}
  have mt : ∀ k ∈ Finset.range 2, MeasurableSet (t k) := by
    intro k _
    dsimp only [t]
    split_ifs
    · exact hs₁.preimage (measurable_pi_apply 1)
    · exact hs₀.preimage (measurable_pi_apply 0)
  have hpre_eq :
      {ω : ExpSample 2 (fun _ : Fin 2 ↦ ℝ) | ω 0 1 ∈ s₁ ∧ ω 1 0 ∈ s₀} =
        ((Finset.range 2 : Finset ℕ) : Set ℕ).pi t := by
    ext ω
    simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    dsimp only [t]
    refine ⟨fun ⟨h0, h1⟩ k hk ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
    · split_ifs with hk0
      · simpa [hk0] using h0
      · have hk1 : k = 1 := by omega
        simpa [hk1] using h1
    · simpa using h 0 (by decide)
    · simpa using h 1 (by decide)
  let _ : ∀ i : Fin 2, IsProbabilityMeasure (twoExpGaussianF i) := fun i ↦ by
    rw [twoExpGaussianF_eval]; infer_instance
  rw [hpre_eq, preLaw_def, Measure.infinitePi_pi _ mt,
    Finset.prod_range_succ, Finset.prod_range_one]
  refine ENNReal.mul_pos ?_ ?_
  · dsimp only [preStepMeasure_apply, t]
    simp only [↓reduceIte]
    have hpi : Measure.pi twoExpGaussianF {x : Fin 2 → ℝ | x 1 ∈ s₁} = twoExpGaussianF 1 s₁ := by
      have heq : {x : Fin 2 → ℝ | x 1 ∈ s₁} =
          Set.pi Set.univ (fun i : Fin 2 ↦ if i = 1 then s₁ else Set.univ) := by
        ext x; simp
      rw [heq, Measure.pi_pi, Fin.prod_univ_two]
      simp
    rw [preStepMeasure_def, hpi, twoExpGaussianF_eval]
    intro hzero
    exact hvol₁ (gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero)
  · dsimp only [preStepMeasure_apply, t]
    simp only [Nat.one_ne_zero, ↓reduceIte]
    have hpi : Measure.pi twoExpGaussianF {x : Fin 2 → ℝ | x 0 ∈ s₀} = twoExpGaussianF 0 s₀ := by
      have heq : {x : Fin 2 → ℝ | x 0 ∈ s₀} =
          Set.pi Set.univ (fun i : Fin 2 ↦ if i = 0 then s₀ else Set.univ) := by
        ext x; simp
      rw [heq, Measure.pi_pi, Fin.prod_univ_two]
      simp
    rw [preStepMeasure_def, hpi, twoExpGaussianF_eval]
    intro hzero
    exact hvol₀ (gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero)

private lemma preLaw_twoExpGaussianF_llr_null :
    preLaw twoExpGaussianF
      ({ω : ExpSample 2 (fun _ : Fin 2 ↦ ℝ) |
          twoExpGaussianLLR 1 (ω 0 1) ≠ (3 / 4 : ℝ) * ω 0 1 - 9 / 32} ∪
        {ω : ExpSample 2 (fun _ : Fin 2 ↦ ℝ) |
          twoExpGaussianLLR 0 (ω 1 0) ≠ (1 / 2 : ℝ) * ω 1 0 - 1 / 8}) = 0 := by
  let N₁ : Set (ExpSample 2 (fun _ : Fin 2 ↦ ℝ)) :=
    {ω | twoExpGaussianLLR 1 (ω 0 1) ≠ (3 / 4 : ℝ) * ω 0 1 - 9 / 32}
  let N₀ : Set (ExpSample 2 (fun _ : Fin 2 ↦ ℝ)) :=
    {ω | twoExpGaussianLLR 0 (ω 1 0) ≠ (1 / 2 : ℝ) * ω 1 0 - 1 / 8}
  let _ : ∀ i : Fin 2, IsProbabilityMeasure (twoExpGaussianF i) := fun i ↦ by
    rw [twoExpGaussianF_eval]; infer_instance
  have hmap_coord : ∀ (k : ℕ) (i : Fin 2),
      (preLaw twoExpGaussianF).map (fun ω : ExpSample 2 (fun _ : Fin 2 ↦ ℝ) ↦ ω k i) =
        ProbabilityTheory.gaussianReal 0 1 := by
    intro k i
    have hcomp :
        (fun ω : ExpSample 2 (fun _ : Fin 2 ↦ ℝ) ↦ ω k i) =
          Function.eval i ∘ fun ω : ExpSample 2 (fun _ : Fin 2 ↦ ℝ) ↦ ω k := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply k),
      preLaw_def, Measure.infinitePi_map_eval, preStepMeasure_def, Measure.pi_map_eval]
    simp [twoExpGaussianF_eval]
  have hmeas01 : Measurable (fun ω : ExpSample 2 (fun _ : Fin 2 ↦ ℝ) ↦ ω 0 1) :=
    (measurable_pi_apply 1).comp (measurable_pi_apply 0)
  have hmeas10 : Measurable (fun ω : ExpSample 2 (fun _ : Fin 2 ↦ ℝ) ↦ ω 1 0) :=
    (measurable_pi_apply 0).comp (measurable_pi_apply 1)
  have hN₁_zero : preLaw twoExpGaussianF N₁ = 0 := by
    have hmeas₁ : MeasurableSet {y : ℝ | twoExpGaussianLLR 1 y ≠ (3 / 4 : ℝ) * y - 9 / 32} :=
      (measurableSet_eq_fun (measurable_twoExpGaussianLLR 1)
        ((measurable_const.mul measurable_id).sub measurable_const)).compl
    have hpre₁ : N₁ = (fun ω : ExpSample 2 (fun _ : Fin 2 ↦ ℝ) ↦ ω 0 1) ⁻¹'
        {y : ℝ | twoExpGaussianLLR 1 y ≠ (3 / 4 : ℝ) * y - 9 / 32} := rfl
    rw [hpre₁, ← Measure.map_apply hmeas01 hmeas₁, hmap_coord 0 1]
    have hae₁ : twoExpGaussianLLR 1 =ᵐ[ProbabilityTheory.gaussianReal 0 1]
        fun y ↦ (3 / 4 : ℝ) * y - 9 / 32 := by
      have h := (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
        (llr_gaussianReal_unit_ae_volume (3 / 4 : ℝ))
      filter_upwards [h] with y hy
      have hlfl : twoExpGaussianLFL 1 = ProbabilityTheory.gaussianReal (3 / 4) 1 := by
        rw [twoExpGaussianLFL, gaussianExampleLFL_apply]
        change ProbabilityTheory.gaussianReal (gaussianExampleMinMean 1) 1 = _
        rw [gaussianExampleMinMean_one]
      have hf : twoExpGaussianF 1 = ProbabilityTheory.gaussianReal 0 1 := twoExpGaussianF_eval 1
      rw [twoExpGaussianLLR_apply, hlfl, hf, hy]
      ring
    exact ae_iff.mp hae₁
  have hN₀_zero : preLaw twoExpGaussianF N₀ = 0 := by
    have hmeas₀ : MeasurableSet {y : ℝ | twoExpGaussianLLR 0 y ≠ (1 / 2 : ℝ) * y - 1 / 8} :=
      (measurableSet_eq_fun (measurable_twoExpGaussianLLR 0)
        ((measurable_const.mul measurable_id).sub measurable_const)).compl
    have hpre₀ : N₀ = (fun ω : ExpSample 2 (fun _ : Fin 2 ↦ ℝ) ↦ ω 1 0) ⁻¹'
        {y : ℝ | twoExpGaussianLLR 0 y ≠ (1 / 2 : ℝ) * y - 1 / 8} := rfl
    rw [hpre₀, ← Measure.map_apply hmeas10 hmeas₀, hmap_coord 1 0]
    have hae₀ : twoExpGaussianLLR 0 =ᵐ[ProbabilityTheory.gaussianReal 0 1]
        fun y ↦ (1 / 2 : ℝ) * y - 1 / 8 := by
      have h := (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
        (llr_gaussianReal_unit_ae_volume (1 / 2 : ℝ))
      filter_upwards [h] with y hy
      have hlfl : twoExpGaussianLFL 0 = ProbabilityTheory.gaussianReal (1 / 2) 1 := by
        rw [twoExpGaussianLFL, gaussianExampleLFL_apply]
        change ProbabilityTheory.gaussianReal (gaussianExampleMinMean 0) 1 = _
        rw [gaussianExampleMinMean_zero]
      have hf : twoExpGaussianF 0 = ProbabilityTheory.gaussianReal 0 1 := twoExpGaussianF_eval 0
      rw [twoExpGaussianLLR_apply, hlfl, hf, hy]
      ring
    exact ae_iff.mp hae₀
  exact measure_union_null hN₁_zero hN₀_zero

/-- **Counterexample to the literal Step 2(c) wording (`main.tex:859` & `main.tex:901`)**:
On the two-experiment Gaussian model (Experiments 1 and 2 of `gaussianExampleModel`), whenever
step 1 undershoots (`U_Y = llr_Y(ω_0^1) < 0`) and step 2(b) undershoots (`llr_X(ω_1^0) < 0`):
1. The literal Step 2(c) rule never samples any experiment again from step `2 + N_0` onward and
   deterministically crosses `A` within at most `2 + N_0 + ⌈(A - a_Y U_Y) / μ⌉` steps.
2. Under the pre-change Gaussian law `preLaw twoExpGaussianF`, there is an event `E` of strictly
   positive probability independent of `A` on which for *every* threshold `A > 0`, the literal
   Step 2(c) stopping time is bounded linearly by `2 + N_0 + ⌈(A + (33/32) a_Y) / μ⌉` (violating
   the exponential `e^A ≤ ARLFA` false-alarm scaling), whereas the corrected `twoERCUSUMPolicy`
   returns to Step 2(b) (`some 0`) when `2 ≤ N_X` and unwinds to Step 1 (`some 1`) when `N_X = 1`.
-/
theorem literalStepTwoC_counterexample (aX aY : ℝ) (N0 NX : ℕ) (μ : ℝ)
    (haX : 0 < aX) (haY : 0 < aY) (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX) (hμ : 0 < μ) :
    (∀ (A : ℝ) (hA : 0 < A) (ω : ExpSample 2 (fun _ : Fin 2 ↦ ℝ)),
      let p := twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ
      let UY := twoExpGaussianLLR 1 (ω 0 1)
      UY < 0 → twoExpGaussianLLR 0 (ω 1 0) < 0 →
        (∀ n : ℕ, 2 + N0 ≤ n → literalStepTwoCAct p twoExpGaussianLLR n ω = none) ∧
        literalStepTwoCStopTime p twoExpGaussianLLR ω ≤
          ((2 + N0 + Nat.ceil ((A - aY * UY) / μ) : ℕ) : WithTop ℕ)) ∧
    (∃ E : Set (ExpSample 2 (fun _ : Fin 2 ↦ ℝ)),
      0 < preLaw twoExpGaussianF E ∧
      ∀ ω ∈ E, ∀ (A : ℝ) (hA : 0 < A),
        let p := twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ
        literalStepTwoCStopTime p twoExpGaussianLLR ω ≤
          ((2 + N0 + Nat.ceil ((A + 33 / 32 * aY) / μ) : ℕ) : WithTop ℕ) ∧
        ∃ n₁ : ℕ, 3 ≤ n₁ ∧ n₁ ≤ 2 + N0 ∧
          (twoERCUSUMPolicy A aX aY N0 NX μ hA haX haY hN0 hNX hμ
            twoExpGaussianLLR measurable_twoExpGaussianLLR).act n₁ ω =
            if 2 ≤ NX then some 0 else some 1) := by
  refine ⟨?_, ?_⟩
  · intro A hA ω
    dsimp only
    intro hUY hUX
    have hμ_p : (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ).μ = μ := by
      rw [twoERCUSUMParams_def]
    simpa [twoERCUSUMParams_N_zero, twoERCUSUMParams_a_one,
      twoERCUSUMParams_A, hμ_p] using
      literalStepTwoC_trapped_of_undershoot
        (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ) twoExpGaussianLLR ω hUY hUX
  · let E₀ : Set (ExpSample 2 (fun _ : Fin 2 ↦ ℝ)) :=
      {ω | ω 0 1 ∈ Set.Icc (-1 : ℝ) 0 ∧ ω 1 0 ∈ Set.Iio (0 : ℝ)}
    let N₁ : Set (ExpSample 2 (fun _ : Fin 2 ↦ ℝ)) :=
      {ω | twoExpGaussianLLR 1 (ω 0 1) ≠ (3 / 4 : ℝ) * ω 0 1 - 9 / 32}
    let N₀ : Set (ExpSample 2 (fun _ : Fin 2 ↦ ℝ)) :=
      {ω | twoExpGaussianLLR 0 (ω 1 0) ≠ (1 / 2 : ℝ) * ω 1 0 - 1 / 8}
    refine ⟨E₀ \ (N₁ ∪ N₀), ?_, ?_⟩
    · rw [MeasureTheory.measure_sdiff_null preLaw_twoExpGaussianF_llr_null]
      refine preLaw_twoExpGaussianF_cyl_pos_of measurableSet_Icc measurableSet_Iio ?_ ?_
      · rw [Real.volume_Icc]; norm_num
      · rw [Real.volume_Iio]; exact ENNReal.top_ne_zero
    · rintro ω ⟨⟨hy_icc, hx_neg⟩, hnotN⟩ A hA
      have hnotN₁ : twoExpGaussianLLR 1 (ω 0 1) = (3 / 4 : ℝ) * ω 0 1 - 9 / 32 :=
        not_ne_iff.mp fun h ↦ hnotN (Or.inl h)
      have hnotN₀ : twoExpGaussianLLR 0 (ω 1 0) = (1 / 2 : ℝ) * ω 1 0 - 1 / 8 :=
        not_ne_iff.mp fun h ↦ hnotN (Or.inr h)
      have hUY : twoExpGaussianLLR 1 (ω 0 1) < 0 := by
        rcases hy_icc with ⟨_, hy_le⟩; linarith
      have hx_lt : ω 1 0 < 0 := hx_neg
      have hUX : twoExpGaussianLLR 0 (ω 1 0) < 0 := by linarith
      have hUY_ge : -(33 / 32 : ℝ) ≤ twoExpGaussianLLR 1 (ω 0 1) := by
        rcases hy_icc with ⟨hy_ge, _⟩; linarith
      refine ⟨?_, twoERCUSUMPolicy_exits_stepTwoC A aX aY N0 NX μ hA haX haY
        hN0 hNX hμ twoExpGaussianLLR measurable_twoExpGaussianLLR ω hUY hUX⟩
      have htrap := (literalStepTwoC_trapped_of_undershoot
        (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ) twoExpGaussianLLR ω hUY hUX).2
      have hceil_le :
          Nat.ceil ((A - aY * twoExpGaussianLLR 1 (ω 0 1)) / μ) ≤
            Nat.ceil ((A + 33 / 32 * aY) / μ) := by
        refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ hμ.le)
        nlinarith
      have hμ_p : (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ).μ = μ := by
        rw [twoERCUSUMParams_def]
      rw [twoERCUSUMParams_N_zero, twoERCUSUMParams_a_one,
        twoERCUSUMParams_A, hμ_p] at htrap
      exact htrap.trans (WithTop.coe_le_coe.mpr (Nat.add_le_add_left hceil_le (2 + N0)))

private lemma mercStat_two_of_undershoot {𝓧 : Fin 2 → Type*} (p : MERCUSUMParams 2)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (ω : ExpSample 2 𝓧)
    (hUY : llrFn 1 (ω 0 1) < 0) (hUX : llrFn 0 (ω 1 0) < 0) :
    mercStat le_rfl p llrFn 2 ω = p.a 1 * llrFn 1 (ω 0 1) + p.a 0 * llrFn 0 (ω 1 0) := by
  have hd0 : (mercInitState 2).stat +
      obsInc llrFn ⟨2 - 1, by omega⟩ (stepObs (some 1) (ω 0)) < 0 := by
    simpa [obsInc_some_self] using hUY
  have hstep1 : mercStateSeq le_rfl p llrFn ω 1 =
      stepState le_rfl p llrFn (mercInitState 2) (stepObs (some 1) (ω 0)) := by
    rw [mercStateSeq_succ, mercStateSeq_zero, obsAt_eq_stepObs, mercAct_zero]; rfl
  rw [stepState_top_neg le_rfl p llrFn (mercInitState_lvl 2) hd0] at hstep1
  set s₁ := mercStateSeq le_rfl p llrFn ω 1
  have hlvl1 : s₁.lvl = 1 := by rw [hstep1]
  have hstat1 : s₁.stat = p.a 1 * llrFn 1 (ω 0 1) := by rw [hstep1]; simp [obsInc_some_self]
  have hz1 : s₁.zeroLvl 1 = p.a 1 * llrFn 1 (ω 0 1) := by rw [hstep1]; simp [obsInc_some_self]
  have hz2 : s₁.zeroLvl 2 = 0 := by rw [hstep1]; simp
  have hact1 : mercAct le_rfl p llrFn 1 ω = some 0 := by
    rw [mercAct_apply, stateAction_of_lvl_sub le_rfl hlvl1.ge (hlvl1.symm ▸ by decide)]
    simp [hlvl1]
  have hstep2 : mercStateSeq le_rfl p llrFn ω 2 =
      stepState le_rfl p llrFn s₁ (stepObs (some 0) (ω 1)) := by
    rw [mercStateSeq_succ le_rfl p llrFn ω 1, obsAt_eq_stepObs, hact1]
  have ha1_neg : p.a 1 * llrFn 1 (ω 0 1) < 0 := mul_neg_of_pos_of_neg (p.ha 1) hUY
  have hlt1 : ¬ (s₁.zeroLvl 2 ≤ s₁.stat + llrFn 0 (ω 1 0) ∨
      s₁.rem 1 - 1 = 0 ∧ s₁.zeroLvl 1 ≤ s₁.stat + llrFn 0 (ω 1 0)) := by
    rw [hz2, hstat1, hz1]; push Not; exact ⟨by linarith, fun _ ↦ by linarith⟩
  have hlt2 : ¬ (s₁.zeroLvl 1 ≤ s₁.stat + llrFn 0 (ω 1 0)) := by
    rw [hz1, hstat1]; linarith
  have hi0 : (⟨min (1 - 1) (2 - 1), by omega⟩ : Fin 2) = 0 := by ext; simp
  have h12 : (1 : ℕ) ≠ 2 := by decide
  have h1ge : 1 ≤ (1 : ℕ) := by decide
  rw [mercStat_apply, hstep2, stepState_def, hlvl1, stepAtLevel_def, stepObs_some]
  simp only [hi0, obsInc_some_self, h12, ↓reduceIte, h1ge]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt1,
    ite_eq_right_iff.mpr fun h ↦ absurd h hlt2]
  dsimp only; rw [hstat1, hz1]; ring

/-- **Counterexample to the unshifted Step 2(c) starting level `a_X U_X` (`main.tex:857, 899`)**:
When `0 < a_X < 1`, Algorithms 1 and 2 literally initialize Step 2(c) at `a_X U_X` rather than
Section 3.3's shifted-zero level `a_Y U_Y + a_X (U_X - a_Y U_Y)` (`main.tex:938–945`). On a
strictly positive-probability Gaussian event `E`, Step 1 and Step 2(b) both undershoot immediately
(`U_Y < 0` and `U_X < a_Y U_Y`), yet the literal starting value `a_X U_X` already lies strictly
above Step 2(c)'s exit threshold `a_Y U_Y` before any `+ μ` update, whereas `mercStat` satisfies
`mercStat ... 2 ω = a_Y U_Y + a_X (U_X - a_Y U_Y) < a_Y U_Y`. -/
theorem literalStepTwoC_start_exceeds_exit_of_lt_one (aX aY : ℝ) (N0 NX : ℕ) (μ A : ℝ)
    (haX : 0 < aX) (haX_lt : aX < 1) (haY : 0 < aY) (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX)
    (hμ : 0 < μ) (hA : 0 < A) :
    ∃ E : Set (ExpSample 2 (fun _ : Fin 2 ↦ ℝ)),
      0 < preLaw twoExpGaussianF E ∧
      ∀ ω ∈ E,
        let p := twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ
        let UY := twoExpGaussianLLR 1 (ω 0 1)
        let UX := aY * UY + twoExpGaussianLLR 0 (ω 1 0)
        UY < 0 ∧ UX < aY * UY ∧ aY * UY < aX * UX ∧
          mercStat le_rfl p twoExpGaussianLLR 2 ω = aY * UY + aX * (UX - aY * UY) ∧
          mercStat le_rfl p twoExpGaussianLLR 2 ω < aY * UY := by
  let δ : ℝ := (1 - aX) * aY / aX * (9 / 32)
  have hδ_pos : 0 < δ := by positivity
  let s₁ : Set ℝ := Set.Icc (-1 : ℝ) 0
  let s₀ : Set ℝ := Set.Ioo (1 / 4 - 2 * δ) (1 / 4)
  let E₀ : Set (ExpSample 2 (fun _ : Fin 2 ↦ ℝ)) := {ω | ω 0 1 ∈ s₁ ∧ ω 1 0 ∈ s₀}
  let N₁ : Set (ExpSample 2 (fun _ : Fin 2 ↦ ℝ)) :=
    {ω | twoExpGaussianLLR 1 (ω 0 1) ≠ (3 / 4 : ℝ) * ω 0 1 - 9 / 32}
  let N₀ : Set (ExpSample 2 (fun _ : Fin 2 ↦ ℝ)) :=
    {ω | twoExpGaussianLLR 0 (ω 1 0) ≠ (1 / 2 : ℝ) * ω 1 0 - 1 / 8}
  refine ⟨E₀ \ (N₁ ∪ N₀), ?_, ?_⟩
  · rw [MeasureTheory.measure_sdiff_null preLaw_twoExpGaussianF_llr_null]
    refine preLaw_twoExpGaussianF_cyl_pos_of measurableSet_Icc measurableSet_Ioo ?_ ?_
    · rw [Real.volume_Icc]; norm_num
    · rw [Real.volume_Ioo]
      intro hvol
      have hle := ENNReal.ofReal_eq_zero.mp hvol
      linarith
  · rintro ω ⟨⟨hy_icc, hx_ioo⟩, hnotN⟩
    have hnotN₁ : twoExpGaussianLLR 1 (ω 0 1) = (3 / 4 : ℝ) * ω 0 1 - 9 / 32 :=
      not_ne_iff.mp fun h ↦ hnotN (Or.inl h)
    have hnotN₀ : twoExpGaussianLLR 0 (ω 1 0) = (1 / 2 : ℝ) * ω 1 0 - 1 / 8 :=
      not_ne_iff.mp fun h ↦ hnotN (Or.inr h)
    have hUY : twoExpGaussianLLR 1 (ω 0 1) < 0 := by
      rcases hy_icc with ⟨_, hy_le⟩; linarith
    have hneg_UY_ge : (9 / 32 : ℝ) ≤ -twoExpGaussianLLR 1 (ω 0 1) := by
      rcases hy_icc with ⟨_, hy_le⟩; linarith
    rcases hx_ioo with ⟨hx_gt, hx_lt⟩
    have hUX_inc_neg : twoExpGaussianLLR 0 (ω 1 0) < 0 := by linarith
    have hUX_inc_gt : -δ < twoExpGaussianLLR 0 (ω 1 0) := by linarith
    dsimp only
    have hm2 := mercStat_two_of_undershoot
      (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ)
      twoExpGaussianLLR ω hUY hUX_inc_neg
    rw [twoERCUSUMParams_a_one, twoERCUSUMParams_a_zero] at hm2
    refine ⟨hUY, by linarith, ?_, ?_, ?_⟩
    · have haX_δ : aX * δ = (1 - aX) * aY * (9 / 32) := by
        dsimp only [δ]
        field_simp [haX.ne']
      have hgap : (1 - aX) * aY * (9 / 32) ≤
          (1 - aX) * aY * (-twoExpGaussianLLR 1 (ω 0 1)) :=
        mul_le_mul_of_nonneg_left hneg_UY_ge (by positivity)
      have hinc_mul : -(aX * δ) < aX * twoExpGaussianLLR 0 (ω 1 0) := by
        nlinarith [haX, hUX_inc_gt]
      nlinarith
    · rw [hm2]; ring
    · rw [hm2]
      nlinarith [mul_neg_of_pos_of_neg haX hUX_inc_neg]

end LiteralStepTwoCCounterexample

end Papers.arxiv_2610_16055
