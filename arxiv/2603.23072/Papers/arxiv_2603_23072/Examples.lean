module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastien Andre-Sloan, Dibyakanti Kumar,
   Alejandro F Frangi, Anirbit Mukherjee, "Generalization Bounds for Physics-Informed Neural
   Networks for the Incompressible Navier-Stokes Equations", arXiv:2603.23072 (v1),
   https://arxiv.org/abs/2603.23072. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2603_23072.Activations
public import Papers.arxiv_2603_23072.Defs
public import Papers.arxiv_2603_23072.MainTheorem
public import Papers.arxiv_2603_23072.Operators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unit-Cube Collocation Measures, Taylor–Green Benchmark, and Signed-Sum Counterexamples

Formalizes the continuous Lebesgue collocation probability measures and benchmark parameters of
Section 6 (`\label{sec:num_experiments}`) of Andre-Sloan, Kumar, Frangi, and Mukherjee
(`arXiv:2603.23072v1`) under standard Lean axioms, instantiates the $(d+1)$-dimensional Rademacher
generalization and sample-complexity bounds unconditionally on the two-dimensional Taylor–Green
vortex benchmark over $[0, 1]^2 \times [0, 1]$, and proves two genuine-carrier $d = 2$
counterexamples documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.«arxiv-2603.23072».unitIntervalMeasure`, `Papers.«arxiv-2603.23072».unitSquareMeasure`,
  `Papers.«arxiv-2603.23072».unitCubeMeasure`, `Papers.«arxiv-2603.23072».unitLineMeasure`,
  `Papers.«arxiv-2603.23072».unitSquare1DMeasure`: uniform probability measures on $[0, 1]$,
  $[0, 1]^2$, $[0, 1]^2 \times [0, 1]$, and $[0, 1] \times [0, 1]$.
- `Papers.«arxiv-2603.23072».hasInitialMomentBound_unitSquare`,
  `Papers.«arxiv-2603.23072».not_hasInitialMomentBound_unitSquare_two_thirds`,
  `Papers.«arxiv-2603.23072».hasInitialMomentBound_unitSquare_one`,
  `Papers.«arxiv-2603.23072».hasInteriorMomentBound_unitCube`: verified collocation moment bounds
  ($C_{\bm{z}} = 1$ on $[0, 1]^2 \times [0, 1]$ and sharp $C_{\bm{z}_0} = \sqrt{2 / 3}$ on
  $[0, 1]^2$, corresponding to second moment $\int_{[0, 1]^2} \|(\bm{x}_0, 0)\|_2^2 = 2 / 3$, which
  refutes the Section 6 claim $C_{\bm{z}_0} = 2 / 3$).
- `Papers.«arxiv-2603.23072».taylorGreenBenchWeightClass`,
  `Papers.«arxiv-2603.23072».taylorGreenBenchWitness`,
  `Papers.«arxiv-2603.23072».netVel_taylorGreenBenchWitness_ne`,
  `Papers.«arxiv-2603.23072».taylorGreen_unitCube_generalization_tanh`,
  `Papers.«arxiv-2603.23072».taylorGreen_unitCube_generalization_tanhCube`,
  `Papers.«arxiv-2603.23072».taylorGreen_unitCube_sample_complexity_tanhCube`,
  `Papers.«arxiv-2603.23072».dimOne_unitInterval_generalization_tanh`: non-degenerate
  $d = 2, p = 2$ coordinatewise weight class, unconditional Section 6 Taylor–Green
  generalization and sample-complexity instantiations, and unconditional non-degenerate
  $d = 1, p = 1$ instantiation on `weightClass`.
- `Papers.«arxiv-2603.23072».half_lt_tanh_one`,
  `Papers.«arxiv-2603.23072».counterexample_thm_NSRad_signedSum_dim_two`,
  `Papers.«arxiv-2603.23072».counterexample_thm_NSRad_initialSignedSum_dim_two`: genuine-carrier
  $d = 2$ counterexamples to the signed-sum formulations of `\label{thm:NSRad}` and
  `\label{def:Wspace}`.

## Source correspondence

- `Sections/Experiments.tex` (`\label{sec:num_experiments}`, line 17), `Sections/MathBackground.tex`
  (`\label{def:collocation}`): `unitIntervalMeasure`, `unitSquareMeasure`, `unitCubeMeasure`,
  `unitSquareMeasure_Icc`, `unitCubeMeasure_Icc`, `hasInitialMomentBound_unitSquare`,
  `not_hasInitialMomentBound_unitSquare_two_thirds`, `hasInitialMomentBound_unitSquare_one`,
  `hasInteriorMomentBound_unitCube`.
- `Sections/Experiments.tex` (`\label{sec:num_experiments}`), `Sections/MainResults.tex`
  (`\label{thm:NSRad}`, `\label{lem:NSRad}`): `taylorGreenBenchA1`, `taylorGreenBenchA2`,
  `taylorGreenBenchWeightClass`, `taylorGreenBenchWitness`, `netVel_taylorGreenBenchWitness_ne`,
  `taylorGreen_unitCube_generalization_tanh`, `taylorGreen_unitCube_generalization_tanhCube`,
  `taylorGreen_unitCube_sample_complexity_tanhCube`, `unitLineMeasure`, `unitSquare1DMeasure`,
  `dimOne_unitInterval_generalization_tanh`.
- `Sections/MainResults.tex` (`\label{thm:NSRad}`), `Sections/MathBackground.tex`
  (`\label{def:Wspace}`): `half_lt_tanh_one`, `counterexample_thm_NSRad_signedSum_dim_two`,
  `counterexample_thm_NSRad_initialSignedSum_dim_two`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2603_23072

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### 1. Unit-Square and Unit-Cube Lebesgue Collocation Probability Measures -/

/-- Uniform Lebesgue probability measure on $[0, 1] \subseteq \mathbb{R}$. -/
def unitIntervalMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
lemma unitIntervalMeasure_def : unitIntervalMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

/-- Full measure of $[0, 1]$ under `unitIntervalMeasure`. -/
theorem unitIntervalMeasure_Icc : unitIntervalMeasure (Set.Icc (0 : ℝ) 1) = 1 := by
  rw [unitIntervalMeasure_def, Measure.restrict_apply_self, Real.volume_Icc]; norm_num

/-- `unitIntervalMeasure` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureUnitIntervalMeasure : IsProbabilityMeasure unitIntervalMeasure :=
  ⟨by rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- Square-integrability of $t \mapsto t^2$ under `unitIntervalMeasure`. -/
theorem integrable_sq_unitIntervalMeasure : Integrable (fun t : ℝ ↦ t ^ 2) unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]; exact (continuous_pow 2).continuousOn.integrableOn_Icc

/-- Exact second moment $\int_0^1 t^2\,\mathrm{d}t = \frac{1}{3}$ under `unitIntervalMeasure`. -/
theorem integral_sq_unitIntervalMeasure : (∫ t, t ^ 2 ∂unitIntervalMeasure) = 1 / 3 := by
  rw [unitIntervalMeasure_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := fun x _ ↦
    by simpa [show ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 3 = x ^ 2 by ring] using
      (hasDerivAt_pow 3 x).div_const (3 : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_pow 2).intervalIntegrable 0 1)]; norm_num

private lemma integrable_comp_of_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {g : α → β} (hg : Measurable g) (hmap : μ.map g = ν)
    {f : β → ℝ} (hf : Integrable f ν) : Integrable (fun x ↦ f (g x)) μ :=
  (integrable_map_measure (hmap.symm ▸ hf.aestronglyMeasurable) hg.aemeasurable).mp (hmap.symm ▸ hf)

private lemma integral_comp_of_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {g : α → β} (hg : Measurable g) (hmap : μ.map g = ν)
    (f : β → ℝ) (hfm : AEStronglyMeasurable f ν) : (∫ x, f (g x) ∂μ) = ∫ y, f y ∂ν :=
  (hmap ▸ integral_map hg.aemeasurable (hmap.symm ▸ hfm)).symm

/-- Continuous uniform Lebesgue probability measure on $[0, 1]^2 \subseteq \mathrm{SpacePoint}\,2$
(`\label{def:collocation}`). -/
def unitSquareMeasure : Measure (SpacePoint 2) :=
  (Measure.pi fun _ : Fin 2 ↦ unitIntervalMeasure).map (WithLp.toLp 2)
lemma unitSquareMeasure_def :
    unitSquareMeasure = (Measure.pi fun _ : Fin 2 ↦ unitIntervalMeasure).map (WithLp.toLp 2) := rfl

private lemma measurable_toLp_fin_two :
    Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → SpacePoint 2) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable

private lemma continuous_norm_sq_toSpaceTime_zero :
    Continuous (fun x₀ : SpacePoint 2 ↦ ‖toSpaceTime x₀ 0‖ ^ 2) :=
  ((continuous_pow 2).comp continuous_norm).comp
    (continuous_toSpaceTime.comp (continuous_id.prodMk continuous_const))

private lemma measurableSet_unitSquareSet :
    MeasurableSet {x : SpacePoint 2 | ∀ m : Fin 2, x m ∈ Set.Icc (0 : ℝ) 1} := by
  have heq : {x : SpacePoint 2 | ∀ m : Fin 2, x m ∈ Set.Icc (0 : ℝ) 1} =
      ⋂ m : Fin 2, (fun x : SpacePoint 2 ↦ x m) ⁻¹' Set.Icc (0 : ℝ) 1 := by ext x; simp
  rw [heq]; exact MeasurableSet.iInter fun m ↦
    (isClosed_Icc.preimage (EuclideanSpace.proj m : SpacePoint 2 →L[ℝ] ℝ).continuous).measurableSet

private lemma unitCubeSet_eq_prod :
    {xt : SpacePoint 2 × ℝ |
        (∀ m : Fin 2, xt.1 m ∈ Set.Icc (0 : ℝ) 1) ∧ xt.2 ∈ Set.Icc (0 : ℝ) 1} =
      {x : SpacePoint 2 | ∀ m : Fin 2, x m ∈ Set.Icc (0 : ℝ) 1} ×ˢ Set.Icc (0 : ℝ) 1 := by
  ext xt; simp [Set.mem_prod]

private lemma measurableSet_unitCubeSet :
    MeasurableSet {xt : SpacePoint 2 × ℝ |
      (∀ m : Fin 2, xt.1 m ∈ Set.Icc (0 : ℝ) 1) ∧ xt.2 ∈ Set.Icc (0 : ℝ) 1} :=
  unitCubeSet_eq_prod ▸ measurableSet_unitSquareSet.prod measurableSet_Icc

/-- `unitSquareMeasure` is a probability measure on `SpacePoint 2`. -/
instance instIsProbabilityMeasureUnitSquareMeasure : IsProbabilityMeasure unitSquareMeasure :=
  ⟨by rw [unitSquareMeasure_def, Measure.map_apply measurable_toLp_fin_two MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Support concentration of `unitSquareMeasure` on $[0, 1]^2$. -/
theorem unitSquareMeasure_Icc :
    unitSquareMeasure {x : SpacePoint 2 | ∀ m : Fin 2, x m ∈ Set.Icc (0 : ℝ) 1} = 1 := by
  rw [unitSquareMeasure_def, Measure.map_apply measurable_toLp_fin_two measurableSet_unitSquareSet]
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → SpacePoint 2) ⁻¹'
        {x : SpacePoint 2 | ∀ m : Fin 2, x m ∈ Set.Icc (0 : ℝ) 1} =
      Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
  rw [hpre, Measure.pi_pi, Fin.prod_univ_two, unitIntervalMeasure_Icc, mul_one]

private lemma integrable_coord_sq_pi (m : Fin 2) :
    Integrable (fun y : Fin 2 → ℝ ↦ (y m) ^ 2) (Measure.pi fun _ : Fin 2 ↦ unitIntervalMeasure) :=
  integrable_comp_of_map_eq (measurable_pi_apply m)
    (measurePreserving_eval (fun _ : Fin 2 ↦ unitIntervalMeasure) m).map_eq
    integrable_sq_unitIntervalMeasure

/-- Integrability of $\|(\bm{x}_0, 0)\|_2^2$ under `unitSquareMeasure`. -/
theorem integrable_norm_sq_toSpaceTime_zero_unitSquareMeasure :
    Integrable (fun x₀ : SpacePoint 2 ↦ ‖toSpaceTime x₀ 0‖ ^ 2) unitSquareMeasure := by
  rw [unitSquareMeasure_def, integrable_map_measure
    continuous_norm_sq_toSpaceTime_zero.aestronglyMeasurable measurable_toLp_fin_two.aemeasurable]
  have hfn : ((fun x₀ : SpacePoint 2 ↦ ‖toSpaceTime x₀ 0‖ ^ 2) ∘ WithLp.toLp 2) =
      fun y : Fin 2 → ℝ ↦ (y 0) ^ 2 + (y 1) ^ 2 := by
    ext y; simp [Function.comp_apply, norm_toSpaceTime_zero, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [hfn]; exact (integrable_coord_sq_pi 0).add (integrable_coord_sq_pi 1)

/-- Exact initial spatial second moment $\mathbb{E}_{\bm{x}_0 \sim \mathrm{Unif}([0, 1]^2)}
[\|(\bm{x}_0, 0)\|_2^2] = \frac{2}{3}$ (`\label{def:collocation}`). -/
theorem integral_norm_sq_toSpaceTime_zero_unitSquareMeasure :
    (∫ x₀, ‖toSpaceTime x₀ 0‖ ^ 2 ∂unitSquareMeasure) = 2 / 3 := by
  rw [unitSquareMeasure_def, integral_map measurable_toLp_fin_two.aemeasurable
    continuous_norm_sq_toSpaceTime_zero.aestronglyMeasurable]
  have hfn : (fun y : Fin 2 → ℝ ↦ ‖toSpaceTime (WithLp.toLp 2 y) 0‖ ^ 2) =
      fun y : Fin 2 → ℝ ↦ (y 0) ^ 2 + (y 1) ^ 2 := by
    ext y; simp [norm_toSpaceTime_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Real.norm_eq_abs, sq_abs]
  have hm : ∀ m : Fin 2,
      (∫ y : Fin 2 → ℝ, (y m) ^ 2 ∂Measure.pi fun _ : Fin 2 ↦ unitIntervalMeasure) =
        ∫ t, t ^ 2 ∂unitIntervalMeasure := fun m ↦
    integral_comp_of_map_eq (measurable_pi_apply m)
      (measurePreserving_eval (fun _ : Fin 2 ↦ unitIntervalMeasure) m).map_eq
      (fun t : ℝ ↦ t ^ 2) integrable_sq_unitIntervalMeasure.aestronglyMeasurable
  rw [hfn, integral_add (integrable_coord_sq_pi 0) (integrable_coord_sq_pi 1), hm 0, hm 1,
    integral_sq_unitIntervalMeasure]; norm_num

/-- Sharp initial collocation second-moment bound $C_{\bm{z}_0} = \sqrt{2 / 3}$ for
`unitSquareMeasure` (`\label{def:collocation}`). -/
theorem hasInitialMomentBound_unitSquare : HasInitialMomentBound unitSquareMeasure √(2 / 3) := by
  rw [hasInitialMomentBound_iff]
  refine ⟨Real.sqrt_nonneg _, integrable_norm_sq_toSpaceTime_zero_unitSquareMeasure, ?_⟩
  rw [integral_norm_sq_toSpaceTime_zero_unitSquareMeasure, Real.sq_sqrt (by positivity)]

/-- Refutation of the Section 6 claim $C_{\bm{z}_0} = \frac{2}{3}$ (`Sections/Experiments.tex`,
line 17) under Definition 3 (`\label{def:collocation}`): since
$\int_{[0, 1]^2} \|(\bm{x}_0, 0)\|_2^2 = \frac{2}{3} > (\frac{2}{3})^2$, the value
$C_{\bm{z}_0} = \frac{2}{3}$ violates `HasInitialMomentBound` (sharp value is $\sqrt{2 / 3}$). -/
theorem not_hasInitialMomentBound_unitSquare_two_thirds :
    ¬ HasInitialMomentBound unitSquareMeasure (2 / 3) := by
  rw [hasInitialMomentBound_iff, integral_norm_sq_toSpaceTime_zero_unitSquareMeasure]
  rintro ⟨_, _, hle⟩
  norm_num at hle

/-- Unit initial collocation second-moment bound $C_{\bm{z}_0} = 1$ for `unitSquareMeasure`. -/
theorem hasInitialMomentBound_unitSquare_one : HasInitialMomentBound unitSquareMeasure 1 := by
  rw [hasInitialMomentBound_iff]
  refine ⟨zero_le_one, integrable_norm_sq_toSpaceTime_zero_unitSquareMeasure, ?_⟩
  rw [integral_norm_sq_toSpaceTime_zero_unitSquareMeasure]; norm_num

/-- Continuous uniform Lebesgue probability measure on $[0, 1]^2 \times [0, 1] \subseteq
\mathrm{SpacePoint}\,2 \times \mathbb{R}$ (`\label{def:collocation}`). -/
def unitCubeMeasure : Measure (SpacePoint 2 × ℝ) := unitSquareMeasure.prod unitIntervalMeasure
lemma unitCubeMeasure_def : unitCubeMeasure = unitSquareMeasure.prod unitIntervalMeasure := rfl

/-- `unitCubeMeasure` is a probability measure on `SpacePoint 2 × ℝ`. -/
instance instIsProbabilityMeasureUnitCubeMeasure : IsProbabilityMeasure unitCubeMeasure := by
  rw [unitCubeMeasure_def]; infer_instance

/-- Support concentration of `unitCubeMeasure` on $[0, 1]^2 \times [0, 1]$. -/
theorem unitCubeMeasure_Icc :
    unitCubeMeasure {xt : SpacePoint 2 × ℝ |
      (∀ m : Fin 2, xt.1 m ∈ Set.Icc (0 : ℝ) 1) ∧ xt.2 ∈ Set.Icc (0 : ℝ) 1} = 1 := by
  rw [unitCubeMeasure_def, unitCubeSet_eq_prod, Measure.prod_prod, unitSquareMeasure_Icc,
    unitIntervalMeasure_Icc, mul_one]

private lemma norm_sq_toSpaceTime_prod :
    (fun xt : SpacePoint 2 × ℝ ↦ ‖toSpaceTime xt.1 xt.2‖ ^ 2) =
      fun xt ↦ ‖toSpaceTime xt.1 0‖ ^ 2 + xt.2 ^ 2 := by
  ext xt; rw [norm_sq_toSpaceTime, norm_toSpaceTime_zero]

/-- Integrability of $\|(\bm{x}, t)\|_2^2$ under `unitCubeMeasure`. -/
theorem integrable_norm_sq_toSpaceTime_unitCubeMeasure :
    Integrable (fun xt : SpacePoint 2 × ℝ ↦ ‖toSpaceTime xt.1 xt.2‖ ^ 2) unitCubeMeasure := by
  rw [unitCubeMeasure_def, norm_sq_toSpaceTime_prod]
  exact (integrable_comp_of_map_eq measurable_fst measurePreserving_fst.map_eq
      integrable_norm_sq_toSpaceTime_zero_unitSquareMeasure).add
    (integrable_comp_of_map_eq measurable_snd measurePreserving_snd.map_eq
      integrable_sq_unitIntervalMeasure)

/-- Exact interior space-time second moment
$\mathbb{E}_{(\bm{x}, t) \sim \mathrm{Unif}([0, 1]^2 \times [0, 1])}[\|(\bm{x}, t)\|_2^2] = 1$
(`\label{def:collocation}`, `\label{sec:num_experiments}`). -/
theorem integral_norm_sq_toSpaceTime_unitCubeMeasure :
    (∫ xt, ‖toSpaceTime xt.1 xt.2‖ ^ 2 ∂unitCubeMeasure) = 1 := by
  rw [unitCubeMeasure_def, norm_sq_toSpaceTime_prod, integral_add
      (integrable_comp_of_map_eq measurable_fst measurePreserving_fst.map_eq
        integrable_norm_sq_toSpaceTime_zero_unitSquareMeasure)
      (integrable_comp_of_map_eq measurable_snd measurePreserving_snd.map_eq
        integrable_sq_unitIntervalMeasure),
    integral_comp_of_map_eq measurable_fst measurePreserving_fst.map_eq
      (fun x₀ : SpacePoint 2 ↦ ‖toSpaceTime x₀ 0‖ ^ 2)
      continuous_norm_sq_toSpaceTime_zero.aestronglyMeasurable,
    integral_comp_of_map_eq measurable_snd measurePreserving_snd.map_eq (fun t : ℝ ↦ t ^ 2)
      integrable_sq_unitIntervalMeasure.aestronglyMeasurable,
    integral_norm_sq_toSpaceTime_zero_unitSquareMeasure, integral_sq_unitIntervalMeasure]; norm_num

/-- Verified interior collocation second-moment bound $C_{\bm{z}} = 1$ for `unitCubeMeasure`,
matching `Sections/Experiments.tex` line 17 (`\label{def:collocation}`). -/
theorem hasInteriorMomentBound_unitCube : HasInteriorMomentBound unitCubeMeasure 1 := by
  rw [hasInteriorMomentBound_iff]
  refine ⟨zero_le_one, integrable_norm_sq_toSpaceTime_unitCubeMeasure, ?_⟩
  rw [integral_norm_sq_toSpaceTime_unitCubeMeasure]; norm_num

/-! ### 2. Concrete Non-Degenerate $d = 2, p = 2$ Benchmark Weight Class -/

/-- Frozen $2 \times 2$ all-ones velocity output matrix $\bm{A}_1$. -/
def taylorGreenBenchA1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
lemma taylorGreenBenchA1_def : taylorGreenBenchA1 = Matrix.of fun _ _ ↦ 1 := rfl
@[simp] theorem taylorGreenBenchA1_apply (k q : Fin 2) : taylorGreenBenchA1 k q = 1 := rfl

/-- Frozen width-$2$ all-ones pressure output vector $\bm{a}_2 = (1, 1)^\top$. -/
def taylorGreenBenchA2 : HiddenVec 2 := WithLp.toLp 2 ![1, 1]
lemma taylorGreenBenchA2_def : taylorGreenBenchA2 = WithLp.toLp 2 ![1, 1] := rfl
@[simp] theorem taylorGreenBenchA2_apply (q : Fin 2) : taylorGreenBenchA2 q = 1 := by
  fin_cases q <;> rfl

/-- Concrete $d = 2, p = 2$ coordinatewise constrained weight class with bounds
$B_{f_1,k} = 1$, $B_{f_2,k} = 4$, $B_{f_3,k} = 1$, $B_{f_4,k} = 2$, and $B_{f_5} = 2$. -/
def taylorGreenBenchWeightClass : Set (Matrix (Fin 2) (Fin (2 + 1)) ℝ) :=
  coordWeightClass taylorGreenBenchA1 taylorGreenBenchA2
    (fun _ ↦ 1) (fun _ ↦ 4) (fun _ ↦ 1) (fun _ ↦ 2) 2
lemma taylorGreenBenchWeightClass_def :
    taylorGreenBenchWeightClass = coordWeightClass taylorGreenBenchA1 taylorGreenBenchA2
      (fun _ ↦ 1) (fun _ ↦ 4) (fun _ ↦ 1) (fun _ ↦ 2) 2 := rfl

/-- Uniform Euclidean row-norm bound $\|\bm{w}_q\|_2 \le \sqrt{3}$ across
`taylorGreenBenchWeightClass`. -/
theorem rowVec_norm_le_of_mem_taylorGreenBenchWeightClass :
    ∀ W ∈ taylorGreenBenchWeightClass, ∀ q : Fin 2, ‖rowVec W q‖ ≤ √3 := by
  intro W hW q; rw [taylorGreenBenchWeightClass_def, mem_coordWeightClass_iff] at hW
  obtain ⟨h1, _, h3, _, _⟩ := hW
  have h10 := h1 0; have h30 := h3 0; have h31 := h3 1
  rw [l1NormHidden_def, Fin.sum_univ_two, coordWeightFun1_def] at h10
  simp only [hadamard_apply, velRow_apply, taylorGreenBenchA1_apply, timeWeightCol_apply,
    one_mul] at h10
  change |W 0 2| + |W 1 2| ≤ 1 at h10
  rw [l1NormHidden_def, Fin.sum_univ_two, coordWeightFun3_def] at h30 h31
  simp only [hadamard_apply, taylorGreenBenchA2_apply, spatialWeightCol_apply, one_mul] at h30 h31
  change |W 0 0| + |W 1 0| ≤ 1 at h30; change |W 0 1| + |W 1 1| ≤ 1 at h31
  have hb {a b : ℝ} (h : |a| + |b| ≤ 1) : a ^ 2 ≤ 1 ∧ b ^ 2 ≤ 1 :=
    ⟨(sq_le_one_iff_abs_le_one a).mpr (by linarith [abs_nonneg b]),
      (sq_le_one_iff_abs_le_one b).mpr (by linarith [abs_nonneg a])⟩
  have hsq : ‖rowVec W q‖ ^ 2 ≤ 3 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [rowVec_apply, Real.norm_eq_abs, sq_abs]
    fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith [hb h30, hb h31, hb h10]
  rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq

/-- Exact coordinatewise velocity output $\ell_1$ sum $\sum_{k=1}^2 \|\bm{a}_{1k}\|_1 = 4$. -/
theorem sum_velRow_taylorGreenBenchA1_eq :
    (∑ k : Fin 2, l1NormHidden (velRow taylorGreenBenchA1 k)) = 4 := by
  simp [l1NormHidden_def]; norm_num

/-- Coordinatewise velocity output $\ell_1$ bound $\sum_{k=1}^2 \|\bm{a}_{1k}\|_1 \le 4$. -/
theorem sum_velRow_taylorGreenBenchA1_le :
    (∑ k : Fin 2, l1NormHidden (velRow taylorGreenBenchA1 k)) ≤ 4 :=
  sum_velRow_taylorGreenBenchA1_eq.le

/-- Concrete non-zero weight matrix $\bm{W} = \frac{1}{2} \mathbf{1}_{2 \times 3}$ inhabiting
`taylorGreenBenchWeightClass`. -/
def taylorGreenBenchWitness : Matrix (Fin 2) (Fin (2 + 1)) ℝ := Matrix.of fun _ _ ↦ 1 / 2
lemma taylorGreenBenchWitness_def : taylorGreenBenchWitness = Matrix.of fun _ _ ↦ 1 / 2 := rfl
@[simp] theorem taylorGreenBenchWitness_apply (q : Fin 2) (j : Fin (2 + 1)) :
    taylorGreenBenchWitness q j = 1 / 2 := rfl

/-- Membership `taylorGreenBenchWitness ∈ taylorGreenBenchWeightClass`. -/
theorem taylorGreenBenchWitness_mem : taylorGreenBenchWitness ∈ taylorGreenBenchWeightClass := by
  rw [taylorGreenBenchWeightClass_def, mem_coordWeightClass_iff]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, ?_⟩
  · rw [l1NormHidden_def, Fin.sum_univ_two, coordWeightFun1_def]; norm_num
  · simp only [Fin.sum_univ_two, coordWeightFun2_def, hadamard_apply, velRow_apply,
      taylorGreenBenchA1_apply, spatialWeightCol_apply, taylorGreenBenchWitness_apply]; norm_num
  · rw [l1NormHidden_def, Fin.sum_univ_two, coordWeightFun3_def]; norm_num
  · rw [l1NormHidden_def, Fin.sum_univ_two, coordWeightFun4_def]
    simp only [Fin.sum_univ_two, PiLp.add_apply, hadamard_apply, velRow_apply,
      taylorGreenBenchA1_apply, spatialWeightCol_apply, taylorGreenBenchWitness_apply]; norm_num
  · rw [l1NormHidden_def, Fin.sum_univ_two, weightFun5_def]
    simp only [Fin.sum_univ_two, PiLp.add_apply, hadamard_apply, velRow_apply,
      taylorGreenBenchA1_apply, spatialWeightCol_apply, taylorGreenBenchWitness_apply]; norm_num

/-- Non-vanishing of `taylorGreenBenchWitness`. -/
theorem taylorGreenBenchWitness_ne_zero : taylorGreenBenchWitness ≠ 0 := fun h ↦ by
  have h00 : taylorGreenBenchWitness 0 0 = 0 := by rw [h]; rfl
  norm_num at h00

/-- Non-constancy of the `tanhCube` PINN velocity predictor associated with
`taylorGreenBenchWitness` on $[0, 1]^2 \times [0, 1]$. -/
theorem netVel_taylorGreenBenchWitness_ne :
    netVel tanhCube taylorGreenBenchA1 taylorGreenBenchWitness (WithLp.toLp 2 ![1, 1], 1) ≠
      netVel tanhCube taylorGreenBenchA1 taylorGreenBenchWitness (0, 0) := by
  intro h; have h0 := congrArg (fun v : SpacePoint 2 ↦ v 0) h
  have hrhs : netVel tanhCube taylorGreenBenchA1 taylorGreenBenchWitness (0, 0) 0 = 0 := by
    simp [netVel_apply, PiLp.inner_apply]
  have hin : ∀ q : Fin 2,
      ⟪rowVec taylorGreenBenchWitness q, toSpaceTime (WithLp.toLp 2 ![1, 1]) 1⟫ = 3 / 2 := by
    intro q; rw [inner_toSpaceTime, Fin.sum_univ_two]
    simp only [rowVec_apply, taylorGreenBenchWitness_apply]; norm_num
  have hlhs : netVel tanhCube taylorGreenBenchA1 taylorGreenBenchWitness
      (WithLp.toLp 2 ![1, 1], 1) 0 = 2 * Real.tanh (3 / 2) ^ 3 := by
    rw [netVel_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, velRow_apply, taylorGreenBenchA1_apply,
      hiddenAct_apply, hin, tanhCube_def]; ring
  have ht : 0 < Real.tanh (3 / 2) := tanh_pos_of_pos (by norm_num)
  linarith [pow_pos ht 3]

private lemma sqrt_three_mul_sqrt_two_thirds : √(3 : ℝ) * √(2 / 3 : ℝ) = √2 := by
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 3)]; norm_num

/-- Unconditional Section 6 (`\label{sec:num_experiments}`) specialization of Theorem 1
(`\label{thm:NSRad}`) with $\sigma = \tanh$, $\nu = 1 / 100$, $\lambda_0 = 1$, $\lambda_1 = 3 / 10$,
$\delta = 1$, uniform unit-cube collocation measures, `taylorGreenInit`, and
`taylorGreenBenchWeightClass` ($d = 2, p = 2$). -/
theorem taylorGreen_unitCube_generalization_tanh {Nr N0 : ℕ} (hNr : 0 < Nr) (hN0 : 0 < N0) :
    pinnExpectedGeneralizationError Nr N0 (huberLoss 1) (1 / 100) 1 (3 / 10) taylorGreenInit
      unitCubeMeasure unitSquareMeasure
      (pinnNet Real.tanh taylorGreenBenchA1 taylorGreenBenchA2 '' taylorGreenBenchWeightClass) ≤
      2 * (√3 * (1904 / 25) + 6) / √(Nr : ℝ) + (24 / 5) * √2 / √(N0 : ℝ) := by
  have h := pinn_generalization_bound_tanh (p := 2) (d := 2) zero_lt_two zero_le_one
    (by norm_num : (0 : ℝ) ≤ 1 / 100) zero_le_one (by norm_num : (0 : ℝ) ≤ 3 / 10)
    hasInteriorMomentBound_unitCube hasInitialMomentBound_unitSquare measurable_taylorGreenInit
    (integrable_taylorGreenInit unitSquareMeasure) taylorGreenBenchA1 taylorGreenBenchA2
    (Bf1 := fun _ ↦ 1) (Bf2 := fun _ ↦ 4) (Bf3 := fun _ ↦ 1) (Bf4 := fun _ ↦ 2) (Bf5 := 2)
    (Bw := √3) (Ba := 4) (fun _ ↦ zero_le_one) (fun _ ↦ by norm_num) (fun _ ↦ zero_le_one)
    (fun _ ↦ by norm_num) (by norm_num) rowVec_norm_le_of_mem_taylorGreenBenchWeightClass
    sum_velRow_taylorGreenBenchA1_le hNr hN0
  rw [← taylorGreenBenchWeightClass_def] at h
  refine h.trans_eq ?_
  rw [nsRadConst1_def, nsRadConst2_def, sqrt_three_mul_sqrt_two_thirds]
  simp only [Fin.sum_univ_two]; norm_num

/-- Unconditional Section 6 (`\label{sec:num_experiments}`) specialization of Theorem 1
(`\label{thm:NSRad}`) with $\sigma = \tanh^3$ (`tanhCube`), $\nu = 1 / 100$, $\lambda_0 = 1$,
$\lambda_1 = 3 / 10$, $\delta = 1$, uniform unit-cube collocation measures, `taylorGreenInit`, and
`taylorGreenBenchWeightClass` ($d = 2, p = 2$). -/
theorem taylorGreen_unitCube_generalization_tanhCube {Nr N0 : ℕ} (hNr : 0 < Nr) (hN0 : 0 < N0) :
    pinnExpectedGeneralizationError Nr N0 (huberLoss 1) (1 / 100) 1 (3 / 10) taylorGreenInit
      unitCubeMeasure unitSquareMeasure
      (pinnNet tanhCube taylorGreenBenchA1 taylorGreenBenchA2 '' taylorGreenBenchWeightClass) ≤
      (4004 / 25) * √3 / √(Nr : ℝ) + (18 / 5) * √2 / √(N0 : ℝ) := by
  have h := pinn_generalization_bound_tanhCube (p := 2) (d := 2) zero_lt_two zero_le_one
    (by norm_num : (0 : ℝ) ≤ 1 / 100) zero_le_one (by norm_num : (0 : ℝ) ≤ 3 / 10)
    hasInteriorMomentBound_unitCube hasInitialMomentBound_unitSquare measurable_taylorGreenInit
    (integrable_taylorGreenInit unitSquareMeasure) taylorGreenBenchA1 taylorGreenBenchA2
    (Bf1 := fun _ ↦ 1) (Bf2 := fun _ ↦ 4) (Bf3 := fun _ ↦ 1) (Bf4 := fun _ ↦ 2) (Bf5 := 2)
    (Bw := √3) (Ba := 4) (fun _ ↦ zero_le_one) (fun _ ↦ by norm_num) (fun _ ↦ zero_le_one)
    (fun _ ↦ by norm_num) (by norm_num) rowVec_norm_le_of_mem_taylorGreenBenchWeightClass
    sum_velRow_taylorGreenBenchA1_le hNr hN0
  rw [← taylorGreenBenchWeightClass_def] at h
  refine h.trans_eq ?_
  rw [nsRadConst1_def, sqrt_three_mul_sqrt_two_thirds]
  simp only [Fin.sum_univ_two]; norm_num; ring

/-- End-to-end Section 6 (`\label{sec:num_experiments}`) sample-complexity and joint non-vacuity
verification: for every $\varepsilon > 0$, explicit positive collocation sample sizes $N_r, N_0$
achieve expected generalization error at most $\varepsilon$ on the non-degenerate $d = 2, p = 2$
`tanhCube` Taylor–Green unit-cube setup whose target initial velocity extends to an exact classical
solution of the incompressible Navier–Stokes system. -/
theorem taylorGreen_unitCube_sample_complexity_tanhCube {ε : ℝ} (hε : 0 < ε) :
    ∃ Nr N0 : ℕ, 0 < Nr ∧ 0 < N0 ∧
      SolvesIncompressibleNavierStokes (1 / 100) taylorGreenInit
        (taylorGreenVel (1 / 100)) (taylorGreenPress (1 / 100) 1) ∧
      taylorGreenBenchWitness ∈ taylorGreenBenchWeightClass ∧
      netVel tanhCube taylorGreenBenchA1 taylorGreenBenchWitness (WithLp.toLp 2 ![1, 1], 1) ≠
        netVel tanhCube taylorGreenBenchA1 taylorGreenBenchWitness (0, 0) ∧
      pinnExpectedGeneralizationError Nr N0 (huberLoss 1) (1 / 100) 1 (3 / 10) taylorGreenInit
        unitCubeMeasure unitSquareMeasure
        (pinnNet tanhCube taylorGreenBenchA1 taylorGreenBenchA2 '' taylorGreenBenchWeightClass) ≤
        ε := by
  refine ⟨minInteriorSamples 1 √3 1
      (nsRadConst1 (1 / 100) 1 (∑ _ : Fin 2, (1 : ℝ)) (∑ _ : Fin 2, (4 : ℝ))
        (∑ _ : Fin 2, (1 : ℝ)) (∑ _ : Fin 2, (2 : ℝ)) 2 (3 / 4) (7 / 5) 6 1 (3 / 4))
      (nsRadConst2 (1 / 100) 1 (∑ _ : Fin 2, (1 : ℝ)) (∑ _ : Fin 2, (4 : ℝ))
        (∑ _ : Fin 2, (1 : ℝ)) (∑ _ : Fin 2, (2 : ℝ)) 2 (3 / 4)
        (tanhCube 0) (deriv tanhCube 0) (deriv (deriv tanhCube) 0)) ε,
    minInitialSamples (3 / 10) 1 4 √3 √(2 / 3) (3 / 4) (tanhCube 0) ε,
    minInteriorSamples_pos .., minInitialSamples_pos ..,
    solvesIncompressibleNavierStokes_taylorGreen (1 / 100),
    taylorGreenBenchWitness_mem, netVel_taylorGreenBenchWitness_ne, ?_⟩
  simpa only [taylorGreenBenchWeightClass_def] using
    pinnExpectedGeneralizationError_minSamples_le (p := 2) (d := 2) zero_lt_two zero_le_one
      (by positivity) zero_le_one (by positivity) hasInteriorMomentBound_unitCube
      hasInitialMomentBound_unitSquare measurable_taylorGreenInit
      (integrable_taylorGreenInit unitSquareMeasure) taylorGreenBenchA1 taylorGreenBenchA2
      (fun _ ↦ zero_le_one) (fun _ ↦ by positivity) (fun _ ↦ zero_le_one) (fun _ ↦ by positivity)
      (by positivity) rowVec_norm_le_of_mem_taylorGreenBenchWeightClass
      sum_velRow_taylorGreenBenchA1_le differentiable_tanhCube differentiable_deriv_tanhCube
      abs_tanhCube_sub_le abs_deriv_tanhCube_sub_le abs_deriv_deriv_tanhCube_sub_le
      abs_tanhCube_le_one abs_deriv_tanhCube_le hε

/-- Continuous uniform Lebesgue probability measure on $[0, 1] \subseteq \mathrm{SpacePoint}\,1$. -/
def unitLineMeasure : Measure (SpacePoint 1) :=
  unitIntervalMeasure.map (fun x : ℝ ↦ WithLp.toLp 2 ![x])
lemma unitLineMeasure_def :
    unitLineMeasure = unitIntervalMeasure.map (fun x : ℝ ↦ WithLp.toLp 2 ![x]) := rfl

private lemma measurable_toLp_fin_one :
    Measurable (fun x : ℝ ↦ (WithLp.toLp 2 ![x] : SpacePoint 1)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ by fin_cases i; exact measurable_id)

/-- `unitLineMeasure` is a probability measure on `SpacePoint 1`. -/
instance instIsProbabilityMeasureUnitLineMeasure : IsProbabilityMeasure unitLineMeasure :=
  ⟨by rw [unitLineMeasure_def, Measure.map_apply measurable_toLp_fin_one MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Continuous uniform Lebesgue probability measure on $[0, 1] \times [0, 1] \subseteq
\mathrm{SpacePoint}\,1 \times \mathbb{R}$. -/
def unitSquare1DMeasure : Measure (SpacePoint 1 × ℝ) :=
  unitLineMeasure.prod unitIntervalMeasure
lemma unitSquare1DMeasure_def :
    unitSquare1DMeasure = unitLineMeasure.prod unitIntervalMeasure := rfl

/-- `unitSquare1DMeasure` is a probability measure on `SpacePoint 1 × ℝ`. -/
instance instIsProbabilityMeasureUnitSquare1DMeasure :
    IsProbabilityMeasure unitSquare1DMeasure := by
  rw [unitSquare1DMeasure_def]; infer_instance

private lemma continuous_norm_sq_toSpaceTime_zero_dimOne :
    Continuous (fun x₀ : SpacePoint 1 ↦ ‖toSpaceTime x₀ 0‖ ^ 2) :=
  ((continuous_pow 2).comp continuous_norm).comp
    (continuous_toSpaceTime.comp (continuous_id.prodMk continuous_const))

private lemma integrable_norm_sq_toSpaceTime_zero_unitLineMeasure :
    Integrable (fun x₀ : SpacePoint 1 ↦ ‖toSpaceTime x₀ 0‖ ^ 2) unitLineMeasure := by
  rw [unitLineMeasure_def, integrable_map_measure
    continuous_norm_sq_toSpaceTime_zero_dimOne.aestronglyMeasurable
    measurable_toLp_fin_one.aemeasurable]
  have hfn : ((fun x₀ : SpacePoint 1 ↦ ‖toSpaceTime x₀ 0‖ ^ 2) ∘
      fun x : ℝ ↦ (WithLp.toLp 2 ![x] : SpacePoint 1)) = fun x : ℝ ↦ x ^ 2 := by
    ext x; simp [Function.comp_apply, norm_toSpaceTime_zero, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs]
  rw [hfn]; exact integrable_sq_unitIntervalMeasure

private lemma integral_norm_sq_toSpaceTime_zero_unitLineMeasure :
    (∫ x₀, ‖toSpaceTime x₀ 0‖ ^ 2 ∂unitLineMeasure) = 1 / 3 := by
  rw [unitLineMeasure_def, integral_map measurable_toLp_fin_one.aemeasurable
    continuous_norm_sq_toSpaceTime_zero_dimOne.aestronglyMeasurable]
  have hfn : (fun x : ℝ ↦ ‖toSpaceTime (WithLp.toLp 2 ![x] : SpacePoint 1) 0‖ ^ 2) =
      fun x : ℝ ↦ x ^ 2 := by
    ext x; simp [norm_toSpaceTime_zero, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [hfn, integral_sq_unitIntervalMeasure]

private lemma hasInitialMomentBound_unitLine_one : HasInitialMomentBound unitLineMeasure 1 := by
  rw [hasInitialMomentBound_iff]
  refine ⟨zero_le_one, integrable_norm_sq_toSpaceTime_zero_unitLineMeasure, ?_⟩
  rw [integral_norm_sq_toSpaceTime_zero_unitLineMeasure]; norm_num

private lemma hasInteriorMomentBound_unitSquare1D_one :
    HasInteriorMomentBound unitSquare1DMeasure 1 := by
  rw [hasInteriorMomentBound_iff]
  have hfn : (fun xt : SpacePoint 1 × ℝ ↦ ‖toSpaceTime xt.1 xt.2‖ ^ 2) =
      fun xt ↦ ‖toSpaceTime xt.1 0‖ ^ 2 + xt.2 ^ 2 := by
    ext xt; rw [norm_sq_toSpaceTime, norm_toSpaceTime_zero]
  have h1 : Integrable (fun xt : SpacePoint 1 × ℝ ↦ ‖toSpaceTime xt.1 0‖ ^ 2)
      unitSquare1DMeasure := by
    rw [unitSquare1DMeasure_def]
    exact integrable_comp_of_map_eq measurable_fst measurePreserving_fst.map_eq
      integrable_norm_sq_toSpaceTime_zero_unitLineMeasure
  have h2 : Integrable (fun xt : SpacePoint 1 × ℝ ↦ xt.2 ^ 2) unitSquare1DMeasure := by
    rw [unitSquare1DMeasure_def]
    exact integrable_comp_of_map_eq measurable_snd measurePreserving_snd.map_eq
      integrable_sq_unitIntervalMeasure
  refine ⟨zero_le_one, hfn ▸ h1.add h2, ?_⟩
  rw [hfn, integral_add h1 h2, unitSquare1DMeasure_def,
    integral_comp_of_map_eq measurable_fst measurePreserving_fst.map_eq
      (fun x₀ : SpacePoint 1 ↦ ‖toSpaceTime x₀ 0‖ ^ 2)
      continuous_norm_sq_toSpaceTime_zero_dimOne.aestronglyMeasurable,
    integral_comp_of_map_eq measurable_snd measurePreserving_snd.map_eq (fun t : ℝ ↦ t ^ 2)
      integrable_sq_unitIntervalMeasure.aestronglyMeasurable,
    integral_norm_sq_toSpaceTime_zero_unitLineMeasure, integral_sq_unitIntervalMeasure]
  norm_num

/-- Unconditional non-degenerate $d = 1, p = 1$ instantiation of the verbatim $d = 1$
generalization bound (`pinn_generalization_bound_dim_one`, `\label{thm:NSRad}`) on
`weightClass` over $[0, 1] \times [0, 1]$ with $\sigma = \tanh$ ($L_{\sigma'} = 4 / 5$),
$\delta = \nu = \lambda_0 = \lambda_1 = 1$, $\bm{A}_1 = (1)$, $\bm{a}_2 = (1)$, and
$B_{f_1} = B_{f_2} = B_{f_3} = B_{f_4} = B_{f_5} = 1$, together with a non-trivial predictor
witness $\bm{W}_0 = (\frac{1}{2}, \frac{1}{2}) \in \mathcal{C}$. -/
theorem dimOne_unitInterval_generalization_tanh :
    (Matrix.of fun _ _ ↦ (1 / 2 : ℝ)) ∈
        weightClass (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.toLp 2 ![1]) 1 1 1 1 1 ∧
      netVel Real.tanh (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of fun _ _ ↦ (1 / 2 : ℝ))
          (WithLp.toLp 2 ![1], 1) ≠
        netVel Real.tanh (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of fun _ _ ↦ (1 / 2 : ℝ))
          (0, 0) ∧
      ∀ {Nr N0 : ℕ}, 0 < Nr → 0 < N0 →
        pinnExpectedGeneralizationError Nr N0 (huberLoss 1) 1 1 1 (fun _ ↦ 0)
          unitSquare1DMeasure unitLineMeasure
          (pinnNet Real.tanh (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.toLp 2 ![1]) ''
            weightClass (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.toLp 2 ![1]) 1 1 1 1 1) ≤
          2 * (16 * √2 + 3) / √(Nr : ℝ) + 4 * √2 / √(N0 : ℝ) := by
  let A₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let a₂ : HiddenVec 1 := WithLp.toLp 2 ![1]
  let W₀ : Matrix (Fin 1) (Fin (1 + 1)) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  have hmem : W₀ ∈ weightClass A₁ a₂ 1 1 1 1 1 := by
    rw [mem_weightClass_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [l1NormHidden_def, Fin.sum_univ_one, weightFun1_def, hadamard_apply,
        velRowSum_apply, timeWeightCol_apply, A₁, W₀, Matrix.one_apply_eq, Matrix.of_apply]
      norm_num
    · simp only [Fin.sum_univ_one, weightFun2_def, hadamard_apply, velRowSum_apply,
        spatialWeightCol_apply, A₁, W₀, Matrix.one_apply_eq, Matrix.of_apply]
      norm_num
    · simp only [l1NormHidden_def, Fin.sum_univ_one, weightFun3_def, hadamard_apply,
        spatialWeightSum_apply, a₂, W₀, Matrix.of_apply, Matrix.cons_val_zero]
      norm_num
    · simp only [l1NormHidden_def, Fin.sum_univ_one, weightFun4_def, hadamard_apply,
        velRowSum_apply, spatialWeightCol_apply, A₁, W₀, Matrix.one_apply_eq, Matrix.of_apply]
      norm_num
    · simp only [l1NormHidden_def, Fin.sum_univ_one, weightFun5_def, hadamard_apply, velRow_apply,
        spatialWeightCol_apply, A₁, W₀, Matrix.one_apply_eq, Matrix.of_apply]
      norm_num
  have hne : netVel Real.tanh A₁ W₀ (WithLp.toLp 2 ![1], 1) ≠ netVel Real.tanh A₁ W₀ (0, 0) := by
    intro h
    have h0 := congrArg (fun v : SpacePoint 1 ↦ v 0) h
    have hrhs : netVel Real.tanh A₁ W₀ (0, 0) 0 = 0 := by
      simp [netVel_apply, PiLp.inner_apply]
    have hin : ⟪rowVec W₀ 0, toSpaceTime (WithLp.toLp 2 ![1]) 1⟫ = 1 := by
      rw [inner_toSpaceTime, Fin.sum_univ_one]
      simp only [rowVec_apply, W₀, Matrix.of_apply]; norm_num
    have hlhs : netVel Real.tanh A₁ W₀ (WithLp.toLp 2 ![1], 1) 0 = Real.tanh 1 := by
      rw [netVel_apply, PiLp.inner_apply, Fin.sum_univ_one]
      simp only [RCLike.inner_apply, conj_trivial, velRow_apply, A₁, Matrix.one_apply_eq,
        hiddenAct_apply, hin]
      ring
    linarith [tanh_one_pos]
  have hBw : ∀ W ∈ weightClass A₁ a₂ 1 1 1 1 1, ∀ q : Fin 1, ‖rowVec W q‖ ≤ √2 := by
    intro W hW q
    rw [mem_weightClass_iff] at hW
    obtain ⟨h1, _, h3, _, _⟩ := hW
    simp only [l1NormHidden_def, Fin.sum_univ_one, weightFun1_def, weightFun3_def, hadamard_apply,
      velRowSum_apply, timeWeightCol_apply, spatialWeightSum_apply, A₁, a₂,
      Matrix.one_apply_eq, Matrix.cons_val_zero, one_mul] at h1 h3
    have hsq : ‖rowVec W q‖ ^ 2 ≤ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [rowVec_apply, Real.norm_eq_abs, sq_abs]
      fin_cases q
      simp only [Fin.zero_eta]
      have h0sq : W 0 0 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one (W 0 0)).mpr h3
      have h1sq : W 0 1 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one (W 0 1)).mpr h1
      linarith
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  have hBa : l1NormHidden (velRowSum A₁) ≤ 1 := by
    simp only [l1NormHidden_def, Fin.sum_univ_one, velRowSum_apply, A₁, Matrix.one_apply_eq]
    norm_num
  refine ⟨hmem, hne, fun {Nr N0} hNr hN0 ↦ ?_⟩
  have hgen := pinn_generalization_bound_dim_one (p := 1) zero_lt_one hNr hN0 zero_le_one
    zero_le_one zero_le_one zero_le_one differentiable_tanh differentiable_deriv_tanh
    abs_tanh_sub_le abs_deriv_tanh_sub_le_four_fifths abs_deriv_deriv_tanh_sub_le
    abs_tanh_le_one abs_deriv_tanh_le_one hasInteriorMomentBound_unitSquare1D_one
    hasInitialMomentBound_unitLine_one measurable_const (integrable_zero _ _ _) A₁ a₂
    zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one hBw hBa
  refine hgen.trans_eq ?_
  rw [nsRadConst1_def, nsRadConst2_def, Real.tanh_zero, deriv_tanh_zero, deriv_deriv_tanh_zero]
  norm_num; ring

/-! ### 3. Genuine-Carrier $d = 2$ Signed-Sum Counterexamples -/

/-- Strict lower bound $\frac{1}{2} < \tanh 1$, derived from $2 < e = \exp(1)$. -/
theorem half_lt_tanh_one : (1 / 2 : ℝ) < Real.tanh 1 := by
  have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos 1), Real.sinh_eq, Real.cosh_eq,
    Real.exp_neg]
  nlinarith [mul_inv_cancel₀ (Real.exp_pos 1).ne']

private lemma isProbabilityMeasure_twoPoint_dirac {α : Type*} [MeasurableSpace α] (a₀ a₁ : α) :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac a₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac a₁) := ⟨by
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)⟩

private lemma twoPoint_dirac_apply_eq_one {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) {a₀ a₁ : α} (h₀ : a₀ ∈ s) (h₁ : a₁ ∈ s) :
    ((1 / 2 : ℝ≥0∞) • Measure.dirac a₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac a₁) s = 1 := by
  rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
    Set.indicator_of_mem h₀, Set.indicator_of_mem h₁]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]; exact ENNReal.add_halves 1

private lemma pi_fin_one_dirac {α : Type*} [MeasurableSpace α] (a : α) :
    Measure.pi (fun _ : Fin 1 ↦ Measure.dirac a) = Measure.dirac (fun _ : Fin 1 ↦ a) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Fin.prod_univ_one, Measure.dirac_apply' _ (MeasurableSet.univ_pi hs),
    Measure.dirac_apply' _ (hs 0)]
  by_cases ha : a ∈ s 0 <;> simp [Fin.forall_fin_one, ha]

private lemma pi_fin_one_twoPoint {α : Type*} [MeasurableSpace α] (a₀ a₁ : α) :
    Measure.pi (fun _ : Fin 1 ↦
        ((1 / 2 : ℝ≥0∞) • Measure.dirac a₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac a₁)) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ : Fin 1 ↦ a₀) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ : Fin 1 ↦ a₁) := by
  have := isProbabilityMeasure_twoPoint_dirac a₀ a₁
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Fin.prod_univ_one]; simp only [add_apply, smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Measure.dirac_apply' _ (hs 0)]
  by_cases ha₀ : a₀ ∈ s 0 <;> by_cases ha₁ : a₁ ∈ s 0 <;> simp [Fin.forall_fin_one, ha₀, ha₁]

private lemma twoPoint_prod_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a₀ a₁ : α) (b : β) :
    (((1 / 2 : ℝ≥0∞) • Measure.dirac a₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac a₁).prod
        (Measure.dirac b)) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (a₀, b) + (1 / 2 : ℝ≥0∞) • Measure.dirac (a₁, b) := by
  have := isProbabilityMeasure_twoPoint_dirac a₀ a₁; refine Measure.prod_eq fun s t hs ht ↦ ?_
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ (hs.prod ht), Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ ht, smul_eq_mul, add_mul, mul_assoc]
  by_cases hb : b ∈ t <;> by_cases ha₀ : a₀ ∈ s <;> by_cases ha₁ : a₁ ∈ s <;>
    simp [Set.mem_prod, hb, ha₀, ha₁]

private lemma dirac_prod_twoPoint {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : α) (b₀ b₁ : β) :
    ((Measure.dirac a).prod
        ((1 / 2 : ℝ≥0∞) • Measure.dirac b₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac b₁)) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (a, b₀) + (1 / 2 : ℝ≥0∞) • Measure.dirac (a, b₁) := by
  have := isProbabilityMeasure_twoPoint_dirac b₀ b₁; refine Measure.prod_eq fun s t hs ht ↦ ?_
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ (hs.prod ht), Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ ht, smul_eq_mul, mul_add]
  by_cases ha : a ∈ s <;> by_cases hb₀ : b₀ ∈ t <;> by_cases hb₁ : b₁ ∈ t <;>
    simp [Set.mem_prod, ha, hb₀, hb₁]

private lemma integrable_twoPoint_dirac {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p₀ p₁ : Ω) (f : Ω → ℝ) :
    Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac p₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac p₁) :=
  integrable_add_measure.mpr ⟨(integrable_dirac (by simp)).smul_measure (by simp),
    (integrable_dirac (by simp)).smul_measure (by simp)⟩

private lemma integral_twoPoint_dirac {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p₀ p₁ : Ω) (f : Ω → ℝ) :
    (∫ ω, f ω ∂((1 / 2 : ℝ≥0∞) • Measure.dirac p₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac p₁)) =
      (1 / 2 : ℝ) * f p₀ + (1 / 2 : ℝ) * f p₁ := by
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

private lemma rowVec_fin_one_norm_le_two {W : Matrix (Fin 1) (Fin (2 + 1)) ℝ}
    (h0 : |W 0 0| ≤ 1) (h1 : |W 0 1| ≤ 1) (h2 : |W 0 2| ≤ 1) (q : Fin 1) : ‖rowVec W q‖ ≤ 2 := by
  fin_cases q; simp only [Fin.zero_eta]
  have hsq : ‖rowVec W 0‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [rowVec_apply, Real.norm_eq_abs, sq_abs]
    linarith [(sq_le_one_iff_abs_le_one (W 0 0)).mpr h0,
      (sq_le_one_iff_abs_le_one (W 0 1)).mpr h1, (sq_le_one_iff_abs_le_one (W 0 2)).mpr h2]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma pinnPopulationRisk_nonneg {d : ℕ} (ν : ℝ)
    (D₁ : Measure (SpacePoint d × ℝ)) (D₂ : Measure (SpacePoint d))
    (h : SpacePoint d × ℝ → SpacePoint d × ℝ) :
    0 ≤ pinnPopulationRisk (huberLoss 1) ν 1 1 (fun _ ↦ 0) D₁ D₂ h := by
  rw [pinnPopulationRisk_def]; refine add_nonneg (integral_nonneg fun _ ↦ ?_)
    (integral_nonneg fun _ ↦ by
      rw [initialLoss_def, one_mul]
      exact Finset.sum_nonneg fun _ _ ↦ huberLoss_nonneg zero_le_one _)
  rw [residualLoss_def, one_mul]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ huberLoss_nonneg zero_le_one _)
    (huberLoss_nonneg zero_le_one _)

private lemma half_excess_le_twoPoint_genError {p d : ℕ}
    {D₁ : Measure (SpacePoint d × ℝ)} [IsProbabilityMeasure D₁]
    {D₂ : Measure (SpacePoint d)} [IsProbabilityMeasure D₂]
    {Cz Bσ Bσ' Lσ'' Bw : ℝ} (hMom₁ : HasInteriorMomentBound D₁ Cz)
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ)) (hσ0 : σ 0 = 0)
    (hBσ : ∀ x, |σ x| ≤ Bσ) (hBσ' : ∀ x, |deriv σ x| ≤ Bσ')
    (hLσ'' : ∀ a b, |deriv (deriv σ) a - deriv (deriv σ) b| ≤ Lσ'' * |a - b|)
    (ν : ℝ) (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    {𝒞 : Set (Matrix (Fin p) (Fin (d + 1)) ℝ)} (hBw : ∀ W ∈ 𝒞, ∀ q : Fin p, ‖rowVec W q‖ ≤ Bw)
    (h0 : 0 ∈ 𝒞) {W : Matrix (Fin p) (Fin (d + 1)) ℝ} (hW : W ∈ 𝒞)
    (S_good S_other : (Fin 1 → SpacePoint d × ℝ) × (Fin 1 → SpacePoint d))
    (hprod : ((Measure.pi fun _ : Fin 1 ↦ D₁).prod (Measure.pi fun _ : Fin 1 ↦ D₂)) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac S_good + (1 / 2 : ℝ≥0∞) • Measure.dirac S_other) :
    (1 / 2 : ℝ) * (residualLoss (huberLoss 1) ν 1 (pinnNet σ A₁ a₂ W) (S_good.1 0) +
        initialLoss (huberLoss 1) 1 (fun _ ↦ 0) (pinnNet σ A₁ a₂ W) (S_good.2 0) -
        pinnPopulationRisk (huberLoss 1) ν 1 1 (fun _ ↦ 0) D₁ D₂ (pinnNet σ A₁ a₂ W)) ≤
      pinnExpectedGeneralizationError 1 1 (huberLoss 1) ν 1 1 (fun _ ↦ 0) D₁ D₂
        (pinnNet σ A₁ a₂ '' 𝒞) := by
  have hell := abs_huberLoss_sub_le (δ := 1) zero_le_one
  obtain ⟨C₀, C₁, _, _, _, hres_bd⟩ := exists_integrable_envelope_residualLoss
    hMom₁ hell hσ hσ' hBσ hBσ' hLσ'' ν 1 A₁ a₂ hBw
  obtain ⟨M₂, _, hinit_bd⟩ := exists_integrable_envelope_initialLoss (f₀ := fun _ ↦ 0)
    (integrable_zero _ _ D₂) hell hBσ 1 A₁ a₂
  have hemp : ∀ (S : (Fin 1 → SpacePoint d × ℝ) × (Fin 1 → SpacePoint d))
      (W' : Matrix (Fin p) (Fin (d + 1)) ℝ),
      pinnEmpiricalRisk (huberLoss 1) ν 1 1 (fun _ ↦ 0) (pinnNet σ A₁ a₂ W') S.1 S.2 =
        residualLoss (huberLoss 1) ν 1 (pinnNet σ A₁ a₂ W') (S.1 0) +
          initialLoss (huberLoss 1) 1 (fun _ ↦ 0) (pinnNet σ A₁ a₂ W') (S.2 0) := fun S W' ↦ by
    rw [pinnEmpiricalRisk_eq_sum_empiricalExpectation, empiricalExpectation_def,
      empiricalExpectation_def, Fintype.card_fin, Fin.sum_univ_one, Fin.sum_univ_one]; ring
  have hle : ∀ (S : (Fin 1 → SpacePoint d × ℝ) × (Fin 1 → SpacePoint d))
      {W' : Matrix (Fin p) (Fin (d + 1)) ℝ}, W' ∈ 𝒞 →
      residualLoss (huberLoss 1) ν 1 (pinnNet σ A₁ a₂ W') (S.1 0) +
          initialLoss (huberLoss 1) 1 (fun _ ↦ 0) (pinnNet σ A₁ a₂ W') (S.2 0) -
          pinnPopulationRisk (huberLoss 1) ν 1 1 (fun _ ↦ 0) D₁ D₂ (pinnNet σ A₁ a₂ W') ≤
        sSup ((fun h ↦ pinnEmpiricalRisk (huberLoss 1) ν 1 1 (fun _ ↦ 0) h S.1 S.2 -
          pinnPopulationRisk (huberLoss 1) ν 1 1 (fun _ ↦ 0) D₁ D₂ h) ''
            (pinnNet σ A₁ a₂ '' 𝒞)) := fun S {W'} hW' ↦ by
    have hbdd : BddAbove ((fun h ↦ pinnEmpiricalRisk (huberLoss 1) ν 1 1 (fun _ ↦ 0) h S.1 S.2 -
        pinnPopulationRisk (huberLoss 1) ν 1 1 (fun _ ↦ 0) D₁ D₂ h) '' (pinnNet σ A₁ a₂ '' 𝒞)) :=
      ⟨C₀ + C₁ * ‖toSpaceTime (S.1 0).1 (S.1 0).2‖ + M₂ (S.2 0), by
        rintro _ ⟨_, ⟨W'', hW'', rfl⟩, rfl⟩; dsimp only; rw [hemp S W'']
        linarith [(le_abs_self _).trans (hres_bd W'' hW'' (S.1 0)),
          (le_abs_self _).trans (hinit_bd W'' (S.2 0)),
          pinnPopulationRisk_nonneg ν D₁ D₂ (pinnNet σ A₁ a₂ W'')]⟩
    rw [← hemp S W']; exact le_csSup hbdd ⟨pinnNet σ A₁ a₂ W', ⟨W', hW', rfl⟩, rfl⟩
  have hres0 : ∀ xt, residualLoss (huberLoss 1) ν 1 (pinnNet σ A₁ a₂ 0) xt = 0 := fun xt ↦ by
    rw [residualLoss_pinnNet_eq_coordWeightFun hσ hσ']; simp [huberLoss_zero zero_le_one]
  have hinit0 : ∀ x₀, initialLoss (huberLoss 1) 1 (fun _ ↦ 0) (pinnNet σ A₁ a₂ 0) x₀ = 0 :=
    fun x₀ ↦ by
      have hact : hiddenAct σ (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) (toSpaceTime x₀ 0) = 0 := by
        ext q; simp [hσ0]
      rw [initialLoss_pinnNet_eq]; simp [hact, huberLoss_zero zero_le_one]
  have hle_good := hle S_good hW; have hle_other := hle S_other h0
  rw [pinnPopulationRisk_def] at hle_other; simp only [hres0, hinit0, integral_zero] at hle_other
  rw [pinnExpectedGeneralizationError_def, hprod, integral_twoPoint_dirac S_good S_other]; linarith

/-- Genuine-carrier $d = 2$ counterexample to the signed-sum `weightClass` + `velRowSum`
generalization bound (`\label{thm:NSRad}`, `\label{def:Wspace}`) with `Real.tanh` activation and
strictly positive parameters, where the literal upper bound equals $86$ while the expected
generalization error exceeds $100$. -/
theorem counterexample_thm_NSRad_signedSum_dim_two :
    let A₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun k _ ↦ if k = 0 then (1001 : ℝ) else -1000
    let a₂ : HiddenVec 1 := 0
    let D₁ : Measure (SpacePoint 2 × ℝ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : SpacePoint 2), (0 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : SpacePoint 2), (1 : ℝ))
    let D₂ : Measure (SpacePoint 2) := Measure.dirac (0 : SpacePoint 2)
    IsProbabilityMeasure D₁ ∧ IsProbabilityMeasure D₂ ∧
      HasInteriorMomentBound D₁ 1 ∧ HasInitialMomentBound D₂ 1 ∧
      D₁ {xt : SpacePoint 2 × ℝ |
        (∀ m : Fin 2, xt.1 m ∈ Set.Icc (0 : ℝ) 1) ∧ xt.2 ∈ Set.Icc (0 : ℝ) 1} = 1 ∧
      D₂ {x : SpacePoint 2 | ∀ m : Fin 2, x m ∈ Set.Icc (0 : ℝ) 1} = 1 ∧
      (∀ W ∈ weightClass A₁ a₂ 1 1 1 1 1, ∀ q : Fin 1, ‖rowVec W q‖ ≤ 2) ∧
      l1NormHidden (velRowSum A₁) ≤ 1 ∧
      2 * 1 * (2 * 1 * nsRadConst1 1 1 1 1 1 1 1 1 1 2 1 1 +
          nsRadConst2 1 1 1 1 1 1 1 1
            (Real.tanh 0) (deriv Real.tanh 0) (deriv (deriv Real.tanh) 0)) / √(1 : ℝ) +
        4 * 1 * 1 * 1 * (2 * 1 * 1 + |Real.tanh 0|) / √(1 : ℝ) <
        pinnExpectedGeneralizationError 1 1 (huberLoss 1) 1 1 1 (fun _ ↦ 0) D₁ D₂
          (pinnNet Real.tanh A₁ a₂ '' weightClass A₁ a₂ 1 1 1 1 1) := by
  intro A₁ a₂ D₁ D₂
  let z₀ : SpacePoint 2 × ℝ := (0, 0); let z₁ : SpacePoint 2 × ℝ := (0, 1)
  have hprob₁ : IsProbabilityMeasure D₁ := isProbabilityMeasure_twoPoint_dirac z₀ z₁
  have hmom₁ : HasInteriorMomentBound D₁ 1 := by
    rw [hasInteriorMomentBound_iff]; refine ⟨zero_le_one, integrable_twoPoint_dirac z₀ z₁ _, ?_⟩
    rw [integral_twoPoint_dirac z₀ z₁]; simp only [z₀, z₁, norm_sq_toSpaceTime, norm_zero]; norm_num
  have hmom₂ : HasInitialMomentBound D₂ 1 := by
    rw [hasInitialMomentBound_iff]; refine ⟨zero_le_one, integrable_dirac (by simp), ?_⟩
    rw [integral_dirac]; simp
  have hvsum : velRowSum A₁ 0 = 1 := by
    rw [velRowSum_apply, Fin.sum_univ_two]
    simp only [A₁, Matrix.of_apply, ite_true, one_ne_zero, ite_false]; norm_num
  have hBw : ∀ W ∈ weightClass A₁ a₂ 1 1 1 1 1, ∀ q : Fin 1, ‖rowVec W q‖ ≤ 2 := fun W hW q ↦ by
    rw [mem_weightClass_iff] at hW; obtain ⟨hw1, hw2, _, _, _⟩ := hW
    rw [l1NormHidden_def, Fin.sum_univ_one, weightFun1_def, hadamard_apply, hvsum,
      timeWeightCol_apply, one_mul] at hw1
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, weightFun2_def, hadamard_apply, hvsum,
      spatialWeightCol_apply, one_mul, A₁, Matrix.of_apply, ite_true, one_ne_zero,
      ite_false] at hw2
    change |W 0 0| * |(1001 : ℝ)| + |W 0 1| * |(-1000 : ℝ)| ≤ 1 at hw2; norm_num at hw2
    exact rowVec_fin_one_norm_le_two (by linarith [abs_nonneg (W 0 0), abs_nonneg (W 0 1)])
      (by linarith [abs_nonneg (W 0 0), abs_nonneg (W 0 1)]) hw1 q
  refine ⟨hprob₁, inferInstance, hmom₁, hmom₂,
    twoPoint_dirac_apply_eq_one measurableSet_unitCubeSet (by simp) (by simp),
    by rw [Measure.dirac_apply' _ measurableSet_unitSquareSet]; simp, hBw,
    by rw [l1NormHidden_def, Fin.sum_univ_one, hvsum]; norm_num, ?_⟩
  let 𝒞 := weightClass A₁ a₂ 1 1 1 1 1
  let Wstar : Matrix (Fin 1) (Fin (2 + 1)) ℝ := Matrix.of fun _ j ↦ if j = 2 then 1 else 0
  have hWstar : Wstar ∈ 𝒞 := by
    rw [mem_weightClass_iff]
    refine ⟨by rw [l1NormHidden_def, Fin.sum_univ_one, weightFun1_def, hadamard_apply, hvsum,
        timeWeightCol_apply]; simp [Wstar], by simp [weightFun2_def, Fin.sum_univ_two, Wstar],
      by simp [l1NormHidden_def, weightFun3_def, a₂],
      by simp [l1NormHidden_def, weightFun4_def, Fin.sum_univ_two, Wstar],
      by simp [l1NormHidden_def, weightFun5_def, Fin.sum_univ_two, Wstar]⟩
  let hstar := pinnNet Real.tanh A₁ a₂ Wstar
  have hres_star : ∀ t : ℝ, residualLoss (huberLoss 1) 1 1 hstar (0, t) =
      huberLoss 1 (1001 * (1 - Real.tanh t ^ 2)) +
        huberLoss 1 (1000 * (1 - Real.tanh t ^ 2)) := fun t ↦ by
    have hin : ⟪rowVec Wstar 0, toSpaceTime (0 : SpacePoint 2) t⟫ = t := by
      rw [inner_toSpaceTime, Fin.sum_univ_two]; simp [Wstar]
    have hdact : hiddenAct (deriv Real.tanh) Wstar (toSpaceTime (0 : SpacePoint 2) t) =
        WithLp.toLp 2 (fun _ ↦ 1 - Real.tanh t ^ 2) := by
      ext q; fin_cases q; simp [hin, deriv_tanh_eq]
    rw [residualLoss_pinnNet_eq differentiable_tanh differentiable_deriv_tanh, Fin.sum_univ_two,
      hdact]
    simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
      hadamard_apply, velRow_apply, timeWeightCol_apply, spatialWeightCol_apply, a₂,
      PiLp.zero_apply, Wstar, A₁, Matrix.of_apply, Fin.last, Fin.castSucc_zero, Fin.castSucc_one]
    norm_num [huberLoss_zero zero_le_one]
    rw [show (1 - Real.tanh t ^ 2) * 1001 = 1001 * (1 - Real.tanh t ^ 2) by ring,
      show (1 - Real.tanh t ^ 2) * 1000 = 1000 * (1 - Real.tanh t ^ 2) by ring]
  have hres_z₀ : residualLoss (huberLoss 1) 1 1 hstar z₀ = 2000 := by
    change residualLoss (huberLoss 1) 1 1 hstar (0, 0) = 2000; rw [hres_star 0, Real.tanh_zero]
    rw [show (1001 : ℝ) * (1 - 0 ^ 2) = 1001 by ring, huberLoss_of_lt_abs (by norm_num),
      show (1000 : ℝ) * (1 - 0 ^ 2) = 1000 by ring, huberLoss_of_lt_abs (by norm_num)]; norm_num
  have hres_z₁ : residualLoss (huberLoss 1) 1 1 hstar z₁ < 1501 := by
    change residualLoss (huberLoss 1) 1 1 hstar (0, 1) < 1501; rw [hres_star 1]
    have ht1 : 1 - Real.tanh 1 ^ 2 < 3 / 4 := by nlinarith [half_lt_tanh_one]
    have ht0 : 0 ≤ 1 - Real.tanh 1 ^ 2 := sub_nonneg.mpr (Real.tanh_sq_lt_one 1).le
    have hub_le : ∀ u : ℝ, huberLoss 1 u ≤ |u| := fun u ↦ by
      have h := abs_huberLoss_sub_le zero_le_one u 0
      rw [huberLoss_zero zero_le_one, sub_zero, sub_zero, one_mul] at h
      exact (le_abs_self _).trans h
    linarith [(hub_le (1001 * (1 - Real.tanh 1 ^ 2))).trans_eq (abs_of_nonneg (by positivity)),
      (hub_le (1000 * (1 - Real.tanh 1 ^ 2))).trans_eq (abs_of_nonneg (by positivity))]
  have hinit_0 : initialLoss (huberLoss 1) 1 (fun _ ↦ 0) hstar 0 = 0 := by
    rw [initialLoss_pinnNet_eq]; simp [PiLp.inner_apply, huberLoss_zero zero_le_one]
  have hpop : pinnPopulationRisk (huberLoss 1) 1 1 1 (fun _ ↦ 0) D₁ D₂ hstar < 1751 := by
    rw [pinnPopulationRisk_def, integral_twoPoint_dirac z₀ z₁, integral_dirac, hinit_0, hres_z₀]
    linarith
  have hgen := half_excess_le_twoPoint_genError (D₁ := D₁) (D₂ := D₂) hmom₁ differentiable_tanh
    differentiable_deriv_tanh Real.tanh_zero abs_tanh_le_one abs_deriv_tanh_le_one
    abs_deriv_deriv_tanh_sub_le 1 A₁ a₂ hBw
    (zero_mem_weightClass A₁ a₂ zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one) hWstar
    (fun _ ↦ z₀, fun _ ↦ 0) (fun _ ↦ z₁, fun _ ↦ 0)
    (by rw [pi_fin_one_twoPoint z₀ z₁, pi_fin_one_dirac (0 : SpacePoint 2), twoPoint_prod_dirac])
  dsimp only at hgen; rw [hres_z₀, hinit_0] at hgen
  have hlhs : 2 * 1 * (2 * 1 * nsRadConst1 1 1 1 1 1 1 1 1 1 2 1 1 +
      nsRadConst2 1 1 1 1 1 1 1 1
        (Real.tanh 0) (deriv Real.tanh 0) (deriv (deriv Real.tanh) 0)) / √(1 : ℝ) +
      4 * 1 * 1 * 1 * (2 * 1 * 1 + |Real.tanh 0|) / √(1 : ℝ) = 86 := by
    rw [nsRadConst1_def, nsRadConst2_def, Real.tanh_zero, deriv_tanh_zero, deriv_deriv_tanh_zero]
    norm_num
  rw [hlhs]; linarith

/-- Genuine-carrier $d = 2$ counterexample showing that even on the coordinatewise constrained
weight class `coordWeightClass` (with summed $\sum_{k=1}^d B_{f_s,k}$ constants and strictly
positive bounds) and `tanhCube` activation, bounding only the signed sum
`l1NormHidden (velRowSum A₁) ≤ Ba` instead of `∑ k, l1NormHidden (velRow A₁ k) ≤ Ba` still violates
the generalization bound of `\label{thm:NSRad}`. -/
theorem counterexample_thm_NSRad_initialSignedSum_dim_two :
    let A₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun k _ ↦ if k = 0 then (201 : ℝ) else -200
    let a₂ : HiddenVec 1 := WithLp.toLp 2 ![1]
    let 𝒞 : Set (Matrix (Fin 1) (Fin (2 + 1)) ℝ) :=
      coordWeightClass A₁ a₂ (fun _ ↦ 201) (fun _ ↦ 80601) (fun _ ↦ 1) (fun _ ↦ 402) 401
    let D₁ : Measure (SpacePoint 2 × ℝ) := Measure.dirac ((0 : SpacePoint 2), (0 : ℝ))
    let D₂ : Measure (SpacePoint 2) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : SpacePoint 2) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (WithLp.toLp 2 ![1, 0])
    IsProbabilityMeasure D₁ ∧ IsProbabilityMeasure D₂ ∧
      HasInteriorMomentBound D₁ (1 / 1000000) ∧ HasInitialMomentBound D₂ 1 ∧
      D₁ {xt : SpacePoint 2 × ℝ |
        (∀ m : Fin 2, xt.1 m ∈ Set.Icc (0 : ℝ) 1) ∧ xt.2 ∈ Set.Icc (0 : ℝ) 1} = 1 ∧
      D₂ {x : SpacePoint 2 | ∀ m : Fin 2, x m ∈ Set.Icc (0 : ℝ) 1} = 1 ∧
      (∀ W ∈ 𝒞, ∀ q : Fin 1, ‖rowVec W q‖ ≤ 2) ∧
      l1NormHidden (velRowSum A₁) ≤ 1 ∧
      2 * 1 * (2 * (1 / 1000000) *
            nsRadConst1 1 1 (∑ _ : Fin 2, 201) (∑ _ : Fin 2, 80601) (∑ _ : Fin 2, 1)
              (∑ _ : Fin 2, 402) 401 (3 / 4) (7 / 5) 6 1 (3 / 4) +
          nsRadConst2 1 1 (∑ _ : Fin 2, 201) (∑ _ : Fin 2, 80601) (∑ _ : Fin 2, 1)
            (∑ _ : Fin 2, 402) 401 (3 / 4)
            (tanhCube 0) (deriv tanhCube 0) (deriv (deriv tanhCube) 0)) / √(1 : ℝ) +
        4 * 1 * 1 * 1 * (2 * 1 * (3 / 4) + |tanhCube 0|) / √(1 : ℝ) <
        pinnExpectedGeneralizationError 1 1 (huberLoss 1) 1 1 1 (fun _ ↦ 0) D₁ D₂
          (pinnNet tanhCube A₁ a₂ '' 𝒞) := by
  intro A₁ a₂ 𝒞 D₁ D₂
  let x₁ : SpacePoint 2 := WithLp.toLp 2 ![1, 0]
  have hprob₂ : IsProbabilityMeasure D₂ := isProbabilityMeasure_twoPoint_dirac 0 x₁
  have hmom₁ : HasInteriorMomentBound D₁ (1 / 1000000) := by
    rw [hasInteriorMomentBound_iff]; refine ⟨by positivity, integrable_dirac (by simp), ?_⟩
    rw [integral_dirac]; simp
  have hmom₂ : HasInitialMomentBound D₂ 1 := by
    rw [hasInitialMomentBound_iff]
    refine ⟨zero_le_one, integrable_twoPoint_dirac (0 : SpacePoint 2) x₁ _, ?_⟩
    rw [integral_twoPoint_dirac (0 : SpacePoint 2) x₁]
    simp only [x₁, norm_toSpaceTime_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      PiLp.zero_apply, Real.norm_eq_abs]; norm_num
  have hvsum : velRowSum A₁ 0 = 1 := by
    rw [velRowSum_apply, Fin.sum_univ_two]
    simp only [A₁, Matrix.of_apply, ite_true, one_ne_zero, ite_false]; norm_num
  have ha2_0 : a₂ 0 = 1 := rfl
  have hBw : ∀ W ∈ 𝒞, ∀ q : Fin 1, ‖rowVec W q‖ ≤ 2 := fun W hW q ↦ by
    rw [mem_coordWeightClass_iff] at hW; obtain ⟨h1, _, h3, _, _⟩ := hW
    have h10 := h1 0; have h30 := h3 0; have h31 := h3 1
    rw [l1NormHidden_def, Fin.sum_univ_one, coordWeightFun1_def, hadamard_apply, velRow_apply,
      timeWeightCol_apply] at h10
    simp only [A₁, Matrix.of_apply, ite_true, abs_mul] at h10
    change |(201 : ℝ)| * |W 0 2| ≤ 201 at h10; norm_num at h10
    rw [l1NormHidden_def, Fin.sum_univ_one, coordWeightFun3_def, hadamard_apply, ha2_0,
      spatialWeightCol_apply, one_mul] at h30 h31
    exact rowVec_fin_one_norm_le_two h30 h31 h10 q
  refine ⟨inferInstance, hprob₂, hmom₁, hmom₂,
    by rw [Measure.dirac_apply' _ measurableSet_unitCubeSet]; simp,
    twoPoint_dirac_apply_eq_one measurableSet_unitSquareSet (by simp)
      (fun m ↦ by fin_cases m <;> simp),
    hBw, by rw [l1NormHidden_def, Fin.sum_univ_one, hvsum]; norm_num, ?_⟩
  let Wstar : Matrix (Fin 1) (Fin (2 + 1)) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hWstar : Wstar ∈ 𝒞 := by
    rw [mem_coordWeightClass_iff]
    refine ⟨fun _ ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
    · rw [l1NormHidden_def, Fin.sum_univ_one, coordWeightFun1_def]; simp [Wstar]
    · fin_cases k <;> { simp only [Fin.sum_univ_two, Fin.sum_univ_one, coordWeightFun2_def,
        hadamard_apply, velRow_apply, spatialWeightCol_apply, A₁, Wstar, Matrix.of_apply,
        Fin.castSucc_zero, Fin.castSucc_one]; norm_num }
    · fin_cases k <;> { rw [l1NormHidden_def, Fin.sum_univ_one, coordWeightFun3_def,
        hadamard_apply, ha2_0]; simp [Wstar] }
    · fin_cases k <;>
      { rw [l1NormHidden_def, Fin.sum_univ_one, coordWeightFun4_def]
        simp only [Fin.sum_univ_two, PiLp.add_apply, hadamard_apply, velRow_apply,
          spatialWeightCol_apply, A₁, Wstar, Matrix.of_apply, Fin.castSucc_zero,
          Fin.castSucc_one]
        norm_num }
    · rw [l1NormHidden_def, Fin.sum_univ_one, weightFun5_def]; simp only [Fin.sum_univ_two,
        PiLp.add_apply, hadamard_apply, velRow_apply, spatialWeightCol_apply, A₁, Wstar,
        Matrix.of_apply, Fin.castSucc_zero, Fin.castSucc_one]; norm_num
  let hstar := pinnNet tanhCube A₁ a₂ Wstar
  have hres_0 : residualLoss (huberLoss 1) 1 1 hstar (0, 0) = 0 := by
    rw [residualLoss_pinnNet_eq differentiable_tanhCube differentiable_deriv_tanhCube,
      Fin.sum_univ_two]
    simp [PiLp.inner_apply, deriv_tanhCube_zero, deriv_deriv_tanhCube_zero,
      huberLoss_zero zero_le_one]
  have hinit_0 : initialLoss (huberLoss 1) 1 (fun _ ↦ 0) hstar 0 = 0 := by
    rw [initialLoss_pinnNet_eq]; simp [PiLp.inner_apply, huberLoss_zero zero_le_one]
  have htc1 : (1 / 8 : ℝ) < tanhCube 1 := by
    rw [tanhCube_def]; nlinarith [half_lt_tanh_one, sq_nonneg (Real.tanh 1 - 1 / 2)]
  have hinit_x₁ : initialLoss (huberLoss 1) 1 (fun _ ↦ 0) hstar x₁ = 401 * tanhCube 1 - 1 := by
    have hin : ⟪rowVec Wstar 0, toSpaceTime x₁ 0⟫ = 1 := by
      rw [inner_toSpaceTime, Fin.sum_univ_two]; simp [Wstar, x₁]
    have hact : hiddenAct tanhCube Wstar (toSpaceTime x₁ 0) =
        WithLp.toLp 2 (fun _ ↦ tanhCube 1) := by ext q; fin_cases q; simp [hin]
    rw [initialLoss_pinnNet_eq, Fin.sum_univ_two, one_mul, hact]
    simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, velRow_apply,
      PiLp.zero_apply, sub_zero, A₁, Matrix.of_apply, ite_true, one_ne_zero, ite_false]
    have h1 : huberLoss 1 (tanhCube 1 * 201) = 201 * tanhCube 1 - 1 / 2 := by
      rw [huberLoss_of_lt_abs (by rw [abs_of_pos (by linarith)]; linarith),
        abs_of_pos (by linarith)]; ring
    have h2 : huberLoss 1 (tanhCube 1 * -200) = 200 * tanhCube 1 - 1 / 2 := by
      rw [show tanhCube 1 * -200 = -(200 * tanhCube 1) by ring, huberLoss_neg,
        huberLoss_of_lt_abs (by rw [abs_of_pos (by linarith)]; linarith),
        abs_of_pos (by linarith)]; ring
    rw [h1, h2]; ring
  have hpop : pinnPopulationRisk (huberLoss 1) 1 1 1 (fun _ ↦ 0) D₁ D₂ hstar =
      (1 / 2 : ℝ) * (401 * tanhCube 1 - 1) := by
    rw [pinnPopulationRisk_def, integral_dirac, integral_twoPoint_dirac (0 : SpacePoint 2) x₁,
      hres_0, hinit_0, hinit_x₁]; ring
  have hgen := half_excess_le_twoPoint_genError (D₁ := D₁) (D₂ := D₂) hmom₁
    differentiable_tanhCube differentiable_deriv_tanhCube tanhCube_zero abs_tanhCube_le_one
    abs_deriv_tanhCube_le abs_deriv_deriv_tanhCube_sub_le 1 A₁ a₂ hBw
    (zero_mem_coordWeightClass A₁ a₂ (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by norm_num)) hWstar
    (fun _ ↦ (0, 0), fun _ ↦ x₁) (fun _ ↦ (0, 0), fun _ ↦ 0)
    (by rw [pi_fin_one_dirac ((0 : SpacePoint 2), (0 : ℝ)), pi_fin_one_twoPoint 0 x₁,
          dirac_prod_twoPoint, add_comm])
  dsimp only at hgen; rw [hres_0, hinit_x₁, hpop] at hgen
  have hlhs : 2 * 1 * (2 * (1 / 1000000) *
        nsRadConst1 1 1 (∑ _ : Fin 2, 201) (∑ _ : Fin 2, 80601) (∑ _ : Fin 2, 1)
          (∑ _ : Fin 2, 402) 401 (3 / 4) (7 / 5) 6 1 (3 / 4) +
      nsRadConst2 1 1 (∑ _ : Fin 2, 201) (∑ _ : Fin 2, 80601) (∑ _ : Fin 2, 1)
        (∑ _ : Fin 2, 402) 401 (3 / 4)
        (tanhCube 0) (deriv tanhCube 0) (deriv (deriv tanhCube) 0)) / √(1 : ℝ) +
      4 * 1 * 1 * 1 * (2 * 1 * (3 / 4) + |tanhCube 0|) / √(1 : ℝ) < 12 := by
    rw [nsRadConst1_def, nsRadConst2_def, tanhCube_zero, deriv_tanhCube_zero,
      deriv_deriv_tanhCube_zero, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    norm_num
  exact hlhs.trans_le (show (12 : ℝ) < _ by linarith).le

end Papers.arxiv_2603_23072
