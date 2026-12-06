module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc de Montella, Sebastian Sager,
   "Adjoint-Compatible Surrogates of the Expected Information Gain for Optimal Experimental
   Design", arXiv:2603.26431 (arXiv:2603.26431v3), https://arxiv.org/abs/2603.26431. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Principal
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2603_26431.TiltedConvergence

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Adjoint-Compatible Optimal Control Surrogates and Benchmark Dynamical Systems

This module formalizes the continuous-time optimal experimental design formulations, finite
Dirac-mixture tilting dynamics, multi-center tilting extensions, differential state-space
dimensions, and controlled dynamical benchmark systems of de Montella and Sager
(`arXiv:2603.26431v3`), under standard Lean axioms.

## Main declarations

1. **Continuous-time Fisher Information Matrix, sensitivity dynamics, and scalar criteria**:
   `sensitivityRHS`, `isCaratheodoryLipschitzOn_sensitivityRHS`, `fimRateMatrix`,
   `continuousAccumulatedFIM`, `cumulativeBudget`, `isSymm_fimRateMatrix`,
   `posSemidef_fimRateMatrix`, `isSymm_continuousAccumulatedFIM`,
   `posSemidef_continuousAccumulatedFIM`, `hasDerivAt_continuousAccumulatedFIM`,
   `fimAOptimality`, `fimDOptimality`, `fimAOptimality_pos`.
2. **Finite Dirac-mixture prior tilting and replicator dynamics**:
   `diracMixtureMeasure`, `isProbabilityMeasure_diracMixtureMeasure`,
   `integral_diracMixtureMeasure`, `tiltedParticleWeight`, `tiltedMeasure_diracMixtureMeasure_eq`,
   `replicatorRHS`, `sum_replicatorRHS_eq_zero`, `hasDerivAt_tiltedParticleWeight`.
3. **Multi-center tilting surrogate and augmented ODE state-space dimensions**:
   `multiCenterParticleWeight`, `sum_multiCenterParticleWeight_eq_one`,
   `multiCenterParticleWeight_fin_one`, `SymmMatrixSpace`, `FIMControlState`, `InstControlState`,
   `TiltControlState`, `MultiCenterControlState`, `finrank_fimControlState`,
   `finrank_instControlState`, `finrank_tiltControlState`,
   `finrank_multiCenterControlState`, `finrank_multiCenterControlState_one`.
4. **Controlled dynamical benchmark systems**:
   `harmonicOscillatorRHS`, `harmonicSensor1`, `harmonicSensor2`, `harmonicInitState`,
   `isCaratheodoryLipschitzOn_harmonicOscillatorRHS`, `lotkaVolterraRHS`, `lotkaVolterraSensor1`,
   `lotkaVolterraSensor2`, `lotkaVolterraInitState`, `existsUnique_lotkaVolterra_pos_solution`.

## Source correspondence

- `sections/general_settings.tex` (Section 2.2, Eq. (6): continuous-time Fisher information
  accumulation, sensitivity equations, cumulative budget, and scalar optimality criteria).
- `sections/in_practice.tex` (Section 5, Eqs. (19), (31), (32): Dirac-mixture tilting closure,
  replicator differential equation, and multi-center tilting extension).
- `sections/numerical_results.tex` (Section 6.1 coupled harmonic oscillator benchmark, Section 6.2
  controlled Lotka--Volterra benchmark, and Section 6.4 Table 2 augmented differential state
  dimensions).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2603_26431

private lemma continuous_sum_fun {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact Continuous.add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma exists_pos_of_sum_pos {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw_pos : 0 < ∑ i : ι, w i) : ∃ i : ι, 0 < w i := by
  by_contra! hle
  linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hle i]

/-! ### 1. Continuous-Time Fisher Information Matrix, Sensitivity ODE, and Scalar Criteria -/

section ContinuousFIM

variable {D ι_x ι_y ι_θ : Type*}

/-- Right-hand side `fx(t) G + fθ(t)` of the forward parameter sensitivity matrix differential
equation along a reference trajectory. -/
def sensitivityRHS [Fintype ι_x] (fx : ℝ → Matrix ι_x ι_x ℝ) (fθ : ℝ → Matrix ι_x ι_θ ℝ)
    (t : ℝ) (G : Matrix ι_x ι_θ ℝ) : Matrix ι_x ι_θ ℝ :=
  fx t * G + fθ t

/-- Definitional equation for `sensitivityRHS`. -/
theorem sensitivityRHS_def [Fintype ι_x] (fx : ℝ → Matrix ι_x ι_x ℝ)
    (fθ : ℝ → Matrix ι_x ι_θ ℝ) (t : ℝ) (G : Matrix ι_x ι_θ ℝ) :
    sensitivityRHS fx fθ t G = fx t * G + fθ t := by rfl

/-- Global $L^1$-Carathéodory-Lipschitz regularity of `G' = fx(t) G + fθ(t)` on `[0, T]`. -/
theorem isCaratheodoryLipschitzOn_sensitivityRHS [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_θ] [DecidableEq ι_θ] {fx : ℝ → Matrix ι_x ι_x ℝ}
    {fθ : ℝ → Matrix ι_x ι_θ ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hfx : IntegrableOn fx (Icc 0 T)) (hfθ : IntegrableOn fθ (Icc 0 T)) :
    ODE.IsCaratheodoryLipschitzOn (sensitivityRHS fx fθ) 0 T (fun t ↦ ‖fx t‖) := by
  have hmul_cont (G : Matrix ι_x ι_θ ℝ) : Continuous (fun A : Matrix ι_x ι_x ℝ ↦ A * G) :=
    continuous_matrix fun i _ ↦
      continuous_sum_fun Finset.univ fun k _ ↦ (continuous_apply_apply i k).mul continuous_const
  refine ⟨hT, hfx.norm, Eventually.of_forall fun _ ↦ norm_nonneg _,
    fun G ↦ ((hmul_cont G).comp_aestronglyMeasurable hfx.aestronglyMeasurable).add
      hfθ.aestronglyMeasurable,
    by simpa only [sensitivityRHS, Matrix.mul_zero, zero_add] using hfθ,
    Eventually.of_forall fun t G₁ G₂ ↦ ?_⟩
  simp only [sensitivityRHS, add_sub_add_right_eq_sub, ← Matrix.mul_sub]
  exact Matrix.l2_opNorm_mul (fx t) (G₁ - G₂)

/-- Cumulative sensor activation budget `z(t) = ∫ s in 0..t, ∑ d, w_d(s)`. -/
def cumulativeBudget [Fintype D] (w : ℝ → D → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ∑ d : D, w s d

/-- Definitional equation for `cumulativeBudget`. -/
theorem cumulativeBudget_def [Fintype D] (w : ℝ → D → ℝ) (t : ℝ) :
    cumulativeBudget w t = ∫ s in (0 : ℝ)..t, ∑ d : D, w s d := by rfl

@[simp, grind =]
theorem cumulativeBudget_zero [Fintype D] (w : ℝ → D → ℝ) :
    cumulativeBudget w 0 = 0 := intervalIntegral.integral_same

/-- Nonnegativity of `cumulativeBudget` for `0 ≤ t` under nonnegative sampling weights. -/
theorem cumulativeBudget_nonneg [Fintype D] {w : ℝ → D → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ s ∈ Icc 0 t, ∀ d : D, 0 ≤ w s d) : 0 ≤ cumulativeBudget w t :=
  intervalIntegral.integral_nonneg ht fun s hs ↦ Finset.sum_nonneg fun d _ ↦ hw s hs d

/-- Time derivative `z'(t) = ∑ d, w_d(t)` of `cumulativeBudget` at continuity points. -/
theorem hasDerivAt_cumulativeBudget [Fintype D] {w : ℝ → D → ℝ} {t : ℝ}
    (hint : IntervalIntegrable (fun s ↦ ∑ d : D, w s d) volume 0 t)
    (hmeas : StronglyMeasurableAtFilter (fun s ↦ ∑ d : D, w s d) (𝓝 t) volume)
    (hcont : ContinuousAt (fun s ↦ ∑ d : D, w s d) t) :
    HasDerivAt (cumulativeBudget w) (∑ d : D, w t d) t :=
  intervalIntegral.integral_hasDerivAt_right hint hmeas hcont

section FIMRateAndAccumulated

variable [Fintype D] [Fintype ι_x] [Fintype ι_y] [DecidableEq ι_y]

/-- Instantaneous continuous-time Fisher information rate matrix
`∑ d, w_d(t) • ((J_x(t, d) G(t))ᵀ R_d⁻¹ (J_x(t, d) G(t)))` across sensors `d : D`. -/
def fimRateMatrix (w : ℝ → D → ℝ) (Jx : ℝ → D → Matrix ι_y ι_x ℝ)
    (G : ℝ → Matrix ι_x ι_θ ℝ) (R : D → Matrix ι_y ι_y ℝ) (t : ℝ) : Matrix ι_θ ι_θ ℝ :=
  ∑ d : D, w t d • ((Jx t d * G t).transpose * (R d)⁻¹ * (Jx t d * G t))

/-- Definitional equation for `fimRateMatrix`. -/
theorem fimRateMatrix_def (w : ℝ → D → ℝ) (Jx : ℝ → D → Matrix ι_y ι_x ℝ)
    (G : ℝ → Matrix ι_x ι_θ ℝ) (R : D → Matrix ι_y ι_y ℝ) (t : ℝ) :
    fimRateMatrix w Jx G R t =
      ∑ d : D, w t d • ((Jx t d * G t).transpose * (R d)⁻¹ * (Jx t d * G t)) := by rfl

@[simp, grind =]
theorem fimRateMatrix_zero_weight (Jx : ℝ → D → Matrix ι_y ι_x ℝ) (G : ℝ → Matrix ι_x ι_θ ℝ)
    (R : D → Matrix ι_y ι_y ℝ) (t : ℝ) : fimRateMatrix 0 Jx G R t = 0 := by simp [fimRateMatrix]

private lemma isSymm_finset_sum {ι n : Type*} (s : Finset ι) (f : ι → Matrix n n ℝ)
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Symmetry of `fimRateMatrix` whenever every noise covariance `R d` is symmetric. -/
theorem isSymm_fimRateMatrix_of_isSymm (w : ℝ → D → ℝ) (Jx : ℝ → D → Matrix ι_y ι_x ℝ)
    (G : ℝ → Matrix ι_x ι_θ ℝ) {R : D → Matrix ι_y ι_y ℝ}
    (hR : ∀ d : D, (R d).IsSymm) (t : ℝ) : (fimRateMatrix w Jx G R t).IsSymm := by
  refine isSymm_finset_sum Finset.univ _ fun d _ ↦ Matrix.IsSymm.smul ?_ (w t d)
  have hRinv : ((R d)⁻¹).transpose = (R d)⁻¹ := by rw [Matrix.transpose_nonsing_inv, (hR d).eq]
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hRinv,
    Matrix.mul_assoc]

/-- Symmetry of `fimRateMatrix` when every sensor noise covariance `R d` is positive definite. -/
theorem isSymm_fimRateMatrix (w : ℝ → D → ℝ) (Jx : ℝ → D → Matrix ι_y ι_x ℝ)
    (G : ℝ → Matrix ι_x ι_θ ℝ) {R : D → Matrix ι_y ι_y ℝ}
    (hR : ∀ d : D, (R d).PosDef) (t : ℝ) : (fimRateMatrix w Jx G R t).IsSymm :=
  isSymm_fimRateMatrix_of_isSymm w Jx G
    (fun d ↦ by simpa [Matrix.IsHermitian, Matrix.IsSymm] using (hR d).isHermitian) t

/-- Hermitian symmetry of `fimRateMatrix` when every `R d` is positive definite. -/
theorem isHermitian_fimRateMatrix (w : ℝ → D → ℝ) (Jx : ℝ → D → Matrix ι_y ι_x ℝ)
    (G : ℝ → Matrix ι_x ι_θ ℝ) {R : D → Matrix ι_y ι_y ℝ}
    (hR : ∀ d : D, (R d).PosDef) (t : ℝ) : (fimRateMatrix w Jx G R t).IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using isSymm_fimRateMatrix w Jx G hR t

/-- Positive semidefiniteness of `fimRateMatrix` under nonnegative sensor weights `0 ≤ w_d(t)`
and positive-definite sensor noise covariances `R_d`. -/
theorem posSemidef_fimRateMatrix {w : ℝ → D → ℝ} (Jx : ℝ → D → Matrix ι_y ι_x ℝ)
    (G : ℝ → Matrix ι_x ι_θ ℝ) {R : D → Matrix ι_y ι_y ℝ} {t : ℝ}
    (hw : ∀ d : D, 0 ≤ w t d) (hR : ∀ d : D, (R d).PosDef) :
    (fimRateMatrix w Jx G R t).PosSemidef := by
  refine Matrix.posSemidef_sum Finset.univ fun d _ ↦ Matrix.PosSemidef.smul ?_ (hw d)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hR d).posSemidef.inv.conjTranspose_mul_mul_same (Jx t d * G t)

section Accumulated

variable [Fintype ι_θ] [DecidableEq ι_θ]

/-- Accumulated continuous-time Fisher information matrix `F(t) = ∫ s in 0..t, fimRateMatrix s`. -/
def continuousAccumulatedFIM (w : ℝ → D → ℝ) (Jx : ℝ → D → Matrix ι_y ι_x ℝ)
    (G : ℝ → Matrix ι_x ι_θ ℝ) (R : D → Matrix ι_y ι_y ℝ) (t : ℝ) : Matrix ι_θ ι_θ ℝ :=
  ∫ s in (0 : ℝ)..t, fimRateMatrix w Jx G R s

/-- Definitional equation for `continuousAccumulatedFIM`. -/
theorem continuousAccumulatedFIM_def (w : ℝ → D → ℝ) (Jx : ℝ → D → Matrix ι_y ι_x ℝ)
    (G : ℝ → Matrix ι_x ι_θ ℝ) (R : D → Matrix ι_y ι_y ℝ) (t : ℝ) :
    continuousAccumulatedFIM w Jx G R t = ∫ s in (0 : ℝ)..t, fimRateMatrix w Jx G R s := by rfl

@[simp, grind =]
theorem continuousAccumulatedFIM_zero (w : ℝ → D → ℝ) (Jx : ℝ → D → Matrix ι_y ι_x ℝ)
    (G : ℝ → Matrix ι_x ι_θ ℝ) (R : D → Matrix ι_y ι_y ℝ) :
    continuousAccumulatedFIM w Jx G R 0 = 0 := intervalIntegral.integral_same

private def matrixEntryCLM (i j : ι_θ) : Matrix ι_θ ι_θ ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  cont := continuous_apply_apply i j

private def matrixQuadFormCLM (x : ι_θ → ℝ) : Matrix ι_θ ι_θ ℝ →L[ℝ] ℝ where
  toFun M := star x ⬝ᵥ M.mulVec x
  map_add' _ _ := by simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' _ _ := by simp [Matrix.smul_mulVec, dotProduct_smul]
  cont := by
    change Continuous fun M : Matrix ι_θ ι_θ ℝ ↦ ∑ i : ι_θ, x i * ∑ j : ι_θ, M i j * x j
    exact continuous_sum_fun Finset.univ fun i _ ↦ continuous_const.mul
      (continuous_sum_fun Finset.univ fun j _ ↦ (continuous_apply_apply i j).mul continuous_const)

/-- Symmetry of `continuousAccumulatedFIM` when every `R d` is positive definite and
`fimRateMatrix` is interval-integrable on `0..t`. -/
theorem isSymm_continuousAccumulatedFIM {w : ℝ → D → ℝ} {Jx : ℝ → D → Matrix ι_y ι_x ℝ}
    {G : ℝ → Matrix ι_x ι_θ ℝ} {R : D → Matrix ι_y ι_y ℝ} {t : ℝ}
    (hint : IntervalIntegrable (fimRateMatrix w Jx G R) volume 0 t)
    (hR : ∀ d : D, (R d).PosDef) : (continuousAccumulatedFIM w Jx G R t).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  have hji := ((matrixEntryCLM j i).intervalIntegral_comp_comm hint).symm
  have hij := ((matrixEntryCLM i j).intervalIntegral_comp_comm hint).symm
  change matrixEntryCLM j i (continuousAccumulatedFIM w Jx G R t) =
    matrixEntryCLM i j (continuousAccumulatedFIM w Jx G R t)
  rw [continuousAccumulatedFIM_def, hji, hij]
  exact intervalIntegral.integral_congr fun s _ ↦ (isSymm_fimRateMatrix w Jx G hR s).apply i j

/-- Hermitian symmetry of `continuousAccumulatedFIM` under interval-integrability and
positive-definite sensor noise covariances. -/
theorem isHermitian_continuousAccumulatedFIM {w : ℝ → D → ℝ} {Jx : ℝ → D → Matrix ι_y ι_x ℝ}
    {G : ℝ → Matrix ι_x ι_θ ℝ} {R : D → Matrix ι_y ι_y ℝ} {t : ℝ}
    (hint : IntervalIntegrable (fimRateMatrix w Jx G R) volume 0 t)
    (hR : ∀ d : D, (R d).PosDef) : (continuousAccumulatedFIM w Jx G R t).IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using isSymm_continuousAccumulatedFIM hint hR

/-- Positive semidefiniteness of `continuousAccumulatedFIM` for `0 ≤ t` under interval
integrability, nonnegative weights `0 ≤ w_d(s)` on `[0, t]`, and positive-definite `R_d`. -/
theorem posSemidef_continuousAccumulatedFIM {w : ℝ → D → ℝ} {Jx : ℝ → D → Matrix ι_y ι_x ℝ}
    {G : ℝ → Matrix ι_x ι_θ ℝ} {R : D → Matrix ι_y ι_y ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hint : IntervalIntegrable (fimRateMatrix w Jx G R) volume 0 t)
    (hw : ∀ s ∈ Icc 0 t, ∀ d : D, 0 ≤ w s d) (hR : ∀ d : D, (R d).PosDef) :
    (continuousAccumulatedFIM w Jx G R t).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_continuousAccumulatedFIM hint hR) fun x ↦ ?_
  have hcomm : star x ⬝ᵥ (continuousAccumulatedFIM w Jx G R t).mulVec x =
      ∫ s in (0 : ℝ)..t, star x ⬝ᵥ (fimRateMatrix w Jx G R s).mulVec x :=
    ((matrixQuadFormCLM x).intervalIntegral_comp_comm hint).symm
  rw [hcomm]
  exact intervalIntegral.integral_nonneg ht fun s hs ↦
    (posSemidef_fimRateMatrix Jx G (hw s hs) hR).dotProduct_mulVec_nonneg x

/-- Fundamental theorem of calculus for `continuousAccumulatedFIM`: at any continuity point `t`
of `fimRateMatrix`, `F'(t) = fimRateMatrix t`. -/
theorem hasDerivAt_continuousAccumulatedFIM {w : ℝ → D → ℝ} {Jx : ℝ → D → Matrix ι_y ι_x ℝ}
    {G : ℝ → Matrix ι_x ι_θ ℝ} {R : D → Matrix ι_y ι_y ℝ} {t : ℝ}
    (hint : IntervalIntegrable (fimRateMatrix w Jx G R) volume 0 t)
    (hmeas : StronglyMeasurableAtFilter (fimRateMatrix w Jx G R) (𝓝 t) volume)
    (hcont : ContinuousAt (fimRateMatrix w Jx G R) t) :
    HasDerivAt (continuousAccumulatedFIM w Jx G R) (fimRateMatrix w Jx G R t) t :=
  intervalIntegral.integral_hasDerivAt_right hint hmeas hcont

/-- Almost-everywhere differential equation `F'(t) = fimRateMatrix t` on `[0, T]` for general
$L^1$-integrable relaxed sensor designs. -/
theorem ae_hasDerivAt_continuousAccumulatedFIM {w : ℝ → D → ℝ} {Jx : ℝ → D → Matrix ι_y ι_x ℝ}
    {G : ℝ → Matrix ι_x ι_θ ℝ} {R : D → Matrix ι_y ι_y ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hint : IntegrableOn (fimRateMatrix w Jx G R) (Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (continuousAccumulatedFIM w Jx G R) (fimRateMatrix w Jx G R t) t :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT hint).mpr
    fun t _ ↦ by simp [continuousAccumulatedFIM]).2

end Accumulated

end FIMRateAndAccumulated

section ScalarCriteria

variable [Fintype ι_θ] [DecidableEq ι_θ]

/-- Classical $A$-optimality scalar design criterion `φ_A(F) = \mathrm{tr}(F⁻¹)`. -/
def fimAOptimality (F : Matrix ι_θ ι_θ ℝ) : ℝ := F⁻¹.trace

/-- Definitional equation for `fimAOptimality`. -/
theorem fimAOptimality_def (F : Matrix ι_θ ι_θ ℝ) : fimAOptimality F = F⁻¹.trace := by rfl

/-- Strict positivity of `fimAOptimality F = \mathrm{tr}(F⁻¹)` for positive-definite `F`. -/
theorem fimAOptimality_pos [Nonempty ι_θ] {F : Matrix ι_θ ι_θ ℝ} (hF : F.PosDef) :
    0 < fimAOptimality F :=
  Finset.sum_pos (fun _ _ ↦ hF.inv.diag_pos) Finset.univ_nonempty

/-- Classical $D$-optimality scalar design criterion `φ_D(F) = -\log(\det F)`. -/
def fimDOptimality (F : Matrix ι_θ ι_θ ℝ) : ℝ := -Real.log F.det

/-- Definitional equation for `fimDOptimality`. -/
theorem fimDOptimality_def (F : Matrix ι_θ ι_θ ℝ) : fimDOptimality F = -Real.log F.det := by rfl

@[simp, grind =]
theorem fimDOptimality_one : fimDOptimality (1 : Matrix ι_θ ι_θ ℝ) = 0 := by simp [fimDOptimality]

/-- Determinant recovery `exp(-φ_D(F)) = \det F` for positive-definite `F`. -/
theorem exp_neg_fimDOptimality {F : Matrix ι_θ ι_θ ℝ} (hF : F.PosDef) :
    Real.exp (-fimDOptimality F) = F.det := by
  rw [fimDOptimality_def, neg_neg, Real.exp_log hF.det_pos]

/-- Antitonicity of `fimDOptimality` in `\det F` on positive-definite information matrices. -/
theorem fimDOptimality_le_of_det_le {F₁ F₂ : Matrix ι_θ ι_θ ℝ} (hF₁ : F₁.PosDef)
    (hdet : F₁.det ≤ F₂.det) : fimDOptimality F₂ ≤ fimDOptimality F₁ := by
  rw [fimDOptimality_def, fimDOptimality_def, neg_le_neg_iff]
  exact Real.log_le_log hF₁.det_pos hdet

end ScalarCriteria

end ContinuousFIM

/-! ### 2. Finite Dirac-Mixture Prior Tilting and Replicator ODE -/

section DiracMixture

variable {ι_θ N : Type*} [Fintype N]

/-- Finite Dirac-mixture measure `∑ k, m_k δ_{θ_k}` on `EuclideanSpace ℝ ι_θ`. -/
def diracMixtureMeasure (m : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ) :
    Measure (EuclideanSpace ℝ ι_θ) :=
  ∑ k : N, ENNReal.ofReal (m k) • Measure.dirac (θ_p k)

/-- Definitional equation for `diracMixtureMeasure`. -/
theorem diracMixtureMeasure_def (m : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ) :
    diracMixtureMeasure m θ_p = ∑ k : N, ENNReal.ofReal (m k) • Measure.dirac (θ_p k) := by rfl

@[simp, grind =]
theorem diracMixtureMeasure_apply (m : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ)
    {s : Set (EuclideanSpace ℝ ι_θ)} (hs : MeasurableSet s) :
    diracMixtureMeasure m θ_p s = ∑ k : N, ENNReal.ofReal (m k) * Measure.dirac (θ_p k) s := by
  simp [diracMixtureMeasure, hs]

instance isFiniteMeasure_diracMixtureMeasure (m : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ) :
    IsFiniteMeasure (diracMixtureMeasure m θ_p) where
  measure_univ_lt_top := by
    rw [diracMixtureMeasure_apply m θ_p MeasurableSet.univ]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp [ENNReal.ofReal_lt_top]

/-- `diracMixtureMeasure m θ_p` is a probability measure whenever `0 ≤ m_k` and `∑ k, m_k = 1`. -/
theorem isProbabilityMeasure_diracMixtureMeasure {m : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ)
    (hm₀ : ∀ k, 0 ≤ m k) (hm₁ : ∑ k, m k = 1) :
    IsProbabilityMeasure (diracMixtureMeasure m θ_p) where
  measure_univ := by
    rw [diracMixtureMeasure_apply m θ_p MeasurableSet.univ]
    simp only [Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hm₀ k), hm₁, ENNReal.ofReal_one]

/-- Bochner expectation under `diracMixtureMeasure m θ_p` with `0 ≤ m_k` reduces to
`∑ k, m_k • g(θ_k)`. -/
theorem integral_diracMixtureMeasure [Finite ι_θ] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ)
    (hm₀ : ∀ k, 0 ≤ m k) (g : EuclideanSpace ℝ ι_θ → E) :
    ∫ θ, g θ ∂(diracMixtureMeasure m θ_p) = ∑ k : N, m k • g (θ_p k) := by
  let _ := Fintype.ofFinite ι_θ
  have hint : ∀ k ∈ (Finset.univ : Finset N),
      Integrable g (ENNReal.ofReal (m k) • Measure.dirac (θ_p k)) := fun k _ ↦
    (integrable_dirac (by simp : ‖g (θ_p k)‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top
  rw [diracMixtureMeasure_def, integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hm₀ k)]

/-- Real-valued expectation under `diracMixtureMeasure m θ_p` with nonnegative weights `m`. -/
theorem integral_diracMixtureMeasure_real [Finite ι_θ] {m : N → ℝ}
    (θ_p : N → EuclideanSpace ℝ ι_θ) (hm₀ : ∀ k, 0 ≤ m k) (g : EuclideanSpace ℝ ι_θ → ℝ) :
    ∫ θ, g θ ∂(diracMixtureMeasure m θ_p) = ∑ k : N, m k * g (θ_p k) := by
  simpa only [smul_eq_mul] using integral_diracMixtureMeasure θ_p hm₀ g

end DiracMixture

section TiltedParticlesAndReplicator

variable {ι_θ N : Type*} [Fintype ι_θ] [DecidableEq ι_θ] [Fintype N]

/-- Partition function of a Dirac-mixture prior under quadratic Gaussian tilting. -/
theorem tiltPartitionZ_diracMixtureMeasure {m : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ)
    (hm₀ : ∀ k, 0 ≤ m k) (θ_ref : EuclideanSpace ℝ ι_θ) (F : Matrix ι_θ ι_θ ℝ) :
    tiltPartitionZ (diracMixtureMeasure m θ_p) θ_ref F =
      ∑ j : N, m j * gaussianTiltFactor θ_ref F (θ_p j) := by
  rw [tiltPartitionZ_def, integral_diracMixtureMeasure_real θ_p hm₀]

/-- Normalized particle weight `μ_k = (m_k φ(θ_k)) / (∑ j, m_j φ(θ_j))` obtained by tilting a
Dirac-mixture prior by the quadratic Gaussian information factor centered at `θ_ref`. -/
def tiltedParticleWeight (m : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F : Matrix ι_θ ι_θ ℝ) (k : N) : ℝ :=
  (m k * gaussianTiltFactor θ_ref F (θ_p k)) /
    (∑ j : N, m j * gaussianTiltFactor θ_ref F (θ_p j))

/-- Definitional equation for `tiltedParticleWeight`. -/
theorem tiltedParticleWeight_def (m : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F : Matrix ι_θ ι_θ ℝ) (k : N) :
    tiltedParticleWeight m θ_p θ_ref F k =
      (m k * gaussianTiltFactor θ_ref F (θ_p k)) /
        (∑ j : N, m j * gaussianTiltFactor θ_ref F (θ_p j)) := by rfl

/-- Strict positivity of the Dirac tilting partition sum whenever `0 ≤ m_k` and `0 < ∑ k, m_k`. -/
theorem sum_mul_gaussianTiltFactor_pos {m : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F : Matrix ι_θ ι_θ ℝ)
    (hm₀ : ∀ k, 0 ≤ m k) (hm_pos : 0 < ∑ k, m k) :
    0 < ∑ j : N, m j * gaussianTiltFactor θ_ref F (θ_p j) := by
  obtain ⟨k₀, hk₀⟩ := exists_pos_of_sum_pos hm_pos
  exact Finset.sum_pos'
    (fun j _ ↦ mul_nonneg (hm₀ j) (gaussianTiltFactor_nonneg θ_ref F (θ_p j)))
    ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀ (gaussianTiltFactor_pos θ_ref F (θ_p k₀))⟩

/-- Nonnegativity of `tiltedParticleWeight` under nonnegative prior weights `0 ≤ m_k`. -/
theorem tiltedParticleWeight_nonneg {m : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F : Matrix ι_θ ι_θ ℝ) (hm₀ : ∀ k, 0 ≤ m k) (k : N) :
    0 ≤ tiltedParticleWeight m θ_p θ_ref F k :=
  div_nonneg (mul_nonneg (hm₀ k) (gaussianTiltFactor_nonneg θ_ref F (θ_p k)))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hm₀ j) (gaussianTiltFactor_nonneg θ_ref F (θ_p j)))

/-- Strict positivity of `tiltedParticleWeight` for any particle with `0 < m_k`. -/
theorem tiltedParticleWeight_pos {m : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F : Matrix ι_θ ι_θ ℝ) (hm₀ : ∀ j, 0 ≤ m j)
    {k : N} (hmk : 0 < m k) : 0 < tiltedParticleWeight m θ_p θ_ref F k := by
  have hm_pos : 0 < ∑ j : N, m j := Finset.sum_pos' (fun j _ ↦ hm₀ j) ⟨k, Finset.mem_univ k, hmk⟩
  exact div_pos (mul_pos hmk (gaussianTiltFactor_pos θ_ref F (θ_p k)))
    (sum_mul_gaussianTiltFactor_pos θ_p θ_ref F hm₀ hm_pos)

/-- Simplex normalization `∑ k, tiltedParticleWeight m θ_p θ_ref F k = 1` whenever `0 ≤ m_k`
and `0 < ∑ k, m_k`. -/
theorem sum_tiltedParticleWeight_eq_one {m : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F : Matrix ι_θ ι_θ ℝ)
    (hm₀ : ∀ k, 0 ≤ m k) (hm_pos : 0 < ∑ k, m k) :
    ∑ k : N, tiltedParticleWeight m θ_p θ_ref F k = 1 := by
  simp_rw [tiltedParticleWeight_def, ← Finset.sum_div]
  exact div_self (sum_mul_gaussianTiltFactor_pos θ_p θ_ref F hm₀ hm_pos).ne'

@[simp, grind =]
theorem tiltedParticleWeight_zero {m : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (hm₁ : ∑ k, m k = 1) (k : N) :
    tiltedParticleWeight m θ_p θ_ref 0 k = m k := by simp [tiltedParticleWeight_def, hm₁]

/-- Exact closure of finite Dirac-mixture measures under quadratic Gaussian tilting: tilting
`diracMixtureMeasure m θ_p` yields
`diracMixtureMeasure (tiltedParticleWeight m θ_p θ_ref F) θ_p`. -/
theorem tiltedMeasure_diracMixtureMeasure_eq {m : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F : Matrix ι_θ ι_θ ℝ) (hm₀ : ∀ k, 0 ≤ m k) :
    tiltedMeasure (diracMixtureMeasure m θ_p) θ_ref F =
      diracMixtureMeasure (tiltedParticleWeight m θ_p θ_ref F) θ_p := by
  classical
  let Z : ℝ := ∑ j : N, m j * gaussianTiltFactor θ_ref F (θ_p j)
  let ρ : EuclideanSpace ℝ ι_θ → ℝ≥0∞ :=
    fun θ ↦ ENNReal.ofReal (gaussianTiltFactor θ_ref F θ / Z)
  have hmeas_ρ : Measurable ρ :=
    ((measurable_gaussianTiltFactor θ_ref F).div_const Z).ennreal_ofReal
  ext s hs
  rw [tiltedMeasure_eq_withDensity, tiltPartitionZ_diracMixtureMeasure θ_p hm₀ θ_ref F,
    withDensity_apply _ hs, ← lintegral_indicator hs, diracMixtureMeasure_def,
    lintegral_finsetSum_measure, diracMixtureMeasure_apply _ θ_p hs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_indicator hs, setLIntegral_dirac' hmeas_ρ hs]
  by_cases hks : θ_p k ∈ s
  · simp only [hks, ↓reduceIte, Measure.dirac_apply' _ hs, Set.indicator_of_mem, Pi.one_apply,
      smul_eq_mul, mul_one, ρ, Z, tiltedParticleWeight_def]
    rw [← ENNReal.ofReal_mul (hm₀ k), mul_div_assoc]
  · simp [hks, Measure.dirac_apply' _ hs]

/-- Probability-measure normalization of the tilted Dirac-mixture measure whenever `0 ≤ m_k` and
`0 < ∑ k, m_k`. -/
theorem isProbabilityMeasure_tiltedMeasure_diracMixtureMeasure {m : N → ℝ}
    (θ_p : N → EuclideanSpace ℝ ι_θ) (θ_ref : EuclideanSpace ℝ ι_θ)
    (F : Matrix ι_θ ι_θ ℝ) (hm₀ : ∀ k, 0 ≤ m k) (hm_pos : 0 < ∑ k, m k) :
    IsProbabilityMeasure (tiltedMeasure (diracMixtureMeasure m θ_p) θ_ref F) := by
  rw [tiltedMeasure_diracMixtureMeasure_eq θ_p θ_ref F hm₀]
  exact isProbabilityMeasure_diracMixtureMeasure θ_p
    (tiltedParticleWeight_nonneg θ_p θ_ref F hm₀)
    (sum_tiltedParticleWeight_eq_one θ_p θ_ref F hm₀ hm_pos)

/-- Replicator right-hand side governing the evolution of tilted particle weights `μ_k(t)` driven
by the instantaneous Fisher information rate `F_dot`. -/
def replicatorRHS (μ : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F_dot : Matrix ι_θ ι_θ ℝ) (k : N) : ℝ :=
  -(2⁻¹ : ℝ) * μ k *
    (⟪θ_p k - θ_ref, F_dot.toEuclideanLin (θ_p k - θ_ref)⟫ -
      ∑ j : N, μ j * ⟪θ_p j - θ_ref, F_dot.toEuclideanLin (θ_p j - θ_ref)⟫)

/-- Definitional equation for `replicatorRHS`. -/
theorem replicatorRHS_def (μ : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F_dot : Matrix ι_θ ι_θ ℝ) (k : N) :
    replicatorRHS μ θ_p θ_ref F_dot k =
      -(2⁻¹ : ℝ) * μ k *
        (⟪θ_p k - θ_ref, F_dot.toEuclideanLin (θ_p k - θ_ref)⟫ -
          ∑ j : N, μ j * ⟪θ_p j - θ_ref, F_dot.toEuclideanLin (θ_p j - θ_ref)⟫) := by rfl

/-- Simplex tangent conservation: whenever `∑ k, μ_k = 1`, the replicator vector field sums to
zero (`∑ k, replicatorRHS μ θ_p θ_ref F_dot k = 0`), preserving the probability simplex. -/
theorem sum_replicatorRHS_eq_zero {μ : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F_dot : Matrix ι_θ ι_θ ℝ) (hμ : ∑ k : N, μ k = 1) :
    ∑ k : N, replicatorRHS μ θ_p θ_ref F_dot k = 0 := by
  let q : N → ℝ := fun j ↦ ⟪θ_p j - θ_ref, F_dot.toEuclideanLin (θ_p j - θ_ref)⟫
  let Q : ℝ := ∑ j : N, μ j * q j
  have hterm (k : N) :
      replicatorRHS μ θ_p θ_ref F_dot k = -(2⁻¹ : ℝ) * (μ k * q k) + (2⁻¹ : ℝ) * Q * μ k := by
    simp only [replicatorRHS_def, q, Q]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  change -(2⁻¹ : ℝ) * Q + (2⁻¹ : ℝ) * Q * ∑ x : N, μ x = 0
  rw [hμ]; ring

private def euclideanQuadCLM (v : EuclideanSpace ℝ ι_θ) : Matrix ι_θ ι_θ ℝ →L[ℝ] ℝ where
  toFun M := ⟪v, M.toEuclideanLin v⟫
  map_add' _ _ := by simp [map_add, inner_add_right]
  map_smul' _ _ := by simp [map_smul, inner_smul_right]
  cont := by
    have hlin : (fun M : Matrix ι_θ ι_θ ℝ ↦ ⟪v, M.toEuclideanLin v⟫) =
        fun M ↦ ∑ i : ι_θ, v i * ∑ j : ι_θ, M i j * v j := by
      ext M
      simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
        dotProduct, Matrix.mulVec, mul_comm (v.ofLp _)]
    rw [hlin]
    exact continuous_sum_fun Finset.univ fun i _ ↦ continuous_const.mul
      (continuous_sum_fun Finset.univ fun j _ ↦ (continuous_apply_apply i j).mul continuous_const)

/-- Exact replicator ODE satisfied by the tilted particle weights: if `F` has derivative `F_dot`
at time `t`, then `s ↦ tiltedParticleWeight m θ_p θ_ref (F s) k` is differentiable at `t` with
derivative `replicatorRHS (tiltedParticleWeight m θ_p θ_ref (F t)) θ_p θ_ref F_dot k`. -/
theorem hasDerivAt_tiltedParticleWeight {m : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) {F : ℝ → Matrix ι_θ ι_θ ℝ} {F_dot : Matrix ι_θ ι_θ ℝ}
    {t : ℝ} (hm₀ : ∀ k, 0 ≤ m k) (hm_pos : 0 < ∑ k, m k) (hF : HasDerivAt F F_dot t) (k : N) :
    HasDerivAt (fun s ↦ tiltedParticleWeight m θ_p θ_ref (F s) k)
      (replicatorRHS (fun j ↦ tiltedParticleWeight m θ_p θ_ref (F t) j) θ_p θ_ref F_dot k) t := by
  let q : N → ℝ := fun j ↦ ⟪θ_p j - θ_ref, F_dot.toEuclideanLin (θ_p j - θ_ref)⟫
  let u : N → ℝ → ℝ := fun j s ↦ m j * gaussianTiltFactor θ_ref (F s) (θ_p j)
  let u' : N → ℝ := fun j ↦ -(2⁻¹ : ℝ) * u j t * q j
  have hu (j : N) : HasDerivAt (u j) (u' j) t := by
    have hquad : HasDerivAt (fun s ↦ ⟪θ_p j - θ_ref, (F s).toEuclideanLin (θ_p j - θ_ref)⟫)
        (q j) t := (euclideanQuadCLM (θ_p j - θ_ref)).hasFDerivAt.comp_hasDerivAt t hF
    have hfun : u j = fun s ↦ m j * Real.exp
        (-(2⁻¹ : ℝ) * ⟪θ_p j - θ_ref, (F s).toEuclideanLin (θ_p j - θ_ref)⟫) := by
      ext s; simp only [u, gaussianTiltFactor_def, quadTiltExponent_def]
    rw [hfun]
    exact (((hquad.const_mul (-(2⁻¹ : ℝ))).exp).const_mul (m j)).congr_deriv
      (by simp only [u', u, gaussianTiltFactor_def, quadTiltExponent_def]; ring)
  let Z : ℝ → ℝ := fun s ↦ ∑ j : N, u j s
  have hZ : HasDerivAt Z (∑ j : N, u' j) t :=
    (HasDerivAt.sum (u := Finset.univ) fun j _ ↦ hu j).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [Z])
  have hZt_ne : Z t ≠ 0 := (sum_mul_gaussianTiltFactor_pos θ_p θ_ref (F t) hm₀ hm_pos).ne'
  refine ((hu k).div hZ hZt_ne).congr_deriv ?_
  have hsum_u' : (∑ j : N, u' j) = -(2⁻¹ : ℝ) * ∑ j : N, u j t * q j := by
    simp only [u', mul_assoc, ← Finset.mul_sum]
  have hsum_mu : (∑ j : N, tiltedParticleWeight m θ_p θ_ref (F t) j * q j) =
      (∑ j : N, u j t * q j) / Z t := by
    simp only [tiltedParticleWeight_def, u, Z, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [replicatorRHS_def, hsum_u', hsum_mu]
  change (-(2⁻¹ : ℝ) * u k t * q k * Z t -
      u k t * (-(2⁻¹ : ℝ) * ∑ j : N, u j t * q j)) / Z t ^ 2 =
    -(2⁻¹ : ℝ) * (u k t / Z t) * (q k - (∑ j : N, u j t * q j) / Z t)
  field_simp [hZt_ne]; ring

/-- Almost-everywhere replicator ODE along `continuousAccumulatedFIM` on `[0, T]` for general
$L^1$-integrable sensor weights. -/
theorem ae_hasDerivAt_tiltedParticleWeight_continuousAccumulatedFIM
    {D ι_x ι_y : Type*} [Fintype D] [Fintype ι_x] [Fintype ι_y] [DecidableEq ι_y]
    {m : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ) (θ_ref : EuclideanSpace ℝ ι_θ)
    {w : ℝ → D → ℝ} {Jx : ℝ → D → Matrix ι_y ι_x ℝ}
    {G : ℝ → Matrix ι_x ι_θ ℝ} {R : D → Matrix ι_y ι_y ℝ} {T : ℝ}
    (hm₀ : ∀ k, 0 ≤ m k) (hm_pos : 0 < ∑ k, m k) (hT : 0 ≤ T)
    (hint : IntegrableOn (fimRateMatrix w Jx G R) (Icc 0 T)) (k : N) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt
        (fun s ↦ tiltedParticleWeight m θ_p θ_ref (continuousAccumulatedFIM w Jx G R s) k)
        (replicatorRHS
          (fun j ↦ tiltedParticleWeight m θ_p θ_ref (continuousAccumulatedFIM w Jx G R t) j)
          θ_p θ_ref (fimRateMatrix w Jx G R t) k) t := by
  filter_upwards [ae_hasDerivAt_continuousAccumulatedFIM hT hint] with t hFt
  exact hasDerivAt_tiltedParticleWeight θ_p θ_ref hm₀ hm_pos hFt k

end TiltedParticlesAndReplicator

/-! ### 3. Multi-Center Tilting Surrogate and Augmented ODE State-Space Dimensions -/

section MultiCenterAndWorkload

section MultiCenterWeights

variable {ι_θ : Type*} [Fintype ι_θ] [DecidableEq ι_θ]

/-- Multi-center tilted particle weight
`μ_k = (m_k ∑ j, m_ref_j φ_j(θ_k)) / (∑ l, m_l ∑ j, m_ref_j φ_j(θ_l))` combining Gaussian
information factors across reference centers `j : N_ref`. -/
def multiCenterParticleWeight {N N_ref : Type*} [Fintype N] [Fintype N_ref]
    (m : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ) (m_ref : N_ref → ℝ)
    (θ_ref : N_ref → EuclideanSpace ℝ ι_θ) (F : N_ref → Matrix ι_θ ι_θ ℝ) (k : N) : ℝ :=
  (m k * ∑ j : N_ref, m_ref j * gaussianTiltFactor (θ_ref j) (F j) (θ_p k)) /
    (∑ l : N, m l * ∑ j : N_ref, m_ref j * gaussianTiltFactor (θ_ref j) (F j) (θ_p l))

/-- Strict positivity of the multi-center mixture factor when `0 ≤ m_ref_j` and
`0 < ∑ j, m_ref_j`. -/
theorem sum_m_ref_gaussianTiltFactor_pos {N_ref : Type*} [Fintype N_ref]
    {m_ref : N_ref → ℝ} (θ_ref : N_ref → EuclideanSpace ℝ ι_θ)
    (F : N_ref → Matrix ι_θ ι_θ ℝ) (θ : EuclideanSpace ℝ ι_θ)
    (hr₀ : ∀ j, 0 ≤ m_ref j) (hr_pos : 0 < ∑ j, m_ref j) :
    0 < ∑ j : N_ref, m_ref j * gaussianTiltFactor (θ_ref j) (F j) θ := by
  obtain ⟨j₀, hj₀⟩ := exists_pos_of_sum_pos hr_pos
  exact Finset.sum_pos'
    (fun j _ ↦ mul_nonneg (hr₀ j) (gaussianTiltFactor_nonneg (θ_ref j) (F j) θ))
    ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (gaussianTiltFactor_pos (θ_ref j₀) (F j₀) θ)⟩

section FixedCenters

variable {N N_ref : Type*} [Fintype N] [Fintype N_ref]

/-- Definitional equation for `multiCenterParticleWeight`. -/
theorem multiCenterParticleWeight_def (m : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ)
    (m_ref : N_ref → ℝ) (θ_ref : N_ref → EuclideanSpace ℝ ι_θ)
    (F : N_ref → Matrix ι_θ ι_θ ℝ) (k : N) :
    multiCenterParticleWeight m θ_p m_ref θ_ref F k =
      (m k * ∑ j : N_ref, m_ref j * gaussianTiltFactor (θ_ref j) (F j) (θ_p k)) /
        (∑ l : N, m l * ∑ j : N_ref, m_ref j * gaussianTiltFactor (θ_ref j) (F j) (θ_p l)) := by rfl

/-- Strict positivity of the multi-center normalization denominator. -/
theorem multiCenterPartition_pos {m : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ)
    {m_ref : N_ref → ℝ} (θ_ref : N_ref → EuclideanSpace ℝ ι_θ)
    (F : N_ref → Matrix ι_θ ι_θ ℝ) (hm₀ : ∀ k, 0 ≤ m k) (hm_pos : 0 < ∑ k, m k)
    (hr₀ : ∀ j, 0 ≤ m_ref j) (hr_pos : 0 < ∑ j, m_ref j) :
    0 < ∑ l : N, m l * ∑ j : N_ref, m_ref j * gaussianTiltFactor (θ_ref j) (F j) (θ_p l) := by
  obtain ⟨k₀, hk₀⟩ := exists_pos_of_sum_pos hm_pos
  exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (hm₀ l) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hr₀ j) (gaussianTiltFactor_nonneg (θ_ref j) (F j) (θ_p l))))
    ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀
      (sum_m_ref_gaussianTiltFactor_pos θ_ref F (θ_p k₀) hr₀ hr_pos)⟩

/-- Nonnegativity of `multiCenterParticleWeight` when `0 ≤ m_k` and `0 ≤ m_ref_j`. -/
theorem multiCenterParticleWeight_nonneg {m : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ)
    {m_ref : N_ref → ℝ} (θ_ref : N_ref → EuclideanSpace ℝ ι_θ)
    (F : N_ref → Matrix ι_θ ι_θ ℝ) (hm₀ : ∀ k, 0 ≤ m k) (hr₀ : ∀ j, 0 ≤ m_ref j) (k : N) :
    0 ≤ multiCenterParticleWeight m θ_p m_ref θ_ref F k :=
  div_nonneg (mul_nonneg (hm₀ k) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hr₀ j) (gaussianTiltFactor_nonneg (θ_ref j) (F j) (θ_p k))))
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hm₀ l) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hr₀ j) (gaussianTiltFactor_nonneg (θ_ref j) (F j) (θ_p l))))

/-- Simplex normalization `∑ k, multiCenterParticleWeight ... k = 1`. -/
theorem sum_multiCenterParticleWeight_eq_one {m : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ)
    {m_ref : N_ref → ℝ} (θ_ref : N_ref → EuclideanSpace ℝ ι_θ)
    (F : N_ref → Matrix ι_θ ι_θ ℝ) (hm₀ : ∀ k, 0 ≤ m k) (hm_pos : 0 < ∑ k, m k)
    (hr₀ : ∀ j, 0 ≤ m_ref j) (hr_pos : 0 < ∑ j, m_ref j) :
    ∑ k : N, multiCenterParticleWeight m θ_p m_ref θ_ref F k = 1 := by
  simp_rw [multiCenterParticleWeight_def, ← Finset.sum_div]
  exact div_self (multiCenterPartition_pos θ_p θ_ref F hm₀ hm_pos hr₀ hr_pos).ne'

/-- At initial zero information (`∀ j, F j = 0`), `multiCenterParticleWeight` recovers `m k`. -/
theorem multiCenterParticleWeight_of_forall_eq_zero {m : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ)
    {m_ref : N_ref → ℝ} (θ_ref : N_ref → EuclideanSpace ℝ ι_θ) {F : N_ref → Matrix ι_θ ι_θ ℝ}
    (hm₁ : ∑ k, m k = 1) (hr_pos : 0 < ∑ j, m_ref j) (hF₀ : ∀ j, F j = 0) (k : N) :
    multiCenterParticleWeight m θ_p m_ref θ_ref F k = m k := by
  rw [multiCenterParticleWeight_def]
  simp only [hF₀, gaussianTiltFactor_zero, mul_one, ← Finset.sum_mul, hm₁, one_mul]
  exact mul_div_cancel_right₀ (m k) hr_pos.ne'

end FixedCenters

/-- Single-center reduction: when `N_ref = Fin 1` and `0 < m_ref 0`, `multiCenterParticleWeight`
coincides identically with `tiltedParticleWeight`. -/
theorem multiCenterParticleWeight_fin_one {N : Type*} [Fintype N]
    (m : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ) {m_ref : Fin 1 → ℝ}
    (θ_ref : Fin 1 → EuclideanSpace ℝ ι_θ) (F : Fin 1 → Matrix ι_θ ι_θ ℝ)
    (hm_ref : 0 < m_ref 0) (k : N) :
    multiCenterParticleWeight m θ_p m_ref θ_ref F k =
      tiltedParticleWeight m θ_p (θ_ref 0) (F 0) k := by
  rw [multiCenterParticleWeight_def, tiltedParticleWeight_def]; simp only [Fin.sum_univ_one]
  have hnum : m k * (m_ref 0 * gaussianTiltFactor (θ_ref 0) (F 0) (θ_p k)) =
      m_ref 0 * (m k * gaussianTiltFactor (θ_ref 0) (F 0) (θ_p k)) := by ring
  have hden : (∑ l : N, m l * (m_ref 0 * gaussianTiltFactor (θ_ref 0) (F 0) (θ_p l))) =
      m_ref 0 * ∑ l : N, m l * gaussianTiltFactor (θ_ref 0) (F 0) (θ_p l) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hnum, hden, mul_div_mul_left _ _ hm_ref.ne']

end MultiCenterWeights

/-! #### Augmented Differential State Vector Spaces and Dimensions -/

section WorkloadDimensions

/-- Real vector space of symmetric `n_θ × n_θ` matrices representing the non-redundant entries
of the accumulated Fisher information matrix in ODE state space. -/
abbrev SymmMatrixSpace (n_θ : ℕ) : Type := ↥(Matrix.symmMatrixSubmodule (Fin n_θ) ℝ)

/-- Augmented differential state space `(x, G, F, z)` for $A$- and $D$-optimal design. -/
abbrev FIMControlState (n_x n_θ : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n_x) × Matrix (Fin n_x) (Fin n_θ) ℝ × SymmMatrixSpace n_θ × ℝ

/-- Augmented differential state space `((x_k)_{k=1}^N, z)` for the instantaneous surrogate. -/
abbrev InstControlState (N n_x : ℕ) : Type := (Fin N → EuclideanSpace ℝ (Fin n_x)) × ℝ

/-- Augmented differential state space `((x_k)_{k=1}^N, x_ref, G, F, μ, z)` for single-center
Gaussian tilting. -/
abbrev TiltControlState (N n_x n_θ : ℕ) : Type :=
  (Fin N → EuclideanSpace ℝ (Fin n_x)) × EuclideanSpace ℝ (Fin n_x) ×
    Matrix (Fin n_x) (Fin n_θ) ℝ × SymmMatrixSpace n_θ × (Fin N → ℝ) × ℝ

/-- Augmented differential state space
`((x_k)_{k=1}^N, (x_j^ref, G_j, F_j)_{j=1}^{N_ref}, μ, z)` for multi-center Gaussian tilting. -/
abbrev MultiCenterControlState (N N_ref n_x n_θ : ℕ) : Type :=
  (Fin N → EuclideanSpace ℝ (Fin n_x)) ×
    (Fin N_ref →
      EuclideanSpace ℝ (Fin n_x) × Matrix (Fin n_x) (Fin n_θ) ℝ × SymmMatrixSpace n_θ) ×
    (Fin N → ℝ) × ℝ

private instance instModuleFiniteMatrixFin (m n : ℕ) :
    Module.Finite ℝ (Matrix (Fin m) (Fin n) ℝ) :=
  inferInstanceAs (Module.Finite ℝ (Fin m → Fin n → ℝ))

private instance instModuleFreeMatrixFin (m n : ℕ) :
    Module.Free ℝ (Matrix (Fin m) (Fin n) ℝ) :=
  inferInstanceAs (Module.Free ℝ (Fin m → Fin n → ℝ))

/-- State-space dimension `n_x + n_x * n_θ + n_θ * (n_θ + 1) / 2 + 1` of `FIMControlState`. -/
theorem finrank_fimControlState (n_x n_θ : ℕ) :
    Module.finrank ℝ (FIMControlState n_x n_θ) =
      n_x + n_x * n_θ + n_θ * (n_θ + 1) / 2 + 1 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin,
    Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one,
    Matrix.finrank_symmMatrixSubmodule]; omega

/-- State-space dimension `N * n_x + 1` of `InstControlState`. -/
theorem finrank_instControlState (N n_x : ℕ) :
    Module.finrank ℝ (InstControlState N n_x) = N * n_x + 1 := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self]; simp

/-- State-space dimension `N * n_x + n_x + n_x * n_θ + n_θ * (n_θ + 1) / 2 + N + 1` of
`TiltControlState`. -/
theorem finrank_tiltControlState (N n_x n_θ : ℕ) :
    Module.finrank ℝ (TiltControlState N n_x n_θ) =
      N * n_x + n_x + n_x * n_θ + n_θ * (n_θ + 1) / 2 + N + 1 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_pi_fintype, finrank_euclideanSpace_fin,
    Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one,
    Matrix.finrank_symmMatrixSubmodule, Module.finrank_pi, Fintype.card_fin]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega

/-- State-space dimension
`N * n_x + N_ref * (n_x + n_x * n_θ + n_θ * (n_θ + 1) / 2) + N + 1` of
`MultiCenterControlState`. -/
theorem finrank_multiCenterControlState (N N_ref n_x n_θ : ℕ) :
    Module.finrank ℝ (MultiCenterControlState N N_ref n_x n_θ) =
      N * n_x + N_ref * (n_x + n_x * n_θ + n_θ * (n_θ + 1) / 2) + N + 1 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_pi_fintype, Module.finrank_pi, Fintype.card_fin, Module.finrank_self]
  simp only [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self, mul_one, Matrix.finrank_symmMatrixSubmodule,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring

/-- Linear isomorphism between `MultiCenterControlState N 1 n_x n_θ` and
`TiltControlState N n_x n_θ`. -/
def multiCenterControlStateOneEquiv (N n_x n_θ : ℕ) :
    MultiCenterControlState N 1 n_x n_θ ≃ₗ[ℝ] TiltControlState N n_x n_θ where
  toFun s := (s.1, (s.2.1 0).1, (s.2.1 0).2.1, (s.2.1 0).2.2, s.2.2.1, s.2.2.2)
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  invFun s := (s.1, fun _ ↦ (s.2.1, s.2.2.1, s.2.2.2.1), s.2.2.2.2.1, s.2.2.2.2.2)
  left_inv s := by
    rcases s with ⟨x_p, x_ref, μ, z⟩
    have href : (fun _ : Fin 1 ↦ ((x_ref 0).1, (x_ref 0).2.1, (x_ref 0).2.2)) = x_ref := by
      ext j : 1; fin_cases j; rfl
    simp only [href]
  right_inv _ := by rfl

/-- Dimension coincidence between `MultiCenterControlState N 1 n_x n_θ` and
`TiltControlState N n_x n_θ` at `N_ref = 1`. -/
theorem finrank_multiCenterControlState_one (N n_x n_θ : ℕ) :
    Module.finrank ℝ (MultiCenterControlState N 1 n_x n_θ) =
      Module.finrank ℝ (TiltControlState N n_x n_θ) :=
  (multiCenterControlStateOneEquiv N n_x n_θ).finrank_eq

end WorkloadDimensions

end MultiCenterAndWorkload

/-! ### 4. Controlled Dynamical Benchmark Systems -/

section BenchmarkSystems

private lemma abs_coord_le_norm_euclidean {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |z i| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i

private lemma abs_sub_coord_le_norm {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i - y i| ≤ ‖x - y‖ := abs_coord_le_norm_euclidean (x - y) i

private lemma norm_euclidean2_le {d : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : |d 0| ≤ a) (h1 : |d 1| ≤ b) : ‖d‖ ≤ a + b := by
  have hsq : ‖d‖ ^ 2 ≤ (a + b) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) h0 2, pow_le_pow_left₀ (abs_nonneg _) h1 2,
      mul_nonneg ha hb]
  exact (sq_le_sq₀ (norm_nonneg d) (add_nonneg ha hb)).mp hsq

private lemma norm_euclidean4_le {d : EuclideanSpace ℝ (Fin 4)} {c : ℝ} (hc : 0 ≤ c)
    (h0 : |d 0| ≤ c) (h1 : |d 1| ≤ c) (h2 : |d 2| ≤ c) (h3 : |d 3| ≤ c) : ‖d‖ ≤ 2 * c := by
  have hsq : ‖d‖ ^ 2 ≤ (2 * c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp only [Real.norm_eq_abs]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) h0 2, pow_le_pow_left₀ (abs_nonneg _) h1 2,
      pow_le_pow_left₀ (abs_nonneg _) h2 2, pow_le_pow_left₀ (abs_nonneg _) h3 2]
  exact (sq_le_sq₀ (norm_nonneg d) (by positivity)).mp hsq

private def coordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ where
  toFun v := v i
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  cont := PiLp.continuous_apply 2 _ i

/-! #### Coupled Harmonic Oscillator -/

section HarmonicOscillator

/-- Controlled coupled harmonic oscillator vector field on `ℝ⁴` (`x = (q₁, q₂, v₁, v₂)ᵀ`):
`q₁' = v₁`, `q₂' = v₂`, `v₁' = -0.5 v₁ - θ₁ q₁ + u₀`, `v₂' = -0.5 v₂ - θ₂ q₂ + u₀`. -/
def harmonicOscillatorRHS (x : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 1))
    (θ : EuclideanSpace ℝ (Fin 2)) (_t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 2, x 3, -0.5 * x 2 - θ 0 * x 0 + u 0, -0.5 * x 3 - θ 1 * x 1 + u 0]

/-- Definitional equation for `harmonicOscillatorRHS`. -/
theorem harmonicOscillatorRHS_def (x : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 1))
    (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    harmonicOscillatorRHS x u θ t =
      WithLp.toLp 2
        ![x 2, x 3, -0.5 * x 2 - θ 0 * x 0 + u 0, -0.5 * x 3 - θ 1 * x 1 + u 0] := by rfl

@[simp, grind =] theorem harmonicOscillatorRHS_apply_zero (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 1)) (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    harmonicOscillatorRHS x u θ t 0 = x 2 := by rfl

@[simp, grind =] theorem harmonicOscillatorRHS_apply_one (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 1)) (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    harmonicOscillatorRHS x u θ t 1 = x 3 := by rfl

@[simp, grind =] theorem harmonicOscillatorRHS_apply_two (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 1)) (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    harmonicOscillatorRHS x u θ t 2 = -0.5 * x 2 - θ 0 * x 0 + u 0 := by rfl

@[simp, grind =] theorem harmonicOscillatorRHS_apply_three (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 1)) (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    harmonicOscillatorRHS x u θ t 3 = -0.5 * x 3 - θ 1 * x 1 + u 0 := by rfl

/-- First position sensor `h₁(x) = q₁ = x₀` of the coupled harmonic oscillator. -/
def harmonicSensor1 (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 0

/-- Second position sensor `h₂(x) = q₂ = x₁` of the coupled harmonic oscillator. -/
def harmonicSensor2 (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 1

@[simp, grind =]
theorem harmonicSensor1_apply (x : EuclideanSpace ℝ (Fin 4)) : harmonicSensor1 x = x 0 := by rfl

@[simp, grind =]
theorem harmonicSensor2_apply (x : EuclideanSpace ℝ (Fin 4)) : harmonicSensor2 x = x 1 := by rfl

/-- Benchmark initial state `x(0) = (1, 1, 0, 0)ᵀ` of the coupled harmonic oscillator. -/
def harmonicInitState : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 0, 0]

@[simp, grind =] theorem harmonicInitState_zero : harmonicInitState 0 = 1 := by rfl
@[simp, grind =] theorem harmonicInitState_one : harmonicInitState 1 = 1 := by rfl
@[simp, grind =] theorem harmonicInitState_two : harmonicInitState 2 = 0 := by rfl
@[simp, grind =] theorem harmonicInitState_three : harmonicInitState 3 = 0 := by rfl

/-- Explicit global state-Lipschitz constant `2 * (1 + |θ₀| + |θ₁|)` for
`harmonicOscillatorRHS`. -/
def harmonicLipschitzConst (θ : EuclideanSpace ℝ (Fin 2)) : ℝ := 2 * (1 + |θ 0| + |θ 1|)

/-- Definitional equation for `harmonicLipschitzConst`. -/
theorem harmonicLipschitzConst_def (θ : EuclideanSpace ℝ (Fin 2)) :
    harmonicLipschitzConst θ = 2 * (1 + |θ 0| + |θ 1|) := by rfl

theorem harmonicLipschitzConst_pos (θ : EuclideanSpace ℝ (Fin 2)) :
    0 < harmonicLipschitzConst θ := by rw [harmonicLipschitzConst_def]; positivity

private lemma norm_harmonicOscillatorRHS_sub_le (x y : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 1)) (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖harmonicOscillatorRHS x u θ t - harmonicOscillatorRHS y u θ t‖ ≤
      harmonicLipschitzConst θ * ‖x - y‖ := by
  let C : ℝ := 1 + |θ 0| + |θ 1|
  have h0 := abs_sub_coord_le_norm x y 0
  have h1 := abs_sub_coord_le_norm x y 1
  have h2 := abs_sub_coord_le_norm x y 2
  have h3 := abs_sub_coord_le_norm x y 3
  set d := harmonicOscillatorRHS x u θ t - harmonicOscillatorRHS y u θ t
  have hd0 : |d 0| ≤ C * ‖x - y‖ := by
    change |x 2 - y 2| ≤ C * ‖x - y‖
    nlinarith [abs_nonneg (θ 0), abs_nonneg (θ 1), norm_nonneg (x - y)]
  have hd1 : |d 1| ≤ C * ‖x - y‖ := by
    change |x 3 - y 3| ≤ C * ‖x - y‖
    nlinarith [abs_nonneg (θ 0), abs_nonneg (θ 1), norm_nonneg (x - y)]
  have hd2 : |d 2| ≤ C * ‖x - y‖ := by
    have heq : d 2 = -0.5 * (x 2 - y 2) - θ 0 * (x 0 - y 0) := by
      simp only [d, PiLp.sub_apply, harmonicOscillatorRHS_apply_two]; ring
    rw [heq]
    calc |-0.5 * (x 2 - y 2) - θ 0 * (x 0 - y 0)|
        ≤ |-0.5 * (x 2 - y 2)| + |θ 0 * (x 0 - y 0)| := abs_sub _ _
      _ = 0.5 * |x 2 - y 2| + |θ 0| * |x 0 - y 0| := by
            rw [abs_mul, abs_mul, show |(-0.5 : ℝ)| = 0.5 by norm_num]
      _ ≤ 0.5 * ‖x - y‖ + |θ 0| * ‖x - y‖ := by gcongr
      _ ≤ C * ‖x - y‖ := by nlinarith [abs_nonneg (θ 1), norm_nonneg (x - y)]
  have hd3 : |d 3| ≤ C * ‖x - y‖ := by
    have heq : d 3 = -0.5 * (x 3 - y 3) - θ 1 * (x 1 - y 1) := by
      simp only [d, PiLp.sub_apply, harmonicOscillatorRHS_apply_three]; ring
    rw [heq]
    calc |-0.5 * (x 3 - y 3) - θ 1 * (x 1 - y 1)|
        ≤ |-0.5 * (x 3 - y 3)| + |θ 1 * (x 1 - y 1)| := abs_sub _ _
      _ = 0.5 * |x 3 - y 3| + |θ 1| * |x 1 - y 1| := by
            rw [abs_mul, abs_mul, show |(-0.5 : ℝ)| = 0.5 by norm_num]
      _ ≤ 0.5 * ‖x - y‖ + |θ 1| * ‖x - y‖ := by gcongr
      _ ≤ C * ‖x - y‖ := by nlinarith [abs_nonneg (θ 0), norm_nonneg (x - y)]
  simpa only [harmonicLipschitzConst_def, mul_assoc] using
    norm_euclidean4_le (by positivity : 0 ≤ C * ‖x - y‖) hd0 hd1 hd2 hd3

/-- Global $L^1$-Carathéodory-Lipschitz regularity of `harmonicOscillatorRHS` on `[0, T]` for any
`0 ≤ T`, parameter `θ`, and measurable bounded control `u` (`‖u t‖ ≤ M` on `[0, T]`). -/
theorem isCaratheodoryLipschitzOn_harmonicOscillatorRHS {T M : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 1)} (θ : EuclideanSpace ℝ (Fin 2))
    (hT : 0 ≤ T) (hu_meas : Measurable u) (hu_bnd : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t x ↦ harmonicOscillatorRHS x (u t) θ t) 0 T
      (fun _ ↦ harmonicLipschitzConst θ) := by
  have hcont_u (x : EuclideanSpace ℝ (Fin 4)) :
      Continuous (fun w : EuclideanSpace ℝ (Fin 1) ↦ harmonicOscillatorRHS x w θ 0) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · change Continuous fun w : EuclideanSpace ℝ (Fin 1) ↦ -0.5 * x 2 - θ 0 * x 0 + w 0
      exact continuous_const.add (PiLp.continuous_apply 2 _ 0)
    · change Continuous fun w : EuclideanSpace ℝ (Fin 1) ↦ -0.5 * x 3 - θ 1 * x 1 + w 0
      exact continuous_const.add (PiLp.continuous_apply 2 _ 0)
  have hmeas_x (x : EuclideanSpace ℝ (Fin 4)) :
      Measurable (fun t ↦ harmonicOscillatorRHS x (u t) θ t) :=
    (hcont_u x).measurable.comp hu_meas
  have hint0 : IntegrableOn (fun t ↦ harmonicOscillatorRHS 0 (u t) θ t) (Icc 0 T) := by
    refine (integrableOn_const (C := 2 * max M 0) (hs := measure_Icc_lt_top.ne)).mono'
      (hmeas_x 0).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hu0 : |u t 0| ≤ max M 0 :=
      (abs_coord_le_norm_euclidean (u t) 0).trans ((hu_bnd t ht).trans (le_max_left M 0))
    exact norm_euclidean4_le (le_max_right M 0)
      (by simp) (by simp) (by simpa using hu0) (by simpa using hu0)
  exact ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ (harmonicLipschitzConst_pos θ).le,
    fun x ↦ (hmeas_x x).aestronglyMeasurable, hint0,
    Eventually.of_forall fun t x y ↦ norm_harmonicOscillatorRHS_sub_le x y (u t) θ t⟩

/-- Specialization of `isCaratheodoryLipschitzOn_harmonicOscillatorRHS` to controls taking values
in `[0, 1]` on `[0, T]` (including the `[0, 10]` benchmark horizon). -/
theorem isCaratheodoryLipschitzOn_harmonicOscillatorRHS_unitControl {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 1)} (θ : EuclideanSpace ℝ (Fin 2))
    (hT : 0 ≤ T) (hu_meas : Measurable u) (hu_unit : ∀ t ∈ Icc 0 T, u t 0 ∈ Icc (0 : ℝ) 1) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t x ↦ harmonicOscillatorRHS x (u t) θ t) 0 T
      (fun _ ↦ harmonicLipschitzConst θ) := by
  refine isCaratheodoryLipschitzOn_harmonicOscillatorRHS (M := 1) θ hT hu_meas fun t ht ↦ ?_
  have h01 := hu_unit t ht
  have hsq : ‖u t‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, abs_of_nonneg h01.1]
    nlinarith [h01.1, h01.2]
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq

end HarmonicOscillator

/-! #### Controlled Lotka--Volterra System -/

section LotkaVolterra

/-- Controlled Lotka--Volterra vector field on `ℝ²` (`x = (x₁, x₂)ᵀ`):
`x₁' = x₁ - θ₁ x₁ x₂ - 0.4 u₀ x₁`, `x₂' = -x₂ + θ₂ x₁ x₂ - 0.2 u₀ x₂`. -/
def lotkaVolterraRHS (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (θ : EuclideanSpace ℝ (Fin 2)) (_t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![x 0 - θ 0 * x 0 * x 1 - 0.4 * u 0 * x 0, -x 1 + θ 1 * x 0 * x 1 - 0.2 * u 0 * x 1]

/-- Definitional equation for `lotkaVolterraRHS`. -/
theorem lotkaVolterraRHS_def (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    lotkaVolterraRHS x u θ t =
      WithLp.toLp 2 ![x 0 - θ 0 * x 0 * x 1 - 0.4 * u 0 * x 0,
        -x 1 + θ 1 * x 0 * x 1 - 0.2 * u 0 * x 1] := by rfl

@[simp, grind =] theorem lotkaVolterraRHS_apply_zero (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    lotkaVolterraRHS x u θ t 0 = x 0 - θ 0 * x 0 * x 1 - 0.4 * u 0 * x 0 := by rfl

@[simp, grind =] theorem lotkaVolterraRHS_apply_one (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    lotkaVolterraRHS x u θ t 1 = -x 1 + θ 1 * x 0 * x 1 - 0.2 * u 0 * x 1 := by rfl

/-- First species population sensor `h₁(x) = x₁ = x₀` of the Lotka--Volterra system. -/
def lotkaVolterraSensor1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0

/-- Second species population sensor `h₂(x) = x₂ = x₁` of the Lotka--Volterra system. -/
def lotkaVolterraSensor2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 1

@[simp, grind =] theorem lotkaVolterraSensor1_apply (x : EuclideanSpace ℝ (Fin 2)) :
    lotkaVolterraSensor1 x = x 0 := by rfl

@[simp, grind =] theorem lotkaVolterraSensor2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    lotkaVolterraSensor2 x = x 1 := by rfl

/-- Benchmark initial population state `x(0) = (0.5, 0.7)ᵀ` of the Lotka--Volterra system. -/
def lotkaVolterraInitState : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.5, 0.7]

@[simp, grind =] theorem lotkaVolterraInitState_zero : lotkaVolterraInitState 0 = 0.5 := by rfl
@[simp, grind =] theorem lotkaVolterraInitState_one : lotkaVolterraInitState 1 = 0.7 := by rfl

private def truncExp (R r : ℝ) : ℝ := Real.exp (min r R)

private lemma truncExp_pos (R r : ℝ) : 0 < truncExp R r := Real.exp_pos _

private lemma truncExp_of_le {R r : ℝ} (hr : r ≤ R) : truncExp R r = Real.exp r := by
  rw [truncExp, min_eq_left hr]

private lemma abs_truncExp_sub_le (R r₁ r₂ : ℝ) :
    |truncExp R r₁ - truncExp R r₂| ≤ Real.exp R * |r₁ - r₂| := by
  wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
  · simpa only [abs_sub_comm] using this r₂ r₁ (le_of_not_ge hle)
  set a := min r₁ R; set b := min r₂ R
  have hab : a ≤ b := min_le_min_right R hle
  have hbR : b ≤ R := min_le_right r₂ R
  have hba_le : b - a ≤ r₂ - r₁ := by
    by_cases h1 : r₁ ≤ R <;> by_cases h2 : r₂ ≤ R
    · simp [a, b, min_eq_left h1, min_eq_left h2]
    · simp only [a, b, min_eq_left h1, min_eq_right (le_of_not_ge h2)]; linarith
    · linarith
    · simp only [a, b, min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)]; linarith
  rw [truncExp, truncExp, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hexp_neg : 1 - Real.exp (a - b) ≤ b - a := by
    have h := Real.one_sub_le_exp_neg (b - a)
    rw [show -(b - a) = a - b by ring] at h; linarith
  calc Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    _ ≤ Real.exp R * (b - a) := mul_le_mul (Real.exp_le_exp.mpr hbR) hexp_neg
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hab))) (Real.exp_nonneg R)
    _ ≤ Real.exp R * (r₂ - r₁) := mul_le_mul_of_nonneg_left hba_le (Real.exp_nonneg R)

private def lvTruncLogRHS (R : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 1))
    (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![1 - θ 0 * truncExp R (q 1) - 0.4 * u t 0, -1 + θ 1 * truncExp R (q 0) - 0.2 * u t 0]

private lemma isCaratheodoryLipschitzOn_lvTruncLogRHS {T R : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 1)} {θ : EuclideanSpace ℝ (Fin 2)}
    (hT : 0 ≤ T) (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) (hu_meas : Measurable u)
    (hu_bnd : ∀ t ∈ Icc 0 T, u t 0 ∈ Icc (0 : ℝ) 1) :
    ODE.IsCaratheodoryLipschitzOn (lvTruncLogRHS R u θ) 0 T
      (fun _ ↦ (θ 0 + θ 1) * Real.exp R) := by
  let L : ℝ := (θ 0 + θ 1) * Real.exp R
  have hL_pos : 0 < L := mul_pos (add_pos hθ0 hθ1) (Real.exp_pos R)
  have hmeas_q (q : EuclideanSpace ℝ (Fin 2)) : Measurable (fun t ↦ lvTruncLogRHS R u θ t q) := by
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2
          ![1 - θ 0 * truncExp R (q 1) - 0.4 * w 0, -1 + θ 1 * truncExp R (q 0) - 0.2 * w 0]) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · change Continuous fun w : EuclideanSpace ℝ (Fin 1) ↦
          1 - θ 0 * truncExp R (q 1) - 0.4 * w 0
        exact continuous_const.sub (continuous_const.mul (PiLp.continuous_apply 2 _ 0))
      · change Continuous fun w : EuclideanSpace ℝ (Fin 1) ↦
          -1 + θ 1 * truncExp R (q 0) - 0.2 * w 0
        exact continuous_const.sub (continuous_const.mul (PiLp.continuous_apply 2 _ 0))
    exact hcont.measurable.comp hu_meas
  have hint0 : IntegrableOn (fun t ↦ lvTruncLogRHS R u θ t 0) (Icc 0 T) := by
    refine (integrableOn_const (C := 2 * (2 + L)) (hs := measure_Icc_lt_top.ne)).mono'
      (hmeas_q 0).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hu01 := hu_bnd t ht
    have hψ0 : truncExp R 0 ≤ Real.exp R := Real.exp_le_exp.mpr (min_le_right 0 R)
    have hc0 : |lvTruncLogRHS R u θ t 0 0| ≤ 2 + L := by
      change |1 - θ 0 * truncExp R 0 - 0.4 * u t 0| ≤ 2 + L
      have hnonneg : 0 ≤ θ 0 * truncExp R 0 := mul_nonneg hθ0.le (truncExp_pos R 0).le
      have hle : θ 0 * truncExp R 0 ≤ L :=
        (mul_le_mul_of_nonneg_left hψ0 hθ0.le).trans (by dsimp only [L]; nlinarith [Real.exp_pos R])
      rw [abs_le]; exact ⟨by linarith [hu01.1, hu01.2], by linarith [hu01.1, hu01.2]⟩
    have hc1 : |lvTruncLogRHS R u θ t 0 1| ≤ 2 + L := by
      change |-1 + θ 1 * truncExp R 0 - 0.2 * u t 0| ≤ 2 + L
      have hnonneg : 0 ≤ θ 1 * truncExp R 0 := mul_nonneg hθ1.le (truncExp_pos R 0).le
      have hle : θ 1 * truncExp R 0 ≤ L :=
        (mul_le_mul_of_nonneg_left hψ0 hθ1.le).trans (by dsimp only [L]; nlinarith [Real.exp_pos R])
      rw [abs_le]; exact ⟨by linarith [hu01.1, hu01.2], by linarith [hu01.1, hu01.2]⟩
    simpa only [two_mul] using norm_euclidean2_le (by positivity) (by positivity) hc0 hc1
  refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hL_pos.le,
    fun q ↦ (hmeas_q q).aestronglyMeasurable, hint0,
    Eventually.of_forall fun t q₁ q₂ ↦ ?_⟩
  set d := lvTruncLogRHS R u θ t q₁ - lvTruncLogRHS R u θ t q₂
  have hd0 : |d 0| ≤ θ 0 * Real.exp R * ‖q₁ - q₂‖ := by
    have heq : d 0 = -(θ 0 * (truncExp R (q₁ 1) - truncExp R (q₂ 1))) := by
      simp only [d, PiLp.sub_apply, lvTruncLogRHS, Matrix.cons_val_zero]; ring
    rw [heq, abs_neg, abs_mul, abs_of_pos hθ0, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((abs_truncExp_sub_le R (q₁ 1) (q₂ 1)).trans
        (mul_le_mul_of_nonneg_left (abs_coord_le_norm_euclidean (q₁ - q₂) 1) (Real.exp_nonneg R)))
      hθ0.le
  have hd1 : |d 1| ≤ θ 1 * Real.exp R * ‖q₁ - q₂‖ := by
    have heq : d 1 = θ 1 * (truncExp R (q₁ 0) - truncExp R (q₂ 0)) := by
      simp only [d, PiLp.sub_apply, lvTruncLogRHS, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    rw [heq, abs_mul, abs_of_pos hθ1, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((abs_truncExp_sub_le R (q₁ 0) (q₂ 0)).trans
        (mul_le_mul_of_nonneg_left (abs_coord_le_norm_euclidean (q₁ - q₂) 0) (Real.exp_nonneg R)))
      hθ1.le
  have hsum : θ 0 * Real.exp R * ‖q₁ - q₂‖ + θ 1 * Real.exp R * ‖q₁ - q₂‖ = L * ‖q₁ - q₂‖ := by
    dsimp only [L]; ring
  rw [← hsum]; exact norm_euclidean2_le (by positivity) (by positivity) hd0 hd1

private lemma norm_lotkaVolterraRHS_sub_le_on_ball {B : ℝ} (hB : 0 ≤ B)
    {y z : EuclideanSpace ℝ (Fin 2)} {u : EuclideanSpace ℝ (Fin 1)}
    (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (hy : ‖y‖ ≤ B) (hz : ‖z‖ ≤ B) (hu : u 0 ∈ Icc (0 : ℝ) 1) :
    ‖lotkaVolterraRHS y u θ t - lotkaVolterraRHS z u θ t‖ ≤
      (4 + 4 * (|θ 0| + |θ 1|) * B) * ‖y - z‖ := by
  let K : ℝ := 2 + 2 * (|θ 0| + |θ 1|) * B
  have hy1 : |y 1| ≤ B := (abs_coord_le_norm_euclidean y 1).trans hy
  have hz0 : |z 0| ≤ B := (abs_coord_le_norm_euclidean z 0).trans hz
  have hd0_diff := abs_sub_coord_le_norm y z 0
  have hd1_diff := abs_sub_coord_le_norm y z 1
  have hprod : |y 0 * y 1 - z 0 * z 1| ≤ 2 * B * ‖y - z‖ := by
    calc |y 0 * y 1 - z 0 * z 1|
        = |(y 0 - z 0) * y 1 + z 0 * (y 1 - z 1)| := by ring_nf
      _ ≤ |(y 0 - z 0) * y 1| + |z 0 * (y 1 - z 1)| := abs_add_le _ _
      _ = |y 0 - z 0| * |y 1| + |z 0| * |y 1 - z 1| := by rw [abs_mul, abs_mul]
      _ ≤ ‖y - z‖ * B + B * ‖y - z‖ := by gcongr
      _ = 2 * B * ‖y - z‖ := by ring
  set d := lotkaVolterraRHS y u θ t - lotkaVolterraRHS z u θ t
  have hc0 : |d 0| ≤ K * ‖y - z‖ := by
    have heq : d 0 = (1 - 0.4 * u 0) * (y 0 - z 0) - θ 0 * (y 0 * y 1 - z 0 * z 1) := by
      simp only [d, PiLp.sub_apply, lotkaVolterraRHS_apply_zero]; ring
    have hu_abs : |1 - 0.4 * u 0| ≤ 2 := by
      rw [abs_le]; exact ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
    have hrem : 0 ≤ 2 * |θ 1| * B * ‖y - z‖ := by positivity
    have hK0 : 2 * ‖y - z‖ + |θ 0| * (2 * B * ‖y - z‖) ≤ K * ‖y - z‖ := by
      have hexp : K * ‖y - z‖ =
          2 * ‖y - z‖ + |θ 0| * (2 * B * ‖y - z‖) + 2 * |θ 1| * B * ‖y - z‖ := by
        dsimp only [K]; ring
      linarith
    rw [heq]
    calc |(1 - 0.4 * u 0) * (y 0 - z 0) - θ 0 * (y 0 * y 1 - z 0 * z 1)|
        ≤ |(1 - 0.4 * u 0) * (y 0 - z 0)| + |θ 0 * (y 0 * y 1 - z 0 * z 1)| := abs_sub _ _
      _ = |1 - 0.4 * u 0| * |y 0 - z 0| + |θ 0| * |y 0 * y 1 - z 0 * z 1| := by
            rw [abs_mul, abs_mul]
      _ ≤ 2 * ‖y - z‖ + |θ 0| * (2 * B * ‖y - z‖) := by gcongr
      _ ≤ K * ‖y - z‖ := hK0
  have hc1 : |d 1| ≤ K * ‖y - z‖ := by
    have heq : d 1 = (-1 - 0.2 * u 0) * (y 1 - z 1) + θ 1 * (y 0 * y 1 - z 0 * z 1) := by
      simp only [d, PiLp.sub_apply, lotkaVolterraRHS_apply_one]; ring
    have hu_abs : |-1 - 0.2 * u 0| ≤ 2 := by
      rw [abs_le]; exact ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
    have hrem : 0 ≤ 2 * |θ 0| * B * ‖y - z‖ := by positivity
    have hK1 : 2 * ‖y - z‖ + |θ 1| * (2 * B * ‖y - z‖) ≤ K * ‖y - z‖ := by
      have hexp : K * ‖y - z‖ =
          2 * ‖y - z‖ + |θ 1| * (2 * B * ‖y - z‖) + 2 * |θ 0| * B * ‖y - z‖ := by
        dsimp only [K]; ring
      linarith
    rw [heq]
    calc |(-1 - 0.2 * u 0) * (y 1 - z 1) + θ 1 * (y 0 * y 1 - z 0 * z 1)|
        ≤ |(-1 - 0.2 * u 0) * (y 1 - z 1)| + |θ 1 * (y 0 * y 1 - z 0 * z 1)| := abs_add_le _ _
      _ = |-1 - 0.2 * u 0| * |y 1 - z 1| + |θ 1| * |y 0 * y 1 - z 0 * z 1| := by
            rw [abs_mul, abs_mul]
      _ ≤ 2 * ‖y - z‖ + |θ 1| * (2 * B * ‖y - z‖) := by gcongr
      _ ≤ K * ‖y - z‖ := hK1
  have h2K : K * ‖y - z‖ + K * ‖y - z‖ = (4 + 4 * (|θ 0| + |θ 1|) * B) * ‖y - z‖ := by
    dsimp only [K]; ring
  rw [← h2K]; exact norm_euclidean2_le (by positivity) (by positivity) hc0 hc1

/-- Global existence, uniqueness, absolute continuity, integral-equation characterization,
almost-everywhere differentiability, and strict positivity on `[0, T]` for the controlled
Lotka--Volterra system with positive initial populations `x₀ 0 > 0, x₀ 1 > 0`, positive
interaction rates `θ 0 > 0, θ 1 > 0`, and measurable control `u t 0 ∈ [0, 1]`. -/
theorem existsUnique_lotkaVolterra_pos_solution {T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    {θ : EuclideanSpace ℝ (Fin 2)}
    (hT : 0 ≤ T) (hx₀0 : 0 < x₀ 0) (hx₀1 : 0 < x₀ 1)
    (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) (hu_meas : Measurable u)
    (hu_bnd : ∀ t ∈ Icc 0 T, u t 0 ∈ Icc (0 : ℝ) 1) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      x 0 = x₀ ∧
      ContinuousOn x (Icc 0 T) ∧
      AbsolutelyContinuousOnInterval x 0 T ∧
      (∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, lotkaVolterraRHS (x s) (u s) θ s) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (lotkaVolterraRHS (x t) (u t) θ t) t) ∧
      (∀ t ∈ Icc 0 T, 0 < x t 0 ∧ 0 < x t 1) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 2), ContinuousOn y (Icc 0 T) →
        (∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in (0 : ℝ)..t, lotkaVolterraRHS (y s) (u s) θ s) →
        EqOn y x (Icc 0 T) := by
  let M₁ : ℝ := Real.log (x₀ 0) + T
  let R_max : ℝ := max M₁ (Real.log (x₀ 1) + T * θ 1 * Real.exp M₁) + 1
  let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.log (x₀ 0), Real.log (x₀ 1)]
  have hg := isCaratheodoryLipschitzOn_lvTruncLogRHS (R := R_max) hT hθ0 hθ1 hu_meas hu_bnd
  let q : ℝ → EuclideanSpace ℝ (Fin 2) := hg.forwardSol q₀
  have hq_init : q 0 = q₀ := hg.forwardSol_initial q₀
  have hq_cont : ContinuousOn q (Icc 0 T) := hg.continuousOn_forwardSol q₀
  have hq_ac : AbsolutelyContinuousOnInterval q 0 T :=
    hg.absolutelyContinuousOnInterval_forwardSol q₀
  have hq_int : IntegrableOn (fun s ↦ lvTruncLogRHS R_max u θ s (q s)) (Icc 0 T) :=
    hg.integrableOn_comp hq_cont
  have hq_sol : ∀ t ∈ Icc 0 T, q t = q₀ + ∫ s in (0 : ℝ)..t, lvTruncLogRHS R_max u θ s (q s) :=
    hg.forwardSol_eq_add_intervalIntegral q₀
  have hq_coord (i : Fin 2) {t : ℝ} (ht : t ∈ Icc 0 T) :
      IntervalIntegrable (fun s ↦ lvTruncLogRHS R_max u θ s (q s) i) volume 0 t ∧
        q t i = q₀ i + ∫ s in (0 : ℝ)..t, lvTruncLogRHS R_max u θ s (q s) i := by
    have hint_t : IntervalIntegrable (fun s ↦ lvTruncLogRHS R_max u θ s (q s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hq_int.mono_set (Icc_subset_Icc_right ht.2))
    have hproj := ((coordCLM i).intervalIntegral_comp_comm hint_t).symm
    have h := congrArg (coordCLM i) (hq_sol t ht)
    rw [map_add, hproj] at h
    exact ⟨intervalIntegrable_iff.mpr ((coordCLM i).integrable_comp hint_t.def'), h⟩
  have hq0_le : ∀ t ∈ Icc 0 T, q t 0 ≤ M₁ := by
    intro t ht
    obtain ⟨hint0, hqt0⟩ := hq_coord 0 ht
    have hle1 : (∫ s in (0 : ℝ)..t, lvTruncLogRHS R_max u θ s (q s) 0) ≤
        ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on ht.1 hint0 intervalIntegrable_const fun s hs ↦ ?_
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      change 1 - θ 0 * truncExp R_max (q s 1) - 0.4 * u s 0 ≤ 1
      linarith [mul_pos hθ0 (truncExp_pos R_max (q s 1)), (hu_bnd s hsT).1]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle1
    dsimp only [M₁]; linarith [hqt0, ht.2, show q₀ 0 = Real.log (x₀ 0) from rfl]
  have hq0_R : ∀ t ∈ Icc 0 T, q t 0 ≤ R_max := fun t ht ↦
    (hq0_le t ht).trans ((le_max_left _ _).trans (by linarith))
  have hq1_R : ∀ t ∈ Icc 0 T, q t 1 ≤ R_max := by
    intro t ht
    obtain ⟨hint1, hqt1⟩ := hq_coord 1 ht
    have hle2 : (∫ s in (0 : ℝ)..t, lvTruncLogRHS R_max u θ s (q s) 1) ≤
        ∫ _ in (0 : ℝ)..t, (θ 1 * Real.exp M₁) := by
      refine intervalIntegral.integral_mono_on ht.1 hint1 intervalIntegrable_const fun s hs ↦ ?_
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hψs : truncExp R_max (q s 0) ≤ Real.exp M₁ := by
        rw [truncExp_of_le (hq0_R s hsT)]; exact Real.exp_le_exp.mpr (hq0_le s hsT)
      change -1 + θ 1 * truncExp R_max (q s 0) - 0.2 * u s 0 ≤ θ 1 * Real.exp M₁
      linarith [mul_le_mul_of_nonneg_left hψs hθ1.le, (hu_bnd s hsT).1]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle2
    have htT : t * (θ 1 * Real.exp M₁) ≤ T * θ 1 * Real.exp M₁ := by
      nlinarith [ht.2, mul_nonneg hθ1.le (Real.exp_nonneg M₁)]
    have hmax : Real.log (x₀ 1) + T * θ 1 * Real.exp M₁ ≤ R_max :=
      (le_max_right _ _).trans (by linarith)
    linarith [hqt1, show q₀ 1 = Real.log (x₀ 1) from rfl]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he00 : e₀ 0 = 1 := by simp [e₀]
  have he01 : e₀ 1 = 0 := by simp [e₀]
  have he10 : e₁ 0 = 0 := by simp [e₁]
  have he11 : e₁ 1 = 1 := by simp [e₁]
  let x : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ Real.exp (q t 0) • e₀ + Real.exp (q t 1) • e₁
  have hx_apply0 (t : ℝ) : x t 0 = Real.exp (q t 0) := by simp [x, he00, he10]
  have hx_apply1 (t : ℝ) : x t 1 = Real.exp (q t 1) := by simp [x, he01, he11]
  have hx_init : x 0 = x₀ := by
    ext i; fin_cases i
    · simp [hx_apply0, hq_init, q₀, Real.exp_log hx₀0]
    · simp [hx_apply1, hq_init, q₀, Real.exp_log hx₀1]
  have hq0_ac : AbsolutelyContinuousOnInterval (fun t ↦ q t 0) 0 T :=
    hq_ac.comp_of_contDiffAt (φ := coordCLM 0) fun _ _ ↦ (coordCLM 0).contDiff.contDiffAt
  have hq1_ac : AbsolutelyContinuousOnInterval (fun t ↦ q t 1) 0 T :=
    hq_ac.comp_of_contDiffAt (φ := coordCLM 1) fun _ _ ↦ (coordCLM 1).contDiff.contDiffAt
  have hx0_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (q t 0) • e₀) 0 T :=
    (hq0_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt).comp_of_contDiffAt
      (φ := fun r : ℝ ↦ r • e₀) fun _ _ ↦ (contDiff_id.smul contDiff_const).contDiffAt
  have hx1_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (q t 1) • e₁) 0 T :=
    (hq1_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt).comp_of_contDiffAt
      (φ := fun r : ℝ ↦ r • e₁) fun _ _ ↦ (contDiff_id.smul contDiff_const).contDiffAt
  have hx_ac : AbsolutelyContinuousOnInterval x 0 T := hx0_ac.add hx1_ac
  have hx_cont : ContinuousOn x (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using hx_ac.continuousOn
  have hx_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt x (lotkaVolterraRHS (x t) (u t) θ t) t := by
    filter_upwards [hg.ae_hasDerivAt_forwardSol q₀, ae_restrict_mem measurableSet_Icc]
      with t hqt ht
    have hqt0 : HasDerivAt (fun s ↦ q s 0) (lvTruncLogRHS R_max u θ t (q t) 0) t :=
      (coordCLM (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hqt
    have hqt1 : HasDerivAt (fun s ↦ q s 1) (lvTruncLogRHS R_max u θ t (q t) 1) t :=
      (coordCLM (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hqt
    refine ((hqt0.exp.smul_const e₀).add (hqt1.exp.smul_const e₁)).congr_deriv ?_
    ext i; fin_cases i
    · change ((Real.exp (q t 0) * lvTruncLogRHS R_max u θ t (q t) 0) • e₀ +
          (Real.exp (q t 1) * lvTruncLogRHS R_max u θ t (q t) 1) • e₁) 0 =
        lotkaVolterraRHS (x t) (u t) θ t 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he00, he10, lvTruncLogRHS,
        Matrix.cons_val_zero, truncExp_of_le (hq1_R t ht), lotkaVolterraRHS_apply_zero,
        hx_apply0, hx_apply1]; ring
    · change ((Real.exp (q t 0) * lvTruncLogRHS R_max u θ t (q t) 0) • e₀ +
          (Real.exp (q t 1) * lvTruncLogRHS R_max u θ t (q t) 1) • e₁) 1 =
        lotkaVolterraRHS (x t) (u t) θ t 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he01, he11, lvTruncLogRHS,
        Matrix.cons_val_one, Matrix.cons_val_zero, truncExp_of_le (hq0_R t ht),
        lotkaVolterraRHS_apply_one, hx_apply0, hx_apply1]; ring
  have hrhs_int_of_cont : ∀ z : ℝ → EuclideanSpace ℝ (Fin 2), ContinuousOn z (Icc 0 T) →
      IntegrableOn (fun s ↦ lotkaVolterraRHS (z s) (u s) θ s) (Icc 0 T) := by
    intro z hz
    obtain ⟨Bz, hBz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
    let B : ℝ := max Bz 0
    have hp0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_fst
    have hp1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦ p.1 1 :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_fst
    have hu0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_snd
    have hcont_lv : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
        lotkaVolterraRHS p.1 p.2 θ 0) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · change Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
          p.1 0 - θ 0 * p.1 0 * p.1 1 - 0.4 * p.2 0 * p.1 0
        exact (hp0.sub ((continuous_const.mul hp0).mul hp1)).sub
          ((continuous_const.mul hu0).mul hp0)
      · change Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
          -p.1 1 + θ 1 * p.1 0 * p.1 1 - 0.2 * p.2 0 * p.1 1
        exact (hp1.neg.add ((continuous_const.mul hp0).mul hp1)).sub
          ((continuous_const.mul hu0).mul hp1)
    have haesm : AEStronglyMeasurable (fun s ↦ lotkaVolterraRHS (z s) (u s) θ s)
        (volume.restrict (Icc 0 T)) :=
      hcont_lv.comp_aestronglyMeasurable
        ((hz.aestronglyMeasurable measurableSet_Icc).prodMk hu_meas.aestronglyMeasurable)
    refine (integrableOn_const (C := (4 + 4 * (|θ 0| + |θ 1|) * B) * B)
      (hs := measure_Icc_lt_top.ne)).mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hzs : ‖z s‖ ≤ B := (hBz s hs).trans (le_max_left Bz 0)
    have h0 : lotkaVolterraRHS 0 (u s) θ s = 0 := by ext i; fin_cases i <;> simp [lotkaVolterraRHS]
    have hb := norm_lotkaVolterraRHS_sub_le_on_ball (z := 0) (le_max_right Bz 0) θ s hzs
      (by simp) (hu_bnd s hs)
    rw [h0, sub_zero, sub_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hzs (by positivity))
  have hx_sol : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, lotkaVolterraRHS (x s) (u s) θ s := by
    simpa only [hx_init] using
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
        (hrhs_int_of_cont x hx_cont)).mp ⟨hx_ac, hx_deriv⟩
  have hx_pos : ∀ t ∈ Icc 0 T, 0 < x t 0 ∧ 0 < x t 1 := fun t _ ↦ by
    rw [hx_apply0, hx_apply1]; exact ⟨Real.exp_pos _, Real.exp_pos _⟩
  refine ⟨x, hx_init, hx_cont, hx_ac, hx_sol, hx_deriv, hx_pos, ?_⟩
  intro y hy_cont hy_sol t ht
  obtain ⟨By, hBy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  obtain ⟨Bx, hBx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  let B : ℝ := max (max By Bx) 0
  have hB0 : 0 ≤ B := le_max_right _ 0
  let K : ℝ := 4 + 4 * (|θ 0| + |θ 1|) * B
  have hK0 : 0 ≤ K := by positivity
  have hy_int := hrhs_int_of_cont y hy_cont
  have hx_int := hrhs_int_of_cont x hx_cont
  have hnorm_cont : ContinuousOn (fun s ↦ ‖y s - x s‖) (Icc 0 T) := (hy_cont.sub hx_cont).norm
  have hgron : ∀ r ∈ Icc 0 T, ‖y r - x r‖ ≤ 0 + ∫ s in (0 : ℝ)..r, K * ‖y s - x s‖ := by
    intro r hr
    have hy_iv : IntervalIntegrable (fun s ↦ lotkaVolterraRHS (y s) (u s) θ s) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hy_int.mono_set (Icc_subset_Icc_right hr.2))
    have hx_iv : IntervalIntegrable (fun s ↦ lotkaVolterraRHS (x s) (u s) θ s) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hx_int.mono_set (Icc_subset_Icc_right hr.2))
    have hdom_iv : IntervalIntegrable (fun s ↦ K * ‖y s - x s‖) volume 0 r :=
      ((hnorm_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1).const_mul K
    have hdiff : y r - x r =
        ∫ s in (0 : ℝ)..r, (lotkaVolterraRHS (y s) (u s) θ s -
          lotkaVolterraRHS (x s) (u s) θ s) := by
      rw [hy_sol r hr, hx_sol r hr, add_sub_add_left_eq_sub,
        intervalIntegral.integral_sub hy_iv hx_iv]
    rw [zero_add, hdiff]
    refine intervalIntegral.norm_integral_le_of_norm_le hr.1 ?_ hdom_iv
    filter_upwards with s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans hr.2⟩
    have hys : ‖y s‖ ≤ B := (hBy s hsT).trans ((le_max_left By Bx).trans (le_max_left _ 0))
    have hxs : ‖x s‖ ≤ B := (hBx s hsT).trans ((le_max_right By Bx).trans (le_max_left _ 0))
    exact norm_lotkaVolterraRHS_sub_le_on_ball hB0 θ s hys hxs (hu_bnd s hsT)
  have hzero := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hnorm_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hK0) hgron t ht
  rw [zero_mul] at hzero
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

/-- Concrete instantiation of `existsUnique_lotkaVolterra_pos_solution` on the benchmark horizon
`[0, 12]` with initial population `lotkaVolterraInitState = (0.5, 0.7)ᵀ`. -/
theorem existsUnique_lotkaVolterra_benchmark_horizon
    {u : ℝ → EuclideanSpace ℝ (Fin 1)} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) (hu_meas : Measurable u)
    (hu_bnd : ∀ t ∈ Icc (0 : ℝ) 12, u t 0 ∈ Icc (0 : ℝ) 1) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      x 0 = lotkaVolterraInitState ∧
      ContinuousOn x (Icc 0 12) ∧
      (∀ t ∈ Icc 0 12,
        x t = lotkaVolterraInitState + ∫ s in (0 : ℝ)..t, lotkaVolterraRHS (x s) (u s) θ s) ∧
      (∀ t ∈ Icc 0 12, 0 < x t 0 ∧ 0 < x t 1) := by
  obtain ⟨x, hx0, hx_cont, _, hx_sol, _, hx_pos, _⟩ :=
    existsUnique_lotkaVolterra_pos_solution (T := 12) (x₀ := lotkaVolterraInitState)
      (by norm_num) (by simp; norm_num) (by simp; norm_num) hθ0 hθ1 hu_meas hu_bnd
  exact ⟨x, hx0, hx_cont, hx_sol, hx_pos⟩

end LotkaVolterra

end BenchmarkSystems

end Papers.arxiv_2603_26431
