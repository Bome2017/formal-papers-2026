module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Habbershaw, John Harlim, Senwei Liang,
   "Learning Closure of Dynamical Systems with Kernel Ridge Regression", arXiv:2610.02564,
   https://arxiv.org/abs/2610.02564. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.ModelReduction.Pod
public import PaperLib.NumericalAnalysis.TimeIntegration.DIRKTableaus
public import Papers.arxiv_2610_02564.KRRAndDM
public import Papers.arxiv_2610_02564.KineticBGK

/-!
# Finite-Volume Kinetic Moment Closures, IMEX-RK2, and Benchmark Metrics

Formalization of the finite-volume upwind kinetic flux, macroscopic Rusanov flux discrepancy,
Pareschi–Russo IMEX-RK2 solver and hybrid rollout conservation, global PCA–KRR and spatially
local KRR closure models, periodic initial conditions, and normalized L2 evaluation metrics from
Section "Application to a kinetic closure problem" and Appendix "Kinetic solver, datasets, and
experimental protocol" of Evan Habbershaw, John Harlim, and Senwei Liang, *Learning Closure of
Dynamical Systems with Kernel Ridge Regression* (`arXiv:2610.02564`), in Lean with standard
axioms.

## Main declarations

* Kinetic upwind, macroscopic Rusanov, IMEX-RK2, and hybrid rollout (`eq:kinetic_distribution_flux`–
  `eq:kinetic_hybrid_rollout`, `app:kinetic_solver`):
  `velPos`, `velNeg`, `kinDistFlux`, `kinMomentInterfaceFlux`, `kinReconstructLeft`,
  `kinReconstructRight`, `kinReconstruct_nonneg`, `rusanovWaveSpeed`, `macRusanovFlux`,
  `kinMomentInterfaceFlux_ne_macRusanovFlux`, `prImex2ImplicitTableau`, `imexRK2Tableau`,
  `stageWeightedFlux`, `rEff`, `correctedFlux`, `macroConservativeUpdate`,
  `kineticHybridRollout`, `sum_macroConservativeUpdate_eq`, `sum_kineticHybridRollout_eq`.
* Closure representations, benchmarks, and metrics (`sec:kinetic_representations`,
  `eq:macroscopic_ic_fields`, `sec:kinetic_evaluation`, `app:kinetic_data`):
  `fieldFlattenEquiv`, `flattenField`, `unflattenField`, `pcaEncode`, `pcaDecode`,
  `globalPCAClosure`, `periodicShift`, `localStencil`, `localDiffFeature`,
  `zerothOrderLocalClosure`, `firstOrderLocalClosure`, `periodicDist`, `icDensity`,
  `icVelocity`, `icTemperature`, `nxBench`, `nvBench`, `dxBench`, `dvBench`, `knBench`,
  `maxVelBoundBench`, `dtBench`, `nStepsBench`, `tFinalBench`, `spatialMidpoint`,
  `velocityMidpoint`, `discreteL2Norm`, `fieldRelError`, `familyMacroError`,
  `validationObjective`, plus concrete non-vacuity witnesses.

## Source correspondence

* `02_sections.tex`, `03_appendix.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_02564

open Matrix
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Kinetic Upwind Flux, Macroscopic Rusanov Flux, IMEX-RK2, and Hybrid Rollout -/

section SolversAndIMEX

/-- Positive part `v⁺ = (v + |v|) / 2` of velocity `v`. -/
def velPos (v : ℝ) : ℝ := (1 / 2 : ℝ) * (v + |v|)

/-- Unfolding formula for `velPos`. -/
theorem velPos_def (v : ℝ) : velPos v = (1 / 2 : ℝ) * (v + |v|) := rfl

/-- Negative part `v⁻ = (v - |v|) / 2` of velocity `v`. -/
def velNeg (v : ℝ) : ℝ := (1 / 2 : ℝ) * (v - |v|)

/-- Unfolding formula for `velNeg`. -/
theorem velNeg_def (v : ℝ) : velNeg v = (1 / 2 : ℝ) * (v - |v|) := rfl

/-- Equivalence of `velPos v` with `max v 0`. -/
theorem velPos_eq_max (v : ℝ) : velPos v = max v 0 := by
  rw [velPos]; rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv, max_eq_left hv]; ring
  · rw [abs_of_nonpos hv, max_eq_right hv]; ring

/-- Equivalence of `velNeg v` with `min v 0`. -/
theorem velNeg_eq_min (v : ℝ) : velNeg v = min v 0 := by
  rw [velNeg]; rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv, min_eq_right hv]; ring
  · rw [abs_of_nonpos hv, min_eq_left hv]; ring

/-- Nonnegativity of `velPos v`. -/
theorem velPos_nonneg (v : ℝ) : 0 ≤ velPos v := by rw [velPos_eq_max]; exact le_max_right _ _

/-- Nonpositivity of `velNeg v`. -/
theorem velNeg_nonpos (v : ℝ) : velNeg v ≤ 0 := by rw [velNeg_eq_min]; exact min_le_right _ _

/-- Decomposition `velPos v + velNeg v = v`. -/
theorem velPos_add_velNeg (v : ℝ) : velPos v + velNeg v = v := by rw [velPos, velNeg]; ring

/-- Upwind kinetic distribution flux `v⁺ f⁻ + v⁻ f⁺`. -/
def kinDistFlux (v fMinus fPlus : ℝ) : ℝ := velPos v * fMinus + velNeg v * fPlus

/-- Unfolding formula for `kinDistFlux`. -/
theorem kinDistFlux_def (v fMinus fPlus : ℝ) :
    kinDistFlux v fMinus fPlus = velPos v * fMinus + velNeg v * fPlus := rfl

/-- Identification of `kinDistFlux` with `NumericalAnalysis.FiniteVolume.upwindInterfacialFlux`. -/
theorem kinDistFlux_eq_upwindInterfacialFlux (v fMinus fPlus : ℝ) :
    kinDistFlux v fMinus fPlus =
      NumericalAnalysis.FiniteVolume.upwindInterfacialFlux v fMinus fPlus := by
  rw [kinDistFlux, velPos_eq_max, velNeg_eq_min,
    NumericalAnalysis.FiniteVolume.upwindInterfacialFlux_eq_max_min]; ring

/-- Symmetric-average plus upwind-jump form of `kinDistFlux`. -/
theorem kinDistFlux_eq_avg_sub_jump (v fMinus fPlus : ℝ) :
    kinDistFlux v fMinus fPlus = (v / 2) * (fMinus + fPlus) - (|v| / 2) * (fPlus - fMinus) := by
  rw [kinDistFlux, velPos, velNeg]; ring

/-- Kinetic moment interface flux `∑_k ω_k ψ(v_k) kinDistFlux(v_k, f_k^-, f_k^+)`. -/
def kinMomentInterfaceFlux {N_v : ℕ} (v ω fMinus fPlus : Fin N_v → ℝ) : Fin 3 → ℝ :=
  fun a ↦ ∑ k : Fin N_v, ω k * psi (v k) a * kinDistFlux (v k) (fMinus k) (fPlus k)

/-- Unfolding formula for `kinMomentInterfaceFlux`. -/
theorem kinMomentInterfaceFlux_def {N_v : ℕ} (v ω fMinus fPlus : Fin N_v → ℝ) :
    kinMomentInterfaceFlux v ω fMinus fPlus =
      fun a ↦ ∑ k : Fin N_v, ω k * psi (v k) a * kinDistFlux (v k) (fMinus k) (fPlus k) := rfl

/-- Generalized-minmod left-side interface reconstruction `f_{i+1/2}^-`. -/
def kinReconstructLeft {N_x N_v : ℕ} [NeZero N_x] (theta : ℝ)
    (f : Fin N_x → Fin N_v → ℝ) (i : Fin N_x) (k : Fin N_v) : ℝ :=
  NumericalAnalysis.FiniteVolume.genMusclRightMinus theta (f (i - 1) k) (f i k) (f (i + 1) k)

/-- Unfolding formula for `kinReconstructLeft`. -/
theorem kinReconstructLeft_def {N_x N_v : ℕ} [NeZero N_x] (theta : ℝ)
    (f : Fin N_x → Fin N_v → ℝ) (i : Fin N_x) (k : Fin N_v) :
    kinReconstructLeft theta f i k =
      NumericalAnalysis.FiniteVolume.genMusclRightMinus theta (f (i - 1) k) (f i k) (f (i + 1) k) :=
  rfl

/-- Generalized-minmod right-side interface reconstruction `f_{i+1/2}^+`. -/
def kinReconstructRight {N_x N_v : ℕ} [NeZero N_x] (theta : ℝ)
    (f : Fin N_x → Fin N_v → ℝ) (i : Fin N_x) (k : Fin N_v) : ℝ :=
  NumericalAnalysis.FiniteVolume.genMusclLeftPlus theta (f i k) (f (i + 1) k) (f (i + 2) k)

/-- Unfolding formula for `kinReconstructRight`. -/
theorem kinReconstructRight_def {N_x N_v : ℕ} [NeZero N_x] (theta : ℝ)
    (f : Fin N_x → Fin N_v → ℝ) (i : Fin N_x) (k : Fin N_v) :
    kinReconstructRight theta f i k =
      NumericalAnalysis.FiniteVolume.genMusclLeftPlus theta (f i k) (f (i + 1) k) (f (i + 2) k) :=
  rfl

/-- Positivity preservation of the generalized-minmod interface reconstructions for `0 ≤ θ ≤ 2`. -/
theorem kinReconstruct_nonneg {N_x N_v : ℕ} [NeZero N_x] {theta : ℝ} (h0 : 0 ≤ theta)
    (h2 : theta ≤ 2) {f : Fin N_x → Fin N_v → ℝ} (hf : ∀ i k, 0 ≤ f i k)
    (i : Fin N_x) (k : Fin N_v) :
    0 ≤ kinReconstructLeft theta f i k ∧ 0 ≤ kinReconstructRight theta f i k :=
  ⟨NumericalAnalysis.FiniteVolume.genMusclRightMinus_nonneg h0 h2 _ (hf i k) (hf (i + 1) k),
   NumericalAnalysis.FiniteVolume.genMusclLeftPlus_nonneg h0 h2 (hf i k) (hf (i + 1) k) _⟩

/-- Local Rusanov wave speed `max(|u^-| + √(3θ^-), |u^+| + √(3θ^+))`. -/
def rusanovWaveSpeed (UMinus UPlus : Fin 3 → ℝ) : ℝ :=
  max (|macroVelocity UMinus| + Real.sqrt (3 * macroTemp UMinus))
    (|macroVelocity UPlus| + Real.sqrt (3 * macroTemp UPlus))

/-- Unfolding formula for `rusanovWaveSpeed`. -/
theorem rusanovWaveSpeed_def (UMinus UPlus : Fin 3 → ℝ) :
    rusanovWaveSpeed UMinus UPlus =
      max (|macroVelocity UMinus| + Real.sqrt (3 * macroTemp UMinus))
        (|macroVelocity UPlus| + Real.sqrt (3 * macroTemp UPlus)) := rfl

/-- Macroscopic Rusanov numerical flux for the zero-heat-flux system `G(U, 0)`. -/
def macRusanovFlux (UMinus UPlus : Fin 3 → ℝ) : Fin 3 → ℝ :=
  NumericalAnalysis.FiniteVolume.laxFriedrichsFlux
    (fun U ↦ macroFlux U 0) (rusanovWaveSpeed UMinus UPlus) UMinus UPlus

/-- Unfolding formula for `macRusanovFlux`. -/
theorem macRusanovFlux_def (UMinus UPlus : Fin 3 → ℝ) :
    macRusanovFlux UMinus UPlus =
      NumericalAnalysis.FiniteVolume.laxFriedrichsFlux
        (fun U ↦ macroFlux U 0) (rusanovWaveSpeed UMinus UPlus) UMinus UPlus := rfl

/-- Consistency of `macRusanovFlux` on equal left and right states. -/
@[simp] theorem macRusanovFlux_self (U : Fin 3 → ℝ) : macRusanovFlux U U = macroFlux U 0 :=
  NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_self _ _ _

/-- **Intrinsic kinetic–macroscopic flux discrepancy at zero heat flux**. -/
theorem kinMomentInterfaceFlux_ne_macRusanovFlux {N_v : ℕ} {v ω g : Fin N_v → ℝ}
    (hω : ∀ k, 0 ≤ ω k) (hg : ∀ k, 0 ≤ g k) (hm0 : (∑ k : Fin N_v, ω k * g k) = 1)
    (hm1 : (∑ k : Fin N_v, ω k * v k * g k) = 0)
    {theta : ℝ} (htheta : 0 < theta) (hm2 : (∑ k : Fin N_v, ω k * v k ^ 2 * g k) = theta)
    {rhoL rhoR : ℝ} (hneq : rhoL ≠ rhoR) :
    kinMomentInterfaceFlux v ω (fun k ↦ rhoL * g k) (fun k ↦ rhoR * g k) ≠
      macRusanovFlux (macroState rhoL 0 theta) (macroState rhoR 0 theta) := by
  have hzero : macroState 0 0 theta = 0 := by ext i; fin_cases i <;> simp
  have hV0 : macroVelocity (macroState 0 0 theta) = 0 := by simp [hzero, macroVelocity_def]
  have hT0 : macroTemp (macroState 0 0 theta) = 0 := by simp [hzero, macroTemp_def]
  have hspeed : rusanovWaveSpeed (macroState rhoL 0 theta) (macroState rhoR 0 theta) =
      Real.sqrt (3 * theta) := by
    rw [rusanovWaveSpeed]
    rcases eq_or_ne rhoL 0 with rfl | hLne <;> rcases eq_or_ne rhoR 0 with rfl | hRne
    · exact absurd rfl hneq
    · rw [hV0, hT0, macroVelocity_macroState hRne, macroTemp_macroState hRne]
      simp [Real.sqrt_nonneg]
    · rw [hV0, hT0, macroVelocity_macroState hLne, macroTemp_macroState hLne]
      simp [Real.sqrt_nonneg]
    · rw [macroVelocity_macroState hLne, macroTemp_macroState hLne,
        macroVelocity_macroState hRne, macroTemp_macroState hRne]; simp
  have hmac0 : macRusanovFlux (macroState rhoL 0 theta) (macroState rhoR 0 theta) 0 =
      (Real.sqrt (3 * theta) / 2) * (rhoL - rhoR) := by
    rw [macRusanovFlux, NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def, Pi.smul_apply,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, smul_eq_mul, hspeed,
      show macroFlux (macroState rhoL 0 theta) 0 0 = 0 by
        simp [macroFlux_def, macroVelocity_def],
      show macroFlux (macroState rhoR 0 theta) 0 0 = 0 by
        simp [macroFlux_def, macroVelocity_def],
      macroState_zero, macroState_zero]; ring
  have hkin0 : kinMomentInterfaceFlux v ω (fun k ↦ rhoL * g k) (fun k ↦ rhoR * g k) 0 =
      ((∑ k : Fin N_v, ω k * |v k| * g k) / 2) * (rhoL - rhoR) := by
    rw [kinMomentInterfaceFlux]
    have hterm : ∀ k : Fin N_v, ω k * psi (v k) 0 * kinDistFlux (v k) (rhoL * g k) (rhoR * g k) =
        ((rhoL + rhoR) / 2) * (ω k * v k * g k) + ((rhoL - rhoR) / 2) * (ω k * |v k| * g k) :=
      fun k ↦ by rw [psi_zero, mul_one, kinDistFlux_eq_avg_sub_jump]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hm1, mul_zero, zero_add]; ring
  have hcs : (∑ k : Fin N_v, ω k * |v k| * g k) ^ 2 ≤ theta := by
    let a : Fin N_v → ℝ := fun k ↦ Real.sqrt (ω k * g k)
    let b : Fin N_v → ℝ := fun k ↦ Real.sqrt (ω k * g k) * |v k|
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have hab : ∀ k : Fin N_v, a k * b k = ω k * |v k| * g k := fun k ↦ by
      dsimp only [a, b]
      rw [mul_left_comm, ← mul_assoc, Real.mul_self_sqrt (mul_nonneg (hω k) (hg k))]; ring
    have ha2 : ∀ k : Fin N_v, a k ^ 2 = ω k * g k := fun k ↦ Real.sq_sqrt (mul_nonneg (hω k) (hg k))
    have hb2 : ∀ k : Fin N_v, b k ^ 2 = ω k * v k ^ 2 * g k := fun k ↦ by
      dsimp only [b]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (hω k) (hg k)), sq_abs]; ring
    simp_rw [hab, ha2, hb2, hm0, hm2, one_mul] at hsq; exact hsq
  have hlt : ∑ k : Fin N_v, ω k * |v k| * g k < Real.sqrt (3 * theta) := by
    have hnn : 0 ≤ ∑ k : Fin N_v, ω k * |v k| * g k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (hω k) (abs_nonneg _)) (hg k)
    nlinarith [Real.sqrt_nonneg (3 * theta), Real.sq_sqrt (by positivity : 0 ≤ 3 * theta)]
  intro heq; have heq0 := congrFun heq 0; rw [hkin0, hmac0] at heq0
  rcases mul_eq_zero.mp (show ((∑ k : Fin N_v, ω k * |v k| * g k) / 2 -
      Real.sqrt (3 * theta) / 2) * (rhoL - rhoR) = 0 by linarith) with h1 | h2
  · linarith
  · exact hneq (sub_eq_zero.mp h2)

/-- Implicit 2-stage L-stable Pareschi–Russo SDIRK tableau with `γ = 1 - 1 / √2 = dirk2Nu`. -/
def prImex2ImplicitTableau : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => dirk2Nu | 1, 0 => 1 - 2 * dirk2Nu | 1, 1 => dirk2Nu | _, _ => 0
  weights := fun _ ↦ 1 / 2
  nodes := fun i ↦ match i.1 with | 0 => dirk2Nu | _ => 1 - dirk2Nu

private lemma pr_m00 : prImex2ImplicitTableau.matrix 0 0 = dirk2Nu := rfl
private lemma pr_m01 : prImex2ImplicitTableau.matrix 0 1 = 0 := rfl
private lemma pr_m10 : prImex2ImplicitTableau.matrix 1 0 = 1 - 2 * dirk2Nu := rfl
private lemma pr_m11 : prImex2ImplicitTableau.matrix 1 1 = dirk2Nu := rfl
private lemma pr_w (i : Fin 2) : prImex2ImplicitTableau.weights i = 1 / 2 := rfl

/-- Node consistency of `prImex2ImplicitTableau`. -/
theorem prImex2ImplicitTableau_isNodeConsistent : prImex2ImplicitTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; fin_cases i <;>
    simp [prImex2ImplicitTableau, Fin.sum_univ_two]; ring

/-- Diagonal implicity of `prImex2ImplicitTableau`. -/
theorem prImex2ImplicitTableau_isDiagonallyImplicit :
    prImex2ImplicitTableau.IsDiagonallyImplicit := by
  rw [ButcherTableau.isDiagonallyImplicit_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [prImex2ImplicitTableau]

/-- Second-order accuracy of `prImex2ImplicitTableau`. -/
theorem prImex2ImplicitTableau_isOrderTwo : prImex2ImplicitTableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff, Fin.sum_univ_two,
    Fin.sum_univ_two]; norm_num [prImex2ImplicitTableau]; ring

/-- Closed-form stability function of `prImex2ImplicitTableau`. -/
theorem prImex2ImplicitTableau_stabilityFunction {z : ℂ} (hz : 1 - (dirk2Nu : ℂ) * z ≠ 0) :
    prImex2ImplicitTableau.stabilityFunction z =
      (1 + (1 - 2 * (dirk2Nu : ℂ)) * z) / (1 - (dirk2Nu : ℂ) * z) ^ 2 := by
  have hdet : (prImex2ImplicitTableau.stabilityPencil z).det = (1 - (dirk2Nu : ℂ) * z) ^ 2 := by
    rw [Matrix.det_fin_two]; simp only [ButcherTableau.stabilityPencil_apply, Matrix.one_apply,
      Fin.isValue, pr_m00, pr_m01, pr_m10, pr_m11, one_ne_zero, zero_ne_one, ↓reduceIte]
    push_cast; ring
  have hdet_ne : (prImex2ImplicitTableau.stabilityPencil z).det ≠ 0 := by
    rw [hdet]; exact pow_ne_zero 2 hz
  rw [prImex2ImplicitTableau.stabilityFunction_eq_det_div hdet_ne, hdet]; congr 1
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, ButcherTableau.stabilityPencil_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, ButcherTableau.complexWeights_apply, smul_eq_mul,
    Matrix.one_apply, Fin.isValue, pr_m00, pr_m01, pr_m10, pr_m11, pr_w,
    one_ne_zero, zero_ne_one, ↓reduceIte]
  have hnu : ((dirk2Nu ^ 2 - 2 * dirk2Nu + 1 / 2 : ℝ) : ℂ) = 0 := by exact_mod_cast dirk2Nu_sq
  push_cast at hnu ⊢; linear_combination (z ^ 2) * hnu

/-- A-stability of `prImex2ImplicitTableau`. -/
theorem prImex2ImplicitTableau_isAStable : prImex2ImplicitTableau.IsAStable := by
  rw [ButcherTableau.isAStable_iff]; intro z hz
  have hre : 0 < (1 - (dirk2Nu : ℂ) * z).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]; nlinarith [dirk2Nu_pos]
  have hlin_ne : 1 - (dirk2Nu : ℂ) * z ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hdet_ne : (prImex2ImplicitTableau.stabilityPencil z).det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp only [ButcherTableau.stabilityPencil_apply, Matrix.one_apply,
      Fin.isValue, pr_m00, pr_m01, pr_m10, pr_m11, one_ne_zero, zero_ne_one, ↓reduceIte]; push_cast
    rw [show (1 - z * ↑dirk2Nu) * (1 - z * ↑dirk2Nu) -
        (0 - z * 0) * (0 - z * (1 - 2 * ↑dirk2Nu)) = (1 - ↑dirk2Nu * z) ^ 2 by ring]
    exact pow_ne_zero 2 hlin_ne
  refine ⟨hdet_ne, ?_⟩
  rw [prImex2ImplicitTableau_stabilityFunction hlin_ne, ← dirk2Tableau_stabilityFunction hlin_ne]
  exact (dirk2Tableau_isAStable z hz).2

/-- L-stability of `prImex2ImplicitTableau`. -/
theorem prImex2ImplicitTableau_isLStable : prImex2ImplicitTableau.IsLStable := by
  refine ⟨prImex2ImplicitTableau_isAStable, dirk2Tableau_isLStable.2.congr' ?_⟩
  have hev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, 1 - (dirk2Nu : ℂ) * z ≠ 0 := by
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) (2 / dirk2Nu)] with z hz h0
    have hn := congrArg norm (show (dirk2Nu : ℂ) * z = 1 by linear_combination -h0)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg dirk2Nu_pos.le, norm_one] at hn
    have hge := mul_le_mul_of_nonneg_left hz dirk2Nu_pos.le
    rw [hn, mul_div_cancel₀ _ dirk2Nu_ne_zero] at hge; norm_num at hge
  filter_upwards [hev] with z hz
  rw [dirk2Tableau_stabilityFunction hz, prImex2ImplicitTableau_stabilityFunction hz]

/-- Pareschi–Russo IMEX-RK2 tableau pairing `prImex2ImplicitTableau` with explicit Heun. -/
def imexRK2Tableau : IMEXButcherTableau 2 where
  implicit := prImex2ImplicitTableau; explicit := heunTableau

/-- Structural DIRK/explicit property of `imexRK2Tableau`. -/
theorem imexRK2Tableau_isDIRKExplicit : imexRK2Tableau.IsDIRKExplicit :=
  ⟨prImex2ImplicitTableau_isDiagonallyImplicit, heunTableau_isExplicit⟩

/-- Componentwise node consistency of `imexRK2Tableau`. -/
theorem imexRK2Tableau_isNodeConsistent_components :
    imexRK2Tableau.implicit.IsNodeConsistent ∧ imexRK2Tableau.explicit.IsNodeConsistent :=
  ⟨prImex2ImplicitTableau_isNodeConsistent, heunTableau_isNodeConsistent⟩

/-- Second-order IMEX accuracy (including coupling conditions) of `imexRK2Tableau`. -/
theorem imexRK2Tableau_isIMEXOrderTwo : imexRK2Tableau.IsIMEXOrderTwo := by
  rw [IMEXButcherTableau.isIMEXOrderTwo_iff]
  refine ⟨prImex2ImplicitTableau_isOrderTwo, heunTableau_isOrderTwo, ?_, ?_⟩
  · norm_num [imexRK2Tableau, prImex2ImplicitTableau, Fin.sum_univ_two]
  · simp [imexRK2Tableau, prImex2ImplicitTableau, Fin.sum_univ_two]; ring

/-- `imexRK2Tableau` is not third-order IMEX accurate. -/
theorem not_imexRK2Tableau_isIMEXOrderThree : ¬ imexRK2Tableau.IsIMEXOrderThree := fun h ↦
  not_heunTableau_isOrderThree h.2.2.1

/-- Stage-weighted IMEX numerical flux `∑_s bE_s G_{s, i}`. -/
def stageWeightedFlux {S N_x : ℕ} (bE : Fin S → ℝ)
    (G_stages : Fin S → Fin N_x → Fin 3 → ℝ) (i : Fin N_x) : Fin 3 → ℝ :=
  ∑ s : Fin S, bE s • G_stages s i

/-- Unfolding formula for `stageWeightedFlux`. -/
theorem stageWeightedFlux_def {S N_x : ℕ} (bE : Fin S → ℝ)
    (G_stages : Fin S → Fin N_x → Fin 3 → ℝ) (i : Fin N_x) :
    stageWeightedFlux bE G_stages i = ∑ s : Fin S, bE s • G_stages s i := rfl

/-- Effective kinetic-minus-macroscopic flux discrepancy `R_eff = ∑_s bE_s (G^kin_s - G^mac_s)`. -/
def rEff {S N_x : ℕ} (bE : Fin S → ℝ)
    (Gkin_stages Gmac_stages : Fin S → Fin N_x → Fin 3 → ℝ) (i : Fin N_x) : Fin 3 → ℝ :=
  stageWeightedFlux bE Gkin_stages i - stageWeightedFlux bE Gmac_stages i

/-- Unfolding formula for `rEff`. -/
theorem rEff_def {S N_x : ℕ} (bE : Fin S → ℝ)
    (Gkin_stages Gmac_stages : Fin S → Fin N_x → Fin 3 → ℝ) (i : Fin N_x) :
    rEff bE Gkin_stages Gmac_stages i =
      stageWeightedFlux bE Gkin_stages i - stageWeightedFlux bE Gmac_stages i := rfl

/-- Closure-corrected macroscopic interface flux `G^mac(U)_i + R̃(U)_i`. -/
def correctedFlux {N_x : ℕ} (Gmac R_tilde : (Fin N_x → Fin 3 → ℝ) → Fin N_x → Fin 3 → ℝ)
    (U : Fin N_x → Fin 3 → ℝ) (i : Fin N_x) : Fin 3 → ℝ := Gmac U i + R_tilde U i

/-- Unfolding formula for `correctedFlux`. -/
theorem correctedFlux_def {N_x : ℕ} (Gmac R_tilde : (Fin N_x → Fin 3 → ℝ) → Fin N_x → Fin 3 → ℝ)
    (U : Fin N_x → Fin 3 → ℝ) (i : Fin N_x) :
    correctedFlux Gmac R_tilde U i = Gmac U i + R_tilde U i := rfl

/-- Conservative periodic finite-volume update `U_i - (Δt / Δx) (Ĝ_i - Ĝ_{i-1})`. -/
def macroConservativeUpdate {N_x : ℕ} [NeZero N_x] (dt dx : ℝ)
    (U G_hat : Fin N_x → Fin 3 → ℝ) (i : Fin N_x) : Fin 3 → ℝ :=
  U i - (dt / dx) • (G_hat i - G_hat (i - 1))

/-- Unfolding formula for `macroConservativeUpdate`. -/
theorem macroConservativeUpdate_def {N_x : ℕ} [NeZero N_x] (dt dx : ℝ)
    (U G_hat : Fin N_x → Fin 3 → ℝ) (i : Fin N_x) :
    macroConservativeUpdate dt dx U G_hat i = U i - (dt / dx) • (G_hat i - G_hat (i - 1)) := rfl

/-- Iterative hybrid macroscopic rollout `U^{n+1} = macroConservativeUpdate(U^n, Gmac + R̃)`. -/
def kineticHybridRollout {N_x : ℕ} [NeZero N_x] (dt dx : ℝ)
    (Gmac R_tilde : (Fin N_x → Fin 3 → ℝ) → Fin N_x → Fin 3 → ℝ)
    (U₀ : Fin N_x → Fin 3 → ℝ) : ℕ → Fin N_x → Fin 3 → ℝ
  | 0 => U₀
  | n + 1 => macroConservativeUpdate dt dx (kineticHybridRollout dt dx Gmac R_tilde U₀ n)
      (correctedFlux Gmac R_tilde (kineticHybridRollout dt dx Gmac R_tilde U₀ n))

/-- Initial step identity for `kineticHybridRollout`. -/
@[simp] theorem kineticHybridRollout_zero {N_x : ℕ} [NeZero N_x] (dt dx : ℝ)
    (Gmac R_tilde : (Fin N_x → Fin 3 → ℝ) → Fin N_x → Fin 3 → ℝ)
    (U₀ : Fin N_x → Fin 3 → ℝ) :
    kineticHybridRollout dt dx Gmac R_tilde U₀ 0 = U₀ := rfl

/-- Recursive step identity for `kineticHybridRollout`. -/
@[simp] theorem kineticHybridRollout_succ {N_x : ℕ} [NeZero N_x] (dt dx : ℝ)
    (Gmac R_tilde : (Fin N_x → Fin 3 → ℝ) → Fin N_x → Fin 3 → ℝ)
    (U₀ : Fin N_x → Fin 3 → ℝ) (n : ℕ) :
    kineticHybridRollout dt dx Gmac R_tilde U₀ (n + 1) =
      macroConservativeUpdate dt dx (kineticHybridRollout dt dx Gmac R_tilde U₀ n)
        (correctedFlux Gmac R_tilde (kineticHybridRollout dt dx Gmac R_tilde U₀ n)) := rfl

/-- Exact conservation of total mass, momentum, and energy in one conservative update step. -/
theorem sum_macroConservativeUpdate_eq {N_x : ℕ} [NeZero N_x] (dt dx : ℝ)
    (U G_hat : Fin N_x → Fin 3 → ℝ) :
    (∑ i : Fin N_x, macroConservativeUpdate dt dx U G_hat i) = ∑ i : Fin N_x, U i := by
  have hshift : (∑ i : Fin N_x, G_hat (i - 1)) = ∑ i : Fin N_x, G_hat i :=
    (Equiv.subRight (1 : Fin N_x)).sum_comp G_hat
  have hflux_zero : (∑ i : Fin N_x, (G_hat i - G_hat (i - 1))) = 0 := by
    rw [Finset.sum_sub_distrib, hshift, sub_self]
  simp_rw [macroConservativeUpdate, Finset.sum_sub_distrib, ← Finset.smul_sum, hflux_zero,
    smul_zero, sub_zero]

/-- Exact discrete conservation of all macroscopic invariants across all steps of
`kineticHybridRollout`. -/
theorem sum_kineticHybridRollout_eq {N_x : ℕ} [NeZero N_x] (dt dx : ℝ)
    (Gmac R_tilde : (Fin N_x → Fin 3 → ℝ) → Fin N_x → Fin 3 → ℝ)
    (U₀ : Fin N_x → Fin 3 → ℝ) (n : ℕ) :
    (∑ i : Fin N_x, kineticHybridRollout dt dx Gmac R_tilde U₀ n i) = ∑ i : Fin N_x, U₀ i := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simpa [kineticHybridRollout] using (sum_macroConservativeUpdate_eq dt dx _ _).trans ih

end SolversAndIMEX

/-! ### 2. Global PCA–KRR, Zeroth-Order Local, and First-Order Local Closures -/

section ClosureRepresentations

open PaperLib

/-- Equivalence between `Fin N_x × Fin 3` and `Fin (3 * N_x)` for flattening macroscopic fields. -/
def fieldFlattenEquiv (N_x : ℕ) : Fin N_x × Fin 3 ≃ Fin (3 * N_x) :=
  (Equiv.prodComm (Fin N_x) (Fin 3)).trans finProdFinEquiv

/-- Flatten a spatially discretized 3-component field into `EuclideanSpace ℝ (Fin (3 * N_x))`. -/
def flattenField {N_x : ℕ} (U : Fin N_x → Fin 3 → ℝ) : EuclideanSpace ℝ (Fin (3 * N_x)) :=
  WithLp.toLp 2 fun idx ↦ let p := (fieldFlattenEquiv N_x).symm idx; U p.1 p.2

/-- Unfolding formula for `flattenField`. -/
theorem flattenField_def {N_x : ℕ} (U : Fin N_x → Fin 3 → ℝ) :
    flattenField U =
      WithLp.toLp 2 fun idx ↦ let p := (fieldFlattenEquiv N_x).symm idx; U p.1 p.2 := rfl

/-- Inverse of `flattenField`, reshaping `EuclideanSpace ℝ (Fin (3 * N_x))` back into a field. -/
def unflattenField {N_x : ℕ} (v : EuclideanSpace ℝ (Fin (3 * N_x))) : Fin N_x → Fin 3 → ℝ :=
  fun i a ↦ v (fieldFlattenEquiv N_x (i, a))

/-- Unfolding formula for `unflattenField`. -/
theorem unflattenField_def {N_x : ℕ} (v : EuclideanSpace ℝ (Fin (3 * N_x))) :
    unflattenField v = fun i a ↦ v (fieldFlattenEquiv N_x (i, a)) := rfl

/-- Left inverse property of `unflattenField` on `flattenField`. -/
@[simp] theorem unflattenField_flattenField {N_x : ℕ} (U : Fin N_x → Fin 3 → ℝ) :
    unflattenField (flattenField U) = U := by ext i a; simp [unflattenField, flattenField]

/-- Right inverse property of `flattenField` on `unflattenField`. -/
@[simp] theorem flattenField_unflattenField {N_x : ℕ} (v : EuclideanSpace ℝ (Fin (3 * N_x))) :
    flattenField (unflattenField v) = v := by ext idx; simp [flattenField, unflattenField]

/-- PCA coordinate encoder `ξ_j = ⟪v - μ, mode_j⟫`. -/
def pcaEncode {D r : ℕ} (mu : EuclideanSpace ℝ (Fin D))
    (modes : Fin r → EuclideanSpace ℝ (Fin D)) (v : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun j ↦ ⟪v - mu, modes j⟫_ℝ

/-- Unfolding formula for `pcaEncode`. -/
theorem pcaEncode_def {D r : ℕ} (mu : EuclideanSpace ℝ (Fin D))
    (modes : Fin r → EuclideanSpace ℝ (Fin D)) (v : EuclideanSpace ℝ (Fin D)) :
    pcaEncode mu modes v = WithLp.toLp 2 fun j ↦ ⟪v - mu, modes j⟫_ℝ := rfl

/-- PCA reconstruction map `μ + ∑_j ξ_j mode_j`. -/
def pcaDecode {D r : ℕ} (mu : EuclideanSpace ℝ (Fin D))
    (modes : Fin r → EuclideanSpace ℝ (Fin D)) (ξ : EuclideanSpace ℝ (Fin r)) :
    EuclideanSpace ℝ (Fin D) := mu + ∑ j : Fin r, ξ j • modes j

/-- Unfolding formula for `pcaDecode`. -/
theorem pcaDecode_def {D r : ℕ} (mu : EuclideanSpace ℝ (Fin D))
    (modes : Fin r → EuclideanSpace ℝ (Fin D)) (ξ : EuclideanSpace ℝ (Fin r)) :
    pcaDecode mu modes ξ = mu + ∑ j : Fin r, ξ j • modes j := rfl

/-- Identification of `pcaDecode ∘ pcaEncode` with affine `podProject`. -/
theorem pcaDecode_pcaEncode_eq_podProject {D r : ℕ} (mu : EuclideanSpace ℝ (Fin D))
    (modes : Fin r → EuclideanSpace ℝ (Fin D)) (v : EuclideanSpace ℝ (Fin D)) :
    pcaDecode mu modes (pcaEncode mu modes v) = mu + ReducedOrder.podProject modes (v - mu) := by
  rw [ReducedOrder.podProject_def]; rfl

/-- Exact PCA round-trip identity on the affine subspace `μ + podSubspace modes`. -/
theorem pcaDecode_pcaEncode_of_mem_podSubspace {D r : ℕ} (mu : EuclideanSpace ℝ (Fin D))
    {modes : Fin r → EuclideanSpace ℝ (Fin D)} (hmodes : Orthonormal ℝ modes)
    {v : EuclideanSpace ℝ (Fin D)} (hv : v - mu ∈ ReducedOrder.podSubspace modes) :
    pcaDecode mu modes (pcaEncode mu modes v) = v := by
  rw [pcaDecode_pcaEncode_eq_podProject]
  have hproj : ‖(v - mu) - ReducedOrder.podProject modes (v - mu)‖ ≤ ‖(v - mu) - (v - mu)‖ :=
    ReducedOrder.norm_sub_podProject_le_of_mem_podSubspace hmodes (v - mu) hv
  rw [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at hproj; rw [← hproj]; abel

/-- Global PCA–KRR closure operator mapping flattened PCA coordinates via RBF KRR to decoded
corrections. -/
def globalPCAClosure {N_x N r_U r_R : ℕ} (eps lam : ℝ)
    (mu_U : EuclideanSpace ℝ (Fin (3 * N_x))) (modes_U : Fin r_U → EuclideanSpace ℝ (Fin (3 * N_x)))
    (mu_R : EuclideanSpace ℝ (Fin (3 * N_x))) (modes_R : Fin r_R → EuclideanSpace ℝ (Fin (3 * N_x)))
    (Xi_U : Fin N → EuclideanSpace ℝ (Fin r_U)) (Xi_R : Matrix (Fin N) (Fin r_R) ℝ)
    (U : Fin N_x → Fin 3 → ℝ) : Fin N_x → Fin 3 → ℝ :=
  let A := krrCoeffMatrix (gramMatrix (rbfKernel eps) Xi_U) lam Xi_R
  unflattenField (pcaDecode mu_R modes_R
    (krrPredictor (rbfKernel eps) Xi_U A (pcaEncode mu_U modes_U (flattenField U))))

/-- Unfolding formula for `globalPCAClosure`. -/
theorem globalPCAClosure_def {N_x N r_U r_R : ℕ} (eps lam : ℝ)
    (mu_U : EuclideanSpace ℝ (Fin (3 * N_x))) (modes_U : Fin r_U → EuclideanSpace ℝ (Fin (3 * N_x)))
    (mu_R : EuclideanSpace ℝ (Fin (3 * N_x))) (modes_R : Fin r_R → EuclideanSpace ℝ (Fin (3 * N_x)))
    (Xi_U : Fin N → EuclideanSpace ℝ (Fin r_U)) (Xi_R : Matrix (Fin N) (Fin r_R) ℝ)
    (U : Fin N_x → Fin 3 → ℝ) :
    globalPCAClosure eps lam mu_U modes_U mu_R modes_R Xi_U Xi_R U =
      unflattenField (pcaDecode mu_R modes_R
        (krrPredictor (rbfKernel eps) Xi_U
          (krrCoeffMatrix (gramMatrix (rbfKernel eps) Xi_U) lam Xi_R)
          (pcaEncode mu_U modes_U (flattenField U)))) := rfl

/-- Periodic cyclic grid shift `U_{i+s}` on `Fin N_x`. -/
def periodicShift {N_x : ℕ} (s : Fin N_x) (U : Fin N_x → Fin 3 → ℝ) :
    Fin N_x → Fin 3 → ℝ := fun i ↦ U (i + s)

/-- Unfolding formula for `periodicShift`. -/
theorem periodicShift_def {N_x : ℕ} (s : Fin N_x) (U : Fin N_x → Fin 3 → ℝ) :
    periodicShift s U = fun i ↦ U (i + s) := rfl

/-- Local `2 * halfWidth`-cell centered stencil feature vector around interface `i + 1/2`. -/
def localStencil {N_x : ℕ} [NeZero N_x] (halfWidth : ℕ) (U : Fin N_x → Fin 3 → ℝ)
    (i : Fin N_x) : EuclideanSpace ℝ (Fin (3 * (2 * halfWidth))) := WithLp.toLp 2 fun idx ↦
    let p := (Equiv.prodComm (Fin (2 * halfWidth)) (Fin 3)).trans finProdFinEquiv |>.symm idx
    U (i + Fin.ofNat N_x (p.1.1 + 1) - Fin.ofNat N_x halfWidth) p.2

/-- Unfolding formula for `localStencil`. -/
theorem localStencil_def {N_x : ℕ} [NeZero N_x] (halfWidth : ℕ) (U : Fin N_x → Fin 3 → ℝ)
    (i : Fin N_x) :
    localStencil halfWidth U i = WithLp.toLp 2 fun idx ↦
      let p := (Equiv.prodComm (Fin (2 * halfWidth)) (Fin 3)).trans finProdFinEquiv |>.symm idx
      U (i + Fin.ofNat N_x (p.1.1 + 1) - Fin.ofNat N_x halfWidth) p.2 := rfl

/-- Local `(2 * halfWidth - 1)`-difference finite-difference feature vector around interface
`i + 1/2`. -/
def localDiffFeature {N_x : ℕ} [NeZero N_x] (halfWidth : ℕ) (dx : ℝ)
    (U : Fin N_x → Fin 3 → ℝ) (i : Fin N_x) :
    EuclideanSpace ℝ (Fin (3 * (2 * halfWidth - 1))) := WithLp.toLp 2 fun idx ↦
    let p := (Equiv.prodComm (Fin (2 * halfWidth - 1)) (Fin 3)).trans finProdFinEquiv
      |>.symm idx
    (U (i + Fin.ofNat N_x (p.1.1 + 2) - Fin.ofNat N_x halfWidth) p.2 -
      U (i + Fin.ofNat N_x (p.1.1 + 1) - Fin.ofNat N_x halfWidth) p.2) / dx

/-- Unfolding formula for `localDiffFeature`. -/
theorem localDiffFeature_def {N_x : ℕ} [NeZero N_x] (halfWidth : ℕ) (dx : ℝ)
    (U : Fin N_x → Fin 3 → ℝ) (i : Fin N_x) :
    localDiffFeature halfWidth dx U i = WithLp.toLp 2 fun idx ↦
      let p := (Equiv.prodComm (Fin (2 * halfWidth - 1)) (Fin 3)).trans finProdFinEquiv
        |>.symm idx
      (U (i + Fin.ofNat N_x (p.1.1 + 2) - Fin.ofNat N_x halfWidth) p.2 -
        U (i + Fin.ofNat N_x (p.1.1 + 1) - Fin.ofNat N_x halfWidth) p.2) / dx := rfl

/-- Shift equivariance of `localStencil`. -/
theorem localStencil_periodicShift {N_x : ℕ} [NeZero N_x] (halfWidth : ℕ) (s : Fin N_x)
    (U : Fin N_x → Fin 3 → ℝ) (i : Fin N_x) :
    localStencil halfWidth (periodicShift s U) i = localStencil halfWidth U (i + s) := by
  ext idx; simp only [localStencil, periodicShift]; congr 2; abel

/-- Shift equivariance of `localDiffFeature`. -/
theorem localDiffFeature_periodicShift {N_x : ℕ} [NeZero N_x] (halfWidth : ℕ) (dx : ℝ)
    (s : Fin N_x) (U : Fin N_x → Fin 3 → ℝ) (i : Fin N_x) :
    localDiffFeature halfWidth dx (periodicShift s U) i =
      localDiffFeature halfWidth dx U (i + s) := by
  ext idx; simp only [localDiffFeature, periodicShift]; congr 2 <;> congr 1 <;> abel

/-- Vanishing of `localDiffFeature` on spatially constant fields. -/
@[simp] theorem localDiffFeature_const {N_x : ℕ} [NeZero N_x] (halfWidth : ℕ) (dx : ℝ)
    (c : Fin 3 → ℝ) (i : Fin N_x) :
    localDiffFeature halfWidth dx (fun _ ↦ c) i = 0 := by ext idx; simp [localDiffFeature]

/-- Zeroth-order local RBF-KRR closure evaluated on `localStencil`. -/
def zerothOrderLocalClosure {N_x N₀ : ℕ} [NeZero N_x] (halfWidth : ℕ) (eps0 lam0 : ℝ)
    (centers0 : Fin N₀ → EuclideanSpace ℝ (Fin (3 * (2 * halfWidth))))
    (Y0 : Matrix (Fin N₀) (Fin 3) ℝ) (U : Fin N_x → Fin 3 → ℝ) (i : Fin N_x) : Fin 3 → ℝ :=
  let A0 := krrCoeffMatrix (gramMatrix (rbfKernel eps0) centers0) lam0 Y0
  krrPredictor (rbfKernel eps0) centers0 A0 (localStencil halfWidth U i)

/-- Unfolding formula for `zerothOrderLocalClosure`. -/
theorem zerothOrderLocalClosure_def {N_x N₀ : ℕ} [NeZero N_x] (halfWidth : ℕ) (eps0 lam0 : ℝ)
    (centers0 : Fin N₀ → EuclideanSpace ℝ (Fin (3 * (2 * halfWidth))))
    (Y0 : Matrix (Fin N₀) (Fin 3) ℝ) (U : Fin N_x → Fin 3 → ℝ) (i : Fin N_x) :
    zerothOrderLocalClosure halfWidth eps0 lam0 centers0 Y0 U i =
      krrPredictor (rbfKernel eps0) centers0
        (krrCoeffMatrix (gramMatrix (rbfKernel eps0) centers0) lam0 Y0)
        (localStencil halfWidth U i) := rfl

/-- First-order residual local RBF-KRR closure adding a difference-feature KRR term to
`zerothOrderLocalClosure`. -/
def firstOrderLocalClosure {N_x N₀ N₁ : ℕ} [NeZero N_x] (halfWidth : ℕ) (dx eps0 lam0 eps1 lam1 : ℝ)
    (centers0 : Fin N₀ → EuclideanSpace ℝ (Fin (3 * (2 * halfWidth))))
    (Y0 : Matrix (Fin N₀) (Fin 3) ℝ)
    (centers1 : Fin N₁ → EuclideanSpace ℝ (Fin (3 * (2 * halfWidth - 1))))
    (Y1 : Matrix (Fin N₁) (Fin 3) ℝ) (U : Fin N_x → Fin 3 → ℝ) (i : Fin N_x) : Fin 3 → ℝ :=
  let A1 := krrCoeffMatrix (gramMatrix (rbfKernel eps1) centers1) lam1 Y1
  zerothOrderLocalClosure halfWidth eps0 lam0 centers0 Y0 U i +
    krrPredictor (rbfKernel eps1) centers1 A1 (localDiffFeature halfWidth dx U i)

/-- Unfolding formula for `firstOrderLocalClosure`. -/
theorem firstOrderLocalClosure_def {N_x N₀ N₁ : ℕ} [NeZero N_x] (halfWidth : ℕ)
    (dx eps0 lam0 eps1 lam1 : ℝ)
    (centers0 : Fin N₀ → EuclideanSpace ℝ (Fin (3 * (2 * halfWidth))))
    (Y0 : Matrix (Fin N₀) (Fin 3) ℝ)
    (centers1 : Fin N₁ → EuclideanSpace ℝ (Fin (3 * (2 * halfWidth - 1))))
    (Y1 : Matrix (Fin N₁) (Fin 3) ℝ) (U : Fin N_x → Fin 3 → ℝ) (i : Fin N_x) :
    firstOrderLocalClosure halfWidth dx eps0 lam0 eps1 lam1 centers0 Y0 centers1 Y1 U i =
      zerothOrderLocalClosure halfWidth eps0 lam0 centers0 Y0 U i +
        krrPredictor (rbfKernel eps1) centers1
          (krrCoeffMatrix (gramMatrix (rbfKernel eps1) centers1) lam1 Y1)
          (localDiffFeature halfWidth dx U i) := rfl

/-- Translation equivariance of `zerothOrderLocalClosure` under `periodicShift`. -/
theorem zerothOrderLocalClosure_periodicShift {N_x N₀ : ℕ} [NeZero N_x] (halfWidth : ℕ)
    (eps0 lam0 : ℝ) (centers0 : Fin N₀ → EuclideanSpace ℝ (Fin (3 * (2 * halfWidth))))
    (Y0 : Matrix (Fin N₀) (Fin 3) ℝ) (s : Fin N_x) (U : Fin N_x → Fin 3 → ℝ) (i : Fin N_x) :
    zerothOrderLocalClosure halfWidth eps0 lam0 centers0 Y0 (periodicShift s U) i =
      zerothOrderLocalClosure halfWidth eps0 lam0 centers0 Y0 U (i + s) := by
  simp only [zerothOrderLocalClosure, localStencil_periodicShift]

/-- Translation equivariance of `firstOrderLocalClosure` under `periodicShift`. -/
theorem firstOrderLocalClosure_periodicShift {N_x N₀ N₁ : ℕ} [NeZero N_x] (halfWidth : ℕ)
    (dx eps0 lam0 eps1 lam1 : ℝ)
    (centers0 : Fin N₀ → EuclideanSpace ℝ (Fin (3 * (2 * halfWidth))))
    (Y0 : Matrix (Fin N₀) (Fin 3) ℝ)
    (centers1 : Fin N₁ → EuclideanSpace ℝ (Fin (3 * (2 * halfWidth - 1))))
    (Y1 : Matrix (Fin N₁) (Fin 3) ℝ) (s : Fin N_x) (U : Fin N_x → Fin 3 → ℝ) (i : Fin N_x) :
    firstOrderLocalClosure halfWidth dx eps0 lam0 eps1 lam1 centers0 Y0 centers1 Y1
        (periodicShift s U) i =
      firstOrderLocalClosure halfWidth dx eps0 lam0 eps1 lam1 centers0 Y0 centers1 Y1 U
        (i + s) := by
  simp only [firstOrderLocalClosure, zerothOrderLocalClosure_periodicShift,
    localDiffFeature_periodicShift]

/-- Translation equivariance of `macroConservativeUpdate` for any shift-equivariant flux `G_hat`. -/
theorem macroConservativeUpdate_periodicShift {N_x : ℕ} [NeZero N_x] (dt dx : ℝ)
    (G_hat : (Fin N_x → Fin 3 → ℝ) → Fin N_x → Fin 3 → ℝ)
    (hG : ∀ s U i, G_hat (periodicShift s U) i = G_hat U (i + s))
    (s : Fin N_x) (U : Fin N_x → Fin 3 → ℝ) :
    macroConservativeUpdate dt dx (periodicShift s U) (G_hat (periodicShift s U)) =
      periodicShift s (macroConservativeUpdate dt dx U (G_hat U)) := by
  ext i a; simp only [macroConservativeUpdate, periodicShift, hG]
  rw [show i - 1 + s = i + s - 1 by abel]

end ClosureRepresentations

/-! ### 3. Benchmark Parameters, Periodic Initial Conditions, and Evaluation Metrics -/

section BenchmarkAndMetrics

/-- Periodic distance `inf_{k ∈ ℤ} |x - μ + L k|` on a circle of length `L`. -/
def periodicDist (L x mu : ℝ) : ℝ := sInf (Set.range fun k : ℤ ↦ |x - mu + L * (k : ℝ)|)

/-- Unfolding formula for `periodicDist`. -/
theorem periodicDist_def (L x mu : ℝ) :
    periodicDist L x mu = sInf (Set.range fun k : ℤ ↦ |x - mu + L * (k : ℝ)|) := rfl

/-- Nonnegativity of `periodicDist`. -/
theorem periodicDist_nonneg (L x mu : ℝ) : 0 ≤ periodicDist L x mu :=
  Real.sInf_nonneg fun _ ⟨_, hk⟩ ↦ hk ▸ abs_nonneg _

/-- Upper bound on `periodicDist` by any integer-shifted representative. -/
theorem periodicDist_le (L x mu : ℝ) (k : ℤ) : periodicDist L x mu ≤ |x - mu + L * (k : ℝ)| :=
  csInf_le ⟨0, fun _ ⟨_, hm⟩ ↦ hm ▸ abs_nonneg _⟩ ⟨k, rfl⟩

/-- Closed-form realization of `periodicDist L x μ` for `0 < L` via nearest-integer rounding. -/
theorem periodicDist_eq_min {L : ℝ} (hL : 0 < L) (x mu : ℝ) :
    let k₀ : ℤ := -⌊(x - mu) / L + 1 / 2⌋
    periodicDist L x mu = |x - mu + L * (k₀ : ℝ)| ∧ periodicDist L x mu ≤ L / 2 := by
  intro k₀; set y : ℝ := (x - mu) / L; set n : ℤ := ⌊y + 1 / 2⌋
  have hle : (n : ℝ) ≤ y + 1 / 2 := Int.floor_le (y + 1 / 2)
  have hlt : y + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one (y + 1 / 2)
  have hy_bound : |y - (n : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hny : -(1 / 2 : ℝ) ≤ y - (n : ℝ) := (abs_le.mp hy_bound).1
  have hyn : y - (n : ℝ) ≤ 1 / 2 := (abs_le.mp hy_bound).2
  have hmin_k : ∀ k : ℤ, |y - (n : ℝ)| ≤ |y + (k : ℝ)| := fun k ↦ by
    set m : ℤ := -k; rw [show (k : ℝ) = -(m : ℝ) by simp [m], ← sub_eq_add_neg]
    rcases lt_trichotomy m n with hmn | hmn | hmn
    · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
      exact hy_bound.trans ((by linarith : 1 / 2 ≤ y - (m : ℝ)).trans (le_abs_self _))
    · rw [hmn]
    · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hmn
      exact hy_bound.trans ((by linarith : 1 / 2 ≤ (m : ℝ) - y).trans
        ((le_abs_self _).trans (abs_sub_comm _ _).le))
  have hy_eq : x - mu = L * y := by simp only [y]; field_simp [hL.ne']
  have heq₀ : x - mu + L * (k₀ : ℝ) = L * (y - (n : ℝ)) := by
    change x - mu + L * ((-n : ℤ) : ℝ) = _; rw [hy_eq]; push_cast; ring
  have hval : periodicDist L x mu = |x - mu + L * (k₀ : ℝ)| := by
    refine le_antisymm (periodicDist_le L x mu k₀) (le_csInf ⟨|x - mu + L * (k₀ : ℝ)|, k₀, rfl⟩ ?_)
    rintro _ ⟨k, rfl⟩; dsimp only
    rw [heq₀, hy_eq, show L * y + L * (k : ℝ) = L * (y + (k : ℝ)) by ring, abs_mul, abs_mul,
      abs_of_pos hL]; exact mul_le_mul_of_nonneg_left (hmin_k k) hL.le
  have hhalf : |x - mu + L * (k₀ : ℝ)| ≤ L / 2 := by
    rw [heq₀, abs_mul, abs_of_pos hL]; nlinarith [hy_bound]
  exact ⟨hval, hval ▸ hhalf⟩

/-- Symmetry of `periodicDist` in `x` and `μ`. -/
theorem periodicDist_symm (L x mu : ℝ) : periodicDist L x mu = periodicDist L mu x := by
  have heq : (Set.range fun k : ℤ ↦ |x - mu + L * (k : ℝ)|) =
      Set.range fun k : ℤ ↦ |mu - x + L * (k : ℝ)| := by
    ext r; constructor <;> rintro ⟨k, rfl⟩ <;> refine ⟨-k, ?_⟩ <;>
      dsimp only <;> rw [← abs_neg] <;> congr 1 <;> push_cast <;> ring
  rw [periodicDist, periodicDist, heq]

/-- Periodicity of `periodicDist` under shifts by integer multiples of `L`. -/
theorem periodicDist_periodic_left (L x mu : ℝ) (m : ℤ) :
    periodicDist L (x + L * (m : ℝ)) mu = periodicDist L x mu := by
  have heq : (Set.range fun k : ℤ ↦ |(x + L * (m : ℝ)) - mu + L * (k : ℝ)|) =
      Set.range fun k : ℤ ↦ |x - mu + L * (k : ℝ)| := by
    ext r; constructor
    · rintro ⟨k, rfl⟩; exact ⟨m + k, by dsimp only; push_cast; ring_nf⟩
    · rintro ⟨k, rfl⟩; exact ⟨k - m, by dsimp only; push_cast; ring_nf⟩
  rw [periodicDist, periodicDist, heq]

/-- Constant unit initial density `ρ₀(x) = 1`. -/
def icDensity (_ : ℝ) : ℝ := 1

/-- Unfolding formula for `icDensity`. -/
theorem icDensity_def (x : ℝ) : icDensity x = 1 := rfl

/-- Zero initial bulk velocity `u₀(x) = 0`. -/
def icVelocity (_ : ℝ) : ℝ := 0

/-- Unfolding formula for `icVelocity`. -/
theorem icVelocity_def (x : ℝ) : icVelocity x = 0 := rfl

/-- Multi-bump periodic Gaussian initial temperature
`θ₀(x) = 1 + ∑_l A_l exp(-(d_per(x, μ_l)/σ_l)^2)`. -/
def icTemperature {P : ℕ} (A σ μ : Fin P → ℝ) (x : ℝ) : ℝ :=
  1 + ∑ l : Fin P, A l * Real.exp (-((periodicDist 2 x (μ l) / σ l) ^ 2))

/-- Unfolding formula for `icTemperature`. -/
theorem icTemperature_def {P : ℕ} (A σ μ : Fin P → ℝ) (x : ℝ) :
    icTemperature A σ μ x =
      1 + ∑ l : Fin P, A l * Real.exp (-((periodicDist 2 x (μ l) / σ l) ^ 2)) := rfl

/-- Lower bound `1 ≤ icTemperature A σ μ x` when all amplitudes `A l` are nonnegative. -/
theorem icTemperature_ge_one {P : ℕ} {A : Fin P → ℝ} (hA : ∀ l, 0 ≤ A l) (σ μ : Fin P → ℝ)
    (x : ℝ) : 1 ≤ icTemperature A σ μ x := by
  have hsum : 0 ≤ ∑ l : Fin P, A l * Real.exp (-((periodicDist 2 x (μ l) / σ l) ^ 2)) :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hA l) (Real.exp_pos _).le
  change 1 ≤ 1 + ∑ l : Fin P, A l * Real.exp (-((periodicDist 2 x (μ l) / σ l) ^ 2)); linarith

/-- Number of spatial cells `N_x = 256` in the kinetic benchmark. -/
def nxBench : ℕ := 256

/-- Number of discrete velocity nodes `N_v = 128` in the kinetic benchmark. -/
def nvBench : ℕ := 128

/-- Spatial cell width `Δx = 2 / N_x` on `[-1, 1]`. -/
def dxBench : ℝ := 2 / (nxBench : ℝ)

/-- Velocity grid spacing `Δv = 16 / N_v` on `[-8, 8]`. -/
def dvBench : ℝ := 16 / (nvBench : ℝ)

/-- Knudsen number `Kn = 10^(-3)` used in the kinetic benchmark. -/
def knBench : ℝ := (10 : ℝ) ^ (-3 : ℤ)

/-- Maximum discrete velocity bound `v_max = 8` used for the CFL time step. -/
def maxVelBoundBench : ℝ := 8

/-- Benchmark time step `Δt = 0.9 Δx / (2 v_max)`. -/
def dtBench : ℝ := (9 / 10 : ℝ) * (dxBench / (2 * maxVelBoundBench))

/-- Number of time steps `455` in the benchmark rollout. -/
def nStepsBench : ℕ := 455

/-- Final simulation time `T = nStepsBench * Δt`. -/
def tFinalBench : ℝ := (nStepsBench : ℝ) * dtBench

/-- Spatial cell midpoint `x_i = -1 + (i + 1/2) (2 / N_x)` on `[-1, 1]`. -/
def spatialMidpoint (N_x : ℕ) (i : Fin N_x) : ℝ := -1 + ((i : ℝ) + 1 / 2) * (2 / (N_x : ℝ))

/-- Unfolding formula for `spatialMidpoint`. -/
theorem spatialMidpoint_def (N_x : ℕ) (i : Fin N_x) :
    spatialMidpoint N_x i = -1 + ((i : ℝ) + 1 / 2) * (2 / (N_x : ℝ)) := rfl

/-- Velocity quadrature midpoint `v_k = -8 + (k + 1/2) (16 / N_v)` on `[-8, 8]`. -/
def velocityMidpoint (N_v : ℕ) (k : Fin N_v) : ℝ := -8 + ((k : ℝ) + 1 / 2) * (16 / (N_v : ℝ))

/-- Unfolding formula for `velocityMidpoint`. -/
theorem velocityMidpoint_def (N_v : ℕ) (k : Fin N_v) :
    velocityMidpoint N_v k = -8 + ((k : ℝ) + 1 / 2) * (16 / (N_v : ℝ)) := rfl

/-- Exact rational values of `dxBench`, `dvBench`, `dtBench`, and `tFinalBench`. -/
theorem bench_constants_exact :
    dxBench = 0.0078125 ∧ dvBench = 0.125 ∧
      dtBench = 4.39453125e-4 ∧ tFinalBench = 0.199951171875 := by
  norm_num [dxBench, dvBench, dtBench, tFinalBench, nxBench, nvBench, maxVelBoundBench, nStepsBench]

/-- Injectivity of the uniform velocity grid `velocityMidpoint N_v`. -/
theorem velocityMidpoint_injective (N_v : ℕ) : Function.Injective (velocityMidpoint N_v) := by
  intro j k hjk; by_cases hN : N_v = 0
  · subst hN; exact Fin.elim0 j
  have hdv : (0 : ℝ) < 16 / (N_v : ℝ) :=
    div_pos (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
  simp only [velocityMidpoint] at hjk
  have h2 := mul_right_cancel₀ hdv.ne' (by linarith :
    ((j : ℝ) + 1 / 2) * (16 / (N_v : ℝ)) = ((k : ℝ) + 1 / 2) * (16 / (N_v : ℝ)))
  exact Fin.ext (Nat.cast_injective (by linarith : (j : ℝ) = (k : ℝ)))

/-- Exact KRR center counts reported for the benchmark experiments. -/
theorem krr_center_budgets_exact :
    72 * 114 = 8208 ∧ 72 * 57 + 72 * 57 = 8208 ∧ 72 * 56 = 4032 ∧
    72 * 28 + 72 * 28 = 4032 ∧ 72 * 112 = 8064 ∧ 72 * 56 + 72 * 56 = 8064 := by norm_num

/-- Discrete spatial `L^2` norm `√(Δx ∑_i |p_i|^2)`. -/
def discreteL2Norm {N_x : ℕ} (dx : ℝ) (p : Fin N_x → ℝ) : ℝ :=
  Real.sqrt (dx * ∑ i : Fin N_x, |p i| ^ 2)

/-- Unfolding formula for `discreteL2Norm`. -/
theorem discreteL2Norm_def {N_x : ℕ} (dx : ℝ) (p : Fin N_x → ℝ) :
    discreteL2Norm dx p = Real.sqrt (dx * ∑ i : Fin N_x, |p i| ^ 2) := rfl

/-- Nonnegativity of `discreteL2Norm`. -/
theorem discreteL2Norm_nonneg {N_x : ℕ} (dx : ℝ) (p : Fin N_x → ℝ) : 0 ≤ discreteL2Norm dx p :=
  Real.sqrt_nonneg _

/-- Scaling identity relating `discreteL2Norm` to the Euclidean `L^2` norm on `Fin N_x`. -/
theorem discreteL2Norm_eq_sqrt_mul_eucl {N_x : ℕ} {dx : ℝ} (hdx : 0 ≤ dx) (p : Fin N_x → ℝ) :
    discreteL2Norm dx p = Real.sqrt dx * ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin N_x))‖ := by
  rw [discreteL2Norm, Real.sqrt_mul hdx, PiLp.norm_eq_of_L2]; rfl

/-- Triangle inequality for `discreteL2Norm` when `0 ≤ dx`. -/
theorem discreteL2Norm_add_le {N_x : ℕ} {dx : ℝ} (hdx : 0 ≤ dx) (p q : Fin N_x → ℝ) :
    discreteL2Norm dx (p + q) ≤ discreteL2Norm dx p + discreteL2Norm dx q := by
  rw [discreteL2Norm_eq_sqrt_mul_eucl hdx, discreteL2Norm_eq_sqrt_mul_eucl hdx,
    discreteL2Norm_eq_sqrt_mul_eucl hdx, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le (WithLp.toLp 2 p) (WithLp.toLp 2 q))
    (Real.sqrt_nonneg _)

/-- Definiteness of `discreteL2Norm` for `0 < dx`. -/
theorem discreteL2Norm_eq_zero_iff {N_x : ℕ} {dx : ℝ} (hdx : 0 < dx) (p : Fin N_x → ℝ) :
    discreteL2Norm dx p = 0 ↔ p = 0 := by
  rw [discreteL2Norm_eq_sqrt_mul_eucl hdx.le, mul_eq_zero,
    eq_false (Real.sqrt_pos.mpr hdx).ne', false_or, norm_eq_zero]
  exact ⟨fun h ↦ by ext i; exact congrFun (congrArg WithLp.ofLp h) i, fun h ↦ by subst h; rfl⟩

/-- Relative discrete `L^2` error `‖p_true - p_pred‖_dx / ‖p_true‖_dx`. -/
def fieldRelError {N_x : ℕ} (dx : ℝ) (p_true p_pred : Fin N_x → ℝ) : ℝ :=
  discreteL2Norm dx (p_true - p_pred) / discreteL2Norm dx p_true

/-- Unfolding formula for `fieldRelError`. -/
theorem fieldRelError_def {N_x : ℕ} (dx : ℝ) (p_true p_pred : Fin N_x → ℝ) :
    fieldRelError dx p_true p_pred =
      discreteL2Norm dx (p_true - p_pred) / discreteL2Norm dx p_true := rfl

/-- Mean relative macroscopic error across `M` trajectories and `4` macroscopic fields. -/
def familyMacroError {N_x M : ℕ} (dx : ℝ)
    (trueFields predFields : Fin M → Fin 4 → Fin N_x → ℝ) : ℝ :=
  (1 / (4 * (M : ℝ))) * ∑ tau : Fin M, ∑ c : Fin 4,
    fieldRelError dx (trueFields tau c) (predFields tau c)

/-- Unfolding formula for `familyMacroError`. -/
theorem familyMacroError_def {N_x M : ℕ} (dx : ℝ)
    (trueFields predFields : Fin M → Fin 4 → Fin N_x → ℝ) :
    familyMacroError dx trueFields predFields =
      (1 / (4 * (M : ℝ))) * ∑ tau : Fin M, ∑ c : Fin 4,
        fieldRelError dx (trueFields tau c) (predFields tau c) := rfl

/-- Combined validation objective summing unimodal and bimodal family macroscopic errors. -/
def validationObjective {N_x M₁ M₂ : ℕ} (dx : ℝ)
    (trueI predI : Fin M₁ → Fin 4 → Fin N_x → ℝ)
    (trueII predII : Fin M₂ → Fin 4 → Fin N_x → ℝ) : ℝ :=
  familyMacroError dx trueI predI + familyMacroError dx trueII predII

/-- Unfolding formula for `validationObjective`. -/
theorem validationObjective_def {N_x M₁ M₂ : ℕ} (dx : ℝ)
    (trueI predI : Fin M₁ → Fin 4 → Fin N_x → ℝ)
    (trueII predII : Fin M₂ → Fin 4 → Fin N_x → ℝ) :
    validationObjective dx trueI predI trueII predII =
      familyMacroError dx trueI predI + familyMacroError dx trueII predII := rfl

/-- Nonnegativity of `fieldRelError`. -/
theorem fieldRelError_nonneg {N_x : ℕ} (dx : ℝ) (p_true p_pred : Fin N_x → ℝ) :
    0 ≤ fieldRelError dx p_true p_pred :=
  div_nonneg (discreteL2Norm_nonneg dx _) (discreteL2Norm_nonneg dx _)

/-- Nonnegativity of `familyMacroError`. -/
theorem familyMacroError_nonneg {N_x M : ℕ} (dx : ℝ)
    (trueFields predFields : Fin M → Fin 4 → Fin N_x → ℝ) :
    0 ≤ familyMacroError dx trueFields predFields :=
  mul_nonneg (div_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg M)))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ fieldRelError_nonneg dx _ _)

/-- Zero characterization of `familyMacroError` when `0 < dx`, `0 < M`, and target fields are
nonzero. -/
theorem familyMacroError_eq_zero_iff {N_x M : ℕ} {dx : ℝ} (hdx : 0 < dx) (hM : 0 < M)
    {trueFields predFields : Fin M → Fin 4 → Fin N_x → ℝ}
    (htrue_ne : ∀ tau c, trueFields tau c ≠ 0) :
    familyMacroError dx trueFields predFields = 0 ↔ predFields = trueFields := by
  have hpref : 0 < (1 / (4 * (M : ℝ))) := by positivity
  rw [familyMacroError, mul_eq_zero, eq_false hpref.ne', false_or,
    Finset.sum_eq_zero_iff_of_nonneg fun (tau : Fin M) _ ↦
      Finset.sum_nonneg fun (c : Fin 4) _ ↦ fieldRelError_nonneg dx (trueFields tau c)
        (predFields tau c)]
  constructor
  · intro h; ext tau c i
    have htau := (Finset.sum_eq_zero_iff_of_nonneg fun (c : Fin 4) _ ↦
      fieldRelError_nonneg dx (trueFields tau c) (predFields tau c)).mp
      (h tau (Finset.mem_univ tau)) c (Finset.mem_univ c)
    rw [fieldRelError, div_eq_zero_iff] at htau
    rcases htau with hnum | hden
    · have hi := congrFun ((discreteL2Norm_eq_zero_iff hdx _).mp hnum) i
      simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hi; exact hi.symm
    · exact absurd ((discreteL2Norm_eq_zero_iff hdx _).mp hden) (htrue_ne tau c)
  · intro h; subst h; intro tau _; refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp [fieldRelError, discreteL2Norm]

end BenchmarkAndMetrics

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section FVWitnesses

/-- Non-vacuity witness for the nonzero kinetic-minus-Rusanov flux discrepancy at zero heat flux. -/
theorem witness_flux_discrepancy_nonzero :
    let v : Fin 4 → ℝ := ![-3, -1, 1, 3]
    let ω : Fin 4 → ℝ := fun _ ↦ 1
    let g : Fin 4 → ℝ := ![1 / 8, 3 / 8, 3 / 8, 1 / 8]
    kinMomentInterfaceFlux v ω (fun k ↦ 1 * g k) (fun k ↦ 2 * g k) ≠
      macRusanovFlux (macroState 1 0 3) (macroState 2 0 3) := by
  intro v ω g
  refine kinMomentInterfaceFlux_ne_macRusanovFlux (fun _ ↦ zero_le_one) ?_ ?_ ?_ (by norm_num) ?_
    (by norm_num)
  · intro k; fin_cases k <;> norm_num [g]
  · simp [g, Fin.sum_univ_four]; norm_num
  · simp [v, g, Fin.sum_univ_four]
  · simp [v, g, Fin.sum_univ_four]; norm_num

/-- Non-vacuity witness for local RBF-KRR shift equivariance, positive definite regularized Gram
matrix, and rollout conservation. -/
theorem witness_local_closures_and_conservation :
    let c0 : Fin 2 → EuclideanSpace ℝ (Fin (3 * (2 * 5))) := ![0, WithLp.toLp 2 (fun _ ↦ 1)]
    let c1 : Fin 2 → EuclideanSpace ℝ (Fin (3 * (2 * 5 - 1))) := ![0, WithLp.toLp 2 (fun _ ↦ 1)]
    let Y : Matrix (Fin 2) (Fin 3) ℝ := fun _ _ ↦ 1
    let R0 := zerothOrderLocalClosure (N_x := 12) 5 1 1 c0 Y
    let R1 := firstOrderLocalClosure (N_x := 12) 5 0.1 1 1 1 1 c0 Y c1 Y
    let U₀ : Fin 12 → Fin 3 → ℝ := fun i ↦ ![1 + (i : ℝ) / 12, 0, 1]
    (gramMatrix (rbfKernel 1) c0 + (1 : ℝ) • 1).PosDef ∧
      R0 (periodicShift 3 U₀) 2 = R0 U₀ (2 + 3) ∧
      R1 (periodicShift 3 U₀) 2 = R1 U₀ (2 + 3) ∧
      (∑ i : Fin 12, kineticHybridRollout 0.01 0.1
        (fun U i ↦ macRusanovFlux (U i) (U (i + 1))) R1 U₀ 4 i) = ∑ i : Fin 12, U₀ i := by
  intro c0 c1 Y R0 R1 U₀
  exact ⟨gramMatrix_rbfKernel_add_smul_one_posDef one_pos one_pos c0,
    zerothOrderLocalClosure_periodicShift 5 1 1 c0 Y 3 U₀ 2,
    firstOrderLocalClosure_periodicShift 5 0.1 1 1 1 1 c0 Y c1 Y 3 U₀ 2,
    sum_kineticHybridRollout_eq 0.01 0.1 _ R1 U₀ 4⟩

/-- Non-vacuity witness for periodic Gaussian initial temperature and `familyMacroError`. -/
theorem witness_ic_and_metrics :
    let A1 : Fin 1 → ℝ := ![2]; let sig1 : Fin 1 → ℝ := ![0.05]; let mu1 : Fin 1 → ℝ := ![0]
    let A2 : Fin 2 → ℝ := ![1.5, 2.5]; let sig2 : Fin 2 → ℝ := ![0.04, 0.06]
    let mu2 : Fin 2 → ℝ := ![-0.25, 0.25]
    1 ≤ icTemperature A1 sig1 mu1 0.5 ∧ 1 ≤ icTemperature A2 sig2 mu2 (-0.3) ∧
      familyMacroError (N_x := 4) (M := 2) 0.5 (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) = 0 := by
  intro A1 sig1 mu1 A2 sig2 mu2
  exact ⟨icTemperature_ge_one (fun l ↦ by fin_cases l; norm_num [A1]) sig1 mu1 0.5,
    icTemperature_ge_one (fun l ↦ by fin_cases l <;> norm_num [A2]) sig2 mu2 (-0.3),
    (familyMacroError_eq_zero_iff (by norm_num) (by decide) fun _ _ h0 ↦ by
      have := congrFun h0 0; norm_num at this).mpr rfl⟩

end FVWitnesses

end Papers.arxiv_2610_02564
