module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetan Singh, Harish Kumar, Deepak Bhoriya,
   Dinshaw S. Balsara, "Entropy stable numerical schemes for divergence diminishing Chew,
   Goldberger & Low equations for plasma flows", arXiv:2602.20757 (v2),
   https://arxiv.org/abs/2602.20757. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20757.ModelDefs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux

/-!
# Entropy Gradient, Godunov Functional, and Non-Conservative Orthogonality

Formalization of Sections 2, 3.1, 3.2 (orthogonality), 3.3 (Godunov potentials), and
Appendix B (`ncMatX`, `ncMatY`, Erratum 1) of `cas-sc-main.tex`
(`arXiv:2602.20757v2`) under standard Lean axioms. Flux derivatives and the PDE chain-rule
equivalence live in `FluxDerivatives.lean`, Lemma 3.1 and Errata 2--3 live in
`EntropyBalance.lean`, and Section 3.3 symmetrization lives in `Symmetrization.lean`.

## Main declarations

* Pressure tensor determinant `pressureTensor_det` and specific entropy formula
  `specificEntropy_eq_log_det`.
* Entropy gradient `hasFDerivAt_entropyFun` and trajectory chain rule
  `hasDerivAt_entropyFun_comp`.
* Godunov degree-1 functional `phiGodunovOfV_eq_phiGodunov`, Euler identity
  `phiGodunov_eq_dot_phiDerivAt`, gradient `hasFDerivAt_phiGodunovOfV`, and entropy potentials
  `potentialX_eq`, `potentialY_eq`.
* Non-conservative orthogonality (`entropyVar_dot_upsilonX`, `entropyVar_dot_upsilonY`,
  `entropyVar_dot_etaGlm`, `entropyVar_vecMul_ncMatX`, `entropyVar_vecMul_ncMatY`,
  `entropyVar_dot_fluxGlm_div`) and Erratum 1 (`ncMatY_row9_zero`).

## Source correspondence

* `cas-sc-main.tex` (`arXiv:2602.20757v2`):
  Section 2 (`\label{CGL_analysis}`), Section 3.1--3.2 (`\label{GLM_formulation}`),
  Section 3.3 Godunov potentials (`\eqref{eq:Phi}`--`\eqref{entropy_potential_y}`),
  and Appendix B (`\label{NC_CGL_Matrices}`; `cas-sc-main.tex:1374-1385` omits the 10th zero row
  of `C_y(U)`, formalized in `ncMatY_row9_zero`).
-/

public section

namespace Papers.arxiv_2602_20757

open scoped Matrix Topology

section EntropyGradient

/-- Determinant of the gyrotropic CGL pressure tensor `det(P) = p_∥ p_⊥²` (`L342`). -/
theorem pressureTensor_det {U : Fin 10 → ℝ} (hB : 0 < magSq U) :
    (pressureTensor U).det = U 4 * pPerp U ^ 2 := by
  have hunit := unitBSq_sum hB
  rw [pressureTensor_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.isValue]
  have h01 : ((0 : Fin 3) = 1) = False := by simp
  have h02 : ((0 : Fin 3) = 2) = False := by simp
  have h10 : ((1 : Fin 3) = 0) = False := by simp
  have h12 : ((1 : Fin 3) = 2) = False := by simp
  have h20 : ((2 : Fin 3) = 0) = False := by simp
  have h21 : ((2 : Fin 3) = 1) = False := by simp
  simp only [↓reduceIte, h01, h02, h10, h12, h20, h21, mul_one, mul_zero, zero_add]
  linear_combination (pPerp U ^ 2 * (U 4 - pPerp U)) * hunit

/-- Specific entropy in terms of the pressure tensor determinant (`L342`). -/
theorem specificEntropy_eq_log_det {U : Fin 10 → ℝ} (hB : 0 < magSq U) :
    specificEntropy U = Real.log ((pressureTensor U).det / U 0 ^ 5) := by
  rw [specificEntropy_apply, pressureTensor_det hB]

/-- Continuous linear functional `h ↦ v ⬝ᵥ h` on `Fin 10 → ℝ`. -/
noncomputable def dotProductCLM (v : Fin 10 → ℝ) : (Fin 10 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 10, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) i

theorem dotProductCLM_def (v : Fin 10 → ℝ) :
    dotProductCLM v =
      ∑ i : Fin 10, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) i := by
  rfl

@[simp] theorem dotProductCLM_apply (v h : Fin 10 → ℝ) :
    dotProductCLM v h = v ⬝ᵥ h := by
  simp [dotProductCLM_def, dotProduct]

/-- Coordinate projection continuous linear functional on `Fin 10 → ℝ`. -/
noncomputable def projCLM (i : Fin 10) : (Fin 10 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) i

theorem projCLM_def (i : Fin 10) :
    projCLM i = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) i := by rfl

@[simp] theorem projCLM_apply (i : Fin 10) (v : Fin 10 → ℝ) : projCLM i v = v i := by rfl

/-- Fréchet derivative of the `i`-th coordinate projection on `Fin 10 → ℝ`. -/
theorem hasFDerivAt_proj (i : Fin 10) (U : Fin 10 → ℝ) :
    HasFDerivAt (fun x : Fin 10 → ℝ ↦ x i) (projCLM i) U := by
  rw [projCLM_def]
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) i).hasFDerivAt

/-- Quotient rule for Fréchet derivatives on `Fin 10 → ℝ`. -/
theorem hasFDerivAt_div_real {f g : (Fin 10 → ℝ) → ℝ}
    {f' g' : (Fin 10 → ℝ) →L[ℝ] ℝ} {U : Fin 10 → ℝ}
    (hf : HasFDerivAt f f' U) (hg : HasFDerivAt g g' U) (hg0 : g U ≠ 0) :
    HasFDerivAt (fun x ↦ f x / g x) ((1 / g U) • f' - (f U / g U ^ 2) • g') U := by
  have hinv := (hasFDerivAt_inv hg0).comp U hg
  have hmul := hf.mul hinv
  refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
  · simp [div_eq_mul_inv]
  · ext v
    simp [div_eq_mul_inv]
    ring

/-- Explicit conservative gradient `∇_U p_⊥` of perpendicular pressure `pPerp`. -/
noncomputable def pPerpGrad (U : Fin 10 → ℝ) : Fin 10 → ℝ := fun i ↦
  match i.1 with
  | 0 => velSq U / 2 | 1 => -vx U | 2 => -vy U | 3 => -vz U
  | 4 => -(1 / 2 : ℝ) | 5 => 1
  | 6 => -U 6 | 7 => -U 7 | 8 => -U 8 | _ => -U 9

theorem pPerpGrad_def (U : Fin 10 → ℝ) :
    pPerpGrad U = fun i ↦
      match i.1 with
      | 0 => velSq U / 2 | 1 => -vx U | 2 => -vy U | 3 => -vz U
      | 4 => -(1 / 2 : ℝ) | 5 => 1
      | 6 => -U 6 | 7 => -U 7 | 8 => -U 8 | _ => -U 9 := by rfl

@[simp] theorem pPerpGrad_apply (U : Fin 10 → ℝ) (i : Fin 10) :
    pPerpGrad U i =
      match i.1 with
      | 0 => velSq U / 2 | 1 => -vx U | 2 => -vy U | 3 => -vz U
      | 4 => -(1 / 2 : ℝ) | 5 => 1
      | 6 => -U 6 | 7 => -U 7 | 8 => -U 8 | _ => -U 9 := by rfl

theorem pPerpGrad_zero (U : Fin 10 → ℝ) : pPerpGrad U 0 = velSq U / 2 := by rfl
theorem pPerpGrad_one (U : Fin 10 → ℝ) : pPerpGrad U 1 = -vx U := by rfl
theorem pPerpGrad_two (U : Fin 10 → ℝ) : pPerpGrad U 2 = -vy U := by rfl
theorem pPerpGrad_three (U : Fin 10 → ℝ) : pPerpGrad U 3 = -vz U := by rfl
theorem pPerpGrad_four (U : Fin 10 → ℝ) : pPerpGrad U 4 = -(1 / 2 : ℝ) := by rfl
theorem pPerpGrad_five (U : Fin 10 → ℝ) : pPerpGrad U 5 = 1 := by rfl
theorem pPerpGrad_six (U : Fin 10 → ℝ) : pPerpGrad U 6 = -U 6 := by rfl
theorem pPerpGrad_seven (U : Fin 10 → ℝ) : pPerpGrad U 7 = -U 7 := by rfl
theorem pPerpGrad_eight (U : Fin 10 → ℝ) : pPerpGrad U 8 = -U 8 := by rfl
theorem pPerpGrad_nine (U : Fin 10 → ℝ) : pPerpGrad U 9 = -U 9 := by rfl

/-- Explicit expansion of `∑ i : Fin 10, f i`. -/
theorem sum_fin10 (f : Fin 10 → ℝ) :
    (∑ i : Fin 10, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

/-- Fréchet derivative of `vx` whenever `U 0 ≠ 0`. -/
theorem hasFDerivAt_vx {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt vx ((1 / U 0) • projCLM 1 - (vx U / U 0) • projCLM 0) U := by
  have h := hasFDerivAt_div_real (hasFDerivAt_proj 1 U) (hasFDerivAt_proj 0 U) hρ
  have hfn : vx = fun x ↦ x 1 / x 0 := funext vx_apply
  rw [← hfn] at h
  convert h using 1
  ext v
  simp only [sub_apply, smul_apply, projCLM_apply, smul_eq_mul, vx_apply]
  field_simp [hρ]

/-- Fréchet derivative of `vy` whenever `U 0 ≠ 0`. -/
theorem hasFDerivAt_vy {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt vy ((1 / U 0) • projCLM 2 - (vy U / U 0) • projCLM 0) U := by
  have h := hasFDerivAt_div_real (hasFDerivAt_proj 2 U) (hasFDerivAt_proj 0 U) hρ
  have hfn : vy = fun x ↦ x 2 / x 0 := funext vy_apply
  rw [← hfn] at h
  convert h using 1
  ext v
  simp only [sub_apply, smul_apply, projCLM_apply, smul_eq_mul, vy_apply]
  field_simp [hρ]

/-- Fréchet derivative of `vz` whenever `U 0 ≠ 0`. -/
theorem hasFDerivAt_vz {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt vz ((1 / U 0) • projCLM 3 - (vz U / U 0) • projCLM 0) U := by
  have h := hasFDerivAt_div_real (hasFDerivAt_proj 3 U) (hasFDerivAt_proj 0 U) hρ
  have hfn : vz = fun x ↦ x 3 / x 0 := funext vz_apply
  rw [← hfn] at h
  convert h using 1
  ext v
  simp only [sub_apply, smul_apply, projCLM_apply, smul_eq_mul, vz_apply]
  field_simp [hρ]

/-- Fréchet derivative of `pPerp` whenever `U 0 ≠ 0`. -/
theorem hasFDerivAt_pPerp {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt pPerp (dotProductCLM (pPerpGrad U)) U := by
  have hvelSq : HasFDerivAt velSq
      (((2 * vx U) • ((1 / U 0) • projCLM 1 - (vx U / U 0) • projCLM 0)) +
        ((2 * vy U) • ((1 / U 0) • projCLM 2 - (vy U / U 0) • projCLM 0)) +
        ((2 * vz U) • ((1 / U 0) • projCLM 3 - (vz U / U 0) • projCLM 0))) U := by
    have h1 := ((hasFDerivAt_vx hρ).pow 2)
    have h2 := ((hasFDerivAt_vy hρ).pow 2)
    have h3 := ((hasFDerivAt_vz hρ).pow 2)
    refine (((h1.add h2).add h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · simp [velSq_apply, vx_apply, vy_apply, vz_apply]
    · ext v; simp
  have hmagSq : HasFDerivAt magSq
      ((2 * U 6) • projCLM 6 + (2 * U 7) • projCLM 7 + (2 * U 8) • projCLM 8) U := by
    have h6 := (hasFDerivAt_proj 6 U).pow 2
    have h7 := (hasFDerivAt_proj 7 U).pow 2
    have h8 := (hasFDerivAt_proj 8 U).pow 2
    refine (((h6.add h7).add h8).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · simp [magSq_apply]
    · ext v; simp
  have hkin := (hasFDerivAt_proj 0 U).mul hvelSq
  have hp := ((((hasFDerivAt_proj 5 U).sub (hkin.const_mul (1 / 2 : ℝ))).sub
    (hmagSq.const_mul (1 / 2 : ℝ))).sub ((hasFDerivAt_proj 4 U).const_mul (1 / 2 : ℝ))).sub
    (((hasFDerivAt_proj 9 U).pow 2).const_mul (1 / 2 : ℝ))
  have hp_eq : pPerp =ᶠ[𝓝 U] fun V ↦
      V 5 - 1 / 2 * (V 0 * velSq V) - 1 / 2 * magSq V - 1 / 2 * V 4 - 1 / 2 * V 9 ^ 2 :=
    Filter.Eventually.of_forall pPerp_def
  refine (hp.congr_of_eventuallyEq hp_eq).congr_fderiv ?_
  ext v
  simp only [dotProductCLM_apply, dotProduct, sum_fin10, pPerpGrad_zero, pPerpGrad_one,
    pPerpGrad_two, pPerpGrad_three, pPerpGrad_four, pPerpGrad_five, pPerpGrad_six,
    pPerpGrad_seven, pPerpGrad_eight, pPerpGrad_nine, sub_apply, add_apply, smul_apply,
    projCLM_apply, smul_eq_mul, velSq_apply, vx_apply, vy_apply, vz_apply]
  field_simp [hρ]
  ring

/-- Gradient of the mathematical entropy `ℰ(U) = -ρ s` equals `entropyVar U` (`L344-348`). -/
theorem hasFDerivAt_entropyFun {U : Fin 10 → ℝ} (hU : IsPositiveState U) :
    HasFDerivAt entropyFun (dotProductCLM (entropyVar U)) U := by
  obtain ⟨hρ_pos, h4_pos, hp_pos⟩ := isPositiveState_iff.mp hU
  have hρ : U 0 ≠ 0 := hρ_pos.ne'
  have h4 : U 4 ≠ 0 := h4_pos.ne'
  have hp : pPerp U ≠ 0 := hp_pos.ne'
  have hpCont : ContinuousAt pPerp U := (hasFDerivAt_pPerp hρ).continuousAt
  have hPos0 : ∀ᶠ V in 𝓝 U, 0 < V 0 := (continuousAt_apply 0 U).eventually (lt_mem_nhds hρ_pos)
  have hPos4 : ∀ᶠ V in 𝓝 U, 0 < V 4 := (continuousAt_apply 4 U).eventually (lt_mem_nhds h4_pos)
  have hPosP : ∀ᶠ V in 𝓝 U, 0 < pPerp V := hpCont.eventually (lt_mem_nhds hp_pos)
  have heq : entropyFun =ᶠ[𝓝 U] fun V ↦
      5 * V 0 * Real.log (V 0) - V 0 * Real.log (V 4) - 2 * V 0 * Real.log (pPerp V) := by
    filter_upwards [hPos0, hPos4, hPosP] with V hV0 hV4 hVP
    rw [entropyFun_apply, specificEntropy_apply,
      Real.log_div (mul_pos hV4 (pow_pos hVP 2)).ne' (pow_pos hV0 5).ne',
      Real.log_mul hV4.ne' (pow_pos hVP 2).ne', Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hL0 : HasFDerivAt (fun V : Fin 10 → ℝ ↦ Real.log (V 0))
      ((U 0)⁻¹ • projCLM 0) U := (hasFDerivAt_proj 0 U).log hρ
  have hL4 : HasFDerivAt (fun V : Fin 10 → ℝ ↦ Real.log (V 4))
      ((U 4)⁻¹ • projCLM 4) U := (hasFDerivAt_proj 4 U).log h4
  have hLP : HasFDerivAt (fun V : Fin 10 → ℝ ↦ Real.log (pPerp V))
      ((pPerp U)⁻¹ • dotProductCLM (pPerpGrad U)) U := (hasFDerivAt_pPerp hρ).log hp
  have hT1 := ((hasFDerivAt_proj 0 U).const_mul 5).mul hL0
  have hT2 := (hasFDerivAt_proj 0 U).mul hL4
  have hT3 := ((hasFDerivAt_proj 0 U).const_mul 2).mul hLP
  have hcomb := (hT1.sub hT2).sub hT3
  refine (hcomb.congr_of_eventuallyEq heq).congr_fderiv ?_
  ext v
  simp only [dotProductCLM_apply, dotProduct, sum_fin10, entropyVar_zero, entropyVar_one,
    entropyVar_two, entropyVar_three, entropyVar_four, entropyVar_five, entropyVar_six,
    entropyVar_seven, entropyVar_eight, entropyVar_nine, specificEntropy_apply, betaPerp_apply,
    betaPar_apply, pPerpGrad_zero, pPerpGrad_one, pPerpGrad_two, pPerpGrad_three,
    pPerpGrad_four, pPerpGrad_five, pPerpGrad_six, pPerpGrad_seven, pPerpGrad_eight,
    pPerpGrad_nine, vx_apply, vy_apply, vz_apply, velSq_apply, sub_apply, add_apply, smul_apply,
    projCLM_apply, smul_eq_mul]
  rw [Real.log_div (mul_pos h4_pos (pow_pos hp_pos 2)).ne' (pow_pos hρ_pos 5).ne',
    Real.log_mul h4 (pow_pos hp_pos 2).ne', Real.log_pow, Real.log_pow]
  push_cast
  set pp := pPerp U
  field_simp [hρ, h4, hp]
  ring

/-- Chain rule for entropy along a differentiable state curve `U : ℝ → Fin 10 → ℝ`. -/
theorem hasDerivAt_entropyFun_comp {U : ℝ → Fin 10 → ℝ} {U' : Fin 10 → ℝ} {t : ℝ}
    (hU : HasDerivAt U U' t) (hPos : IsPositiveState (U t)) :
    HasDerivAt (fun τ ↦ entropyFun (U τ)) (entropyVar (U t) ⬝ᵥ U') t := by
  have hFD := hasFDerivAt_entropyFun hPos
  exact NumericalAnalysis.SummationByParts.hasDerivAt_comp_of_gradient hU hFD.differentiableAt
    fun v ↦ by rw [hFD.fderiv, dotProductCLM_apply]

end EntropyGradient

section GodunovFunctional

/-- Godunov degree-1 functional evaluated at entropy variables matches `phiGodunov` (`L505-508`). -/
theorem phiGodunovOfV_eq_phiGodunov {U : Fin 10 → ℝ} (hU : IsPositiveState U) :
    phiGodunovOfV (entropyVar U) = phiGodunov U := by
  obtain ⟨hρ_pos, _, hp_pos⟩ := isPositiveState_iff.mp hU
  have hρ : U 0 ≠ 0 := hρ_pos.ne'
  have hp : pPerp U ≠ 0 := hp_pos.ne'
  simp only [phiGodunovOfV_apply, phiGodunov_apply, entropyVar_one, entropyVar_two,
    entropyVar_three, entropyVar_five, entropyVar_six, entropyVar_seven, entropyVar_eight,
    betaPerp_apply, vDotB_apply, vx_apply, vy_apply, vz_apply]
  set pp := pPerp U
  field_simp [hρ, hp]

private lemma phiDerivAt_0 (U : Fin 10 → ℝ) : phiDerivAt U 0 = 0 := by rw [phiDerivAt_apply]; rfl
private lemma phiDerivAt_1 (U : Fin 10 → ℝ) : phiDerivAt U 1 = U 6 := by rw [phiDerivAt_apply]; rfl
private lemma phiDerivAt_2 (U : Fin 10 → ℝ) : phiDerivAt U 2 = U 7 := by rw [phiDerivAt_apply]; rfl
private lemma phiDerivAt_3 (U : Fin 10 → ℝ) : phiDerivAt U 3 = U 8 := by rw [phiDerivAt_apply]; rfl
private lemma phiDerivAt_4 (U : Fin 10 → ℝ) : phiDerivAt U 4 = 0 := by rw [phiDerivAt_apply]; rfl
private lemma phiDerivAt_5 (U : Fin 10 → ℝ) : phiDerivAt U 5 = vDotB U := by
  rw [phiDerivAt_apply]; rfl
private lemma phiDerivAt_6 (U : Fin 10 → ℝ) : phiDerivAt U 6 = vx U := by
  rw [phiDerivAt_apply]; rfl
private lemma phiDerivAt_7 (U : Fin 10 → ℝ) : phiDerivAt U 7 = vy U := by
  rw [phiDerivAt_apply]; rfl
private lemma phiDerivAt_8 (U : Fin 10 → ℝ) : phiDerivAt U 8 = vz U := by
  rw [phiDerivAt_apply]; rfl
private lemma phiDerivAt_9 (U : Fin 10 → ℝ) : phiDerivAt U 9 = 0 := by rw [phiDerivAt_apply]; rfl

/-- Euler homogeneous degree-1 identity `Φ(U) = V(U) ⬝ᵥ Φ'(V(U))` (`L505`). -/
theorem phiGodunov_eq_dot_phiDerivAt (U : Fin 10 → ℝ) (hρ : U 0 ≠ 0) (hp : pPerp U ≠ 0) :
    phiGodunov U = entropyVar U ⬝ᵥ phiDerivAt U := by
  simp only [phiGodunov_apply, dotProduct, sum_fin10, phiDerivAt_0, phiDerivAt_1, phiDerivAt_2,
    phiDerivAt_3, phiDerivAt_4, phiDerivAt_5, phiDerivAt_6, phiDerivAt_7, phiDerivAt_8,
    phiDerivAt_9, entropyVar_one, entropyVar_two, entropyVar_three, entropyVar_five,
    entropyVar_six, entropyVar_seven, entropyVar_eight, betaPerp_apply, vDotB_apply, vx_apply,
    vy_apply, vz_apply]
  set pp := pPerp U
  field_simp [hρ, hp]
  ring

/-- Explicit gradient vector of `phiGodunovOfV` in entropy variables `V`. -/
noncomputable def phiGodunovOfVGrad (V : Fin 10 → ℝ) : Fin 10 → ℝ := fun i ↦
  match i.1 with
  | 1 => -V 6 / V 5 | 2 => -V 7 / V 5 | 3 => -V 8 / V 5
  | 5 => (V 1 * V 6 + V 2 * V 7 + V 3 * V 8) / V 5 ^ 2
  | 6 => -V 1 / V 5 | 7 => -V 2 / V 5 | 8 => -V 3 / V 5
  | _ => 0

theorem phiGodunovOfVGrad_def (V : Fin 10 → ℝ) :
    phiGodunovOfVGrad V = fun i ↦
      match i.1 with
      | 1 => -V 6 / V 5 | 2 => -V 7 / V 5 | 3 => -V 8 / V 5
      | 5 => (V 1 * V 6 + V 2 * V 7 + V 3 * V 8) / V 5 ^ 2
      | 6 => -V 1 / V 5 | 7 => -V 2 / V 5 | 8 => -V 3 / V 5
      | _ => 0 := by rfl

@[simp] theorem phiGodunovOfVGrad_apply (V : Fin 10 → ℝ) (i : Fin 10) :
    phiGodunovOfVGrad V i =
      match i.1 with
      | 1 => -V 6 / V 5 | 2 => -V 7 / V 5 | 3 => -V 8 / V 5
      | 5 => (V 1 * V 6 + V 2 * V 7 + V 3 * V 8) / V 5 ^ 2
      | 6 => -V 1 / V 5 | 7 => -V 2 / V 5 | 8 => -V 3 / V 5
      | _ => 0 := by rfl

/-- Gradient of `phiGodunovOfV` whenever `V 5 ≠ 0` (`L508-511`). -/
theorem hasFDerivAt_phiGodunovOfV {V : Fin 10 → ℝ} (h5 : V 5 ≠ 0) :
    HasFDerivAt phiGodunovOfV (dotProductCLM (phiGodunovOfVGrad V)) V := by
  have h16 := (hasFDerivAt_proj 1 V).mul (hasFDerivAt_proj 6 V)
  have h27 := (hasFDerivAt_proj 2 V).mul (hasFDerivAt_proj 7 V)
  have h38 := (hasFDerivAt_proj 3 V).mul (hasFDerivAt_proj 8 V)
  have hnum := ((h16.add h27).add h38).neg
  have hdiv := hasFDerivAt_div_real hnum (hasFDerivAt_proj 5 V) h5
  refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun W ↦ ?_)).congr_fderiv ?_
  · simp [phiGodunovOfV_apply]
  · ext h
    simp [dotProductCLM_apply, dotProduct, sum_fin10, phiGodunovOfVGrad_apply]
    field_simp [h5]
    ring

/-- At `V = entropyVar U`, `phiGodunovOfVGrad` equals `phiDerivAt U` (`L511`). -/
theorem phiGodunovOfVGrad_entropyVar {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) (hp : pPerp U ≠ 0) :
    phiGodunovOfVGrad (entropyVar U) = phiDerivAt U := by
  have h5' : -2 * (U 0 / pPerp U) ≠ 0 := by
    rw [neg_mul]
    exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero (div_ne_zero hρ hp))
  ext i
  fin_cases i <;>
    simp only [phiGodunovOfVGrad_apply, phiDerivAt_apply, entropyVar_one, entropyVar_two,
      entropyVar_three, entropyVar_five, entropyVar_six, entropyVar_seven, entropyVar_eight,
      betaPerp_apply, vDotB_apply, vx_apply, vy_apply, vz_apply]
  all_goals field_simp [hρ, hp, h5']

/-- Entropy-variable gradient of `phiGodunovOfV` at `entropyVar U` matches `phiDerivAt U`. -/
theorem hasFDerivAt_phiGodunovOfV_entropyVar {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) (hp : pPerp U ≠ 0) :
    HasFDerivAt phiGodunovOfV (dotProductCLM (phiDerivAt U)) (entropyVar U) := by
  have h5 : entropyVar U 5 ≠ 0 := by
    rw [entropyVar_five, betaPerp_apply]
    exact mul_ne_zero (by norm_num) (div_ne_zero hρ hp)
  rw [← phiGodunovOfVGrad_entropyVar hρ hp]
  exact hasFDerivAt_phiGodunovOfV h5

/-- Expansion of `E - Ψ²/2` in primitive-like conservative quantities. -/
theorem totalEnergy_sub_half_psi_sq (U : Fin 10 → ℝ) :
    U 5 - (1 / 2 : ℝ) * U 9 ^ 2 =
      (1 / 2 : ℝ) * (U 0 * velSq U + magSq U + U 4) + pPerp U := by
  rw [pPerp_def]; ring

/-- Entropy potential identity in `x`: `ℱ_x = V ⬝ᵥ f_x + Φ B_x - q_x` (`L520`). -/
theorem potentialX_eq {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) (h4 : U 4 ≠ 0) (hp : pPerp U ≠ 0)
    (ch : ℝ) :
    potentialX ch U = entropyVar U ⬝ᵥ fluxX ch U + phiGodunov U * U 6 - entropyFluxX U := by
  simp only [potentialX_apply, dotProduct, sum_fin10, entropyVar_zero, entropyVar_one,
    entropyVar_two, entropyVar_three, entropyVar_four, entropyVar_five, entropyVar_six,
    entropyVar_seven, entropyVar_eight, entropyVar_nine, fluxX_zero, fluxX_one, fluxX_two,
    fluxX_three, fluxX_four, fluxX_five, fluxX_six, fluxX_seven, fluxX_eight, fluxX_nine,
    phiGodunov_apply, entropyFluxX_apply, entropyFun_apply, cglEnergy_eq,
    totalEnergy_sub_half_psi_sq, betaPerp_apply, betaPar_apply, vDotB_apply, vx_apply, vy_apply,
    vz_apply, velSq_apply, magSq_apply]
  set pp := pPerp U
  field_simp [hρ, h4, hp]
  ring

/-- Entropy potential identity in `y`: `ℱ_y = V ⬝ᵥ f_y + Φ B_y - q_y` (`L521`). -/
theorem potentialY_eq {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) (h4 : U 4 ≠ 0) (hp : pPerp U ≠ 0)
    (ch : ℝ) :
    potentialY ch U = entropyVar U ⬝ᵥ fluxY ch U + phiGodunov U * U 7 - entropyFluxY U := by
  simp only [potentialY_apply, dotProduct, sum_fin10, entropyVar_zero, entropyVar_one,
    entropyVar_two, entropyVar_three, entropyVar_four, entropyVar_five, entropyVar_six,
    entropyVar_seven, entropyVar_eight, entropyVar_nine, fluxY_zero, fluxY_one, fluxY_two,
    fluxY_three, fluxY_four, fluxY_five, fluxY_six, fluxY_seven, fluxY_eight, fluxY_nine,
    phiGodunov_apply, entropyFluxY_apply, entropyFun_apply, cglEnergy_eq,
    totalEnergy_sub_half_psi_sq, betaPerp_apply, betaPar_apply, vDotB_apply, vx_apply, vy_apply,
    vz_apply, velSq_apply, magSq_apply]
  set pp := pPerp U
  field_simp [hρ, h4, hp]
  ring

end GodunovFunctional

section NonConservativeAndAppendixB

private lemma upsilonX_eq_val (U : Fin 10 → ℝ) :
    upsilonX U 0 = 0 ∧ upsilonX U 1 = 0 ∧ upsilonX U 2 = 0 ∧ upsilonX U 3 = 0 ∧
      upsilonX U 4 = 0 ∧ upsilonX U 5 = U 9 * vx U ∧ upsilonX U 6 = 0 ∧
      upsilonX U 7 = 0 ∧ upsilonX U 8 = 0 ∧ upsilonX U 9 = vx U := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [upsilonX_apply]; rfl)

private lemma upsilonY_eq_val (U : Fin 10 → ℝ) :
    upsilonY U 0 = 0 ∧ upsilonY U 1 = 0 ∧ upsilonY U 2 = 0 ∧ upsilonY U 3 = 0 ∧
      upsilonY U 4 = 0 ∧ upsilonY U 5 = U 9 * vy U ∧ upsilonY U 6 = 0 ∧
      upsilonY U 7 = 0 ∧ upsilonY U 8 = 0 ∧ upsilonY U 9 = vy U := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [upsilonY_apply]; rfl)

/-- Orthogonality of GLM non-conservative vector `Υ_x` to `V` (`L476`). -/
theorem entropyVar_dot_upsilonX (U : Fin 10 → ℝ) : entropyVar U ⬝ᵥ upsilonX U = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := upsilonX_eq_val U
  simp only [dotProduct, sum_fin10, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, entropyVar_five,
    entropyVar_nine]
  ring

/-- Orthogonality of GLM non-conservative vector `Υ_y` to `V` (`L476`). -/
theorem entropyVar_dot_upsilonY (U : Fin 10 → ℝ) : entropyVar U ⬝ᵥ upsilonY U = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := upsilonY_eq_val U
  simp only [dotProduct, sum_fin10, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, entropyVar_five,
    entropyVar_nine]
  ring

/-- Zero rows `0, 6, 7, 8, 9` of `ncMatX`. -/
theorem ncMatX_row_zero (U : Fin 10 → ℝ) (j : Fin 10) :
    ncMatX U 0 j = 0 ∧ ncMatX U 6 j = 0 ∧ ncMatX U 7 j = 0 ∧
      ncMatX U 8 j = 0 ∧ ncMatX U 9 j = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [ncMatX_def, Matrix.of_apply]; fin_cases j <;> rfl)

/-- Zero rows `0, 6, 7, 8, 9` of `ncMatY`. -/
theorem ncMatY_row_zero (U : Fin 10 → ℝ) (j : Fin 10) :
    ncMatY U 0 j = 0 ∧ ncMatY U 6 j = 0 ∧ ncMatY U 7 j = 0 ∧
      ncMatY U 8 j = 0 ∧ ncMatY U 9 j = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [ncMatY_def, Matrix.of_apply]; fin_cases j <;> rfl)

/-- Identity `B_x = b_x |B|` whenever `|B| ≠ 0`. -/
theorem magX_eq_unit {U : Fin 10 → ℝ} (hbn : magNorm U ≠ 0) :
    U 6 = unitBX U * magNorm U := by rw [unitBX_apply, div_mul_cancel₀ _ hbn]

/-- Identity `B_y = b_y |B|` whenever `|B| ≠ 0`. -/
theorem magY_eq_unit {U : Fin 10 → ℝ} (hbn : magNorm U ≠ 0) :
    U 7 = unitBY U * magNorm U := by rw [unitBY_apply, div_mul_cancel₀ _ hbn]

/-- Identity `B_z = b_z |B|` whenever `|B| ≠ 0`. -/
theorem magZ_eq_unit {U : Fin 10 → ℝ} (hbn : magNorm U ≠ 0) :
    U 8 = unitBZ U * magNorm U := by rw [unitBZ_apply, div_mul_cancel₀ _ hbn]

/-- Row-orthogonality of Appendix B matrix `C_x(U)` to `V` (`L480`). -/
theorem entropyVar_vecMul_ncMatX {U : Fin 10 → ℝ} (hU : IsPositiveState U)
    (hB : 0 < magSq U) : entropyVar U ᵥ* ncMatX U = 0 := by
  obtain ⟨hρ_pos, h4_pos, hp_pos⟩ := isPositiveState_iff.mp hU
  have hρ : U 0 ≠ 0 := hρ_pos.ne'
  have h4 : U 4 ≠ 0 := h4_pos.ne'
  have hp : pPerp U ≠ 0 := hp_pos.ne'
  have hbn : magNorm U ≠ 0 := by
    rw [magNorm_apply, ← magSq_apply]
    exact (Real.sqrt_pos.mpr hB).ne'
  have hb6 := magX_eq_unit hbn
  have hb7 := magY_eq_unit hbn
  have hb8 := magZ_eq_unit hbn
  ext j
  obtain ⟨z0, z6, z7, z8, z9⟩ := ncMatX_row_zero U j
  simp only [Matrix.vecMul, dotProduct, sum_fin10, Pi.zero_apply, z0, z6, z7, z8, z9, mul_zero,
    zero_add, add_zero]
  rw [ncMatX_def]
  set pp := pPerp U
  set bx := unitBX U
  set by_ := unitBY U
  set bz := unitBZ U
  set bn := magNorm U
  set vx_ := vx U
  set vy_ := vy U
  set vz_ := vz U
  have hvel : velSq U = vx_ ^ 2 + vy_ ^ 2 + vz_ ^ 2 := by
    dsimp only [vx_, vy_, vz_]
    rw [velSq_apply, vx_apply, vy_apply, vz_apply]
  have hbv : vDotUnitB U = vx_ * bx + vy_ * by_ + vz_ * bz := by
    dsimp only [vx_, vy_, vz_, bx, by_, bz]
    rw [vDotUnitB_apply, vx_apply, vy_apply, vz_apply]
  have hfn3 : ((3 : Fin 10) : ℕ) = 3 := rfl
  have hfn4 : ((4 : Fin 10) : ℕ) = 4 := rfl
  have hfn5 : ((5 : Fin 10) : ℕ) = 5 := rfl
  fin_cases j <;>
    (simp only [Matrix.of_apply, Fin.val_one, Fin.val_two, hfn3, hfn4, hfn5,
       entropyVar_one, entropyVar_two, entropyVar_three, entropyVar_four,
       entropyVar_five, betaPerp_apply, betaPar_apply, ncGamma_apply, ncTheta1X_apply,
       ncTheta2X_apply, ncTheta3X_apply, deltaP_apply, hb6, hb7, hb8, hvel, hbv]
     change _ = 0
     simp only [show vx U = vx_ from rfl, show vy U = vy_ from rfl, show vz U = vz_ from rfl,
       show unitBX U = bx from rfl, show unitBY U = by_ from rfl, show unitBZ U = bz from rfl,
       show magNorm U = bn from rfl, show pPerp U = pp from rfl]
     field_simp [hρ, h4, hp, hbn]
     ring)

/-- Row-orthogonality of Appendix B matrix `C_y(U)` to `V` (`L480`). -/
theorem entropyVar_vecMul_ncMatY {U : Fin 10 → ℝ} (hU : IsPositiveState U)
    (hB : 0 < magSq U) : entropyVar U ᵥ* ncMatY U = 0 := by
  obtain ⟨hρ_pos, h4_pos, hp_pos⟩ := isPositiveState_iff.mp hU
  have hρ : U 0 ≠ 0 := hρ_pos.ne'
  have h4 : U 4 ≠ 0 := h4_pos.ne'
  have hp : pPerp U ≠ 0 := hp_pos.ne'
  have hbn : magNorm U ≠ 0 := by
    rw [magNorm_apply, ← magSq_apply]
    exact (Real.sqrt_pos.mpr hB).ne'
  have hb6 := magX_eq_unit hbn
  have hb7 := magY_eq_unit hbn
  have hb8 := magZ_eq_unit hbn
  ext j
  obtain ⟨z0, z6, z7, z8, z9⟩ := ncMatY_row_zero U j
  simp only [Matrix.vecMul, dotProduct, sum_fin10, Pi.zero_apply, z0, z6, z7, z8, z9, mul_zero,
    zero_add, add_zero]
  rw [ncMatY_def]
  set pp := pPerp U
  set bx := unitBX U
  set by_ := unitBY U
  set bz := unitBZ U
  set bn := magNorm U
  set vx_ := vx U
  set vy_ := vy U
  set vz_ := vz U
  have hvel : velSq U = vx_ ^ 2 + vy_ ^ 2 + vz_ ^ 2 := by
    dsimp only [vx_, vy_, vz_]
    rw [velSq_apply, vx_apply, vy_apply, vz_apply]
  have hbv : vDotUnitB U = vx_ * bx + vy_ * by_ + vz_ * bz := by
    dsimp only [vx_, vy_, vz_, bx, by_, bz]
    rw [vDotUnitB_apply, vx_apply, vy_apply, vz_apply]
  have hfn3 : ((3 : Fin 10) : ℕ) = 3 := rfl
  have hfn4 : ((4 : Fin 10) : ℕ) = 4 := rfl
  have hfn5 : ((5 : Fin 10) : ℕ) = 5 := rfl
  fin_cases j <;>
    (simp only [Matrix.of_apply, Fin.val_one, Fin.val_two, hfn3, hfn4, hfn5,
       entropyVar_one, entropyVar_two, entropyVar_three, entropyVar_four,
       entropyVar_five, betaPerp_apply, betaPar_apply, ncGamma_apply, ncTheta1Y_apply,
       ncTheta2Y_apply, ncTheta3Y_apply, deltaP_apply, hb6, hb7, hb8, hvel, hbv]
     change _ = 0
     simp only [show vx U = vx_ from rfl, show vy U = vy_ from rfl, show vz U = vz_ from rfl,
       show unitBX U = bx from rfl, show unitBY U = by_ from rfl, show unitBZ U = bz from rfl,
       show magNorm U = bn from rfl, show pPerp U = pp from rfl]
     field_simp [hρ, h4, hp, hbn]
     ring)

/-- Erratum 1 (`cas-sc-main.tex:1374-1385`): Appendix B omits the 10th zero row of `C_y(U)`. -/
theorem ncMatY_row9_zero (U : Fin 10 → ℝ) (j : Fin 10) : ncMatY U 9 j = 0 :=
  (ncMatY_row_zero U j).2.2.2.2

private lemma fluxGlmX_zero (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmX ch U 0 = 0 := by
  rw [fluxGlmX_apply]; rfl
private lemma fluxGlmX_one (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmX ch U 1 = 0 := by
  rw [fluxGlmX_apply]; rfl
private lemma fluxGlmX_two (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmX ch U 2 = 0 := by
  rw [fluxGlmX_apply]; rfl
private lemma fluxGlmX_three (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmX ch U 3 = 0 := by
  rw [fluxGlmX_apply]; rfl
private lemma fluxGlmX_four (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmX ch U 4 = 0 := by
  rw [fluxGlmX_apply]; rfl
private lemma fluxGlmX_five (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmX ch U 5 = ch * U 9 * U 6 := by
  rw [fluxGlmX_apply]; rfl
private lemma fluxGlmX_six (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmX ch U 6 = ch * U 9 := by
  rw [fluxGlmX_apply]; rfl
private lemma fluxGlmX_seven (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmX ch U 7 = 0 := by
  rw [fluxGlmX_apply]; rfl
private lemma fluxGlmX_eight (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmX ch U 8 = 0 := by
  rw [fluxGlmX_apply]; rfl
private lemma fluxGlmX_nine (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmX ch U 9 = ch * U 6 := by
  rw [fluxGlmX_apply]; rfl

private lemma fluxGlmY_zero (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmY ch U 0 = 0 := by
  rw [fluxGlmY_apply]; rfl
private lemma fluxGlmY_one (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmY ch U 1 = 0 := by
  rw [fluxGlmY_apply]; rfl
private lemma fluxGlmY_two (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmY ch U 2 = 0 := by
  rw [fluxGlmY_apply]; rfl
private lemma fluxGlmY_three (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmY ch U 3 = 0 := by
  rw [fluxGlmY_apply]; rfl
private lemma fluxGlmY_four (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmY ch U 4 = 0 := by
  rw [fluxGlmY_apply]; rfl
private lemma fluxGlmY_five (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmY ch U 5 = ch * U 9 * U 7 := by
  rw [fluxGlmY_apply]; rfl
private lemma fluxGlmY_six (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmY ch U 6 = 0 := by
  rw [fluxGlmY_apply]; rfl
private lemma fluxGlmY_seven (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmY ch U 7 = ch * U 9 := by
  rw [fluxGlmY_apply]; rfl
private lemma fluxGlmY_eight (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmY ch U 8 = 0 := by
  rw [fluxGlmY_apply]; rfl
private lemma fluxGlmY_nine (ch : ℝ) (U : Fin 10 → ℝ) : fluxGlmY ch U 9 = ch * U 7 := by
  rw [fluxGlmY_apply]; rfl

/-- Directional derivative of `fluxGlmX ch (U · y)` at `x`. -/
lemma hasDerivAt_fluxGlmX_comp (ch : ℝ) {γ : ℝ → Fin 10 → ℝ} {γ' : Fin 10 → ℝ} {x : ℝ}
    (hγ : HasDerivAt γ γ' x) :
    HasDerivAt (fun ξ ↦ fluxGlmX ch (γ ξ))
      (fun i ↦ if i = 5 then ch * (γ' 9 * γ x 6 + γ x 9 * γ' 6)
        else if i = 6 then ch * γ' 9 else if i = 9 then ch * γ' 6 else 0) x := by
  rw [hasDerivAt_pi]
  intro i
  have hi : ∀ j : Fin 10, HasDerivAt (fun ξ ↦ γ ξ j) (γ' j) x := hasDerivAt_pi.mp hγ
  fin_cases i
  · simpa [fluxGlmX_zero] using hasDerivAt_const x (0 : ℝ)
  · simpa [fluxGlmX_one] using hasDerivAt_const x (0 : ℝ)
  · simpa [fluxGlmX_two] using hasDerivAt_const x (0 : ℝ)
  · simpa [fluxGlmX_three] using hasDerivAt_const x (0 : ℝ)
  · simpa [fluxGlmX_four] using hasDerivAt_const x (0 : ℝ)
  · simpa [fluxGlmX_five, mul_assoc] using ((hi 9).mul (hi 6)).const_mul ch
  · simpa [fluxGlmX_six] using (hi 9).const_mul ch
  · simpa [fluxGlmX_seven] using hasDerivAt_const x (0 : ℝ)
  · simpa [fluxGlmX_eight] using hasDerivAt_const x (0 : ℝ)
  · simpa [fluxGlmX_nine] using (hi 6).const_mul ch

/-- Directional derivative of `fluxGlmY ch (U x ·)` at `y`. -/
lemma hasDerivAt_fluxGlmY_comp (ch : ℝ) {γ : ℝ → Fin 10 → ℝ} {γ' : Fin 10 → ℝ} {y : ℝ}
    (hγ : HasDerivAt γ γ' y) :
    HasDerivAt (fun η ↦ fluxGlmY ch (γ η))
      (fun i ↦ if i = 5 then ch * (γ' 9 * γ y 7 + γ y 9 * γ' 7)
        else if i = 7 then ch * γ' 9 else if i = 9 then ch * γ' 7 else 0) y := by
  rw [hasDerivAt_pi]
  intro i
  have hi : ∀ j : Fin 10, HasDerivAt (fun η ↦ γ η j) (γ' j) y := hasDerivAt_pi.mp hγ
  fin_cases i
  · simpa [fluxGlmY_zero] using hasDerivAt_const y (0 : ℝ)
  · simpa [fluxGlmY_one] using hasDerivAt_const y (0 : ℝ)
  · simpa [fluxGlmY_two] using hasDerivAt_const y (0 : ℝ)
  · simpa [fluxGlmY_three] using hasDerivAt_const y (0 : ℝ)
  · simpa [fluxGlmY_four] using hasDerivAt_const y (0 : ℝ)
  · simpa [fluxGlmY_five, mul_assoc] using ((hi 9).mul (hi 7)).const_mul ch
  · simpa [fluxGlmY_six] using hasDerivAt_const y (0 : ℝ)
  · simpa [fluxGlmY_seven] using (hi 9).const_mul ch
  · simpa [fluxGlmY_eight] using hasDerivAt_const y (0 : ℝ)
  · simpa [fluxGlmY_nine] using (hi 7).const_mul ch

/-- Pointwise GLM flux divergence orthogonality `V(U)^T (∇ · f_{glm}) = 0` (`L366-370`). -/
theorem entropyVar_dot_fluxGlm_div (ch : ℝ) {U : ℝ → ℝ → Fin 10 → ℝ} {x y : ℝ}
    (hx : DifferentiableAt ℝ (fun ξ ↦ U ξ y) x)
    (hy : DifferentiableAt ℝ (fun η ↦ U x η) y) :
    entropyVar (U x y) ⬝ᵥ
      (deriv (fun ξ ↦ fluxGlmX ch (U ξ y)) x + deriv (fun η ↦ fluxGlmY ch (U x η)) y) = 0 := by
  rw [(hasDerivAt_fluxGlmX_comp ch hx.hasDerivAt).deriv,
    (hasDerivAt_fluxGlmY_comp ch hy.hasDerivAt).deriv]
  simp only [dotProduct, sum_fin10, Pi.add_apply, entropyVar_five, entropyVar_six,
    entropyVar_seven, entropyVar_nine]
  norm_num
  ring

/-- GLM non-conservative vector `η_{glm} = (0, 0, 0, Ψ v, 0, v) · ∇Ψ` in 2D
(`cas-sc-main.tex:312-319, 373`). -/
noncomputable def etaGlm (U : ℝ → ℝ → Fin 10 → ℝ) (x y : ℝ) : Fin 10 → ℝ :=
  deriv (fun ξ ↦ U ξ y 9) x • upsilonX (U x y) +
    deriv (fun η ↦ U x η 9) y • upsilonY (U x y)

theorem etaGlm_def (U : ℝ → ℝ → Fin 10 → ℝ) (x y : ℝ) :
    etaGlm U x y =
      deriv (fun ξ ↦ U ξ y 9) x • upsilonX (U x y) +
        deriv (fun η ↦ U x η 9) y • upsilonY (U x y) := by rfl

@[simp] theorem etaGlm_apply (U : ℝ → ℝ → Fin 10 → ℝ) (x y : ℝ) (i : Fin 10) :
    etaGlm U x y i =
      deriv (fun ξ ↦ U ξ y 9) x * upsilonX (U x y) i +
        deriv (fun η ↦ U x η 9) y * upsilonY (U x y) i := by rfl

/-- Pointwise orthogonality `V(U)^T η_{glm} = 0` (`cas-sc-main.tex:373`, Eq.
`\eqref{entropy_glm_condition_2}`). -/
theorem entropyVar_dot_etaGlm (U : ℝ → ℝ → Fin 10 → ℝ) (x y : ℝ) :
    entropyVar (U x y) ⬝ᵥ etaGlm U x y = 0 := by
  rw [etaGlm_def, dotProduct_add, dotProduct_smul, dotProduct_smul,
    entropyVar_dot_upsilonX, entropyVar_dot_upsilonY, smul_zero, smul_zero, add_zero]

end NonConservativeAndAppendixB

end Papers.arxiv_2602_20757
