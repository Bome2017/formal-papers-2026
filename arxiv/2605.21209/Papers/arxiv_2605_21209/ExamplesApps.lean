module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Aksamit, Małgorzata M. O'Reilly,
   Zbigniew Palmowski, "Sensitivity analysis of Stochastic Fluid Models: Stationary and
   transient quantities with applications", arXiv:2605.21209, https://arxiv.org/abs/2605.21209.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21209.TransientPosStart
public import Papers.arxiv_2605_21209.Stationary
public import PaperLib.Probability.Distributions.PhaseType

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Sections 5.2 and 5.3: Hydro-Power Generation and Insurer Ruin Applications

Complete formalization of Subsections 5.2 (`\label{ex:appl}`, `L4619-4959`) and 5.3
(`\label{ex:insurance}`, `L5014-5283`) of `arXiv:2605.21209` (`sens_sfms_2024_v32.tex`).

## Main declarations

* Subsection 5.2 (`\label{ex:appl}`, hydro-power generation system):
  `hydroGenPP`, `hydroGenPM`, `hydroGenMP`, `hydroGenMM`, `hydroGen`,
  `isMarkovGenerator_hydroGen`, `hydroRatesPos`, `hydroRatesNeg`, `hydroTheta`,
  `hydroParamRatesPos`, `hydroParamRatesNeg`, `isFluidRateSplit_hydro`,
  `hydroCheckPmp`, `hydroHatPpp`, `hydroHatPpp_row_four_zero`, `hydroHatPp0`, `hydroHatT0m`,
  `hydroHatT00`, `hydroHatT0p`, `hydroBarPpp`, `hydroW`, `hydroL`, `hydroAlphaInit`,
  `hydro_paramDeriv_alpha_mul_L`, `hydro_paramDeriv_L`, `hydro_paramDeriv_W`,
  `hydro_paramDeriv_inv_sub_Gpm_checkPmp`, `hydro_paramDeriv_Q_blocks`,
  `hydro_coordMatrixDeriv_cPos_inv`, `hydro_coordMatrixDeriv_absCNeg_inv`.
* Subsection 5.3 (`\label{ex:insurance}`, insurer ruin with 2-Erlang(2) mixture claims):
  `insureClaimInit`, `insureClaimSubintensity`, `insureClaim_isInit`,
  `insureClaim_isSubintensity`, `insureClaim_isProb_and_mean`, `insureGen`,
  `insureRatesPos`, `insureRatesNeg`, `isMarkovGenerator_insureGen`,
  `insure_drift_pos_at_one_two`, `insure_coordMatrixDeriv_gen_zero`,
  `insure_coordMatrixDeriv_gen_one`, `insure_coordMatrixDeriv_Qmp_and_Qmm_zero`,
  `insure_coordMatrixDeriv_Qmp_and_Qmm_one`, `insureRuinProb`, `insureRuinProb_eq`,
  `insure_paramDeriv_ruinProb`, `insure_paramDeriv_D`,
  `insure_paramDeriv_psi_mul_exp_D`, `insure_laplace_expDeriv_D`.

## Source correspondence

`sens_sfms_2024_v32.tex` (`arXiv:2605.21209`):
* Section 5.2 (`L4619-4959`): `\label{ex:appl}`, generator `\eqref{e-T}`, parameters
  `\eqref{eq:ex2par}`, lifetime Laplace transform `\eqref{eq_L}`, and matrix sensitivities.
* Section 5.3 (`L5014-5283`): `\label{ex:insurance}`, fluid embedding of `Erlang(2, θ₁)` /
  `Erlang(2, θ₂)` mixture claims, sensitivities `\eqref{eq:psix_der}`--`\eqref{eq:mproduct_insure}`,
  and Laplace transform `\eqref{eq:exptrickD}`.

## Source discrepancies

1. In `L4848-4855`, the block display for `∂_θ Q(s; θ)` repeats `[∂_θ Q_{++}, ∂_θ Q_{+-}]` on
   the bottom row instead of `[∂_θ Q_{-+}, ∂_θ Q_{--}]`; we formalize all four exact blocks.
2. In `L4939-4941`, `-diag(e_6) |c_6|^{-2}` is simplified to scalar `-|c_6|^{-2}`, which holds
   as a `1 × 1` matrix because `|S_-| = 1`; we state
   `-((θ 5) ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Topology
open scoped BigOperators Kronecker Matrix Topology

namespace Papers.arxiv_2605_21209

/-! ### 1. Subsection 5.2: Hydro-Power Generation System (`\label{ex:appl}`, `L4619-4959`) -/

section HydroPowerExample

/-- `5 × 5` positive-phase generator subblock `T_{++}` (`\eqref{e-T}`, `L4641-4653`). -/
def hydroGenPP : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-83.9, 40.7, 0, 43.2, 0;
     180.2, -262.9, 0, 82.7, 0;
     1085.5, 314.9, -1440.0, 39.6, 0;
     0, 0, 17.6, -1440.0, 1422.4;
     0, 0, 62.3, 0, -64.8]

/-- `5 × 1` positive-to-negative generator subblock `T_{+-}` (`\eqref{e-T}`). -/
def hydroGenPM : Matrix (Fin 5) (Fin 1) ℝ := !![0; 0; 0; 0; 2.5]

/-- `1 × 5` negative-to-positive generator subblock `T_{-+}` (`\eqref{e-T}`). -/
def hydroGenMP : Matrix (Fin 1) (Fin 5) ℝ := !![0, 0, 0, 0, 39.4]

/-- `1 × 1` negative-phase generator subblock `T_{--}` (`\eqref{e-T}`). -/
def hydroGenMM : Matrix (Fin 1) (Fin 1) ℝ := !![-39.4]

/-- `6`-phase background Markov generator `T` on `(Fin 5 ⊕ Fin 1) ⊕ Empty` (`\eqref{e-T}`). -/
def hydroGen : Matrix ((Fin 5 ⊕ Fin 1) ⊕ Empty) ((Fin 5 ⊕ Fin 1) ⊕ Empty) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks hydroGenPP hydroGenPM hydroGenMP hydroGenMM) 0 0 0

/-- `hydroGen` is a conservative continuous-time Markov generator (`L4641-4653`). -/
theorem isMarkovGenerator_hydroGen : hydroGen.IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · rcases x with (i | j) | e <;> rcases y with (i' | j') | e'
    · have hii' : i ≠ i' := fun h ↦ hxy (congrArg Sum.inl (congrArg Sum.inl h))
      fin_cases i <;> fin_cases i' <;>
        simp only [hydroGen, hydroGenPP, Matrix.fromBlocks_apply₁₁, ne_eq, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, not_true_eq_false] at hii' ⊢ <;> norm_num
    · fin_cases i <;> fin_cases j' <;>
        simp only [hydroGen, hydroGenPM, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂] <;>
        norm_num
    · cases e'
    · fin_cases j; fin_cases i' <;>
        simp only [hydroGen, hydroGenMP, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁] <;>
        norm_num
    · fin_cases j; fin_cases j'; exact absurd rfl hxy
    · cases e'
    · cases e
    · cases e
    · cases e
  · rcases x with (i | j) | e
    · fin_cases i <;>
        simp [hydroGen, hydroGenPP, hydroGenPM, Fintype.sum_sum_type, Fin.sum_univ_five] <;>
        norm_num
    · fin_cases j
      simp [hydroGen, hydroGenMP, hydroGenMM, Fintype.sum_sum_type, Fin.sum_univ_five]
    · cases e

/-- Estimated positive deterioration rates `[c_1, ..., c_5]` (`L4661`). -/
def hydroRatesPos : Fin 5 → ℝ := ![0.004, 0.017, 0.020, 0.020, 0.001]

/-- Estimated maintenance rate `[c_6] = [-0.01]` (`L4661`). -/
def hydroRatesNeg : Fin 1 → ℝ := ![-(0.01)]

/-- Parameter vector `θ = [|c_1|, ..., |c_6|]` (`\eqref{eq:ex2par}`, `L4667-4674`). -/
def hydroTheta : Fin 6 → ℝ := ![0.004, 0.017, 0.020, 0.020, 0.001, 0.01]

/-- Parameterized positive rates `c_i(θ') = θ'_i` for `i = 1, ..., 5`. -/
def hydroParamRatesPos (θ' : Fin 6 → ℝ) (i : Fin 5) : ℝ := θ' i.castSucc

/-- Parameterized negative rate `c_6(θ') = -θ'_6` (`θ_6 = |c_6|`, `L4666`). -/
def hydroParamRatesNeg (θ' : Fin 6 → ℝ) (_ : Fin 1) : ℝ := -(θ' 5)

/-- `hydroRatesPos` and `hydroRatesNeg` satisfy `IsFluidRateSplit`. -/
theorem isFluidRateSplit_hydro : IsFluidRateSplit hydroRatesPos hydroRatesNeg := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> norm_num [hydroRatesPos]
  · fin_cases j; norm_num [hydroRatesNeg]

/-- Lower-boundary transition matrix `\check{P}_{-+}` (`L4703`). -/
def hydroCheckPmp : Matrix (Fin 1) (Fin 5) ℂ := Matrix.of fun _ j ↦ if j = 4 then 1 else 0

/-- Upper-boundary jump matrix `\hat{P}_{++}` (`L4712-4719`). -/
def hydroHatPpp : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j ↦ if i ≠ 4 ∧ j = 4 then 1 else 0

/-- Row `5` (`i = 4`) of `\hat{P}_{++}` vanishes while rows `1..4` (`i ≠ 4`) jump to phase `5`
(`j = 4`, `L4712-4719`). -/
theorem hydroHatPpp_row_four_zero (j : Fin 5) :
    hydroHatPpp 4 j = 0 ∧ ∀ i : Fin 5, i ≠ 4 → hydroHatPpp i 4 = 1 := by
  refine ⟨by simp [hydroHatPpp], fun i hi ↦ by simp [hydroHatPpp, hi]⟩

/-- Upper-boundary entrance matrix `\hat{P}_{+0}` (`L4721-4728`). -/
def hydroHatPp0 : Matrix (Fin 5) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 4 then 1 else 0

/-- Upper-boundary rate matrix `\hat{T}_{0-} = [0]` (`L4730`). -/
def hydroHatT0m : Matrix (Fin 1) (Fin 1) ℂ := 0

/-- Upper-boundary rate matrix `\hat{T}_{00} = [-64.8]` (`L4730`). -/
def hydroHatT00 : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (-64.8 : ℂ)

/-- Upper-boundary exit matrix `\hat{T}_{0+} = [0, 0, 0, 0, 64.8]` (`L4730`). -/
def hydroHatT0p : Matrix (Fin 1) (Fin 5) ℂ :=
  Matrix.of fun _ j ↦ if j = 4 then (64.8 : ℂ) else 0

/-- Upper-boundary Laplace transform `\bar{P}_{++}(s)` (`L4706`). -/
def hydroBarPpp (s : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  hydroHatPpp +
    hydroHatPp0 * (s • (1 : Matrix (Fin 1) (Fin 1) ℂ) - hydroHatT00)⁻¹ * hydroHatT0p

/-- First-passage-to-`1` Laplace transform
`W(s; θ) = (I - G_{+-}^{(0,1)} \check{P}_{-+})⁻¹ H_{++}^{(0,1)}` (`L4694`). -/
def hydroW (Gpm : Matrix (Fin 5) (Fin 1) ℂ) (Hpp : Matrix (Fin 5) (Fin 5) ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  ((1 : Matrix (Fin 5) (Fin 5) ℂ) - Gpm * hydroCheckPmp)⁻¹ * Hpp

/-- Lifetime Laplace transform `L(s; θ) = W(s; θ) \bar{P}_{++}(s) 1`
(`\eqref{eq_L}`, `L4688-4690`). -/
def hydroL (s : ℂ) (Gpm : Matrix (Fin 5) (Fin 1) ℂ) (Hpp : Matrix (Fin 5) (Fin 5) ℂ) :
    Matrix (Fin 5) Unit ℂ :=
  hydroW Gpm Hpp * hydroBarPpp s * sfmOnesCol (Fin 5) ℂ

/-- Initial distribution `α = [0, 0, 0, 0, 1]` starting in the idle phase `5` (`L5005`). -/
def hydroAlphaInit : Matrix Unit (Fin 5) ℂ := Matrix.of fun _ j ↦ if j = 4 then 1 else 0

/-- `∂_θ (α L(s; θ)) = α ∂_θ L(s; θ)` (`L4757-4763`). -/
theorem hydro_paramDeriv_alpha_mul_L {Gpm : (Fin 6 → ℝ) → Matrix (Fin 5) (Fin 1) ℂ}
    {Hpp : (Fin 6 → ℝ) → Matrix (Fin 5) (Fin 5) ℂ} {θ : Fin 6 → ℝ} (s : ℂ)
    (hL : IsParamDiffAt (fun θ' ↦ hydroL s (Gpm θ') (Hpp θ')) θ) :
    paramDeriv (fun θ' ↦ hydroAlphaInit * hydroL s (Gpm θ') (Hpp θ')) θ =
      hydroAlphaInit * paramDeriv (fun θ' ↦ hydroL s (Gpm θ') (Hpp θ')) θ := by
  rw [matrixProductDeriv (isParamDiffAt_const hydroAlphaInit θ) hL, paramDeriv_const,
    Matrix.zero_mul, zero_add]

/-- `∂_θ L(s; θ) = (∂_θ W(s; θ)) (I ⊗ \bar{P}_{++}(s) 1)` (`L4764-4773`). -/
theorem hydro_paramDeriv_L {Gpm : (Fin 6 → ℝ) → Matrix (Fin 5) (Fin 1) ℂ}
    {Hpp : (Fin 6 → ℝ) → Matrix (Fin 5) (Fin 5) ℂ} {θ : Fin 6 → ℝ} (s : ℂ)
    (hW : IsParamDiffAt (fun θ' ↦ hydroW (Gpm θ') (Hpp θ')) θ) :
    paramDeriv (fun θ' ↦ hydroL s (Gpm θ') (Hpp θ')) θ =
      paramDeriv (fun θ' ↦ hydroW (Gpm θ') (Hpp θ')) θ *
        ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ (hydroBarPpp s * sfmOnesCol (Fin 5) ℂ)) := by
  have heq : (fun θ' ↦ hydroL s (Gpm θ') (Hpp θ')) =
      fun θ' ↦ hydroW (Gpm θ') (Hpp θ') * (hydroBarPpp s * sfmOnesCol (Fin 5) ℂ) := by
    funext θ'; simp only [hydroL, Matrix.mul_assoc]
  rw [heq, matrixProductDeriv hW (isParamDiffAt_const _ θ), paramDeriv_const,
    Matrix.mul_zero, add_zero]

/-- Derivative of `(I - G_{+-}^{(0,1)} \check{P}_{-+})⁻¹` (`L4792-4808`). -/
theorem hydro_paramDeriv_inv_sub_Gpm_checkPmp {Gpm : (Fin 6 → ℝ) → Matrix (Fin 5) (Fin 1) ℂ}
    {θ : Fin 6 → ℝ} (hG : IsParamDiffAt Gpm θ)
    (hu : IsUnit ((1 : Matrix (Fin 5) (Fin 5) ℂ) - Gpm θ * hydroCheckPmp)) :
    paramDeriv (fun θ' ↦ ((1 : Matrix (Fin 5) (Fin 5) ℂ) - Gpm θ' * hydroCheckPmp)⁻¹) θ =
      ((1 : Matrix (Fin 5) (Fin 5) ℂ) - Gpm θ * hydroCheckPmp)⁻¹ *
        paramDeriv Gpm θ *
        ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ hydroCheckPmp) *
        ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ
          ((1 : Matrix (Fin 5) (Fin 5) ℂ) - Gpm θ * hydroCheckPmp)⁻¹) := by
  have h1 : IsParamDiffAt (fun θ' ↦ (1 : Matrix (Fin 5) (Fin 5) ℂ) - Gpm θ' * hydroCheckPmp) θ :=
    (isParamDiffAt_const 1 θ).sub (hG.mul (isParamDiffAt_const hydroCheckPmp θ))
  rw [matrixInverseDeriv h1 hu,
    paramDeriv_sub (isParamDiffAt_const 1 θ) (hG.mul (isParamDiffAt_const hydroCheckPmp θ)),
    paramDeriv_const, zero_sub,
    matrixProductDeriv hG (isParamDiffAt_const hydroCheckPmp θ), paramDeriv_const,
    Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  simp only [Matrix.mul_assoc]

/-- Derivative of `W(s; θ) = (I - G_{+-}^{(0,1)} \check{P}_{-+})⁻¹ H_{++}^{(0,1)}`
(`L4776-4791`). -/
theorem hydro_paramDeriv_W {Gpm : (Fin 6 → ℝ) → Matrix (Fin 5) (Fin 1) ℂ}
    {Hpp : (Fin 6 → ℝ) → Matrix (Fin 5) (Fin 5) ℂ} {θ : Fin 6 → ℝ}
    (hG : IsParamDiffAt Gpm θ) (hH : IsParamDiffAt Hpp θ)
    (hu : IsUnit ((1 : Matrix (Fin 5) (Fin 5) ℂ) - Gpm θ * hydroCheckPmp)) :
    paramDeriv (fun θ' ↦ hydroW (Gpm θ') (Hpp θ')) θ =
      paramDeriv (fun θ' ↦ ((1 : Matrix (Fin 5) (Fin 5) ℂ) - Gpm θ' * hydroCheckPmp)⁻¹) θ *
          ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ Hpp θ) +
        ((1 : Matrix (Fin 5) (Fin 5) ℂ) - Gpm θ * hydroCheckPmp)⁻¹ * paramDeriv Hpp θ := by
  have hinv : IsParamDiffAt
      (fun θ' ↦ ((1 : Matrix (Fin 5) (Fin 5) ℂ) - Gpm θ' * hydroCheckPmp)⁻¹) θ :=
    ((isParamDiffAt_const 1 θ).sub (hG.mul (isParamDiffAt_const hydroCheckPmp θ))).inv hu
  exact matrixProductDeriv hinv hH

/-- Block sensitivities `∂_θ Q_{++}`, `∂_θ Q_{+-}`, `∂_θ Q_{--}`, `∂_θ Q_{-+}` for `S_0 = Empty`
(`L4857-4896`). -/
theorem hydro_paramDeriv_Q_blocks
    {T : (Fin 6 → ℝ) → Matrix ((Fin 5 ⊕ Fin 1) ⊕ Empty) ((Fin 5 ⊕ Fin 1) ⊕ Empty) ℝ}
    {cPos : (Fin 6 → ℝ) → Fin 5 → ℝ} {cNeg : (Fin 6 → ℝ) → Fin 1 → ℝ} {θ : Fin 6 → ℝ}
    (hT : IsParamDiffAt T θ)
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (s : ℂ) :
    (paramDeriv (fun θ' ↦ fluidQpp (T θ') (cPos θ') s) θ =
      paramDeriv (fun θ' ↦ ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹) θ *
          ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ
            ((sfmBlockPP (T θ)).map Complex.ofRealHom - s • (1 : Matrix (Fin 5) (Fin 5) ℂ))) +
        ((fluidCPos (cPos θ)).map Complex.ofRealHom)⁻¹ *
          paramDeriv (fun θ' ↦ (sfmBlockPP (T θ')).map Complex.ofRealHom) θ) ∧
    (paramDeriv (fun θ' ↦ fluidQpm (T θ') (cPos θ') s) θ =
      paramDeriv (fun θ' ↦ ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹) θ *
          ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ (sfmBlockPM (T θ)).map Complex.ofRealHom) +
        ((fluidCPos (cPos θ)).map Complex.ofRealHom)⁻¹ *
          paramDeriv (fun θ' ↦ (sfmBlockPM (T θ')).map Complex.ofRealHom) θ) ∧
    (paramDeriv (fun θ' ↦ fluidQmm (T θ') (cNeg θ') s) θ =
      paramDeriv (fun θ' ↦ ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) θ *
          ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ
            ((sfmBlockMM (T θ)).map Complex.ofRealHom - s • (1 : Matrix (Fin 1) (Fin 1) ℂ))) +
        ((fluidAbsCNeg (cNeg θ)).map Complex.ofRealHom)⁻¹ *
          paramDeriv (fun θ' ↦ (sfmBlockMM (T θ')).map Complex.ofRealHom) θ) ∧
    (paramDeriv (fun θ' ↦ fluidQmp (T θ') (cNeg θ') s) θ =
      paramDeriv (fun θ' ↦ ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) θ *
          ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ (sfmBlockMP (T θ)).map Complex.ofRealHom) +
        ((fluidAbsCNeg (cNeg θ)).map Complex.ofRealHom)⁻¹ *
          paramDeriv (fun θ' ↦ (sfmBlockMP (T θ')).map Complex.ofRealHom) θ) :=
  ⟨paramDeriv_fluidQpp_of_isEmpty hT hcPos hpos s,
   paramDeriv_fluidQpm_of_isEmpty hT hcPos hpos s,
   paramDeriv_fluidQmm_of_isEmpty hT hcNeg hneg s,
   paramDeriv_fluidQmp_of_isEmpty hT hcNeg hneg s⟩

/-- Coordinate derivative `∂ (C_+⁻¹) / ∂ θ_i = -c_i^{-2} diag(e_i)` for `i = 1, ..., 5`
(`L4917-4928`). -/
theorem hydro_coordMatrixDeriv_cPos_inv {θ : Fin 6 → ℝ} (hpos : ∀ j : Fin 5, θ j.castSucc ≠ 0)
    (i : Fin 5) :
    coordMatrixDeriv (fun θ' ↦ (fluidCPos (hydroParamRatesPos θ'))⁻¹) θ i.castSucc =
      -((θ i.castSucc) ^ 2)⁻¹ • Matrix.single i i (1 : ℝ) := by
  ext r c
  rw [coordMatrixDeriv_apply]
  by_cases hrc : r = i ∧ c = i
  · rcases hrc with ⟨hri, hci⟩
    rw [hri, hci]
    have hev : (fun t : ℝ ↦
        (fluidCPos (hydroParamRatesPos (Function.update θ i.castSucc t)))⁻¹ i i)
        =ᶠ[𝓝 (θ i.castSucc)] fun t : ℝ ↦ t⁻¹ := by
      filter_upwards [eventually_ne_nhds (hpos i)] with t ht
      have hne : ∀ j : Fin 5,
          hydroParamRatesPos (Function.update θ i.castSucc t) j ≠ 0 := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa [hydroParamRatesPos] using ht
        · have hjc : j.castSucc ≠ i.castSucc := Fin.castSucc_inj.ne.mpr hj
          simpa [hydroParamRatesPos, hjc] using hpos j
      rw [inv_fluidCPos hne, Matrix.diagonal_apply_eq]
      simp [hydroParamRatesPos]
    have hd : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-((θ i.castSucc) ^ 2)⁻¹) (θ i.castSucc) :=
      ((hasDerivAt_id (θ i.castSucc)).inv (hpos i)).congr_deriv (by simp [id_eq]; ring)
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    simp
  · have hev : (fun t : ℝ ↦
        (fluidCPos (hydroParamRatesPos (Function.update θ i.castSucc t)))⁻¹ r c)
        =ᶠ[𝓝 (θ i.castSucc)] fun _ : ℝ ↦ if r = c then (θ r.castSucc)⁻¹ else 0 := by
      filter_upwards [eventually_ne_nhds (hpos i)] with t ht
      have hne : ∀ j : Fin 5,
          hydroParamRatesPos (Function.update θ i.castSucc t) j ≠ 0 := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa [hydroParamRatesPos] using ht
        · have hjc : j.castSucc ≠ i.castSucc := Fin.castSucc_inj.ne.mpr hj
          simpa [hydroParamRatesPos, hjc] using hpos j
      rw [inv_fluidCPos hne]
      by_cases hrc' : r = c
      · subst hrc'
        have hri : r ≠ i := fun h ↦ hrc ⟨h, h⟩
        have hric : r.castSucc ≠ i.castSucc := Fin.castSucc_inj.ne.mpr hri
        simp only [Matrix.diagonal_apply_eq, ↓reduceIte, hydroParamRatesPos,
          Function.update_of_ne hric]
      · simp [hrc']
    rw [hev.deriv_eq, deriv_const]
    have hnot : ¬(i = r ∧ i = c) := fun ⟨h1, h2⟩ ↦ hrc ⟨h1.symm, h2.symm⟩
    simp [hnot]

/-- Coordinate derivative `∂ (|C_-|⁻¹) / ∂ θ_6 = -|c_6|^{-2} • 1` (`L4932-4942`). -/
theorem hydro_coordMatrixDeriv_absCNeg_inv {θ : Fin 6 → ℝ} (h6 : 0 < θ 5) :
    coordMatrixDeriv (fun θ' ↦ (fluidAbsCNeg (hydroParamRatesNeg θ'))⁻¹) θ 5 =
      -((θ 5) ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext r c; fin_cases r; fin_cases c
  simp only [coordMatrixDeriv_apply, Fin.zero_eta, Fin.isValue]
  have hev : (fun t : ℝ ↦ (fluidAbsCNeg (hydroParamRatesNeg (Function.update θ 5 t)))⁻¹ 0 0)
      =ᶠ[𝓝 (θ 5)] fun t : ℝ ↦ t⁻¹ := by
    filter_upwards [eventually_gt_nhds h6] with t ht
    have hne : ∀ j : Fin 1, hydroParamRatesNeg (Function.update θ 5 t) j ≠ 0 := fun _ ↦ by
      simp [hydroParamRatesNeg, ht.ne']
    rw [inv_fluidAbsCNeg hne, Matrix.diagonal_apply_eq]
    simp [hydroParamRatesNeg, abs_of_pos ht]
  have hd : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-((θ 5) ^ 2)⁻¹) (θ 5) :=
    ((hasDerivAt_id (θ 5)).inv h6.ne').congr_deriv (by simp [id_eq]; ring)
  rw [(hd.congr_of_eventuallyEq hev).deriv]
  simp

end HydroPowerExample

/-! ### 2. Subsection 5.3: Insurer Ruin Example (`\label{ex:insurance}`, `L5014-5283`) -/

section InsurerRuinExample

/-- Initial vector `α = [1/2, 0, 1/2, 0]` for the symmetric `Erlang(2)` claim mixture (`L5087`). -/
def insureClaimInit : Fin 2 ⊕ Fin 2 → ℝ :=
  phaseTypeMixInit (1 / 2) erlangTwoInit erlangTwoInit

/-- Subintensity matrix `M(θ₁, θ₂) = diag(Erlang(2, θ₁), Erlang(2, θ₂))` (`L5088-5096`). -/
def insureClaimSubintensity (θ₁ θ₂ : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  phaseTypeMixMatrix (erlangTwoSubintensity θ₁) (erlangTwoSubintensity θ₂)

/-- `insureClaimInit` is a phase-type initial probability vector. -/
theorem insureClaim_isInit : IsPhaseTypeInitVec insureClaimInit :=
  isPhaseTypeInitVec_phaseTypeMixInit ⟨by norm_num, by norm_num⟩
    isPhaseTypeInitVec_erlangTwoInit isPhaseTypeInitVec_erlangTwoInit

/-- `insureClaimSubintensity θ₁ θ₂` is a phase-type subintensity matrix for `θ₁, θ₂ > 0`. -/
theorem insureClaim_isSubintensity {θ₁ θ₂ : ℝ} (h₁ : 0 < θ₁) (h₂ : 0 < θ₂) :
    IsPhaseTypeSubintensity (insureClaimSubintensity θ₁ θ₂) :=
  isPhaseTypeSubintensity_phaseTypeMixMatrix
    (isPhaseTypeSubintensity_erlangTwoSubintensity h₁)
    (isPhaseTypeSubintensity_erlangTwoSubintensity h₂)

/-- The claim-size law `PH(α, M(θ₁, θ₂))` is a probability measure with mean `θ₁⁻¹ + θ₂⁻¹`. -/
theorem insureClaim_isProb_and_mean {θ₁ θ₂ : ℝ} (h₁ : 0 < θ₁) (h₂ : 0 < θ₂) :
    IsProbabilityMeasure (phaseTypeDistMeasure insureClaimInit (insureClaimSubintensity θ₁ θ₂)) ∧
      ∫ y : ℝ, y ∂phaseTypeDistMeasure insureClaimInit (insureClaimSubintensity θ₁ θ₂) =
        θ₁⁻¹ + θ₂⁻¹ := by
  have hβ : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨isProbabilityMeasure_twoErlangMixture hβ h₁ h₂, ?_⟩
  unfold insureClaimInit insureClaimSubintensity
  rw [integral_id_twoErlangMixture hβ h₁ h₂]
  ring

/-- `5`-phase fluid-embedded generator `T(θ₁, θ₂)` on `(Unit ⊕ (Fin 2 ⊕ Fin 2)) ⊕ Empty`
with `λ = 1` (`L5098-5121`). -/
def insureGen (θ₁ θ₂ : ℝ) :
    Matrix ((Unit ⊕ (Fin 2 ⊕ Fin 2)) ⊕ Empty) ((Unit ⊕ (Fin 2 ⊕ Fin 2)) ⊕ Empty) ℝ :=
  Matrix.fromBlocks (phaseTypeRuinGen 1 insureClaimInit (insureClaimSubintensity θ₁ θ₂)) 0 0 0

/-- Premium rate `c_1 = 4` (`L5087`). -/
def insureRatesPos : Unit → ℝ := fun _ ↦ 4

/-- Claim fluid-embedding rates `c_2 = ... = c_5 = -1` (`L5062`). -/
def insureRatesNeg : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ -1

/-- `insureGen θ₁ θ₂` is a conservative Markov generator for `θ₁, θ₂ ≥ 0` (`L5099-5121`). -/
theorem isMarkovGenerator_insureGen {θ₁ θ₂ : ℝ} (h₁ : 0 ≤ θ₁) (h₂ : 0 ≤ θ₂) :
    (insureGen θ₁ θ₂).IsMarkovGenerator := by
  have hT :
      (phaseTypeRuinGen 1 insureClaimInit (insureClaimSubintensity θ₁ θ₂)).IsMarkovGenerator :=
    isMarkovGenerator_phaseTypeRuinGen zero_le_one insureClaim_isInit
      (fun x y hxy ↦ by
        rcases x with i | i <;> rcases y with j | j
        · fin_cases i <;> fin_cases j <;>
            simp [insureClaimSubintensity, erlangTwoSubintensity_def, h₁] at hxy ⊢
        · simp [insureClaimSubintensity]
        · simp [insureClaimSubintensity]
        · fin_cases i <;> fin_cases j <;>
            simp [insureClaimSubintensity, erlangTwoSubintensity_def, h₂] at hxy ⊢)
      (fun x ↦ by
        rcases x with i | i <;> fin_cases i <;>
          simp [insureClaimSubintensity, erlangTwoSubintensity_def, Fintype.sum_sum_type,
            Fin.sum_univ_two, h₁, h₂])
  rw [Matrix.isMarkovGenerator_iff] at hT ⊢
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · rcases x with a | e <;> rcases y with b | e'
    · exact hT.1 a b fun h ↦ hxy (congrArg Sum.inl h)
    · cases e'
    · cases e
    · cases e
  · rcases x with a | e
    · simpa [insureGen, Fintype.sum_sum_type] using hT.2 a
    · cases e

/-- At `(θ₁, θ₂) = (1, 2)` (`\cite{DICKSON1998251}`, `L5097`), the stationary fluid drift equals
`1 > 0` (`λ μ_PH = 3/2 < 4 = c`). -/
theorem insure_drift_pos_at_one_two :
    dotProduct (phaseTypeRuinStationary 1 insureClaimInit (insureClaimSubintensity 1 2))
        (Sum.elim insureRatesPos insureRatesNeg) = 1 ∧
      0 < dotProduct (phaseTypeRuinStationary 1 insureClaimInit (insureClaimSubintensity 1 2))
        (Sum.elim insureRatesPos insureRatesNeg) := by
  have hdot : dotProduct insureClaimInit
      ((-insureClaimSubintensity 1 2)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) = 3 / 2 := by
    have hM1 := isPhaseTypeSubintensity_erlangTwoSubintensity zero_lt_one
    have hM2 := isPhaseTypeSubintensity_erlangTwoSubintensity zero_lt_two
    rw [insureClaimSubintensity, inv_neg_phaseTypeMixMatrix hM1 hM2, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
      insureClaimInit, phaseTypeMixInit_inl, phaseTypeMixInit_inr, Sum.elim_inl, Sum.elim_inr]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    change (1 / 2 : ℝ) * dotProduct erlangTwoInit ((-erlangTwoSubintensity 1)⁻¹ *ᵥ fun _ ↦ 1) +
      (1 - 1 / 2) * dotProduct erlangTwoInit ((-erlangTwoSubintensity 2)⁻¹ *ᵥ fun _ ↦ 1) = 3 / 2
    rw [mean_erlangTwo one_ne_zero, mean_erlangTwo two_ne_zero]
    norm_num
  have hdrift : dotProduct (phaseTypeRuinStationary 1 insureClaimInit (insureClaimSubintensity 1 2))
      (Sum.elim insureRatesPos insureRatesNeg) = 1 := by
    rw [show insureRatesPos = fun _ : Unit ↦ (4 : ℝ) from rfl,
      show insureRatesNeg = fun _ : Fin 2 ⊕ Fin 2 ↦ (-1 : ℝ) from rfl,
      dotProduct_phaseTypeRuinStationary_drift, hdot]
    norm_num
  exact ⟨hdrift, by linarith⟩

/-- Exact coordinate derivative `∂ T(θ₁, θ₂) / ∂ θ₁` (`L5124-5136`). -/
theorem insure_coordMatrixDeriv_gen_zero (θ : Fin 2 → ℝ) :
    coordMatrixDeriv (fun θ' : Fin 2 → ℝ ↦ insureGen (θ' 0) (θ' 1)) θ 0 =
      Matrix.fromBlocks
        (Matrix.fromBlocks 0 0
          (Matrix.of fun (x : Fin 2 ⊕ Fin 2) (_ : Unit) ↦
            Sum.elim (![0, 1] : Fin 2 → ℝ) (![0, 0] : Fin 2 → ℝ) x)
          (Matrix.fromBlocks !![-1, 1; 0, -1] 0 0 0)) 0 0 0 := by
  ext ((u | (i | j)) | e) ((v | (i' | j')) | e')
  · simp [coordMatrixDeriv_apply, insureGen]
  · simp [coordMatrixDeriv_apply, insureGen]
  · simp [coordMatrixDeriv_apply, insureGen]
  · cases e'
  · fin_cases i <;>
      simp [coordMatrixDeriv_apply, insureGen, insureClaimSubintensity, erlangTwoSubintensity_def]
  · fin_cases i <;> fin_cases i' <;>
      simp [coordMatrixDeriv_apply, insureGen, insureClaimSubintensity, erlangTwoSubintensity_def]
  · fin_cases i <;> fin_cases j' <;>
      simp [coordMatrixDeriv_apply, insureGen, insureClaimSubintensity]
  · cases e'
  · fin_cases j <;>
      simp [coordMatrixDeriv_apply, insureGen, insureClaimSubintensity, erlangTwoSubintensity_def]
  · fin_cases j <;> fin_cases i' <;>
      simp [coordMatrixDeriv_apply, insureGen, insureClaimSubintensity]
  · fin_cases j <;> fin_cases j' <;>
      simp [coordMatrixDeriv_apply, insureGen, insureClaimSubintensity, erlangTwoSubintensity_def]
  · cases e'
  · cases e
  · cases e
  · cases e
  · cases e

/-- Exact coordinate derivative `∂ T(θ₁, θ₂) / ∂ θ₂` (`L5139-5152`). -/
theorem insure_coordMatrixDeriv_gen_one (θ : Fin 2 → ℝ) :
    coordMatrixDeriv (fun θ' : Fin 2 → ℝ ↦ insureGen (θ' 0) (θ' 1)) θ 1 =
      Matrix.fromBlocks
        (Matrix.fromBlocks 0 0
          (Matrix.of fun (x : Fin 2 ⊕ Fin 2) (_ : Unit) ↦
            Sum.elim (![0, 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) x)
          (Matrix.fromBlocks 0 0 0 !![-1, 1; 0, -1])) 0 0 0 := by
  ext ((u | (i | j)) | e) ((v | (i' | j')) | e')
  · simp [coordMatrixDeriv_apply, insureGen]
  · simp [coordMatrixDeriv_apply, insureGen]
  · simp [coordMatrixDeriv_apply, insureGen]
  · cases e'
  · fin_cases i <;>
      simp [coordMatrixDeriv_apply, insureGen, insureClaimSubintensity, erlangTwoSubintensity_def]
  · fin_cases i <;> fin_cases i' <;>
      simp [coordMatrixDeriv_apply, insureGen, insureClaimSubintensity, erlangTwoSubintensity_def]
  · fin_cases i <;> fin_cases j' <;>
      simp [coordMatrixDeriv_apply, insureGen, insureClaimSubintensity]
  · cases e'
  · fin_cases j <;>
      simp [coordMatrixDeriv_apply, insureGen, insureClaimSubintensity, erlangTwoSubintensity_def]
  · fin_cases j <;> fin_cases i' <;>
      simp [coordMatrixDeriv_apply, insureGen, insureClaimSubintensity]
  · fin_cases j <;> fin_cases j' <;>
      simp [coordMatrixDeriv_apply, insureGen, insureClaimSubintensity, erlangTwoSubintensity_def]
  · cases e'
  · cases e
  · cases e
  · cases e
  · cases e

private lemma isParamDiffAt_insureGen (θ : Fin 2 → ℝ) :
    IsParamDiffAt (fun θ' : Fin 2 → ℝ ↦ insureGen (θ' 0) (θ' 1)) θ := by
  have hneg : ∀ x : ℝ, DifferentiableAt ℝ (fun t : ℝ ↦ -t) x := fun x ↦
    (differentiableAt_id (𝕜 := ℝ)).neg
  rintro k ((u | (i | j)) | e) ((v | (i' | j')) | e')
  · simp [insureGen]
  · simp [insureGen]
  · simp [insureGen]
  · cases e'
  · fin_cases i <;> fin_cases k <;>
      simp [insureGen, insureClaimSubintensity, erlangTwoSubintensity_def]
  · fin_cases i <;> fin_cases i' <;> fin_cases k <;>
      simp [insureGen, insureClaimSubintensity, erlangTwoSubintensity_def, hneg]
  · fin_cases i <;> fin_cases j' <;> fin_cases k <;>
      simp [insureGen, insureClaimSubintensity]
  · cases e'
  · fin_cases j <;> fin_cases k <;>
      simp [insureGen, insureClaimSubintensity, erlangTwoSubintensity_def]
  · fin_cases j <;> fin_cases i' <;> fin_cases k <;>
      simp [insureGen, insureClaimSubintensity]
  · fin_cases j <;> fin_cases j' <;> fin_cases k <;>
      simp [insureGen, insureClaimSubintensity, erlangTwoSubintensity_def, hneg]
  · cases e'
  · cases e
  · cases e
  · cases e
  · cases e

private lemma coordMatrixDeriv_map_ofReal {m n : Type*}
    {A : (Fin 2 → ℝ) → Matrix m n ℝ} {θ : Fin 2 → ℝ} (hA : IsParamDiffAt A θ) (k : Fin 2) :
    coordMatrixDeriv (fun θ' ↦ (A θ').map Complex.ofRealHom) θ k =
      (coordMatrixDeriv A θ k).map Complex.ofRealHom := by
  ext i j
  rw [coordMatrixDeriv_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    coordMatrixDeriv_apply]
  exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (θ k)
    (hA k i j).hasDerivAt)).deriv

/-- Exact `θ₁`-derivatives `∂_{θ₁} Q_{-+}` and `∂_{θ₁} Q_{--}` (`L5236-5255`). -/
theorem insure_coordMatrixDeriv_Qmp_and_Qmm_zero (θ : Fin 2 → ℝ) :
    coordMatrixDeriv (fun θ' : Fin 2 → ℝ ↦
        fluidQmp (insureGen (θ' 0) (θ' 1)) insureRatesNeg 0) θ 0 =
      (Matrix.of fun (x : Fin 2 ⊕ Fin 2) (_ : Unit) ↦
        Sum.elim (![0, 1] : Fin 2 → ℝ) (![0, 0] : Fin 2 → ℝ) x).map Complex.ofRealHom ∧
    coordMatrixDeriv (fun θ' : Fin 2 → ℝ ↦
        fluidQmm (insureGen (θ' 0) (θ' 1)) insureRatesNeg 0) θ 0 =
      (Matrix.fromBlocks !![-1, 1; 0, -1] 0 0 0).map Complex.ofRealHom := by
  have hQmp : ∀ θ' : Fin 2 → ℝ, fluidQmp (insureGen (θ' 0) (θ' 1)) insureRatesNeg 0 =
      (sfmBlockMP (insureGen (θ' 0) (θ' 1))).map Complex.ofRealHom := fun θ' ↦ by
    rw [fluidQmp_of_isEmpty]
    have hc1 : ((fluidAbsCNeg insureRatesNeg).map Complex.ofRealHom)⁻¹ = 1 := by
      ext (i | j) (i' | j') <;> simp [insureRatesNeg, fluidAbsCNeg_def]
    rw [hc1, Matrix.one_mul]
  have hQmm : ∀ θ' : Fin 2 → ℝ, fluidQmm (insureGen (θ' 0) (θ' 1)) insureRatesNeg 0 =
      (sfmBlockMM (insureGen (θ' 0) (θ' 1))).map Complex.ofRealHom := fun θ' ↦ by
    rw [fluidQmm_of_isEmpty]
    have hc1 : ((fluidAbsCNeg insureRatesNeg).map Complex.ofRealHom)⁻¹ = 1 := by
      ext (i | j) (i' | j') <;> simp [insureRatesNeg, fluidAbsCNeg_def]
    rw [hc1, Matrix.one_mul, zero_smul, sub_zero]
  simp_rw [hQmp, hQmm]
  rw [coordMatrixDeriv_map_ofReal (isParamDiffAt_sfmBlockMP (isParamDiffAt_insureGen θ)) 0,
    coordMatrixDeriv_map_ofReal (isParamDiffAt_sfmBlockMM (isParamDiffAt_insureGen θ)) 0]
  refine ⟨congrArg (fun M ↦ Matrix.map M Complex.ofRealHom) ?_,
    congrArg (fun M ↦ Matrix.map M Complex.ofRealHom) ?_⟩
  · ext (i | j) ⟨⟩ <;> [fin_cases i; fin_cases j] <;>
      simp [coordMatrixDeriv_apply, insureGen, insureClaimSubintensity, erlangTwoSubintensity_def]
  · ext (i | j) (i' | j') <;>
      [fin_cases i <;> fin_cases i'; fin_cases i <;> fin_cases j';
       fin_cases j <;> fin_cases i'; fin_cases j <;> fin_cases j'] <;>
      simp [coordMatrixDeriv_apply, insureGen, insureClaimSubintensity, erlangTwoSubintensity_def]

/-- Exact `θ₂`-derivatives `∂_{θ₂} Q_{-+}` and `∂_{θ₂} Q_{--}` (`L5257-5277`). -/
theorem insure_coordMatrixDeriv_Qmp_and_Qmm_one (θ : Fin 2 → ℝ) :
    coordMatrixDeriv (fun θ' : Fin 2 → ℝ ↦
        fluidQmp (insureGen (θ' 0) (θ' 1)) insureRatesNeg 0) θ 1 =
      (Matrix.of fun (x : Fin 2 ⊕ Fin 2) (_ : Unit) ↦
        Sum.elim (![0, 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) x).map Complex.ofRealHom ∧
    coordMatrixDeriv (fun θ' : Fin 2 → ℝ ↦
        fluidQmm (insureGen (θ' 0) (θ' 1)) insureRatesNeg 0) θ 1 =
      (Matrix.fromBlocks 0 0 0 !![-1, 1; 0, -1]).map Complex.ofRealHom := by
  have hQmp : ∀ θ' : Fin 2 → ℝ, fluidQmp (insureGen (θ' 0) (θ' 1)) insureRatesNeg 0 =
      (sfmBlockMP (insureGen (θ' 0) (θ' 1))).map Complex.ofRealHom := fun θ' ↦ by
    rw [fluidQmp_of_isEmpty]
    have hc1 : ((fluidAbsCNeg insureRatesNeg).map Complex.ofRealHom)⁻¹ = 1 := by
      ext (i | j) (i' | j') <;> simp [insureRatesNeg, fluidAbsCNeg_def]
    rw [hc1, Matrix.one_mul]
  have hQmm : ∀ θ' : Fin 2 → ℝ, fluidQmm (insureGen (θ' 0) (θ' 1)) insureRatesNeg 0 =
      (sfmBlockMM (insureGen (θ' 0) (θ' 1))).map Complex.ofRealHom := fun θ' ↦ by
    rw [fluidQmm_of_isEmpty]
    have hc1 : ((fluidAbsCNeg insureRatesNeg).map Complex.ofRealHom)⁻¹ = 1 := by
      ext (i | j) (i' | j') <;> simp [insureRatesNeg, fluidAbsCNeg_def]
    rw [hc1, Matrix.one_mul, zero_smul, sub_zero]
  simp_rw [hQmp, hQmm]
  rw [coordMatrixDeriv_map_ofReal (isParamDiffAt_sfmBlockMP (isParamDiffAt_insureGen θ)) 1,
    coordMatrixDeriv_map_ofReal (isParamDiffAt_sfmBlockMM (isParamDiffAt_insureGen θ)) 1]
  refine ⟨congrArg (fun M ↦ Matrix.map M Complex.ofRealHom) ?_,
    congrArg (fun M ↦ Matrix.map M Complex.ofRealHom) ?_⟩
  · ext (i | j) ⟨⟩ <;> [fin_cases i; fin_cases j] <;>
      simp [coordMatrixDeriv_apply, insureGen, insureClaimSubintensity, erlangTwoSubintensity_def]
  · ext (i | j) (i' | j') <;>
      [fin_cases i <;> fin_cases i'; fin_cases i <;> fin_cases j';
       fin_cases j <;> fin_cases i'; fin_cases j <;> fin_cases j'] <;>
      simp [coordMatrixDeriv_apply, insureGen, insureClaimSubintensity, erlangTwoSubintensity_def]

/-- Derivative of `D(θ) = Q_{--}(θ) + Q_{-+}(θ) Ψ(θ)` (`L5213-5233`). -/
theorem insure_paramDeriv_D {Ψ : (Fin 2 → ℝ) → Matrix Unit (Fin 2 ⊕ Fin 2) ℂ} {θ : Fin 2 → ℝ}
    (hΨ : IsParamDiffAt Ψ θ) :
    paramDeriv (fun θ' ↦ fluidDOf (insureGen (θ' 0) (θ' 1)) insureRatesNeg 0 (Ψ θ')) θ =
      paramDeriv (fun θ' ↦ fluidQmm (insureGen (θ' 0) (θ' 1)) insureRatesNeg 0) θ +
        paramDeriv (fun θ' ↦ fluidQmp (insureGen (θ' 0) (θ' 1)) insureRatesNeg 0) θ *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Ψ θ) +
        fluidQmp (insureGen (θ 0) (θ 1)) insureRatesNeg 0 * paramDeriv Ψ θ := by
  have hu0 : IsUnit
      ((0 : ℂ) • (1 : Matrix Empty Empty ℂ) -
        (sfmBlock00 (insureGen (θ 0) (θ 1))).map Complex.ofRealHom) := by
    have heq0 : ((0 : ℂ) • (1 : Matrix Empty Empty ℂ) -
        (sfmBlock00 (insureGen (θ 0) (θ 1))).map Complex.ofRealHom) = 1 :=
      Subsingleton.elim _ _
    rw [heq0]; exact isUnit_one
  have hQmm : IsParamDiffAt
      (fun θ' ↦ fluidQmm (insureGen (θ' 0) (θ' 1)) insureRatesNeg 0) θ :=
    isParamDiffAt_fluidQmm (isParamDiffAt_insureGen θ) (isParamDiffAt_const _ θ)
      (fun _ ↦ by norm_num [insureRatesNeg]) hu0
  have hQmp : IsParamDiffAt
      (fun θ' ↦ fluidQmp (insureGen (θ' 0) (θ' 1)) insureRatesNeg 0) θ :=
    isParamDiffAt_fluidQmp (isParamDiffAt_insureGen θ) (isParamDiffAt_const _ θ)
      (fun _ ↦ by norm_num [insureRatesNeg]) hu0
  have heq : (fun θ' ↦ fluidDOf (insureGen (θ' 0) (θ' 1)) insureRatesNeg 0 (Ψ θ')) =
      fun θ' ↦ fluidQmm (insureGen (θ' 0) (θ' 1)) insureRatesNeg 0 +
        fluidQmp (insureGen (θ' 0) (θ' 1)) insureRatesNeg 0 * Ψ θ' := by
    funext θ'; exact fluidDOf_def _ _ _ _
  rw [heq, paramDeriv_add hQmm (hQmp.mul hΨ), matrixProductDeriv hQmp hΨ, add_assoc]

/-- Ruin probability `ψ(x) = ∑ j, [G^{(x)}(0; θ)]_{1j}` of the `5`-phase fluid-embedded insurer
ruin model (`L5072-5075`). -/
def insureRuinProb (D : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (Ψ : Matrix Unit (Fin 2 ⊕ Fin 2) ℂ) (x : ℝ) : ℂ :=
  ∑ j : Unit ⊕ (Fin 2 ⊕ Fin 2), sfmFreeG D Ψ x (.inl ()) j

/-- Simplification `ψ(x) = ∑ j : Fin 2 ⊕ Fin 2, (Ψ e^{D x})_{1j}` (`L5072-5075`, `L5164`). -/
theorem insureRuinProb_eq (D : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (Ψ : Matrix Unit (Fin 2 ⊕ Fin 2) ℂ) (x : ℝ) :
    insureRuinProb D Ψ x = ∑ j : Fin 2 ⊕ Fin 2, (Ψ * NormedSpace.exp (x • D)) () j := by
  simp [insureRuinProb, Fintype.sum_sum_type]

/-- Partial derivative `∂_{θ_k} ψ(x) = ∑ j, [∂_θ (Ψ(θ) e^{D(θ) x})]_{1, (k, j)}`
(`\eqref{eq:psix_der}`, `L5158-5168`). -/
theorem insure_paramDeriv_ruinProb
    {D : (Fin 2 → ℝ) → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ}
    {Ψ : (Fin 2 → ℝ) → Matrix Unit (Fin 2 ⊕ Fin 2) ℂ} {θ : Fin 2 → ℝ}
    (hD : IsParamDiffAt D θ) (hΨ : IsParamDiffAt Ψ θ) (x : ℝ) (k : Fin 2) :
    HasDerivAt
        (fun t : ℝ ↦
          insureRuinProb (D (Function.update θ k t)) (Ψ (Function.update θ k t)) x)
        (∑ j : Fin 2 ⊕ Fin 2,
          paramDeriv (fun θ' ↦ Ψ θ' * NormedSpace.exp (x • D θ')) θ () (k, j)) (θ k) ∧
      deriv
        (fun t : ℝ ↦
          insureRuinProb (D (Function.update θ k t)) (Ψ (Function.update θ k t)) x) (θ k) =
        ∑ j : Fin 2 ⊕ Fin 2,
          paramDeriv (fun θ' ↦ Ψ θ' * NormedSpace.exp (x • D θ')) θ () (k, j) := by
  have hM : IsParamDiffAt (fun θ' ↦ Ψ θ' * NormedSpace.exp (x • D θ')) θ :=
    hΨ.mul (hD.exp_smul x)
  have hd : HasDerivAt
      (fun t : ℝ ↦
        ∑ j : Fin 2 ⊕ Fin 2,
          (Ψ (Function.update θ k t) * NormedSpace.exp (x • D (Function.update θ k t))) () j)
      (∑ j : Fin 2 ⊕ Fin 2,
        paramDeriv (fun θ' ↦ Ψ θ' * NormedSpace.exp (x • D θ')) θ () (k, j)) (θ k) :=
    HasDerivAt.fun_sum fun j _ ↦ hM.hasParamDerivAt.coord_hasDerivAt k () j
  have hruin : HasDerivAt
      (fun t : ℝ ↦
        insureRuinProb (D (Function.update θ k t)) (Ψ (Function.update θ k t)) x)
      (∑ j : Fin 2 ⊕ Fin 2,
        paramDeriv (fun θ' ↦ Ψ θ' * NormedSpace.exp (x • D θ')) θ () (k, j)) (θ k) := by
    simpa only [insureRuinProb_eq] using hd
  exact ⟨hruin, hruin.deriv⟩

/-- Product-rule expansion of `∂_θ (Ψ(θ) e^{D(θ) x})` (`\eqref{eq:mproduct_insure}`,
`L5171-5187`). -/
theorem insure_paramDeriv_psi_mul_exp_D
    {D : (Fin 2 → ℝ) → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ}
    {Ψ : (Fin 2 → ℝ) → Matrix Unit (Fin 2 ⊕ Fin 2) ℂ} {θ : Fin 2 → ℝ}
    (hD : IsParamDiffAt D θ) (hΨ : IsParamDiffAt Ψ θ) (x : ℝ) :
    paramDeriv (fun θ' ↦ Ψ θ' * NormedSpace.exp (x • D θ')) θ =
      paramDeriv Ψ θ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ NormedSpace.exp (x • D θ)) +
        Ψ θ * paramDeriv (fun θ' ↦ NormedSpace.exp (x • D θ')) θ :=
  paramDeriv_psi_mul_exp_D hD hΨ x

/-- Laplace transform of `∂_θ e^{D(θ) x}` (`\eqref{eq:exptrickD}`, `L5191-5209`). -/
theorem insure_laplace_expDeriv_D
    {D : (Fin 2 → ℝ) → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} {θ : Fin 2 → ℝ}
    (hD : IsParamDiffAt D θ) {C M v : ℝ} (hg : HasExpGrowthBound (D θ) C M) (hv : M < v)
    (i j : Fin 2 ⊕ Fin 2) (k : Fin 2) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-v * x) •
        paramDeriv (fun θ' ↦ NormedSpace.exp (x • D θ')) θ i (k, j) =
      ((D θ - (v : ℂ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ))⁻¹ *
        paramDeriv D θ *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (D θ - (v : ℂ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ))⁻¹)) i (k, j) :=
  laplace_expDeriv_eq_D hD hg hv i j k

end InsurerRuinExample

end Papers.arxiv_2605_21209
