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

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2605_21209.Stationary
public import Papers.arxiv_2605_21209.TransientDensities

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Compiled Statement-Discrepancy Counterexamples for `arXiv:2605.21209`

Compiling, non-degenerate genuine-carrier counterexamples (`¬ (...)` theorems) refuting each
mathematical discrepancy in `sens_sfms_2024_v32.tex` and
contrasting the verbatim compiled expressions against the repaired theorems in
`Stationary.lean`, `TransientLemmas.lean`, `Transient.lean`, and `TransientDensities.lean`.

## Main declarations

* `erratum_Q_bottom_row_false` (`L340–348`, `L4848–4855`): refutes duplicating `[Q_{++}, Q_{+-}]`
  (and `[∂_θ Q_{++}, ∂_θ Q_{+-}]`) in the bottom row of `Q(s; θ)` and `∂_θ Q(s; θ)` instead of
  `[Q_{-+}, Q_{--}]` (`[∂_θ Q_{-+}, ∂_θ Q_{--}]`).
* `erratum_theorem3_laplace_missing_v_false` (`L803–805`, `L834–836`, `L852–854`, `L875–877`,
  `L1526–1528`): refutes omitting `-v I` inside `(v I - K(θ))⁻¹` in `L_{∂π}(v; θ)_{±}` (repaired
  in `stationaryLaplaceActive_paramDeriv`).
* `erratum_theorem3_alpha_deriv_missing_factor_false` (`L1123–1335`): refutes omitting the outer
  `-α(θ)^2` factor (and inverting the three summands) in `∂_θ α(θ)` (repaired in
  `stationaryAlphaMat_paramDeriv`).
* `erratum_corollary1_exptrick_missing_v_false` (`L1855`): refutes replacing `(K(θ) - v I)⁻¹` by
  `K(θ)⁻¹` in the right Kronecker factor of `∫₀^∞ e^{-vx} ∂_θ e^{K(θ)x} dx` (repaired in
  `stationaryExpK_laplace_deriv`).
* `erratum_lemma1_missing_inv_false` (`L2027–2047`): refutes omitting `⁻¹` on `M_den(y; θ)` in the
  first product-rule term of Lemma 1 (repaired in `paramDeriv_sfmFirstPassagePair_lemma1`).
* `erratum_theorem4_kronecker_and_cPosInv_false` (`L2995`, `L3080–3133`, `L2890`, `L2822`,
  `L3143`): refutes writing Kronecker sum `I ⊕ ...` in place of `I ⊗ ...` (`2 ≠ 1`) and
  substituting `Ψ |C_-|⁻¹` for `(C_+)⁻¹` in the super-level `1{x > z}` term of `∂_θ \tilde{f}_+`
  (`1/2 ≠ 1`, repaired in `paramDeriv_superLevel_posTerm`).
* `erratum_section5_1_threshold_missing_b_false` (`L3924`): refutes omitting the factor `b` in
  the positivity threshold `0 < ∂_a π_+(x; a, b) ↔ x < 2 / (a^2 - b^2)` on `twoPhaseGen 3 2`
  at `x = 1 / 2` (`2 / 5 < 1 / 2 < 4 / 5`, repaired in
  `simpleSfm_stationaryDensityPos_paramDeriv_a_pos_iff`).
* `erratum_section5_2_scalar_vs_matrix_false` (`L4939–4941`): refutes equating the rank-one
  diagonal matrix `∂_{θ_k} |C_-(θ)|⁻¹` (`-(1/4) • Matrix.single 0 0 1`) with a scalar multiple
  `r • 1` when `|S_-| ≥ 2`.

## Source correspondence

`sens_sfms_2024_v32.tex` (`arXiv:2605.21209`):
* Section 2.2 (`L340–348`): `Q(s; θ)` block display.
* Section 3 (`L803–877`, `L1123–1335`, `L1526–1528`, `L1855`): Theorem 3 and Corollary 1.
* Section 4 (`L2027–2047`, `L2822`, `L2890`, `L2927`, `L2995`, `L3080–3143`): Lemma 1 and Theorem 4.
* Section 5.1 (`L3924`): `∂_a π_+(x; a, b) > 0` threshold.
* Section 5.2 (`L4848–4855`, `L4939–4941`): `∂_θ Q(s; θ)` and `∂_{θ_6} |C_-(s; θ)|⁻¹`.

## Source discrepancies

All eight counterexamples in this module certify falsity of the verbatim compiled formulas listed
above on genuine SFM, matrix, and Laplace transform carriers.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_21209

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Topology
open scoped BigOperators Kronecker Matrix Topology

/-! ### Private Evaluators on `twoPhaseGen` -/

section Helpers

private lemma twoPhase_K_fun (θ' : Fin 2 → ℝ) :
    stationaryFluidK (twoPhaseGen (θ' 0) (θ' 1)) (fun _ : Unit ↦ (1 : ℝ))
      (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ) =
      Matrix.of fun _ _ : Unit ↦ -(θ' 0 - θ' 1) :=
  twoPhase_stationaryFluidK (θ' 0) (θ' 1)

private lemma twoPhase_K_deriv_zero :
    paramDeriv (fun θ' : Fin 2 → ℝ ↦
        stationaryFluidK (twoPhaseGen (θ' 0) (θ' 1)) (fun _ : Unit ↦ (1 : ℝ))
          (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ)) ![3, 2] () (0, ()) = -1 := by
  simp_rw [twoPhase_K_fun]
  rw [paramDeriv_apply]
  have hfun : (fun t : ℝ ↦
      (Matrix.of fun _ _ : Unit ↦
        -(Function.update (![3, 2] : Fin 2 → ℝ) 0 t 0 -
          Function.update (![3, 2] : Fin 2 → ℝ) 0 t 1)) () ()) =
      fun t : ℝ ↦ 2 - t := by
    funext t
    simp [Function.update_self, Function.update_of_ne]
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ 2 - t) (-1) 3 := by
    simpa using (hasDerivAt_id (3 : ℝ)).const_sub (2 : ℝ)
  exact hd.deriv

private lemma unit_mat_inv_apply {c : ℝ} (hc : c ≠ 0) :
    (Matrix.of fun _ _ : Unit ↦ c)⁻¹ () () = c⁻¹ := by
  have hinv : (Matrix.of fun _ _ : Unit ↦ c)⁻¹ = Matrix.of fun _ _ : Unit ↦ c⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext ⟨⟩ ⟨⟩
    simp [Matrix.mul_apply, hc]
  rw [hinv, Matrix.of_apply]

private lemma twoPhase_isParamDiffAt (θ : Fin 2 → ℝ) :
    IsParamDiffAt (fun θ' : Fin 2 → ℝ ↦ twoPhaseGen (θ' 0) (θ' 1)) θ := by
  rintro k ((_ | _) | ⟨⟨⟩⟩) ((_ | _) | ⟨⟨⟩⟩) <;>
    fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Function.update_self,
      Function.update_of_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      twoPhaseGen_pos_pos, twoPhaseGen_pos_neg, twoPhaseGen_neg_pos,
      twoPhaseGen_neg_neg] <;>
    fun_prop

private lemma twoPhase_k_isParamDiffAt (θ : Fin 2 → ℝ) :
    IsParamDiffAt (fun θ' : Fin 2 → ℝ ↦
      stationaryFluidK (twoPhaseGen (θ' 0) (θ' 1)) (fun _ : Unit ↦ (1 : ℝ))
        (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ)) θ := by
  simp_rw [twoPhase_K_fun]
  intro k ⟨⟩ ⟨⟩
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Function.update_self,
      Function.update_of_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      neg_sub, Matrix.of_apply] <;>
    fun_prop

private lemma twoPhase_hTT : IsUnit (-sfmBlockThetaTheta (twoPhaseGen 3 2)) := by
  refine ⟨⟨-sfmBlockThetaTheta (twoPhaseGen 3 2),
    Matrix.of fun _ _ : Unit ⊕ Empty ↦ (1 / 2 : ℝ), ?_, ?_⟩, rfl⟩
  all_goals
    ext (⟨⟩ | ⟨⟨⟩⟩) (⟨⟩ | ⟨⟨⟩⟩)
    simp [sfmBlockThetaTheta_apply_inl_inl, Matrix.mul_apply]

private lemma twoPhase_h00 : IsUnit (-sfmBlock00 (twoPhaseGen 3 2)) := by
  refine ⟨⟨0, 0, ?_, ?_⟩, ?_⟩ <;> ext ⟨⟨⟩⟩

private lemma twoPhase_negK_isUnit :
    IsUnit (-stationaryFluidK (twoPhaseGen 3 2) (fun _ : Unit ↦ (1 : ℝ))
      (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ)) := by
  have hKv : -stationaryFluidK (twoPhaseGen 3 2) (fun _ : Unit ↦ (1 : ℝ))
      (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ) = 1 := by
    rw [twoPhase_stationaryFluidK]
    ext ⟨⟩ ⟨⟩
    simp
    norm_num
  rw [hKv]
  exact isUnit_one

private lemma twoPhase_laplace_active_eval {v a b : ℝ} (hb : 0 < b) (hba : b < a)
    (hv : v + a - b ≠ 0) :
    stationaryLaplaceActive v (twoPhaseGen a b) (fun _ : Unit ↦ (1 : ℝ))
      (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ)
      (stationaryFluidK (twoPhaseGen a b) (fun _ : Unit ↦ (1 : ℝ))
        (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ))
      (1 : Matrix Unit Unit ℝ) () (.inl ()) =
      ((a - b) / (a + b)) * b * (v + a - b)⁻¹ := by
  have hsub : v • (1 : Matrix Unit Unit ℝ) -
      stationaryFluidK (twoPhaseGen a b) (fun _ : Unit ↦ (1 : ℝ))
        (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ) =
      Matrix.of fun _ _ : Unit ↦ v + a - b := by
    rw [twoPhase_stationaryFluidK]
    ext ⟨⟩ ⟨⟩
    simp
    ring
  rw [stationaryLaplaceActive_def, hsub, stationaryDensityFactor_def]
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_empty, add_zero,
    Finset.univ_unique, Finset.sum_singleton, sfmBlockThetaPos_apply_inl, sfmBlockMP_apply,
    Matrix.fromCols_apply_inl, twoPhase_stationaryBoundaryProb hb hba, twoPhaseGen_neg_pos,
    unit_mat_inv_apply hv]
  have hcp : (fluidCPos (fun _ : Unit ↦ (1 : ℝ)))⁻¹ () () = 1 := by
    have h1 : fluidCPos (fun _ : Unit ↦ (1 : ℝ)) = 1 := by ext ⟨⟩ ⟨⟩; simp
    rw [h1, inv_one, Matrix.one_apply_eq]
  rw [hcp, mul_one]

private lemma twoPhase_laplace_active_deriv_zero {v d : ℝ} (hv : v + 3 - 2 ≠ 0)
    (hd : HasDerivAt (fun t : ℝ ↦ ((t - 2) / (t + 2)) * 2 * (v + t - 2)⁻¹) d 3) :
    paramDeriv (fun θ' : Fin 2 → ℝ ↦
      stationaryLaplaceActive v (twoPhaseGen (θ' 0) (θ' 1)) (fun _ : Unit ↦ (1 : ℝ))
        (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ)
        (stationaryFluidK (twoPhaseGen (θ' 0) (θ' 1)) (fun _ : Unit ↦ (1 : ℝ))
          (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ))
        (1 : Matrix Unit Unit ℝ)) ![3, 2] () (0, .inl ()) = d := by
  rw [paramDeriv_apply]
  have hev : (fun t : ℝ ↦
      stationaryLaplaceActive v (twoPhaseGen (Function.update (![3, 2] : Fin 2 → ℝ) 0 t 0)
        (Function.update (![3, 2] : Fin 2 → ℝ) 0 t 1)) (fun _ : Unit ↦ (1 : ℝ))
        (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ)
        (stationaryFluidK (twoPhaseGen (Function.update (![3, 2] : Fin 2 → ℝ) 0 t 0)
          (Function.update (![3, 2] : Fin 2 → ℝ) 0 t 1)) (fun _ : Unit ↦ (1 : ℝ))
          (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ))
        (1 : Matrix Unit Unit ℝ) () (.inl ())) =ᶠ[𝓝 (3 : ℝ)]
      fun t : ℝ ↦ ((t - 2) / (t + 2)) * 2 * (v + t - 2)⁻¹ := by
    have hcont : Continuous fun t : ℝ ↦ v + t - 2 := by fun_prop
    filter_upwards [eventually_gt_nhds (by norm_num : (2 : ℝ) < 3),
      (continuous_iff_continuousAt.mp hcont 3).eventually_ne hv] with t ht hvt
    have hupd0 : Function.update (![3, 2] : Fin 2 → ℝ) 0 t 0 = t := by simp
    have hupd1 : Function.update (![3, 2] : Fin 2 → ℝ) 0 t 1 = 2 := by simp [Function.update_of_ne]
    rw [hupd0, hupd1]
    exact twoPhase_laplace_active_eval (by norm_num) ht hvt
  have hθ0 : (![3, 2] : Fin 2 → ℝ) 0 = 3 := rfl
  rw [hθ0]
  exact (hd.congr_of_eventuallyEq hev).deriv

private lemma diag2_inv (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal (![a, b] : Fin 2 → ℝ))⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ha, hb]

private lemma hasDerivAt_ofReal (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h : (fun y : ℝ ↦ (y - x)⁻¹ • ((y : ℂ) - (x : ℂ))) =ᶠ[𝓝[≠] x] fun _ ↦ (1 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hyx : (y : ℂ) - (x : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hy)
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub, inv_mul_cancel₀ hyx]
  exact tendsto_const_nhds.congr' h.symm

end Helpers

/-! ### 1. Fluid Generator Bottom Row Duplication (`L340–348`, `L4848–4855`) -/

section Erratum1

/-- **Erratum 1 (`L340–348`, `L4848–4855`)**:
In Section 2.2 (`L340–348`) and Section 5.2 (`L4848–4855`), the displayed `2 × 2` block matrices
for `Q(s; θ)` and `∂_θ Q(s; θ)` duplicate `[Q_{++}, Q_{+-}]` in the bottom row instead of
`[Q_{-+}, Q_{--}]`. On `twoPhaseGen 3 2` (`c₁ = 1`, `c₂ = -1`) at `σ = 0` and `θ = ![3, 2]`, the
compiled display `[[ -3, 3 ], [ -3, 3 ]]` differs from the true fluid generator
`[[ -3, 3 ], [ 2, -2 ]]`, and the derivative display `[[ -1, 1 ], [ -1, 1 ]]` differs from
`[[ -1, 1 ], [ 0, 0 ]]`.
Repaired in `Defs.lean` (`fluidQpp`, `fluidQpm`, `fluidQmm`, `fluidQmp`). -/
theorem erratum_Q_bottom_row_false :
    let T := twoPhaseGen 3 2
    let cPos : Unit → ℝ := fun _ ↦ 1
    let cNeg : Unit → ℝ := fun _ ↦ -1
    let Qpp := fluidQppReal T cPos 0
    let Qpm := fluidQpmReal T cPos 0
    let Qmp := fluidQmpReal T cNeg 0
    let Qmm := fluidQmmReal T cNeg 0
    let dQpp := paramDeriv (fun θ' : Fin 2 → ℝ ↦
      fluidQpp (twoPhaseGen (θ' 0) (θ' 1)) cPos 0) ![3, 2]
    let dQpm := paramDeriv (fun θ' : Fin 2 → ℝ ↦
      fluidQpm (twoPhaseGen (θ' 0) (θ' 1)) cPos 0) ![3, 2]
    let dQmp := paramDeriv (fun θ' : Fin 2 → ℝ ↦
      fluidQmp (twoPhaseGen (θ' 0) (θ' 1)) cNeg 0) ![3, 2]
    let dQmm := paramDeriv (fun θ' : Fin 2 → ℝ ↦
      fluidQmm (twoPhaseGen (θ' 0) (θ' 1)) cNeg 0) ![3, 2]
    ¬ (Matrix.fromBlocks Qpp Qpm Qpp Qpm = Matrix.fromBlocks Qpp Qpm Qmp Qmm ∨
      Matrix.fromBlocks dQpp dQpm dQpp dQpm = Matrix.fromBlocks dQpp dQpm dQmp dQmm) := by
  intro T cPos cNeg Qpp Qpm Qmp Qmm dQpp dQpm dQmp dQmm h
  rcases h with hQ | hdQ
  · have h21 := congr_fun (congr_fun hQ (.inr ())) (.inl ())
    simp only [Qpp, Qmp, T, cPos, cNeg, Matrix.fromBlocks_apply₂₁, fluidQppReal_of_isEmpty,
      fluidQmpReal_of_isEmpty, zero_smul, sub_zero, fluidCPos_def, fluidAbsCNeg_def,
      Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, twoPhaseGen_def] at h21
    norm_num at h21
  · have h21 := congr_fun (congr_fun hdQ (.inr ())) (.inl (0, ()))
    dsimp only [dQpp, dQmp, cPos, cNeg] at h21
    simp only [Matrix.fromBlocks_apply₂₁, fluidQpp_twoPhaseGen, fluidQmp_twoPhaseGen,
      paramDeriv_apply, Matrix.of_apply, add_zero, Function.update_self, Function.update_of_ne,
      ne_eq, Fin.reduceEq, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_ofNat] at h21
    have hdL : HasDerivAt (fun t : ℝ ↦ -(t : ℂ)) (-1 : ℂ) 3 := (hasDerivAt_ofReal 3).neg
    rw [hdL.deriv, deriv_const] at h21
    norm_num at h21

end Erratum1

/-! ### 2. Missing `-v I` Shift in Theorem 3 Laplace Transform (`L803–877`, `L1526–1528`) -/

section Erratum2

/-- **Erratum 2 (`L803–805`, `L834–836`, `L852–854`, `L875–877`, `L1526–1528`)**:
In `L1526–1528` and Theorem 3 (`L803–805`, `L834–836`, `L852–854`, `L875–877`), the compiled text
writes `(-K(θ))⁻¹` instead of `(v I - K(θ))⁻¹` in `L_π(v; θ)_{±}` and `L_{∂π}(v; θ)_{±}`.
On `twoPhaseGen (θ' 0) (θ' 1)` at `θ = ![3, 2]` and `v = 1`, the compiled `L_{∂π}(1; θ)_{±}`
formula evaluates at `(() , (0, .inl ()))` to `-2 / 25`, whereas the true derivative
`paramDeriv (fun θ' ↦ stationaryLaplaceActive 1 ...) ![3, 2] () (0, .inl ())` (repaired in
`stationaryLaplaceActive_paramDeriv`) equals `3 / 50`. -/
theorem erratum_theorem3_laplace_missing_v_false :
    let T := fun θ' : Fin 2 → ℝ ↦ twoPhaseGen (θ' 0) (θ' 1)
    let cPos : (Fin 2 → ℝ) → Unit → ℝ := fun _ _ ↦ 1
    let cNeg : (Fin 2 → ℝ) → Unit → ℝ := fun _ _ ↦ -1
    let Ψ : (Fin 2 → ℝ) → Matrix Unit Unit ℝ := fun _ ↦ 1
    let ξ : (Fin 2 → ℝ) → Matrix Unit Unit ℝ := fun _ ↦ 1
    let K := fun θ' : Fin 2 → ℝ ↦ stationaryFluidK (T θ') (cPos θ') (cNeg θ') (Ψ θ')
    let θ : Fin 2 → ℝ := ![3, 2]
    let compiledLaplaceActiveDeriv : Matrix Unit (Fin 2 × (Unit ⊕ Unit)) ℝ :=
      paramDeriv (fun θ' ↦
          stationaryBoundaryProb (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
          (sfmBlockThetaPos (T θ) * (-K θ)⁻¹ *
            stationaryDensityFactor (cPos θ) (cNeg θ) (Ψ θ))) +
      stationaryBoundaryProb (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) *
        (paramDeriv (fun θ' ↦ sfmBlockThetaPos (T θ')) θ *
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
              ((-K θ)⁻¹ * stationaryDensityFactor (cPos θ) (cNeg θ) (Ψ θ))) +
          sfmBlockThetaPos (T θ) *
            paramDeriv (fun θ' ↦ (-K θ')⁻¹) θ *
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ stationaryDensityFactor (cPos θ) (cNeg θ) (Ψ θ)) +
          sfmBlockThetaPos (T θ) * (-K θ)⁻¹ *
            paramDeriv (fun θ' ↦ stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ')) θ)
    ¬ (compiledLaplaceActiveDeriv =
      paramDeriv (fun θ' ↦
        stationaryLaplaceActive 1 (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ) := by
  intro T cPos cNeg Ψ ξ K θ compiledLaplaceActiveDeriv h
  have hcomp_eq : compiledLaplaceActiveDeriv =
      paramDeriv (fun θ' ↦
        stationaryLaplaceActive 0 (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ := by
    have hTθ : T θ = twoPhaseGen 3 2 := rfl
    have hKθ : -K θ =
        -stationaryFluidK (twoPhaseGen 3 2) (fun _ ↦ 1) (fun _ ↦ -1) 1 := rfl
    have hK0 : IsUnit ((0 : ℝ) • (1 : Matrix Unit Unit ℝ) - K θ) := by
      simpa only [zero_smul, zero_sub, hKθ] using twoPhase_negK_isUnit
    have hD : stationaryAlphaDenom (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) () () ≠ 0 := by
      rw [← stationaryAlphaDenom_isUnit]
      refine ⟨⟨stationaryAlphaDenom (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ),
        Matrix.of fun _ _ : Unit ↦ (2 / 5 : ℝ), ?_, ?_⟩, rfl⟩
      all_goals
        have halpha := twoPhase_stationaryAlpha (a := 3) (b := 2) (by norm_num) (by norm_num)
        rw [stationaryAlpha_eq_inv] at halpha
        have hden : stationaryAlphaDenom (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) () () =
            5 / 2 := by
          have h1 :
              (stationaryAlphaDenom (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) () ())⁻¹ =
              2 / 5 := by
            rw [show T θ = twoPhaseGen 3 2 from rfl, show cPos θ = fun _ ↦ 1 from rfl,
              show cNeg θ = fun _ ↦ -1 from rfl, show Ψ θ = 1 from rfl,
              show K θ = stationaryFluidK (twoPhaseGen 3 2) (fun _ ↦ 1) (fun _ ↦ -1) 1 from rfl,
              show ξ θ = 1 from rfl, halpha]
            norm_num
          exact inv_injective (by simpa using h1)
        ext ⟨⟩ ⟨⟩
        simp [Matrix.mul_apply, hden]
    have hrep := stationaryLaplaceActive_paramDeriv (v := 0) (twoPhase_isParamDiffAt θ)
      (hTθ ▸ twoPhase_hTT) (isParamDiffAt_const (fluidCPos fun _ ↦ 1) θ) (fun _ ↦ one_ne_zero)
      (isParamDiffAt_const (fluidAbsCNeg fun _ ↦ -1) θ) (fun _ ↦ by norm_num)
      (hTθ ▸ twoPhase_h00) (isParamDiffAt_const (1 : Matrix Unit Unit ℝ) θ)
      (twoPhase_k_isParamDiffAt θ) (by simpa using hK0)
      (isParamDiffAt_const (1 : Matrix Unit Unit ℝ) θ) hD hK0
    simpa only [compiledLaplaceActiveDeriv, zero_smul, zero_sub] using hrep.symm
  have hd0 : HasDerivAt (fun t : ℝ ↦ ((t - 2) / (t + 2)) * 2 * (0 + t - 2)⁻¹) (-2 / 25) 3 := by
    have hev : (fun t : ℝ ↦ ((t - 2) / (t + 2)) * 2 * (0 + t - 2)⁻¹) =ᶠ[𝓝 (3 : ℝ)]
        fun t : ℝ ↦ 2 / (t + 2) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (2 : ℝ) < 3)] with t ht
      rw [zero_add]
      field_simp [show t - 2 ≠ 0 by linarith]
    refine ((HasDerivAt.div (hasDerivAt_const (3 : ℝ) (2 : ℝ))
      ((hasDerivAt_id (3 : ℝ)).add_const (2 : ℝ)) (by norm_num)).congr_deriv
      (by norm_num)).congr_of_eventuallyEq hev
  have hd1 : HasDerivAt (fun t : ℝ ↦ ((t - 2) / (t + 2)) * 2 * (1 + t - 2)⁻¹) (3 / 50) 3 := by
    have hfn : (fun t : ℝ ↦ ((t - 2) / (t + 2)) * 2 * (1 + t - 2)⁻¹) =
        fun t : ℝ ↦ ((t - 2) / (t + 2)) * 2 * (t - 1)⁻¹ := by
      funext t; ring_nf
    rw [hfn]
    refine (((HasDerivAt.div ((hasDerivAt_id (3 : ℝ)).sub_const (2 : ℝ))
      ((hasDerivAt_id (3 : ℝ)).add_const (2 : ℝ)) (by norm_num)).mul_const (2 : ℝ)).mul
      (HasDerivAt.inv ((hasDerivAt_id (3 : ℝ)).sub_const (1 : ℝ)) (by norm_num))).congr_deriv ?_
    norm_num
  have hentry := congr_fun (congr_fun h ()) (0, .inl ())
  rw [hcomp_eq, twoPhase_laplace_active_deriv_zero (by norm_num) hd0,
    twoPhase_laplace_active_deriv_zero (by norm_num) hd1] at hentry
  norm_num at hentry

end Erratum2

/-! ### 3. Omitted `-α(θ)^2` Factor in Theorem 3 `∂_θ α(θ)` (`L1123–1335`) -/

section Erratum3

/-- **Erratum 3 (`L1123–1335`)**:
In Theorem 3 (`L1123–1335`), `∂_θ α(θ)` for `α(θ) = D(θ)⁻¹` omits the outer `-α(θ)^2` factor and
raises each of the three product-rule summands of `∂_θ D(θ)` to `^{-1}`. On
`twoPhaseGen (θ' 0) (θ' 1)` at `θ = ![3, 2]` along coordinate `0` (`∂/∂a`), the true derivative
`paramDeriv (fun θ' ↦ stationaryAlphaMat ...) ![3, 2] () (0, ())` (repaired in
`stationaryAlphaMat_paramDeriv`) equals `8 / 25`, whereas omitting `-α(θ)^2` gives
`∂_a D(3, 2) = -2` and summing the inverted summands gives `0⁻¹ + (-2)⁻¹ + 0⁻¹ = -1 / 2`. -/
theorem erratum_theorem3_alpha_deriv_missing_factor_false :
    let T := fun θ' : Fin 2 → ℝ ↦ twoPhaseGen (θ' 0) (θ' 1)
    let cPos : (Fin 2 → ℝ) → Unit → ℝ := fun _ _ ↦ 1
    let cNeg : (Fin 2 → ℝ) → Unit → ℝ := fun _ _ ↦ -1
    let Ψ : (Fin 2 → ℝ) → Matrix Unit Unit ℝ := fun _ ↦ 1
    let ξ : (Fin 2 → ℝ) → Matrix Unit Unit ℝ := fun _ ↦ 1
    let K := fun θ' : Fin 2 → ℝ ↦ stationaryFluidK (T θ') (cPos θ') (cNeg θ') (Ψ θ')
    let θ : Fin 2 → ℝ := ![3, 2]
    let dDenom := paramDeriv (fun θ' ↦
      stationaryAlphaDenom (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ
    let dAlpha := paramDeriv (fun θ' ↦
      stationaryAlphaMat (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ
    let term1 := paramDeriv (fun θ' ↦ stationaryNonposMassVec (T θ') (ξ θ')) θ *
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
        stationaryNonposReturnVec (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ))
    let term2 := stationaryNonposMassVec (T θ) (ξ θ) *
      ((paramDeriv (fun θ' ↦ sfmBlockThetaPos (T θ')) θ *
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (-K θ)⁻¹) +
          sfmBlockThetaPos (T θ) * paramDeriv (fun θ' ↦ (-K θ')⁻¹) θ) *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
          (stationaryDensityFactor (cPos θ) (cNeg θ) (Ψ θ) * stationaryZeroReturnVec (T θ))))
    let term3 := stationaryNonposMassVec (T θ) (ξ θ) *
      ((sfmBlockThetaPos (T θ) * (-K θ)⁻¹) *
        (paramDeriv (fun θ' ↦ stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ')) θ *
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ stationaryZeroReturnVec (T θ)) +
          stationaryDensityFactor (cPos θ) (cNeg θ) (Ψ θ) *
            paramDeriv (fun θ' ↦ stationaryZeroReturnVec (T θ')) θ))
    ¬ (dDenom = dAlpha ∨
      ((term1 () (0, ()))⁻¹ + (term2 () (0, ()))⁻¹ + (term3 () (0, ()))⁻¹ =
        dAlpha () (0, ()))) := by
  intro T cPos cNeg Ψ ξ K θ dDenom dAlpha term1 term2 term3 h
  have hdAlpha_val : dAlpha () (0, ()) = 8 / 25 := by
    dsimp only [dAlpha]
    rw [paramDeriv_apply]
    have hev : (fun t : ℝ ↦
        stationaryAlphaMat (T (Function.update θ 0 t)) (cPos (Function.update θ 0 t))
          (cNeg (Function.update θ 0 t)) (Ψ (Function.update θ 0 t)) (K (Function.update θ 0 t))
          (ξ (Function.update θ 0 t)) () ()) =ᶠ[𝓝 (3 : ℝ)]
        fun t : ℝ ↦ 2 * (t - 2) / (t + 2) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (2 : ℝ) < 3)] with t ht
      have ha := twoPhase_stationaryAlpha (a := t) (b := 2) (by norm_num) ht
      simpa only [stationaryAlpha_def, T, cPos, cNeg, Ψ, K, ξ, θ, Function.update_self,
        Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, Matrix.cons_val_zero,
        Matrix.cons_val_one] using ha
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * (t - 2) / (t + 2)) (8 / 25) 3 := by
      refine (HasDerivAt.div (((hasDerivAt_id (3 : ℝ)).sub_const (2 : ℝ)).const_mul (2 : ℝ))
        ((hasDerivAt_id (3 : ℝ)).add_const (2 : ℝ)) (by norm_num)).congr_deriv ?_
      norm_num
    have hθ0 : θ 0 = 3 := rfl
    rw [hθ0]
    exact (hd.congr_of_eventuallyEq hev).deriv
  have hdDenom_val : dDenom () (0, ()) = -2 := by
    dsimp only [dDenom]
    rw [paramDeriv_apply]
    have hev : (fun t : ℝ ↦
        stationaryAlphaDenom (T (Function.update θ 0 t)) (cPos (Function.update θ 0 t))
          (cNeg (Function.update θ 0 t)) (Ψ (Function.update θ 0 t)) (K (Function.update θ 0 t))
          (ξ (Function.update θ 0 t)) () ()) =ᶠ[𝓝 (3 : ℝ)]
        fun t : ℝ ↦ (t + 2) / (2 * (t - 2)) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (2 : ℝ) < 3)] with t ht
      have ha := twoPhase_stationaryAlpha (a := t) (b := 2) (by norm_num) ht
      rw [stationaryAlpha_eq_inv] at ha
      have hinv : (stationaryAlphaDenom (twoPhaseGen t 2) (fun _ : Unit ↦ (1 : ℝ))
          (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ)
          (stationaryFluidK (twoPhaseGen t 2) (fun _ : Unit ↦ (1 : ℝ))
            (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ))
          (1 : Matrix Unit Unit ℝ) () ()) = (t + 2) / (2 * (t - 2)) := by
        rw [← inv_inv (stationaryAlphaDenom _ _ _ _ _ _ () ()), ha, inv_div]
      simpa only [T, cPos, cNeg, Ψ, K, ξ, θ, Function.update_self, Function.update_of_ne, ne_eq,
        Fin.reduceEq, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one] using hinv
    have hd : HasDerivAt (fun t : ℝ ↦ (t + 2) / (2 * (t - 2))) (-2) 3 := by
      refine (HasDerivAt.div ((hasDerivAt_id (3 : ℝ)).add_const (2 : ℝ))
        (((hasDerivAt_id (3 : ℝ)).sub_const (2 : ℝ)).const_mul (2 : ℝ))
        (by norm_num)).congr_deriv ?_
      norm_num
    have hθ0 : θ 0 = 3 := rfl
    rw [hθ0]
    exact (hd.congr_of_eventuallyEq hev).deriv
  rcases h with h1 | h2
  · have hentry := congr_fun (congr_fun h1 ()) (0, ())
    rw [hdDenom_val, hdAlpha_val] at hentry
    norm_num at hentry
  · have ht1 : term1 () (0, ()) = 0 := by
      have hmass0 : paramDeriv (fun θ' ↦ stationaryNonposMassVec (T θ') (ξ θ')) θ ()
          (0, .inl ()) = 0 := by
        rw [paramDeriv_apply]
        have hconst : (fun t : ℝ ↦
            stationaryNonposMassVec (T (Function.update θ 0 t))
              (ξ (Function.update θ 0 t)) () (.inl ())) =
            fun _ : ℝ ↦ (2 : ℝ)⁻¹ := by
          funext t
          rw [stationaryNonposMassVec_def]
          have hTT : -sfmBlockThetaTheta (T (Function.update θ 0 t)) =
              Matrix.of fun _ _ : Unit ⊕ Empty ↦ (2 : ℝ) := by
            ext (⟨⟩ | ⟨⟨⟩⟩) (⟨⟩ | ⟨⟨⟩⟩)
            simp [T, θ, sfmBlockThetaTheta_apply_inl_inl, Function.update_of_ne]
          have hTTinv : (-sfmBlockThetaTheta (T (Function.update θ 0 t)))⁻¹ =
              Matrix.of fun _ _ : Unit ⊕ Empty ↦ (2 : ℝ)⁻¹ := by
            refine Matrix.inv_eq_right_inv ?_
            rw [hTT]
            ext (⟨⟩ | ⟨⟨⟩⟩) (⟨⟩ | ⟨⟨⟩⟩)
            simp [Matrix.mul_apply]
          rw [hTTinv]
          simp [ξ, Matrix.mul_apply]
        rw [hconst, deriv_const]
      simp only [term1, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
        Fintype.sum_empty, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two,
        Fin.isValue, Matrix.kroneckerMap_apply, Matrix.one_apply, one_ne_zero,
        ↓reduceIte, mul_zero, zero_mul, add_zero, hmass0]
    have ht3 : term3 () (0, ()) = 0 := by
      have hW : paramDeriv (fun θ' ↦ stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ')) θ = 0 := by
        have hconst : (fun θ' ↦ stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ')) =
            fun _ ↦ stationaryDensityFactor (fun _ ↦ 1) (fun _ ↦ -1) 1 := rfl
        rw [hconst, paramDeriv_const]
      have hZ : paramDeriv (fun θ' ↦ stationaryZeroReturnVec (T θ')) θ = 0 := by
        have hconst : (fun θ' ↦ stationaryZeroReturnVec (T θ')) =
            fun _ ↦ sfmOnesCol (Unit ⊕ Unit) ℝ := by
          funext θ'; rw [stationaryZeroReturnVec_def]; ext (⟨⟩ | ⟨⟩) ⟨⟩ <;> simp [Matrix.mul_apply]
        rw [hconst, paramDeriv_const]
      simp [term3, hW, hZ]
    have ht2 : term2 () (0, ()) = -2 := by
      have hsum : dDenom () (0, ()) =
          term1 () (0, ()) + term2 () (0, ()) + term3 () (0, ()) := by
        have hTθ : T θ = twoPhaseGen 3 2 := rfl
        have hKθ : -K θ =
            -stationaryFluidK (twoPhaseGen 3 2) (fun _ ↦ 1) (fun _ ↦ -1) 1 := rfl
        have hd1 := stationaryAlphaDenom_paramDeriv (twoPhase_isParamDiffAt θ)
          (hTθ ▸ twoPhase_hTT) (isParamDiffAt_const (fluidCPos fun _ ↦ 1) θ) (fun _ ↦ one_ne_zero)
          (isParamDiffAt_const (fluidAbsCNeg fun _ ↦ -1) θ) (fun _ ↦ by norm_num)
          (hTθ ▸ twoPhase_h00) (isParamDiffAt_const (1 : Matrix Unit Unit ℝ) θ)
          (twoPhase_k_isParamDiffAt θ) (hKθ ▸ twoPhase_negK_isUnit)
          (isParamDiffAt_const (1 : Matrix Unit Unit ℝ) θ)
        have hd2 := stationaryNonposReturnVec_paramDeriv (twoPhase_isParamDiffAt θ)
          (isParamDiffAt_const (fluidCPos fun _ ↦ 1) θ) (fun _ ↦ one_ne_zero)
          (isParamDiffAt_const (fluidAbsCNeg fun _ ↦ -1) θ) (fun _ ↦ by norm_num)
          (hTθ ▸ twoPhase_h00) (isParamDiffAt_const (1 : Matrix Unit Unit ℝ) θ)
          (twoPhase_k_isParamDiffAt θ) (hKθ ▸ twoPhase_negK_isUnit)
        have hfull : dDenom = term1 + term2 + term3 := by
          dsimp only [dDenom, term1, term2, term3]
          rw [hd1, hd2, Matrix.mul_add, ← Matrix.mul_assoc, ← add_assoc]
        exact congr_fun (congr_fun hfull ()) (0, ())
      linarith [hdDenom_val, ht1, ht3, hsum]
    rw [ht1, ht2, ht3, hdAlpha_val] at h2
    norm_num at h2

end Erratum3

/-! ### 4. Missing `-v I` in Corollary 1 Exponential Laplace Identity (`L1855`) -/

section Erratum4

/-- **Erratum 4 (`L1855`)**:
In Corollary 1 (`L1841–1857`), the right-hand side of `∫₀^∞ e^{-vx} ∂_θ e^{K(θ)x} dx` writes
`(K(θ) - v I)⁻¹ ∂_θ K(θ) (I ⊗ K(θ)⁻¹)`, omitting `-v I` in the right Kronecker factor (`L1855`).
On `twoPhaseGen (θ' 0) (θ' 1)` at `θ = ![3, 2]` and `v = 1`, the compiled expression evaluates at
`(() , (0, ()))` to `(-1/2) * (-1) * (-1) = -1 / 2`, whereas the true Laplace integral (repaired
in `stationaryExpK_laplace_deriv`) equals `(-1/2) * (-1) * (-1/2) = -1 / 4`. -/
theorem erratum_corollary1_exptrick_missing_v_false :
    let K := fun θ' : Fin 2 → ℝ ↦
      stationaryFluidK (twoPhaseGen (θ' 0) (θ' 1)) (fun _ : Unit ↦ (1 : ℝ))
        (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ)
    let θ : Fin 2 → ℝ := ![3, 2]
    let v : ℝ := 1
    let compiledRHS :=
      ((K θ - v • (1 : Matrix Unit Unit ℝ))⁻¹ * paramDeriv K θ *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (K θ)⁻¹)) () (0, ())
    ¬ (∫ x in Set.Ioi (0 : ℝ), Real.exp (-v * x) •
        paramDeriv (fun θ' ↦ NormedSpace.exp (x • K θ')) θ () (0, ()) = compiledRHS) := by
  intro K θ v compiledRHS h
  have hg : HasExpGrowthBound (K θ) 1 (-(3 - 2)) := by
    simpa only [K, θ, Matrix.cons_val_zero, Matrix.cons_val_one] using
      twoPhase_hasExpGrowthBound 3 2
  have htrue := stationaryExpK_laplace_deriv (v := v) (twoPhase_k_isParamDiffAt θ) hg
    (by norm_num [v]) () () 0
  have hK_val : K θ = Matrix.of fun _ _ : Unit ↦ (-1 : ℝ) := by
    simp only [K, θ, twoPhase_K_fun]; ext ⟨⟩ ⟨⟩
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hKv_val : K θ - v • (1 : Matrix Unit Unit ℝ) = Matrix.of fun _ _ : Unit ↦ (-2 : ℝ) := by
    rw [hK_val]; ext ⟨⟩ ⟨⟩; simp [v]; norm_num
  have hK_inv : (K θ)⁻¹ () () = -1 := by
    rw [hK_val, unit_mat_inv_apply (by norm_num)]; norm_num
  have hKv_inv : (K θ - v • (1 : Matrix Unit Unit ℝ))⁻¹ () () = -1 / 2 := by
    rw [hKv_val, unit_mat_inv_apply (by norm_num)]; norm_num
  have htrue_val :
      ((K θ - v • (1 : Matrix Unit Unit ℝ))⁻¹ * paramDeriv K θ *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (K θ - v • (1 : Matrix Unit Unit ℝ))⁻¹)) () (0, ()) =
      -1 / 4 := by
    rw [mul_one_kronecker_right_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.mul_apply,
      Finset.univ_unique, Finset.sum_singleton, hKv_inv, twoPhase_K_deriv_zero]
    norm_num
  have hcomp_val : compiledRHS = -1 / 2 := by
    dsimp only [compiledRHS]
    rw [mul_one_kronecker_right_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.mul_apply,
      Finset.univ_unique, Finset.sum_singleton, hKv_inv, twoPhase_K_deriv_zero, hK_inv]
    norm_num
  rw [htrue, htrue_val, hcomp_val] at h
  norm_num at h

end Erratum4

/-! ### 5. Omitted Inverse on `M_den(y; θ)` in Lemma 1 (`L2027–2047`) -/

section Erratum5

private noncomputable def lemma1WitnessInv :
    Matrix ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ℂ :=
  let e2 : ℂ := Complex.exp (-2 : ℂ)
  let e3 : ℂ := Complex.exp (-3 : ℂ)
  let e5 : ℂ := Complex.exp (-5 : ℂ)
  let d : ℂ := (1 - (1 / 6 : ℂ) * e5)⁻¹
  Matrix.fromBlocks
    (Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 : ℂ))
      (Matrix.of fun _ _ ↦ (1 / 2 : ℂ) * e5 * d)
      0 (Matrix.of fun _ _ ↦ d))
    (Matrix.fromBlocks (Matrix.of fun _ _ ↦ -e3 * d) 0
      (Matrix.of fun _ _ ↦ -(1 / 3 : ℂ) * e3 * d) 0)
    (Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ -(1 / 2 : ℂ) * e2 * d)
      0 (Matrix.of fun _ _ ↦ -e2 * d))
    (Matrix.fromBlocks (Matrix.of fun _ _ ↦ d) 0
      (Matrix.of fun _ _ ↦ (1 / 3 : ℂ) * e5 * d) (Matrix.of fun _ _ ↦ (1 : ℂ)))

private lemma lemma1Witness_denom_ne_zero :
    (1 - (1 / 6 : ℂ) * Complex.exp (-5 : ℂ)) ≠ 0 := by
  intro h0
  have heq : Complex.exp (-5 : ℂ) = 6 := by linear_combination -6 * h0
  have hnorm := congrArg norm heq
  rw [Complex.norm_exp, show (-5 : ℂ).re = -5 by simp] at hnorm
  have hlt : Real.exp (-5) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  norm_num at hnorm
  linarith

private lemma exp_one_smul_unit (c : ℂ) :
    NormedSpace.exp ((1 : ℝ) • Matrix.of fun _ _ : Unit ↦ c) =
      Matrix.of fun _ _ : Unit ↦ Complex.exp c := by
  have hsmul : ((1 : ℝ) • Matrix.of fun _ _ : Unit ↦ c) = Matrix.diagonal (fun _ : Unit ↦ c) := by
    ext ⟨⟩ ⟨⟩; simp
  rw [hsmul, Matrix.exp_diagonal]
  ext ⟨⟩ ⟨⟩; simp [Complex.exp_eq_exp_ℂ]

private lemma lemma1Witness_den_mul_inv :
    sfmFirstPassageDen (Matrix.of fun _ _ : Unit ↦ (-2 : ℂ))
        (Matrix.of fun _ _ : Unit ↦ (-3 : ℂ))
        (Matrix.of fun _ _ : Unit ↦ (1 / 2 : ℂ))
        (Matrix.of fun _ _ : Unit ↦ (1 / 3 : ℂ)) 1 * lemma1WitnessInv = 1 := by
  have hd0 := lemma1Witness_denom_ne_zero
  have hd0' : 6 - Complex.exp (-5 : ℂ) ≠ 0 :=
    fun h ↦ hd0 (by linear_combination (1 / 6 : ℂ) * h)
  have hexp5 : Complex.exp (-3 : ℂ) * Complex.exp (-2 : ℂ) = Complex.exp (-5 : ℂ) := by
    rw [← Complex.exp_add]; norm_num
  have hexp5' : Complex.exp (-2 : ℂ) * Complex.exp (-3 : ℂ) = Complex.exp (-5 : ℂ) := by
    rw [mul_comm, hexp5]
  ext ((⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)) ((⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)) <;>
    simp only [sfmFirstPassageDen_def, sfmFreeH_def, sfmFreeG_def, exp_one_smul_unit,
      lemma1WitnessInv, Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply,
      Matrix.of_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, mul_one, one_mul,
      mul_zero, zero_mul, add_zero, zero_add, mul_assoc] <;>
    (field_simp [hd0, hd0']; (try rw [hexp5]); (try rw [hexp5']); ring)

private lemma lemma1Witness_inv_mul_den :
    lemma1WitnessInv *
      sfmFirstPassageDen (Matrix.of fun _ _ : Unit ↦ (-2 : ℂ))
        (Matrix.of fun _ _ : Unit ↦ (-3 : ℂ))
        (Matrix.of fun _ _ : Unit ↦ (1 / 2 : ℂ))
        (Matrix.of fun _ _ : Unit ↦ (1 / 3 : ℂ)) 1 = 1 := by
  have hd0 := lemma1Witness_denom_ne_zero
  have hd0' : 6 - Complex.exp (-5 : ℂ) ≠ 0 :=
    fun h ↦ hd0 (by linear_combination (1 / 6 : ℂ) * h)
  have hexp5 : Complex.exp (-3 : ℂ) * Complex.exp (-2 : ℂ) = Complex.exp (-5 : ℂ) := by
    rw [← Complex.exp_add]; norm_num
  have hexp5' : Complex.exp (-2 : ℂ) * Complex.exp (-3 : ℂ) = Complex.exp (-5 : ℂ) := by
    rw [mul_comm, hexp5]
  ext ((⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)) ((⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)) <;>
    simp only [sfmFirstPassageDen_def, sfmFreeH_def, sfmFreeG_def, exp_one_smul_unit,
      lemma1WitnessInv, Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply,
      Matrix.of_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, mul_one, one_mul,
      mul_zero, zero_mul, add_zero, zero_add, mul_assoc] <;>
    (field_simp [hd0, hd0']; (try rw [hexp5]); (try rw [hexp5']); ring)

/-- **Erratum 5 (`L2027–2047`)**:
In Lemma 1 (`\label{lem:GHder}`, `L2027–2047`), the first product-rule summand omits the inverse
superscript `⁻¹` on the `4 × 4` denominator block matrix `M_den(y; θ)`. On the `twoPhaseGen 3 2`
carrier at `θ = ![3, 2]`, `s = 1`, `x = 1 / 2`, `y = 1` (`D = -2`, `U = -3`, `Ψ(θ) = 1/2`,
`Ξ = 1/3`), the compiled first summand contributes `exp(-1)` at entry
`(.inl (), (0, .inl (.inr ())))`, whereas the true derivative
`paramDeriv (fun θ' ↦ sfmFirstPassagePair ...) θ` (repaired in
`paramDeriv_sfmFirstPassagePair_lemma1`) contributes `exp(-1) * (1 - (1/6) exp(-5))⁻¹`. -/
theorem erratum_lemma1_missing_inv_false :
    let D : (Fin 2 → ℝ) → Matrix Unit Unit ℂ := fun _ ↦ Matrix.of fun _ _ ↦ (-2 : ℂ)
    let U : (Fin 2 → ℝ) → Matrix Unit Unit ℂ := fun _ ↦ Matrix.of fun _ _ ↦ (-3 : ℂ)
    let Ψ : (Fin 2 → ℝ) → Matrix Unit Unit ℂ :=
      fun θ' ↦ Matrix.of fun _ _ ↦ ((1 / 2 + (θ' 0 - 3) : ℝ) : ℂ)
    let Ξ : (Fin 2 → ℝ) → Matrix Unit Unit ℂ := fun _ ↦ Matrix.of fun _ _ ↦ (1 / 3 : ℂ)
    let θ : Fin 2 → ℝ := ![3, 2]
    let x : ℝ := 1 / 2
    let y : ℝ := 1
    let compiledLemma1RHS :=
      paramDeriv (fun θ' ↦ sfmFirstPassageNum (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) y) +
        sfmFirstPassageNum (D θ) (U θ) (Ψ θ) (Ξ θ) x y *
          paramDeriv (fun θ' ↦ (sfmFirstPassageDen (D θ') (U θ') (Ψ θ') (Ξ θ') y)⁻¹) θ
    ¬ (compiledLemma1RHS =
      paramDeriv (fun θ' ↦ sfmFirstPassagePair (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ) := by
  intro D U Ψ Ξ θ x y compiledLemma1RHS h
  have hΨθ : Ψ θ = Matrix.of fun _ _ : Unit ↦ (1 / 2 : ℂ) := by
    ext ⟨⟩ ⟨⟩; simp [Ψ, θ, Matrix.cons_val_zero]
  have hu : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) y) := by
    rw [hΨθ]
    exact ⟨⟨_, lemma1WitnessInv, lemma1Witness_den_mul_inv, lemma1Witness_inv_mul_den⟩, rfl⟩
  have hΨ_diff : IsParamDiffAt Ψ θ := by
    intro k ⟨⟩ ⟨⟩
    fin_cases k <;>
      simp only [Ψ, θ, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
        Function.update_self, Function.update_of_ne, ne_eq, zero_ne_one,
        not_false_eq_true, Matrix.cons_val_zero] <;>
      fun_prop
  have hrep := paramDeriv_sfmFirstPassagePair_lemma1 (x := x) (y := y)
    (isParamDiffAt_const (D θ) θ) (isParamDiffAt_const (U θ) θ) hΨ_diff
    (isParamDiffAt_const (Ξ θ) θ) hu
  rw [hrep] at h
  have hcancel :
      paramDeriv (fun θ' ↦ sfmFirstPassageNum (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) y) =
      paramDeriv (fun θ' ↦ sfmFirstPassageNum (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) y)⁻¹) :=
    add_right_cancel h
  have hdNum :
      ∀ b : (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit),
        paramDeriv (fun θ' ↦ sfmFirstPassageNum (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ (.inl ())
          (0, b) = if b = .inl (.inr ()) then Complex.exp (-1 : ℂ) else 0 := by
    intro b
    rw [paramDeriv_apply]
    have hexp_half : NormedSpace.exp (x • Matrix.of fun _ _ : Unit ↦ (-2 : ℂ)) =
        Matrix.of fun _ _ : Unit ↦ Complex.exp (-1 : ℂ) := by
      have hsmul : x • (Matrix.of fun _ _ : Unit ↦ (-2 : ℂ)) =
          Matrix.diagonal (fun _ : Unit ↦ (-1 : ℂ)) := by
        ext ⟨⟩ ⟨⟩; simp [x]
      rw [hsmul, Matrix.exp_diagonal]
      ext ⟨⟩ ⟨⟩; simp [Complex.exp_eq_exp_ℂ]
    rcases b with (⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩) <;>
      simp only [sfmFirstPassageNum_def, sfmFreeG_def, sfmFreeH_def, D, U, Ψ, Ξ,
        hexp_half, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.of_apply,
        deriv_const, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
    have hθ0 : θ 0 = 3 := rfl
    have hfun : (fun t : ℝ ↦
        ((1 / 2 + (Function.update θ 0 t 0 - 3) : ℝ) : ℂ) * Complex.exp (-1 : ℂ)) =
        fun t : ℝ ↦ ((t : ℂ) - 5 / 2) * Complex.exp (-1 : ℂ) := by
      funext t
      simp only [Function.update_self, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    rw [hθ0, hfun]
    have hd : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) - 5 / 2) * Complex.exp (-1 : ℂ))
        (Complex.exp (-1 : ℂ)) 3 := by
      simpa using ((hasDerivAt_ofReal 3).sub_const (5 / 2 : ℂ)).mul_const (Complex.exp (-1 : ℂ))
    exact hd.deriv
  have hinv_eq : (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) y)⁻¹ = lemma1WitnessInv := by
    rw [hΨθ]
    exact Matrix.inv_eq_right_inv lemma1Witness_den_mul_inv
  have hentry := congr_fun (congr_fun hcancel (.inl ())) (0, .inl (.inr ()))
  rw [mul_one_kronecker_right_apply, mul_one_kronecker_right_apply] at hentry
  simp_rw [hdNum] at hentry
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    hinv_eq] at hentry
  have hden_11 : sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) y (.inl (.inr ())) (.inl (.inr ())) =
      1 := by
    simp [sfmFirstPassageDen_def, Matrix.fromBlocks_apply₁₁]
  have hinv_11 : lemma1WitnessInv (.inl (.inr ())) (.inl (.inr ())) =
      (1 - (1 / 6 : ℂ) * Complex.exp (-5 : ℂ))⁻¹ := by
    simp [lemma1WitnessInv]
  rw [hden_11, hinv_11, mul_one] at hentry
  have hexp1_ne : Complex.exp (-1 : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have h1_eq : (1 - (1 / 6 : ℂ) * Complex.exp (-5 : ℂ))⁻¹ = 1 :=
    mul_left_cancel₀ hexp1_ne (by simpa using hentry.symm)
  have hden_eq : 1 - (1 / 6 : ℂ) * Complex.exp (-5 : ℂ) = 1 :=
    inv_injective (by rw [h1_eq, inv_one])
  have hexp5_zero : Complex.exp (-5 : ℂ) = 0 := by linear_combination -6 * hden_eq
  exact Complex.exp_ne_zero _ hexp5_zero

end Erratum5

/-! ### 6. Kronecker Sum `I ⊕ ...` and `Ψ |C_-|⁻¹` Typo in Theorem 4 (`L2995`, `L3080–3133`) -/

section Erratum6

/-- **Erratum 6 (`L2995`, `L3080–3133`, `L2890`, `L2822`, `L3143`)**:
In Theorem 4, (a) the compiled text writes direct/Kronecker sum `I ⊕ ...` instead of Kronecker
product `I ⊗ ...` (`L2995`, `L3017`, `L3042`, `L3074`, `L3097`, `L3125`, `L3155`, `L3176`,
`L3218`, `L3241`, `L3286`, `L3329`), which fails already for `I₂` and `B = I₁` (`2 ≠ 1` at the
`((0, 0), (0, 0))` entry); and (b) in the super-level `1{x > z}` sub-formula of `∂_θ \tilde{f}_+`
(`L3080–3133`), the text copy-pastes `Ψ |C_-|⁻¹` from `∂_θ \tilde{f}_-` in place of `(C_+)⁻¹`,
which on `twoPhaseGen 3 2` at `s = 1` (`Ψ = (1/2)`, `cPos = 1`, `cNeg = -1`) substitutes `1 / 2`
for `1` (repaired in `paramDeriv_superLevel_posTerm`). -/
theorem erratum_theorem4_kronecker_and_cPosInv_false :
    let I2 : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Ψ : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (1 / 2 : ℂ)
    let cPos : Unit → ℝ := fun _ ↦ 1
    let cNeg : Unit → ℝ := fun _ ↦ -1
    ¬ (kroneckerSum I2 B = I2 ⊗ₖ B ∨
      Ψ * ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹ =
        ((fluidCPos cPos).map Complex.ofRealHom)⁻¹) := by
  intro I2 B Ψ cPos cNeg h
  rcases h with hKron | hFactor
  · have hentry := congr_fun (congr_fun hKron (0, 0)) (0, 0)
    simp only [I2, B, Matrix.kroneckerSum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
      mul_one] at hentry
    norm_num at hentry
  · have hentry := congr_fun (congr_fun hFactor ()) ()
    have hcp : ((fluidCPos cPos).map Complex.ofRealHom)⁻¹ = 1 := by
      have h1 : (fluidCPos cPos).map Complex.ofRealHom = 1 := by
        ext ⟨⟩ ⟨⟩; simp [cPos]
      rw [h1, inv_one]
    have hcn : ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹ = 1 := by
      have h1 : (fluidAbsCNeg cNeg).map Complex.ofRealHom = 1 := by
        ext ⟨⟩ ⟨⟩; simp [cNeg]
      rw [h1, inv_one]
    rw [hcp, hcn, Matrix.mul_one] at hentry
    simp only [Ψ, Matrix.of_apply, Matrix.one_apply_eq] at hentry
    norm_num at hentry

end Erratum6

/-! ### 7. Rank-One Matrix vs. Scalar Derivative in Section 5.2 (`L4939–4941`) -/

section Erratum7

/-- **Erratum 7 (`L4939–4941`)**:
In Section 5.2 (`L4939–4941`), after differentiating `|C_-(s; θ)|⁻¹` with respect to `θ_6 = |c_6|`
to obtain `-diag(e_6) |c_6|^{-2}`, the text adds `= -|c_6|^{-2}`, equating a rank-one diagonal
matrix with a scalar (or scalar multiple of the identity matrix). When `|S_-| ≥ 2` (`Sneg = Fin 2`,
`cNeg = ![-2, -3]`), `coordMatrixDeriv (fun θ' ↦ (fluidAbsCNeg (cNeg' θ'))⁻¹) ![2, 3] 0` equals
`-(1 / 4 : ℝ) • Matrix.single 0 0 1`, whose `(0, 0)` entry is `-1 / 4` while its `(1, 1)` entry is
`0`, so it is not `r • (1 : Matrix (Fin 2) (Fin 2) ℝ)` for any `r : ℝ`. -/
theorem erratum_section5_2_scalar_vs_matrix_false :
    let cNeg' : (Fin 2 → ℝ) → Fin 2 → ℝ := fun θ' ↦ ![-θ' 0, -θ' 1]
    let θ : Fin 2 → ℝ := ![2, 3]
    ¬ ∃ r : ℝ,
      coordMatrixDeriv (fun θ' ↦ (fluidAbsCNeg (cNeg' θ'))⁻¹) θ 0 =
        r • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro cNeg' θ ⟨r, hr⟩
  have hev_inv : ∀ᶠ t : ℝ in 𝓝 (2 : ℝ),
      (fluidAbsCNeg (cNeg' (Function.update θ 0 t)))⁻¹ = Matrix.diagonal ![t⁻¹, 3⁻¹] := by
    filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 2)] with t ht
    have hmat : fluidAbsCNeg (cNeg' (Function.update θ 0 t)) = Matrix.diagonal ![t, 3] := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [cNeg', θ, Function.update_self, Function.update_of_ne, abs_of_pos ht]
    rw [hmat, diag2_inv t 3 ht.ne' (by norm_num)]
  have hθ0 : θ 0 = 2 := rfl
  have h00_val : coordMatrixDeriv (fun θ' ↦ (fluidAbsCNeg (cNeg' θ'))⁻¹) θ 0 0 0 =
      -(1 / 4 : ℝ) := by
    rw [coordMatrixDeriv_apply, hθ0]
    have hev : (fun t : ℝ ↦ (fluidAbsCNeg (cNeg' (Function.update θ 0 t)))⁻¹ 0 0) =ᶠ[𝓝 (2 : ℝ)]
        fun t : ℝ ↦ t⁻¹ :=
      hev_inv.mono fun t ht ↦ by simpa using congr_fun (congr_fun ht 0) 0
    have hd : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(1 / 4 : ℝ)) 2 :=
      (HasDerivAt.inv (hasDerivAt_id (2 : ℝ)) (by norm_num)).congr_deriv (by norm_num)
    exact (hd.congr_of_eventuallyEq hev).deriv
  have h11_val : coordMatrixDeriv (fun θ' ↦ (fluidAbsCNeg (cNeg' θ'))⁻¹) θ 0 1 1 = 0 := by
    rw [coordMatrixDeriv_apply, hθ0]
    have hev : (fun t : ℝ ↦ (fluidAbsCNeg (cNeg' (Function.update θ 0 t)))⁻¹ 1 1) =ᶠ[𝓝 (2 : ℝ)]
        fun _ : ℝ ↦ (3 : ℝ)⁻¹ :=
      hev_inv.mono fun t ht ↦ by simpa using congr_fun (congr_fun ht 1) 1
    rw [hev.deriv_eq, deriv_const]
  have h00 := congr_fun (congr_fun hr 0) 0
  have h11 := congr_fun (congr_fun hr 1) 1
  rw [h00_val] at h00
  rw [h11_val] at h11
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00 h11
  linarith

end Erratum7

/-! ### 8. Missing Factor `b` in Section 5.1 Positivity Threshold (`L3924`) -/

section Erratum8

/-- **Erratum 8 (`L3924`)**:
In Section 5.1 (`L3924`), the positivity threshold for `∂_a π_+(x; a, b) > 0` prints
`x < 2 / (a^2 - b^2)`, omitting the factor `b` in the numerator (`x < 2 b / (a^2 - b^2)`).
On `twoPhaseGen 3 2` (`c₁ = 1`, `c₂ = -1`, `0 < b < a`) at `x = 1 / 2`, we have
`2 / (3^2 - 2^2) = 2 / 5 < 1 / 2 < 4 / 5 = 2 * 2 / (3^2 - 2^2)`, so `∂_a π_+(1/2; 3, 2) > 0`
whereas `1 / 2 < 2 / (3^2 - 2^2)` is false (repaired in
`simpleSfm_stationaryDensityPos_paramDeriv_a_pos_iff`). -/
theorem erratum_section5_1_threshold_missing_b_false :
    let a : ℝ := 3
    let b : ℝ := 2
    let x : ℝ := 1 / 2
    let cPos : Unit → ℝ := fun _ ↦ 1
    let cNeg : Unit → ℝ := fun _ ↦ -1
    ¬ (0 < coordMatrixDeriv (fun θ' : Fin 2 → ℝ ↦
        stationaryDensityPos x (twoPhaseGen (θ' 0) (θ' 1)) cPos cNeg
          (1 : Matrix Unit Unit ℝ)
          (stationaryFluidK (twoPhaseGen (θ' 0) (θ' 1)) cPos cNeg
            (1 : Matrix Unit Unit ℝ))
          (1 : Matrix Unit Unit ℝ)) ![a, b] 0 () () ↔
      x < 2 / (a ^ 2 - b ^ 2)) := by
  intro a b x cPos cNeg hiff
  have hev : (fun t : ℝ ↦
      stationaryDensityPos x (twoPhaseGen (Function.update ![a, b] 0 t 0)
        (Function.update ![a, b] 0 t 1)) cPos cNeg (1 : Matrix Unit Unit ℝ)
        (stationaryFluidK (twoPhaseGen (Function.update ![a, b] 0 t 0)
          (Function.update ![a, b] 0 t 1)) cPos cNeg (1 : Matrix Unit Unit ℝ))
        (1 : Matrix Unit Unit ℝ) () ()) =ᶠ[𝓝 a]
      fun t : ℝ ↦ ((t - b) / (t + b)) * (b * Real.exp ((b - t) * x)) := by
    filter_upwards [eventually_gt_nhds (by norm_num [a, b] : b < a)] with t ht
    simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [twoPhase_stationaryDensityPos (by norm_num [b] : (0 : ℝ) < b) ht x]
    have hbt : -(t - b) * x = (b - t) * x := by ring
    rw [hbt]
    ring
  have hapb0 : a + b ≠ 0 := by norm_num [a, b]
  have hd1 : HasDerivAt (fun t : ℝ ↦ (t - b) / (t + b)) (2 * b / (a + b) ^ 2) a := by
    refine (((hasDerivAt_id a).sub_const b).div
      ((hasDerivAt_id a).add_const b) hapb0).congr_deriv ?_
    simp only [id_eq]
    ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ b * Real.exp ((b - t) * x))
      (b * (Real.exp ((b - a) * x) * (-x))) a := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (b - t) * x) (-x) a := by
      simpa using ((hasDerivAt_id a).const_sub b).mul_const x
    exact hlin.exp.const_mul b
  have hderiv : coordMatrixDeriv (fun θ' : Fin 2 → ℝ ↦
      stationaryDensityPos x (twoPhaseGen (θ' 0) (θ' 1)) cPos cNeg
        (1 : Matrix Unit Unit ℝ)
        (stationaryFluidK (twoPhaseGen (θ' 0) (θ' 1)) cPos cNeg
          (1 : Matrix Unit Unit ℝ))
        (1 : Matrix Unit Unit ℝ)) ![a, b] 0 () () =
      (3 / 25 : ℝ) * Real.exp (-1 / 2) := by
    simp only [coordMatrixDeriv_apply, Matrix.cons_val_zero]
    rw [((hd1.mul hd2).congr_of_eventuallyEq hev).deriv]
    norm_num [a, b, x]
    ring
  have hpos : 0 < coordMatrixDeriv (fun θ' : Fin 2 → ℝ ↦
      stationaryDensityPos x (twoPhaseGen (θ' 0) (θ' 1)) cPos cNeg
        (1 : Matrix Unit Unit ℝ)
        (stationaryFluidK (twoPhaseGen (θ' 0) (θ' 1)) cPos cNeg
          (1 : Matrix Unit Unit ℝ))
        (1 : Matrix Unit Unit ℝ)) ![a, b] 0 () () := by
    rw [hderiv]
    exact mul_pos (by norm_num) (Real.exp_pos _)
  have hlt := hiff.mp hpos
  norm_num [a, b, x] at hlt

end Erratum8

end Papers.arxiv_2605_21209
