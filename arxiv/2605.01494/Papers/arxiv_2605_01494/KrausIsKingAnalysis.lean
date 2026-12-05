module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter DelMastro, Daniel Appelö, Yingda
   Cheng, "Completely Positive and Trace Preserving Schemes with Tensor Train Compression for
   the Lindblad Equation", arXiv:2605.01494 (v1), https://arxiv.org/abs/2605.01494v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01494.KrausIsKingScheme
public import Papers.arxiv_2605_01494.QuantumModels

/-!
# `Algorithm 4.1` Error Propagation, Stage-Jump Indexing, and Multi-Qubit Witnesses

This module proves stagewise and end-to-end discrete Grönwall Frobenius error bounds for the
general `s`-stage TT-compressed Kraus-is-King scheme (`Algorithm 4.1`), formalizes the literal
line 408 stage-jump indexing discrepancy (`s = 3` counterexample vs. `s = 2` equivalence), and
instantiates the schemes on the dissipative spin-1/2 XX Heisenberg chain (`Section 6.1`) of
DelMastro, Appelö, and Cheng, *Completely Positive and Trace Preserving Schemes with Tensor Train
Compression for the Lindblad Equation* (`arXiv:2605.01494v1`), under standard Lean axioms.

## Main declarations

* `Algorithm 4.1` Frobenius error propagation (`Sec. 4.1`): `alg41_stage_error_le`,
  `alg41_final_error_le`, `alg41_budget_step_error_le`.
* Literal `Algorithm 4.1` stage-jump indexing (`main.tex`, lines 408–420):
  `alg41LiteralStageAux`, `alg41LiteralFinalFactor`, `alg41Literal_eq_kikDensityStep_twoStage`,
  `ssprk3Tableau`, `ssprk3Tableau_props`, `alg41Literal_ssprk3_ne_kikDensityStep`.
* Intended-domain multi-qubit XX Heisenberg chain witnesses (`Sec. 6.1`):
  `heisenberg2_kik_euler_witness`, `heisenberg2_kik_midpoint_witness`,
  `heisenberg2_alg41_midpoint_witness`.

## Source correspondence

* Section 4.1 (`main.tex`, lines 379–428, Algorithm 4.1 `\label{alg:tt-kraus-is-king}`):
  `alg41_stage_error_le`, `alg41_final_error_le`, `alg41_budget_step_error_le`,
  `alg41LiteralStageAux`, `alg41LiteralFinalFactor`, `alg41Literal_eq_kikDensityStep_twoStage`,
  `alg41Literal_ssprk3_ne_kikDensityStep`.
* Section 6.1 (`main.tex`, lines 770–845): `heisenberg2_kik_euler_witness`,
  `heisenberg2_kik_midpoint_witness`, `heisenberg2_alg41_midpoint_witness`.

## Formalization Notes

See `README.md#formalization-notes` §5 for Algorithm 4.1 (`main.tex`, line 408 vs. lines
410, 418, 420): writing `W^i = TT-Compress-L([L_1 V^{i-1}, …, L_P V^{i-1}], τ)` instead of
`W^{i-1}` (cf. Algorithm 3.1 line 274) leaves `W^i` shifted by one stage for `s ≥ 3`
(`alg41Literal_ssprk3_ne_kikDensityStep`), while 2-stage explicit schemes with `c_0 = 0` and
`b_0 = 0` such as `explicitMidpointTableau` still match (`alg41Literal_eq_kikDensityStep_twoStage`).
-/

@[expose] public section
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius ComplexConjugate ComplexOrder

namespace Papers.arxiv_2605_01494

/-! ### 1. Multi-Stage Frobenius Error Propagation for `Algorithm 4.1` -/

section Alg41Analysis

open NumericalAnalysis

private lemma real_smul_matrix {ι : Type*} (r : ℝ) (M : Matrix ι ι ℂ) :
    r • M = (r : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

private lemma frobenius_norm_schrodingerConj_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (Heff M : Matrix ι ι ℂ) :
    ‖schrodingerConj dt Heff M‖ ≤ ‖schrodingerFlow dt Heff‖ ^ 2 * ‖M‖ := by
  rw [schrodingerConj_apply]
  calc ‖schrodingerFlow dt Heff * M * (schrodingerFlow dt Heff)ᴴ‖
      ≤ ‖schrodingerFlow dt Heff * M‖ * ‖(schrodingerFlow dt Heff)ᴴ‖ :=
        Matrix.frobenius_norm_mul _ _
    _ ≤ (‖schrodingerFlow dt Heff‖ * ‖M‖) * ‖schrodingerFlow dt Heff‖ := by
        rw [Matrix.frobenius_norm_conjTranspose]
        exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
    _ = ‖schrodingerFlow dt Heff‖ ^ 2 * ‖M‖ := by ring

private lemma frobenius_norm_jumpSuperop_le {ι : Type*} [Fintype ι] {P : ℕ}
    (L : Fin P → Matrix ι ι ℂ) (M : Matrix ι ι ℂ) :
    ‖jumpSuperop L M‖ ≤ (∑ p : Fin P, ‖L p‖ ^ 2) * ‖M‖ := by
  rw [jumpSuperop_apply]
  calc ‖∑ p : Fin P, L p * M * (L p)ᴴ‖
      ≤ ∑ p : Fin P, ‖L p * M * (L p)ᴴ‖ := norm_sum_le _ _
    _ ≤ ∑ p : Fin P, ‖L p‖ ^ 2 * ‖M‖ := Finset.sum_le_sum fun p _ ↦ by
        calc ‖L p * M * (L p)ᴴ‖
            ≤ ‖L p * M‖ * ‖(L p)ᴴ‖ := Matrix.frobenius_norm_mul _ _
          _ ≤ (‖L p‖ * ‖M‖) * ‖L p‖ := by
              rw [Matrix.frobenius_norm_conjTranspose]
              exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
          _ = ‖L p‖ ^ 2 * ‖M‖ := by ring
    _ = (∑ p : Fin P, ‖L p‖ ^ 2) * ‖M‖ := (Finset.sum_mul _ _ _).symm

/-- Exact stagewise Frobenius error recurrence for `Algorithm 4.1`: given per-subroutine errors
`ε_U k`, `ε_Y k j` (`TT-Schrodinger-Solve`), `ε_W j` (`TT-Compress-L`), and `ε_C k`
(`TT-Compress`), bounds `‖V^k (V^k)† - ρ^{n, k}‖_F` in terms of prior stage errors `δ j`. -/
theorem alg41_stage_error_le {ι : Type*} [Fintype ι] [DecidableEq ι] {P s : ℕ}
    (T : ButcherTableau s) (Heff : Matrix ι ι ℂ) (L : Fin P → Matrix ι ι ℂ)
    {h : ℝ} (τ : ℝ) (hh : 0 ≤ h) (ha : ∀ i j : Fin s, 0 ≤ T.matrix i j)
    (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι)
    (V₀ : FactorMatrix ι)
    {ε_U ε_W ε_C : Fin s → ℝ} {ε_Y : (k : Fin s) → Fin k.1 → ℝ}
    (hU : ∀ k : Fin s,
      let τ_sub := τ / (3 * ((s : ℝ) + 1))
      ‖factorDensity (ttSolve (T.nodes k * h) τ_sub V₀) -
          schrodingerConj (T.nodes k * h) Heff (factorDensity V₀)‖ ≤ ε_U k)
    (hY : ∀ (k : Fin s) (j : Fin k.1),
      let τ_sub := τ / (3 * ((s : ℝ) + 1))
      let V_j := alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ ⟨j.1, by omega⟩
      let W_j := ttCompL τ_sub V_j
      let α := Real.sqrt (T.matrix k ⟨j.1, by omega⟩ * h)
      let dt := (T.nodes k - T.nodes ⟨j.1, by omega⟩) * h
      ‖factorDensity (ttSolve dt (τ_sub / ((k.1 : ℝ) + 1)) (factorScale α W_j)) -
          schrodingerConj dt Heff (factorDensity (factorScale α W_j))‖ ≤ ε_Y k j)
    (hW : ∀ j : Fin s,
      let τ_sub := τ / (3 * ((s : ℝ) + 1))
      let V_j := alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ j
      ‖factorDensity (ttCompL τ_sub V_j) - jumpSuperop L (factorDensity V_j)‖ ≤ ε_W j)
    (hC : ∀ k : Fin s,
      let τ_sub := τ / (3 * ((s : ℝ) + 1))
      let U_k := ttSolve (T.nodes k * h) τ_sub V₀
      let Y_k : Fin k.1 → FactorMatrix ι := fun j ↦
        let V_j := alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ ⟨j.1, by omega⟩
        let W_j := ttCompL τ_sub V_j
        let α := Real.sqrt (T.matrix k ⟨j.1, by omega⟩ * h)
        ttSolve ((T.nodes k - T.nodes ⟨j.1, by omega⟩) * h) (τ_sub / ((k.1 : ℝ) + 1))
          (factorScale α W_j)
      ‖factorDensity (alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ k) -
          factorDensity (concatFactorCols U_k Y_k)‖ ≤ ε_C k) :
    ∀ k : Fin s,
      let δ (j : Fin s) :=
        ‖factorDensity (alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ j) -
          kikDensityStage T Heff L h (factorDensity V₀) j‖
      δ k ≤ ε_C k + ε_U k + ∑ j : Fin k.1, (ε_Y k j +
        (h * T.matrix k ⟨j.1, by omega⟩) *
          ‖schrodingerFlow ((T.nodes k - T.nodes ⟨j.1, by omega⟩) * h) Heff‖ ^ 2 *
          (ε_W ⟨j.1, by omega⟩ + (∑ p : Fin P, ‖L p‖ ^ 2) * δ ⟨j.1, by omega⟩)) := by
  intro ⟨kval, hk⟩ δ
  let τ_sub := τ / (3 * ((s : ℝ) + 1))
  cases kval with
  | zero =>
    let k : Fin s := ⟨0, hk⟩
    let U_k := ttSolve (T.nodes k * h) τ_sub V₀
    let Y_k : Fin k.1 → FactorMatrix ι := fun j ↦
      let V_j := alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ ⟨j.1, by omega⟩
      let W_j := ttCompL τ_sub V_j
      let α := Real.sqrt (T.matrix k ⟨j.1, by omega⟩ * h)
      ttSolve ((T.nodes k - T.nodes ⟨j.1, by omega⟩) * h) (τ_sub / ((k.1 : ℝ) + 1))
        (factorScale α W_j)
    have hY0 : (∑ j : Fin k.1, factorDensity (Y_k j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ False.elim (Nat.not_lt_zero j.1 j.2)
    have hdecomp : factorDensity (concatFactorCols U_k Y_k) -
        kikDensityStage T Heff L h (factorDensity V₀) k =
        factorDensity U_k - schrodingerConj (T.nodes k * h) Heff (factorDensity V₀) := by
      rw [concatFactorCols_density, hY0, add_zero, show k = ⟨0, hk⟩ from rfl,
        kikDensityStage_zero_idx]
    have htri : δ k ≤
        ‖factorDensity (alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ k) -
            factorDensity (concatFactorCols U_k Y_k)‖ +
          ‖factorDensity (concatFactorCols U_k Y_k) -
            kikDensityStage T Heff L h (factorDensity V₀) k‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hsum_zero :
        (∑ j : Fin k.1, (ε_Y k j +
          (h * T.matrix k ⟨j.1, by omega⟩) *
            ‖schrodingerFlow ((T.nodes k - T.nodes ⟨j.1, by omega⟩) * h) Heff‖ ^ 2 *
            (ε_W ⟨j.1, by omega⟩ + (∑ p : Fin P, ‖L p‖ ^ 2) * δ ⟨j.1, by omega⟩))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ False.elim (Nat.not_lt_zero j.1 j.2)
    rw [hsum_zero, add_zero]
    rw [hdecomp] at htri
    exact htri.trans (add_le_add (hC k) (hU k))
  | succ m =>
    let k : Fin s := ⟨m + 1, hk⟩
    let V_k := alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ k
    let U_k := ttSolve (T.nodes k * h) τ_sub V₀
    let Y_k : Fin (m + 1) → FactorMatrix ι := fun j ↦
      let V_j := alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ ⟨j.1, by omega⟩
      let W_j := ttCompL τ_sub V_j
      let α := Real.sqrt (T.matrix k ⟨j.1, by omega⟩ * h)
      ttSolve ((T.nodes k - T.nodes ⟨j.1, by omega⟩) * h) (τ_sub / ((k.1 : ℝ) + 1))
        (factorScale α W_j)
    have hcomp_err : ‖factorDensity V_k - factorDensity (concatFactorCols U_k Y_k)‖ ≤ ε_C k :=
      hC k
    have hdecomp : factorDensity (concatFactorCols U_k Y_k) -
        kikDensityStage T Heff L h (factorDensity V₀) k =
        (factorDensity U_k - schrodingerConj (T.nodes k * h) Heff (factorDensity V₀)) +
          ∑ j : Fin (m + 1),
            (factorDensity (Y_k j) -
              (h : ℂ) • (T.matrix k ⟨j.1, by omega⟩ : ℂ) •
                schrodingerConj ((T.nodes k - T.nodes ⟨j.1, by omega⟩) * h) Heff
                  (jumpSuperop L (kikDensityStage T Heff L h (factorDensity V₀)
                    ⟨j.1, by omega⟩))) := by
      rw [concatFactorCols_density, show k = ⟨m + 1, hk⟩ from rfl, kikDensityStage_succ_idx,
        real_smul_matrix h, Finset.smul_sum, add_sub_add_comm, ← Finset.sum_sub_distrib]
    have htri :
        ‖factorDensity V_k - kikDensityStage T Heff L h (factorDensity V₀) k‖ ≤
          ‖factorDensity V_k - factorDensity (concatFactorCols U_k Y_k)‖ +
            ‖factorDensity (concatFactorCols U_k Y_k) -
              kikDensityStage T Heff L h (factorDensity V₀) k‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hsum_bound :
        ‖factorDensity (concatFactorCols U_k Y_k) -
            kikDensityStage T Heff L h (factorDensity V₀) k‖ ≤
          ε_U k + ∑ j : Fin (m + 1), (ε_Y k j +
            (h * T.matrix k ⟨j.1, by omega⟩) *
              ‖schrodingerFlow ((T.nodes k - T.nodes ⟨j.1, by omega⟩) * h) Heff‖ ^ 2 *
              (ε_W ⟨j.1, by omega⟩ + (∑ p : Fin P, ‖L p‖ ^ 2) * δ ⟨j.1, by omega⟩)) := by
      rw [hdecomp]
      refine (norm_add_le _ _).trans (add_le_add (hU k) ((norm_sum_le _ _).trans ?_))
      refine Finset.sum_le_sum fun j _ ↦ ?_
      let j_idx : Fin s := ⟨j.1, by omega⟩
      let V_j := alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ j_idx
      let W_j := ttCompL τ_sub V_j
      let dt := (T.nodes k - T.nodes j_idx) * h
      let α := Real.sqrt (T.matrix k j_idx * h)
      let exact_j := schrodingerConj dt Heff (factorDensity (factorScale α W_j))
      have hterm_tri : ‖factorDensity (Y_k j) -
          (h : ℂ) • (T.matrix k j_idx : ℂ) •
            schrodingerConj dt Heff (jumpSuperop L (kikDensityStage T Heff L h
              (factorDensity V₀) j_idx))‖ ≤
          ‖factorDensity (Y_k j) - exact_j‖ +
            ‖exact_j - (h : ℂ) • (T.matrix k j_idx : ℂ) •
              schrodingerConj dt Heff (jumpSuperop L (kikDensityStage T Heff L h
                (factorDensity V₀) j_idx))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ exact_j _
      have hexact_eq : exact_j =
          (h : ℂ) • (T.matrix k j_idx : ℂ) • schrodingerConj dt Heff (factorDensity W_j) := by
        dsimp only [exact_j]
        rw [factorDensity_scale, Real.sq_sqrt (mul_nonneg (ha k j_idx) hh), real_smul_matrix,
          map_smul, Complex.ofReal_mul, mul_comm (T.matrix k j_idx : ℂ) _, smul_smul]
      have hdiff_eq : exact_j - (h : ℂ) • (T.matrix k j_idx : ℂ) •
          schrodingerConj dt Heff (jumpSuperop L (kikDensityStage T Heff L h
            (factorDensity V₀) j_idx)) =
          ((h * T.matrix k j_idx : ℝ) : ℂ) • schrodingerConj dt Heff
            ((factorDensity W_j - jumpSuperop L (factorDensity V_j)) +
              jumpSuperop L (factorDensity V_j -
                kikDensityStage T Heff L h (factorDensity V₀) j_idx)) := by
        rw [hexact_eq]
        simp only [map_add, map_sub, smul_add, smul_sub, Complex.ofReal_mul, smul_smul]
        abel
      have hprop_bound :
          ‖((h * T.matrix k j_idx : ℝ) : ℂ) • schrodingerConj dt Heff
              ((factorDensity W_j - jumpSuperop L (factorDensity V_j)) +
                jumpSuperop L (factorDensity V_j -
                  kikDensityStage T Heff L h (factorDensity V₀) j_idx))‖ ≤
            (h * T.matrix k j_idx) * ‖schrodingerFlow dt Heff‖ ^ 2 *
              (ε_W j_idx + (∑ p : Fin P, ‖L p‖ ^ 2) * δ j_idx) := by
        have hha : 0 ≤ h * T.matrix k j_idx := mul_nonneg hh (ha k j_idx)
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hha,
          mul_assoc (h * T.matrix k j_idx)]
        refine mul_le_mul_of_nonneg_left ?_ hha
        refine (frobenius_norm_schrodingerConj_le dt Heff _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact (norm_add_le _ _).trans (add_le_add (hW j_idx) (frobenius_norm_jumpSuperop_le L _))
      rw [← hdiff_eq] at hprop_bound
      exact hterm_tri.trans (add_le_add (hY k j) hprop_bound)
    calc δ k = ‖factorDensity V_k - kikDensityStage T Heff L h (factorDensity V₀) k‖ := rfl
      _ ≤ ‖factorDensity V_k - factorDensity (concatFactorCols U_k Y_k)‖ +
            ‖factorDensity (concatFactorCols U_k Y_k) -
              kikDensityStage T Heff L h (factorDensity V₀) k‖ := htri
      _ ≤ ε_C k + (ε_U k + ∑ j : Fin (m + 1), _) := add_le_add hcomp_err hsum_bound
      _ = ε_C k + ε_U k + ∑ j : Fin (m + 1), _ := by ring

/-- Exact final-step Frobenius error bound for `Algorithm 4.1` comparing `alg41FinalDensity`
against `kikDensityStep` in terms of the stage errors `δ i` and final-stage subroutine errors
`ε_U_fin`, `ε_Y_fin i`, `ε_W i`, and `ε_C_fin`. -/
theorem alg41_final_error_le {ι : Type*} [Fintype ι] [DecidableEq ι] {P s : ℕ}
    (T : ButcherTableau s) (Heff : Matrix ι ι ℂ) (L : Fin P → Matrix ι ι ℂ)
    {h : ℝ} (τ : ℝ) (hh : 0 ≤ h) (hb : ∀ i : Fin s, 0 ≤ T.weights i)
    (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι)
    (V₀ : FactorMatrix ι)
    {ε_U_fin ε_C_fin : ℝ} {ε_Y_fin ε_W : Fin s → ℝ}
    (hU : let τ_sub := τ / (3 * ((s : ℝ) + 1))
      ‖factorDensity (ttSolve h τ_sub V₀) - schrodingerConj h Heff (factorDensity V₀)‖ ≤ ε_U_fin)
    (hY : ∀ i : Fin s,
      let τ_sub := τ / (3 * ((s : ℝ) + 1))
      let V_i := alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ i
      let W_i := ttCompL τ_sub V_i
      let β := Real.sqrt (T.weights i * h)
      let dt := (1 - T.nodes i) * h
      ‖factorDensity (ttSolve dt (τ_sub / (s : ℝ)) (factorScale β W_i)) -
          schrodingerConj dt Heff (factorDensity (factorScale β W_i))‖ ≤ ε_Y_fin i)
    (hW : ∀ i : Fin s,
      let τ_sub := τ / (3 * ((s : ℝ) + 1))
      let V_i := alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ i
      ‖factorDensity (ttCompL τ_sub V_i) - jumpSuperop L (factorDensity V_i)‖ ≤ ε_W i)
    (hC : let τ_sub := τ / (3 * ((s : ℝ) + 1))
      let U_fin := ttSolve h τ_sub V₀
      let Y_fin : Fin s → FactorMatrix ι := fun i ↦
        let V_i := alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ i
        let W_i := ttCompL τ_sub V_i
        let β := Real.sqrt (T.weights i * h)
        ttSolve ((1 - T.nodes i) * h) (τ_sub / (s : ℝ)) (factorScale β W_i)
      ‖alg41FinalDensity T h τ ttSolve ttCompL ttComp V₀ -
          factorDensity (concatFactorCols U_fin Y_fin)‖ ≤ ε_C_fin) :
    let δ (i : Fin s) :=
      ‖factorDensity (alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ i) -
        kikDensityStage T Heff L h (factorDensity V₀) i‖
    ‖alg41FinalDensity T h τ ttSolve ttCompL ttComp V₀ -
        kikDensityStep T Heff L h (factorDensity V₀)‖ ≤
      ε_C_fin + ε_U_fin + ∑ i : Fin s, (ε_Y_fin i +
        (h * T.weights i) * ‖schrodingerFlow ((1 - T.nodes i) * h) Heff‖ ^ 2 *
          (ε_W i + (∑ p : Fin P, ‖L p‖ ^ 2) * δ i)) := by
  intro δ
  let τ_sub := τ / (3 * ((s : ℝ) + 1))
  let U_fin := ttSolve h τ_sub V₀
  let Y_fin : Fin s → FactorMatrix ι := fun i ↦
    let V_i := alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ i
    let W_i := ttCompL τ_sub V_i
    let β := Real.sqrt (T.weights i * h)
    ttSolve ((1 - T.nodes i) * h) (τ_sub / (s : ℝ)) (factorScale β W_i)
  have hdecomp : factorDensity (concatFactorCols U_fin Y_fin) -
      kikDensityStep T Heff L h (factorDensity V₀) =
      (factorDensity U_fin - schrodingerConj h Heff (factorDensity V₀)) +
        ∑ i : Fin s,
          (factorDensity (Y_fin i) -
            (h : ℂ) • (T.weights i : ℂ) •
              schrodingerConj ((1 - T.nodes i) * h) Heff
                (jumpSuperop L (kikDensityStage T Heff L h (factorDensity V₀) i))) := by
    rw [concatFactorCols_density, kikDensityStep_def, real_smul_matrix h, Finset.smul_sum,
      add_sub_add_comm, ← Finset.sum_sub_distrib]
  have htri : ‖alg41FinalDensity T h τ ttSolve ttCompL ttComp V₀ -
      kikDensityStep T Heff L h (factorDensity V₀)‖ ≤
      ‖alg41FinalDensity T h τ ttSolve ttCompL ttComp V₀ -
          factorDensity (concatFactorCols U_fin Y_fin)‖ +
        ‖factorDensity (concatFactorCols U_fin Y_fin) -
          kikDensityStep T Heff L h (factorDensity V₀)‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hsum_bound : ‖factorDensity (concatFactorCols U_fin Y_fin) -
      kikDensityStep T Heff L h (factorDensity V₀)‖ ≤
      ε_U_fin + ∑ i : Fin s, (ε_Y_fin i +
        (h * T.weights i) * ‖schrodingerFlow ((1 - T.nodes i) * h) Heff‖ ^ 2 *
          (ε_W i + (∑ p : Fin P, ‖L p‖ ^ 2) * δ i)) := by
    rw [hdecomp]
    refine (norm_add_le _ _).trans (add_le_add hU ((norm_sum_le _ _).trans ?_))
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let V_i := alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ i
    let W_i := ttCompL τ_sub V_i
    let dt := (1 - T.nodes i) * h
    let β := Real.sqrt (T.weights i * h)
    let exact_i := schrodingerConj dt Heff (factorDensity (factorScale β W_i))
    have hterm_tri : ‖factorDensity (Y_fin i) -
        (h : ℂ) • (T.weights i : ℂ) •
          schrodingerConj dt Heff (jumpSuperop L (kikDensityStage T Heff L h
            (factorDensity V₀) i))‖ ≤
        ‖factorDensity (Y_fin i) - exact_i‖ +
          ‖exact_i - (h : ℂ) • (T.weights i : ℂ) •
            schrodingerConj dt Heff (jumpSuperop L (kikDensityStage T Heff L h
              (factorDensity V₀) i))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ exact_i _
    have hexact_eq : exact_i =
        (h : ℂ) • (T.weights i : ℂ) • schrodingerConj dt Heff (factorDensity W_i) := by
      dsimp only [exact_i]
      rw [factorDensity_scale, Real.sq_sqrt (mul_nonneg (hb i) hh), real_smul_matrix, map_smul,
        Complex.ofReal_mul, mul_comm (T.weights i : ℂ) _, smul_smul]
    have hdiff_eq : exact_i - (h : ℂ) • (T.weights i : ℂ) •
        schrodingerConj dt Heff (jumpSuperop L (kikDensityStage T Heff L h
          (factorDensity V₀) i)) =
        ((h * T.weights i : ℝ) : ℂ) • schrodingerConj dt Heff
          ((factorDensity W_i - jumpSuperop L (factorDensity V_i)) +
            jumpSuperop L (factorDensity V_i -
              kikDensityStage T Heff L h (factorDensity V₀) i)) := by
      rw [hexact_eq]
      simp only [map_add, map_sub, smul_add, smul_sub, Complex.ofReal_mul, smul_smul]
      abel
    have hprop_bound :
        ‖((h * T.weights i : ℝ) : ℂ) • schrodingerConj dt Heff
            ((factorDensity W_i - jumpSuperop L (factorDensity V_i)) +
              jumpSuperop L (factorDensity V_i -
                kikDensityStage T Heff L h (factorDensity V₀) i))‖ ≤
          (h * T.weights i) * ‖schrodingerFlow dt Heff‖ ^ 2 *
            (ε_W i + (∑ p : Fin P, ‖L p‖ ^ 2) * δ i) := by
      have hhb : 0 ≤ h * T.weights i := mul_nonneg hh (hb i)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hhb, mul_assoc (h * T.weights i)]
      refine mul_le_mul_of_nonneg_left ?_ hhb
      refine (frobenius_norm_schrodingerConj_le dt Heff _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact (norm_add_le _ _).trans (add_le_add (hW i) (frobenius_norm_jumpSuperop_le L _))
    rw [← hdiff_eq] at hprop_bound
    exact hterm_tri.trans (add_le_add (hY i) hprop_bound)
  calc ‖alg41FinalDensity T h τ ttSolve ttCompL ttComp V₀ -
        kikDensityStep T Heff L h (factorDensity V₀)‖
      ≤ ε_C_fin + (ε_U_fin + ∑ i : Fin s, _) := htri.trans (add_le_add hC hsum_bound)
    _ = ε_C_fin + ε_U_fin + ∑ i : Fin s, _ := by ring

private lemma discrete_gronwall_fin {s : ℕ} (δ : Fin s → ℝ) {η α : ℝ}
    (_hη : 0 ≤ η) (hα : 0 ≤ α)
    (hrec : ∀ k : Fin s, δ k ≤ η + α * ∑ j : Fin k.1, δ ⟨j.1, by omega⟩) :
    ∀ k : Fin s, δ k ≤ η * (1 + α) ^ k.1 := by
  intro ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    have hm := hrec ⟨m, hk⟩
    have hsum : ∑ j : Fin m, δ ⟨j.1, by omega⟩ ≤ ∑ j : Fin m, η * (1 + α) ^ j.1 :=
      Finset.sum_le_sum fun j _ ↦ ih j.1 j.2 (by omega)
    have hpull : ∑ j : Fin m, η * (1 + α) ^ j.1 = η * ∑ j : Fin m, (1 + α) ^ j.1 :=
      (Finset.mul_sum _ _ _).symm
    have hgeom : α * ∑ j : Fin m, (1 + α) ^ j.1 = (1 + α) ^ m - 1 := by
      rw [Fin.sum_univ_eq_sum_range]
      have hgm := geom_sum_mul (1 + α) m
      linarith
    calc δ ⟨m, hk⟩ ≤ η + α * ∑ j : Fin m, δ ⟨j.1, by omega⟩ := hm
      _ ≤ η + α * ∑ j : Fin m, η * (1 + α) ^ j.1 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hα)
      _ = η + η * (α * ∑ j : Fin m, (1 + α) ^ j.1) := by rw [hpull]; ring
      _ = η * (1 + α) ^ m := by rw [hgeom]; ring

/-- End-to-end `Algorithm 4.1` discrete Grönwall error bound and trace-normalized CPTP output
guarantee (`main.tex`, lines 401–426): when each call to `TT-Schrodinger-Solve`, `TT-Compress-L`,
and `TT-Compress` respects the `τ / (3(s + 1))` budget schedule (with `τ_sub / i` and `τ_sub / s`
for inner jump propagations), the density-matrix error satisfies `O((1 + C h)^s τ)`, and whenever
this error is strictly below `‖kikDensityStep‖_F`, the Frobenius-normalized output `V' / ‖V'‖_F`
yields a valid unit-trace `Matrix.IsDensityMatrix`. -/
theorem alg41_budget_step_error_le {ι : Type*} [Fintype ι] [DecidableEq ι] {P s : ℕ}
    (T : ButcherTableau s) (Heff : Matrix ι ι ℂ) (L : Fin P → Matrix ι ι ℂ)
    {h τ M_a M_U : ℝ} (hh : 0 ≤ h) (hτ : 0 ≤ τ) (hMa : 0 ≤ M_a) (hMU : 0 ≤ M_U)
    (ha_nn : ∀ i j : Fin s, 0 ≤ T.matrix i j) (hb_nn : ∀ i : Fin s, 0 ≤ T.weights i)
    (ha_le : ∀ i j : Fin s, T.matrix i j ≤ M_a) (hb_le : ∀ i : Fin s, T.weights i ≤ M_a)
    (hU_stage_norm : ∀ (k : Fin s) (j : Fin k.1),
      ‖schrodingerFlow ((T.nodes k - T.nodes ⟨j.1, by omega⟩) * h) Heff‖ ^ 2 ≤ M_U)
    (hU_fin_norm : ∀ i : Fin s, ‖schrodingerFlow ((1 - T.nodes i) * h) Heff‖ ^ 2 ≤ M_U)
    (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι)
    (V₀ : FactorMatrix ι)
    (hU_stage : ∀ k : Fin s,
      let τ_sub := τ / (3 * ((s : ℝ) + 1))
      ‖factorDensity (ttSolve (T.nodes k * h) τ_sub V₀) -
          schrodingerConj (T.nodes k * h) Heff (factorDensity V₀)‖ ≤ τ_sub)
    (hY_stage : ∀ (k : Fin s) (j : Fin k.1),
      let τ_sub := τ / (3 * ((s : ℝ) + 1))
      let V_j := alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ ⟨j.1, by omega⟩
      let W_j := ttCompL τ_sub V_j
      let α := Real.sqrt (T.matrix k ⟨j.1, by omega⟩ * h)
      let dt := (T.nodes k - T.nodes ⟨j.1, by omega⟩) * h
      ‖factorDensity (ttSolve dt (τ_sub / ((k.1 : ℝ) + 1)) (factorScale α W_j)) -
          schrodingerConj dt Heff (factorDensity (factorScale α W_j))‖ ≤
        τ_sub / ((k.1 : ℝ) + 1))
    (hW : ∀ j : Fin s,
      let τ_sub := τ / (3 * ((s : ℝ) + 1))
      let V_j := alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ j
      ‖factorDensity (ttCompL τ_sub V_j) - jumpSuperop L (factorDensity V_j)‖ ≤ τ_sub)
    (hC_stage : ∀ k : Fin s,
      let τ_sub := τ / (3 * ((s : ℝ) + 1))
      let U_k := ttSolve (T.nodes k * h) τ_sub V₀
      let Y_k : Fin k.1 → FactorMatrix ι := fun j ↦
        let V_j := alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ ⟨j.1, by omega⟩
        let W_j := ttCompL τ_sub V_j
        let α := Real.sqrt (T.matrix k ⟨j.1, by omega⟩ * h)
        ttSolve ((T.nodes k - T.nodes ⟨j.1, by omega⟩) * h) (τ_sub / ((k.1 : ℝ) + 1))
          (factorScale α W_j)
      ‖factorDensity (alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ k) -
          factorDensity (concatFactorCols U_k Y_k)‖ ≤ τ_sub)
    (hU_fin : let τ_sub := τ / (3 * ((s : ℝ) + 1))
      ‖factorDensity (ttSolve h τ_sub V₀) - schrodingerConj h Heff (factorDensity V₀)‖ ≤ τ_sub)
    (hY_fin : ∀ i : Fin s,
      let τ_sub := τ / (3 * ((s : ℝ) + 1))
      let V_i := alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ i
      let W_i := ttCompL τ_sub V_i
      let β := Real.sqrt (T.weights i * h)
      let dt := (1 - T.nodes i) * h
      ‖factorDensity (ttSolve dt (τ_sub / (s : ℝ)) (factorScale β W_i)) -
          schrodingerConj dt Heff (factorDensity (factorScale β W_i))‖ ≤ τ_sub / (s : ℝ))
    (hC_fin : let τ_sub := τ / (3 * ((s : ℝ) + 1))
      let U_fin := ttSolve h τ_sub V₀
      let Y_fin : Fin s → FactorMatrix ι := fun i ↦
        let V_i := alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ i
        let W_i := ttCompL τ_sub V_i
        let β := Real.sqrt (T.weights i * h)
        ttSolve ((1 - T.nodes i) * h) (τ_sub / (s : ℝ)) (factorScale β W_i)
      ‖alg41FinalDensity T h τ ttSolve ttCompL ttComp V₀ -
          factorDensity (concatFactorCols U_fin Y_fin)‖ ≤ τ_sub) :
    let τ_sub := τ / (3 * ((s : ℝ) + 1))
    let M_L := ∑ p : Fin P, ‖L p‖ ^ 2
    let η := (3 + (s : ℝ) * h * M_a * M_U) * τ_sub
    let α := h * M_a * M_U * M_L
    let errBound := η * (1 + α) ^ s
    (∀ k : Fin s,
      ‖factorDensity (alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ k) -
        kikDensityStage T Heff L h (factorDensity V₀) k‖ ≤ η * (1 + α) ^ k.1) ∧
      ‖alg41FinalDensity T h τ ttSolve ttCompL ttComp V₀ -
        kikDensityStep T Heff L h (factorDensity V₀)‖ ≤ errBound ∧
      (errBound < ‖kikDensityStep T Heff L h (factorDensity V₀)‖ →
        (alg41FinalDensityNormalized T h τ ttSolve ttCompL ttComp V₀).IsDensityMatrix) := by
  intro τ_sub M_L η α errBound
  have hτ_sub : 0 ≤ τ_sub := div_nonneg hτ (by positivity)
  have hML : 0 ≤ M_L := Finset.sum_nonneg fun p _ ↦ sq_nonneg _
  have hη : 0 ≤ η := mul_nonneg (by positivity) hτ_sub
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hstage_raw := alg41_stage_error_le T Heff L τ hh ha_nn ttSolve ttCompL ttComp V₀
    hU_stage hY_stage hW hC_stage
  let δ (j : Fin s) :=
    ‖factorDensity (alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ j) -
      kikDensityStage T Heff L h (factorDensity V₀) j‖
  have hrec : ∀ k : Fin s, δ k ≤ η + α * ∑ j : Fin k.1, δ ⟨j.1, by omega⟩ := fun k ↦ by
    have hk_raw := hstage_raw k
    have hY_sum : (∑ _j : Fin k.1, τ_sub / ((k.1 : ℝ) + 1)) ≤ τ_sub := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpos : (0 : ℝ) < (k.1 : ℝ) + 1 := by positivity
      calc (k.1 : ℝ) * (τ_sub / ((k.1 : ℝ) + 1))
          = ((k.1 : ℝ) / ((k.1 : ℝ) + 1)) * τ_sub := by ring
        _ ≤ 1 * τ_sub := by
            refine mul_le_mul_of_nonneg_right ((div_le_one hpos).mpr ?_) hτ_sub
            linarith
        _ = τ_sub := one_mul _
    have hprop_sum : (∑ j : Fin k.1,
        (h * T.matrix k ⟨j.1, by omega⟩) *
          ‖schrodingerFlow ((T.nodes k - T.nodes ⟨j.1, by omega⟩) * h) Heff‖ ^ 2 *
          (τ_sub + M_L * δ ⟨j.1, by omega⟩)) ≤
        (s : ℝ) * h * M_a * M_U * τ_sub + α * ∑ j : Fin k.1, δ ⟨j.1, by omega⟩ := by
      have hle : ∀ j : Fin k.1,
          (h * T.matrix k ⟨j.1, by omega⟩) *
            ‖schrodingerFlow ((T.nodes k - T.nodes ⟨j.1, by omega⟩) * h) Heff‖ ^ 2 *
            (τ_sub + M_L * δ ⟨j.1, by omega⟩) ≤
            (h * M_a * M_U) * τ_sub + α * δ ⟨j.1, by omega⟩ := fun j ↦ by
        have h1 : h * T.matrix k ⟨j.1, by omega⟩ ≤ h * M_a :=
          mul_le_mul_of_nonneg_left (ha_le _ _) hh
        have h2 : (h * T.matrix k ⟨j.1, by omega⟩) *
            ‖schrodingerFlow ((T.nodes k - T.nodes ⟨j.1, by omega⟩) * h) Heff‖ ^ 2 ≤
            h * M_a * M_U :=
          mul_le_mul h1 (hU_stage_norm k j) (sq_nonneg _) (mul_nonneg hh hMa)
        have h3 : 0 ≤ τ_sub + M_L * δ ⟨j.1, by omega⟩ :=
          add_nonneg hτ_sub (mul_nonneg hML (norm_nonneg _))
        calc (h * T.matrix k ⟨j.1, by omega⟩) *
              ‖schrodingerFlow ((T.nodes k - T.nodes ⟨j.1, by omega⟩) * h) Heff‖ ^ 2 *
              (τ_sub + M_L * δ ⟨j.1, by omega⟩)
            ≤ (h * M_a * M_U) * (τ_sub + M_L * δ ⟨j.1, by omega⟩) :=
              mul_le_mul_of_nonneg_right h2 h3
          _ = (h * M_a * M_U) * τ_sub + α * δ ⟨j.1, by omega⟩ := by dsimp [α]; ring
      refine (Finset.sum_le_sum fun j _ ↦ hle j).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      have hks : (k.1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast k.2.le
      refine add_le_add ?_ le_rfl
      calc (k.1 : ℝ) * ((h * M_a * M_U) * τ_sub) ≤ (s : ℝ) * ((h * M_a * M_U) * τ_sub) := by
            exact mul_le_mul_of_nonneg_right hks (by positivity)
        _ = (s : ℝ) * h * M_a * M_U * τ_sub := by ring
    dsimp only [τ_sub, M_L] at hk_raw hY_sum hprop_sum
    rw [Finset.sum_add_distrib] at hk_raw
    calc δ k ≤ τ / (3 * ((s : ℝ) + 1)) + τ / (3 * ((s : ℝ) + 1)) +
          ((∑ _j : Fin k.1, τ / (3 * ((s : ℝ) + 1)) / ((k.1 : ℝ) + 1)) +
            ∑ j : Fin k.1, (h * T.matrix k ⟨j.1, by omega⟩) *
              ‖schrodingerFlow ((T.nodes k - T.nodes ⟨j.1, by omega⟩) * h) Heff‖ ^ 2 *
              (τ / (3 * ((s : ℝ) + 1)) + (∑ p : Fin P, ‖L p‖ ^ 2) * δ ⟨j.1, by omega⟩)) :=
          hk_raw
      _ ≤ τ_sub + τ_sub + (τ_sub + ((s : ℝ) * h * M_a * M_U * τ_sub +
            α * ∑ j : Fin k.1, δ ⟨j.1, by omega⟩)) :=
          add_le_add le_rfl (add_le_add hY_sum hprop_sum)
      _ = η + α * ∑ j : Fin k.1, δ ⟨j.1, by omega⟩ := by dsimp [τ_sub, η]; ring
  have hgron : ∀ k : Fin s, δ k ≤ η * (1 + α) ^ k.1 := discrete_gronwall_fin δ hη hα hrec
  have hfin_raw := alg41_final_error_le T Heff L τ hh hb_nn ttSolve ttCompL ttComp V₀
    hU_fin hY_fin hW hC_fin
  have hY_fin_sum : (∑ _i : Fin s, τ_sub / (s : ℝ)) ≤ τ_sub := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp [hτ_sub]
    · have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
      rw [mul_div_cancel₀ _ hs0]
  have hfin_prop_sum : (∑ i : Fin s, (h * T.weights i) *
      ‖schrodingerFlow ((1 - T.nodes i) * h) Heff‖ ^ 2 * (τ_sub + M_L * δ i)) ≤
      (s : ℝ) * h * M_a * M_U * τ_sub + α * ∑ i : Fin s, δ i := by
    have hle : ∀ i : Fin s, (h * T.weights i) *
        ‖schrodingerFlow ((1 - T.nodes i) * h) Heff‖ ^ 2 * (τ_sub + M_L * δ i) ≤
        (h * M_a * M_U) * τ_sub + α * δ i := fun i ↦ by
      have h1 : h * T.weights i ≤ h * M_a := mul_le_mul_of_nonneg_left (hb_le i) hh
      have h2 : (h * T.weights i) * ‖schrodingerFlow ((1 - T.nodes i) * h) Heff‖ ^ 2 ≤
          h * M_a * M_U :=
        mul_le_mul h1 (hU_fin_norm i) (sq_nonneg _) (mul_nonneg hh hMa)
      have h3 : 0 ≤ τ_sub + M_L * δ i := add_nonneg hτ_sub (mul_nonneg hML (norm_nonneg _))
      calc (h * T.weights i) * ‖schrodingerFlow ((1 - T.nodes i) * h) Heff‖ ^ 2 *
            (τ_sub + M_L * δ i)
          ≤ (h * M_a * M_U) * (τ_sub + M_L * δ i) := mul_le_mul_of_nonneg_right h2 h3
        _ = (h * M_a * M_U) * τ_sub + α * δ i := by dsimp [α]; ring
    refine (Finset.sum_le_sum fun i _ ↦ hle i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring_nf; rfl
  have hfin_err : ‖alg41FinalDensity T h τ ttSolve ttCompL ttComp V₀ -
      kikDensityStep T Heff L h (factorDensity V₀)‖ ≤ errBound := by
    dsimp only [τ_sub, M_L] at hfin_raw hY_fin_sum hfin_prop_sum
    rw [Finset.sum_add_distrib] at hfin_raw
    have hsum_gron : ∑ i : Fin s, δ i ≤ ∑ i : Fin s, η * (1 + α) ^ i.1 :=
      Finset.sum_le_sum fun i _ ↦ hgron i
    have hpull : ∑ i : Fin s, η * (1 + α) ^ i.1 = η * ∑ i : Fin s, (1 + α) ^ i.1 :=
      (Finset.mul_sum _ _ _).symm
    have hgeom : α * ∑ i : Fin s, (1 + α) ^ i.1 = (1 + α) ^ s - 1 := by
      rw [Fin.sum_univ_eq_sum_range]
      have hgm := geom_sum_mul (1 + α) s
      linarith
    calc ‖alg41FinalDensity T h τ ttSolve ttCompL ttComp V₀ -
          kikDensityStep T Heff L h (factorDensity V₀)‖
        ≤ τ_sub + τ_sub + (τ_sub + ((s : ℝ) * h * M_a * M_U * τ_sub +
            α * ∑ i : Fin s, δ i)) :=
          hfin_raw.trans (add_le_add le_rfl (add_le_add hY_fin_sum hfin_prop_sum))
      _ = η + α * ∑ i : Fin s, δ i := by dsimp [τ_sub, η]; ring
      _ ≤ η + α * ∑ i : Fin s, η * (1 + α) ^ i.1 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_gron hα)
      _ = η + η * (α * ∑ i : Fin s, (1 + α) ^ i.1) := by rw [hpull]; ring
      _ = errBound := by dsimp [errBound]; rw [hgeom]; ring
  refine ⟨hgron, hfin_err, fun hlt ↦ ?_⟩
  have hV'_ne : (alg41FinalFactor T h τ ttSolve ttCompL ttComp V₀).2 ≠ 0 := by
    intro hzero
    have hdens0 : alg41FinalDensity T h τ ttSolve ttCompL ttComp V₀ = 0 := by
      rw [alg41FinalDensity_def, factorDensity_def, hzero, Matrix.zero_mul]
    have hle := hfin_err.trans_lt hlt
    rw [hdens0, zero_sub, norm_neg] at hle
    exact lt_irrefl _ hle
  exact (alg41FinalDensityNormalized_isDensityMatrix T h τ ttSolve ttCompL ttComp V₀ hV'_ne).2

end Alg41Analysis

/-! ### 2. Literal `Algorithm 4.1` Stage-Jump Indexing & `s = 3` Counterexample -/

section Alg41LiteralIndexing

open NumericalAnalysis

/-- Literal `Algorithm 4.1` stage pair `(V_loop[k], W_loop[k+1])` modeling `main.tex`, line 408
literally (`W^i = TT-Compress-L([L_1 V^{i-1}, …, L_P V^{i-1}], τ)` instead of `W^{i-1}`), and line
418 overwriting `W^s` in the final stage. -/
def alg41LiteralStageAux {ι : Type*} {s : ℕ} (T : ButcherTableau s) (h τ : ℝ)
    (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι)
    (V₀ : FactorMatrix ι) : (k : ℕ) → k < s → FactorMatrix ι × FactorMatrix ι
  | 0, hk =>
    let τ_sub := τ / (3 * ((s : ℝ) + 1))
    let U_0 := ttSolve (T.nodes ⟨0, hk⟩ * h) τ_sub V₀
    let W_0 := ttCompL τ_sub V₀
    let V_0 := ttComp τ_sub (concatFactorCols U_0 (Fin.elim0 : Fin 0 → FactorMatrix ι))
    (V_0, W_0)
  | k + 1, hk =>
    let τ_sub := τ / (3 * ((s : ℝ) + 1))
    let prev := alg41LiteralStageAux T h τ ttSolve ttCompL ttComp V₀ k (by omega)
    let U_k := ttSolve (T.nodes ⟨k + 1, hk⟩ * h) τ_sub V₀
    let W_k := ttCompL τ_sub prev.1
    let Y : Fin (k + 1) → FactorMatrix ι := fun j ↦
      let W_j := (alg41LiteralStageAux T h τ ttSolve ttCompL ttComp V₀ j.1 (by omega)).2
      let α := Real.sqrt (T.matrix ⟨k + 1, hk⟩ ⟨j.1, by omega⟩ * h)
      ttSolve ((T.nodes ⟨k + 1, hk⟩ - T.nodes ⟨j.1, by omega⟩) * h)
        (τ_sub / ((k + 1 : ℝ) + 1)) (factorScale α W_j)
    let V_k := ttComp τ_sub (concatFactorCols U_k Y)
    (V_k, W_k)
termination_by k => k
decreasing_by
  · omega
  · exact j.2

private lemma alg41LiteralStageAux_zero {ι : Type*} {s : ℕ} (T : ButcherTableau s) (h τ : ℝ)
    (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι)
    (V₀ : FactorMatrix ι) (hk : 0 < s) :
    alg41LiteralStageAux T h τ ttSolve ttCompL ttComp V₀ 0 hk =
      (ttComp (τ / (3 * ((s : ℝ) + 1)))
          (concatFactorCols (ttSolve (T.nodes ⟨0, hk⟩ * h) (τ / (3 * ((s : ℝ) + 1))) V₀)
            (Fin.elim0 : Fin 0 → FactorMatrix ι)),
        ttCompL (τ / (3 * ((s : ℝ) + 1))) V₀) := by
  rw [alg41LiteralStageAux]

private lemma alg41LiteralStageAux_succ {ι : Type*} {s : ℕ} (T : ButcherTableau s) (h τ : ℝ)
    (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι)
    (V₀ : FactorMatrix ι) (k : ℕ) (hk : k + 1 < s) :
    alg41LiteralStageAux T h τ ttSolve ttCompL ttComp V₀ (k + 1) hk =
      let τ_sub := τ / (3 * ((s : ℝ) + 1))
      let prev := alg41LiteralStageAux T h τ ttSolve ttCompL ttComp V₀ k (by omega)
      let U_k := ttSolve (T.nodes ⟨k + 1, hk⟩ * h) τ_sub V₀
      let W_k := ttCompL τ_sub prev.1
      let Y : Fin (k + 1) → FactorMatrix ι := fun j ↦
        let W_j := (alg41LiteralStageAux T h τ ttSolve ttCompL ttComp V₀ j.1 (by omega)).2
        let α := Real.sqrt (T.matrix ⟨k + 1, hk⟩ ⟨j.1, by omega⟩ * h)
        ttSolve ((T.nodes ⟨k + 1, hk⟩ - T.nodes ⟨j.1, by omega⟩) * h)
          (τ_sub / ((k + 1 : ℝ) + 1)) (factorScale α W_j)
      (ttComp τ_sub (concatFactorCols U_k Y), W_k) := by
  rw [alg41LiteralStageAux]

/-- Literal `Algorithm 4.1` final factor `V'` (`main.tex`, lines 417–422, reading `W^i` after
overwriting `W^s` at line 418). -/
def alg41LiteralFinalFactor {ι : Type*} {s : ℕ} (T : ButcherTableau s) (h τ : ℝ)
    (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι)
    (V₀ : FactorMatrix ι) : FactorMatrix ι :=
  let τ_sub := τ / (3 * ((s : ℝ) + 1))
  let U_fin := ttSolve h τ_sub V₀
  let Y_fin : Fin s → FactorMatrix ι := fun i ↦
    let st := alg41LiteralStageAux T h τ ttSolve ttCompL ttComp V₀ i.1 i.2
    let W_i := if i.1 + 1 = s then ttCompL τ_sub st.1 else st.2
    let β := Real.sqrt (T.weights i * h)
    ttSolve ((1 - T.nodes i) * h) (τ_sub / (s : ℝ)) (factorScale β W_i)
  ttComp τ_sub (concatFactorCols U_fin Y_fin)

/-- For any 2-stage scheme with `c_0 = 0` and `b_0 = 0` (such as `explicitMidpointTableau` used in
all Section 6 experiments), the literal `Algorithm 4.1` line 408 indexing agrees with
`kikDensityStep` when subroutines are exact. -/
theorem alg41Literal_eq_kikDensityStep_twoStage {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ℕ}
    (T : ButcherTableau 2) (Heff : Matrix ι ι ℂ) (L : Fin P → Matrix ι ι ℂ)
    {h : ℝ} (τ : ℝ) (hh : 0 ≤ h) (ha : ∀ i j : Fin 2, 0 ≤ T.matrix i j)
    (hb : ∀ i : Fin 2, 0 ≤ T.weights i) (hc0 : T.nodes 0 = 0) (hb0 : T.weights 0 = 0)
    (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι)
    (hSolve : ∀ dt tol X,
      factorDensity (ttSolve dt tol X) = schrodingerConj dt Heff (factorDensity X))
    (hCompL : ∀ tol X, factorDensity (ttCompL tol X) = jumpSuperop L (factorDensity X))
    (hComp : ∀ tol X, factorDensity (ttComp tol X) = factorDensity X)
    (V₀ : FactorMatrix ι) :
    factorDensity (alg41LiteralFinalFactor T h τ ttSolve ttCompL ttComp V₀) =
      kikDensityStep T Heff L h (factorDensity V₀) := by
  let τ_sub := τ / (3 * ((2 : ℝ) + 1))
  have hst0_V : factorDensity
      (alg41LiteralStageAux T h τ ttSolve ttCompL ttComp V₀ 0 (by decide)).1 =
      factorDensity V₀ := by
    rw [alg41LiteralStageAux_zero, hComp, concatFactorCols_density, hSolve, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    change schrodingerConj (T.nodes 0 * h) Heff (factorDensity V₀) = factorDensity V₀
    rw [hc0, zero_mul, schrodingerConj_zero]
  have hst0_k : factorDensity
      (alg41LiteralStageAux T h τ ttSolve ttCompL ttComp V₀ 0 (by decide)).1 =
      kikDensityStage T Heff L h (factorDensity V₀) 0 := by
    rw [hst0_V, show (0 : Fin 2) = ⟨0, by decide⟩ from rfl, kikDensityStage_zero_idx,
      show T.nodes ⟨0, by decide⟩ = T.nodes 0 from rfl, hc0, zero_mul, schrodingerConj_zero]
  have hW0 : factorDensity
      (alg41LiteralStageAux T h τ ttSolve ttCompL ttComp V₀ 0 (by decide)).2 =
      jumpSuperop L (kikDensityStage T Heff L h (factorDensity V₀) 0) := by
    rw [alg41LiteralStageAux_zero, hCompL]
    congr 1
    exact hst0_V.symm.trans hst0_k
  have hst1_k : factorDensity
      (alg41LiteralStageAux T h τ ttSolve ttCompL ttComp V₀ 1 (by decide)).1 =
      kikDensityStage T Heff L h (factorDensity V₀) 1 := by
    rw [alg41LiteralStageAux_succ, hComp, concatFactorCols_density, hSolve, Fin.sum_univ_one,
      hSolve, factorDensity_scale, Real.sq_sqrt (mul_nonneg (ha _ _) hh), real_smul_matrix]
    simp only [Fin.val_zero]
    rw [hW0, show (1 : Fin 2) = ⟨0 + 1, by decide⟩ from rfl, kikDensityStage_succ_idx,
      real_smul_matrix h, Fin.sum_univ_one]
    simp only [Fin.val_zero, map_smul, smul_smul, Complex.ofReal_mul]
    congr 1; congr 1; ring
  rw [alg41LiteralFinalFactor, hComp, concatFactorCols_density, hSolve, kikDensityStep_def,
    real_smul_matrix h, Finset.smul_sum, Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp only [Fin.isValue]
  congr 1
  congr 1
  · rw [hSolve, factorDensity_scale, hb0, zero_mul, Real.sq_sqrt le_rfl, zero_smul, map_zero,
      Complex.ofReal_zero, zero_smul, smul_zero]
  · simp only [↓reduceIte, Fin.val_one, hSolve, factorDensity_scale,
      Real.sq_sqrt (mul_nonneg (hb 1) hh), real_smul_matrix, hCompL, hst1_k, map_smul, smul_smul,
      Complex.ofReal_mul]
    congr 1; ring

/-- 3-stage explicit positive-coefficient Shu–Osher SSPRK3 Butcher tableau:
`c = (0, 1, 1/2)`, `a_{10} = 1`, `a_{20} = a_{21} = 1/4`, `b = (1/6, 1/6, 2/3)`. -/
def ssprk3Tableau : ButcherTableau 3 where
  matrix := ![![0, 0, 0], ![1, 0, 0], ![1 / 4, 1 / 4, 0]]
  weights := ![1 / 6, 1 / 6, 2 / 3]
  nodes := ![0, 1, 1 / 2]

/-- Nonnegativity, explicitness, and node consistency of `ssprk3Tableau`. -/
theorem ssprk3Tableau_props :
    ssprk3Tableau.IsExplicit ∧ ssprk3Tableau.IsNodeConsistent ∧
      (∀ i j : Fin 3, 0 ≤ ssprk3Tableau.matrix i j) ∧
      (∀ i : Fin 3, 0 ≤ ssprk3Tableau.weights i) := by
  refine ⟨ButcherTableau.isExplicit_iff.mpr ?_,
    ButcherTableau.isNodeConsistent_iff.mpr ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ssprk3Tableau]
  · intro i
    fin_cases i <;> norm_num [ssprk3Tableau, Fin.sum_univ_three]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [ssprk3Tableau]
  · intro i
    fin_cases i <;> norm_num [ssprk3Tableau]

private lemma ssprk3_node0 : ssprk3Tableau.nodes 0 = 0 := by norm_num [ssprk3Tableau]
private lemma ssprk3_node1 : ssprk3Tableau.nodes 1 = 1 := by norm_num [ssprk3Tableau]
private lemma ssprk3_node2 : ssprk3Tableau.nodes 2 = 1 / 2 := by norm_num [ssprk3Tableau]
private lemma ssprk3_w0 : ssprk3Tableau.weights 0 = 1 / 6 := by norm_num [ssprk3Tableau]
private lemma ssprk3_w1 : ssprk3Tableau.weights 1 = 1 / 6 := by norm_num [ssprk3Tableau]
private lemma ssprk3_w2 : ssprk3Tableau.weights 2 = 2 / 3 := by norm_num [ssprk3Tableau]
private lemma ssprk3_a10 : ssprk3Tableau.matrix 1 0 = 1 := by norm_num [ssprk3Tableau]
private lemma ssprk3_a20 : ssprk3Tableau.matrix 2 0 = 1 / 4 := by norm_num [ssprk3Tableau]
private lemma ssprk3_a21 : ssprk3Tableau.matrix 2 1 = 1 / 4 := by norm_num [ssprk3Tableau]

/-- Counterexample for literal `Algorithm 4.1` line 408 stage-jump indexing (`main.tex`, lines
408–420): on the 3-stage explicit positive-coefficient scheme `ssprk3Tableau` with `H = 0`, single
jump `L_0 = I`, `h = 1`, and pure initial state `|0⟩⟨0|`, even exact TT subroutines produce a
strictly wrong final density matrix (`lit_{0,0} - exact_{0,0} = (1 - 2 e⁻¹)/3 > 0`), whereas the
repaired stage-aligned indexing `alg41FinalDensity` matches `kikDensityStep` identically. -/
theorem alg41Literal_ssprk3_ne_kikDensityStep :
    let H : Matrix (Fin 2) (Fin 2) ℂ := 0
    let L : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := ![1]
    let Heff := effectiveHamiltonian H L
    let V₀ : FactorMatrix (Fin 2) := ⟨1, Matrix.of ![![1], ![0]]⟩
    let ttSolve : ℝ → ℝ → FactorMatrix (Fin 2) → FactorMatrix (Fin 2) :=
      fun dt _ X ↦ ⟨X.1, schrodingerFlow dt Heff * X.2⟩
    let ttCompL : ℝ → FactorMatrix (Fin 2) → FactorMatrix (Fin 2) := fun _ X ↦ X
    let ttComp : ℝ → FactorMatrix (Fin 2) → FactorMatrix (Fin 2) := fun _ X ↦ X
    (factorDensity V₀).IsDensityMatrix ∧
      alg41FinalDensity ssprk3Tableau 1 0 ttSolve ttCompL ttComp V₀ =
        kikDensityStep ssprk3Tableau Heff L 1 (factorDensity V₀) ∧
      factorDensity (alg41LiteralFinalFactor ssprk3Tableau 1 0 ttSolve ttCompL ttComp V₀) ≠
        kikDensityStep ssprk3Tableau Heff L 1 (factorDensity V₀) := by
  intro H L Heff V₀ ttSolve ttCompL ttComp
  have hρ₀_eq : factorDensity V₀ = Matrix.of ![![(1 : ℂ), 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [factorDensity_def, V₀, Matrix.mul_apply]
  have hρ₀ : (factorDensity V₀).IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨factorDensity_posSemidef V₀, ?_⟩
    rw [hρ₀_eq, Matrix.trace_fin_two]
    simp
  have hSolve : ∀ dt tol X,
      factorDensity (ttSolve dt tol X) = schrodingerConj dt Heff (factorDensity X) := by
    intro dt tol X
    rw [schrodingerConj_apply]
    simp only [ttSolve, factorDensity_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hCompL : ∀ tol X, factorDensity (ttCompL tol X) = jumpSuperop L (factorDensity X) := by
    intro tol X
    rw [jumpSuperop_apply, Fin.sum_univ_one]
    simp [ttCompL, L]
  have hComp : ∀ tol X, factorDensity (ttComp tol X) = factorDensity X := fun _ _ ↦ rfl
  have hprops := ssprk3Tableau_props
  have hexact := (alg41_exact_eq_kikDensityStep ssprk3Tableau Heff L 0 zero_le_one
    hprops.2.2.1 hprops.2.2.2 ttSolve ttCompL ttComp hSolve hCompL hComp V₀).2
  refine ⟨hρ₀, hexact, ?_⟩
  have hHeff : (-Complex.I) • Heff = (-(1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp only [Heff]
    rw [neg_I_smul_effectiveHamiltonian, Fin.sum_univ_one]
    simp [H, L]
  have hflow (dt : ℝ) : schrodingerFlow dt Heff =
      ((Real.exp (-dt / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [schrodingerFlow_def,
      show (-Complex.I * (dt : ℂ)) • Heff = (dt : ℂ) • ((-Complex.I) • Heff) by
        rw [smul_smul, mul_comm],
      hHeff, smul_smul, show (dt : ℂ) * -(1 / 2 : ℂ) = (((-dt / 2 : ℝ) : ℂ)) by push_cast; ring,
      ← Algebra.algebraMap_eq_smul_one ((-dt / 2 : ℝ) : ℂ)]
    have hcont : Continuous (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ)) := by
      have hfn : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ)) =
          fun c : ℂ ↦ c • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
        funext Algebra.algebraMap_eq_smul_one
      rw [hfn]
      exact continuous_id.smul continuous_const
    rw [← NormedSpace.map_exp _ hcont, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp,
      Algebra.algebraMap_eq_smul_one]
  have hconj (dt : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
      schrodingerConj dt Heff M = ((Real.exp (-dt) : ℝ) : ℂ) • M := by
    rw [schrodingerConj_apply, hflow, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring_nf
  have hjump (M : Matrix (Fin 2) (Fin 2) ℂ) : jumpSuperop L M = M := by
    rw [jumpSuperop_apply, Fin.sum_univ_one]; simp [L]
  have hSolve0 (dt : ℝ) (X : FactorMatrix (Fin 2)) :
      factorDensity (⟨X.1, schrodingerFlow dt Heff * X.2⟩ : FactorMatrix (Fin 2)) =
        schrodingerConj dt Heff (factorDensity X) := by
    rw [schrodingerConj_apply]
    simp only [factorDensity_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hL0 : factorDensity
      (alg41LiteralStageAux ssprk3Tableau 1 0 ttSolve ttCompL ttComp V₀ 0 (by decide)).1 =
      factorDensity V₀ := by
    rw [alg41LiteralStageAux_zero]
    dsimp only [ttComp, ttSolve]
    rw [concatFactorCols_density, hSolve0, Finset.univ_eq_empty, Finset.sum_empty, add_zero, hconj]
    change ((Real.exp (-(ssprk3Tableau.nodes 0 * 1)) : ℝ) : ℂ) • factorDensity V₀ = _
    rw [ssprk3_node0, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul]
  have hW0 : factorDensity
      (alg41LiteralStageAux ssprk3Tableau 1 0 ttSolve ttCompL ttComp V₀ 0 (by decide)).2 =
      factorDensity V₀ := by
    rw [alg41LiteralStageAux_zero]
  have hL1 : factorDensity
      (alg41LiteralStageAux ssprk3Tableau 1 0 ttSolve ttCompL ttComp V₀ 1 (by decide)).1 =
      ((2 * Real.exp (-1) : ℝ) : ℂ) • factorDensity V₀ := by
    rw [alg41LiteralStageAux_succ]
    dsimp only [ttComp, ttSolve]
    rw [concatFactorCols_density, hSolve0, Fin.sum_univ_one]
    simp only [Fin.val_zero, hSolve0, factorDensity_scale, real_smul_matrix]
    rw [show (⟨0 + 1, by decide⟩ : Fin 3) = 1 from rfl,
      show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, ssprk3_node0, ssprk3_node1, ssprk3_a10,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 * 1), hW0]
    simp only [sub_zero, mul_one, hconj, Complex.ofReal_one, one_smul]
    rw [← two_smul ℂ _, two_smul, ← add_smul]
    congr 1; push_cast; ring
  have hW1 : factorDensity
      (alg41LiteralStageAux ssprk3Tableau 1 0 ttSolve ttCompL ttComp V₀ 1 (by decide)).2 =
      factorDensity V₀ := by
    rw [alg41LiteralStageAux_succ]
    dsimp only [ttCompL]
    exact hL0
  have hL2 : factorDensity
      (alg41LiteralStageAux ssprk3Tableau 1 0 ttSolve ttCompL ttComp V₀ 2 (by decide)).1 =
      (((5 / 4 : ℝ) * Real.exp (-(1 / 2)) + (1 / 4 : ℝ) * Real.exp (1 / 2) : ℝ) : ℂ) •
        factorDensity V₀ := by
    rw [alg41LiteralStageAux_succ]
    dsimp only [ttComp, ttSolve]
    rw [concatFactorCols_density, hSolve0, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, hSolve0, factorDensity_scale, real_smul_matrix]
    rw [show (⟨1 + 1, by decide⟩ : Fin 3) = 2 from rfl,
      show (⟨0, by omega⟩ : Fin 3) = 0 from rfl,
      show (⟨1, by omega⟩ : Fin 3) = 1 from rfl,
      hW0, hW1, ssprk3_node0, ssprk3_node1, ssprk3_node2, ssprk3_a20, ssprk3_a21]
    simp only [mul_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 4), hconj, smul_smul]
    rw [← add_smul, ← add_smul]
    congr 1
    norm_num; ring
  have hE0 : kikDensityStage ssprk3Tableau Heff L 1 (factorDensity V₀) 0 = factorDensity V₀ := by
    rw [show (0 : Fin 3) = ⟨0, by decide⟩ from rfl, kikDensityStage_zero_idx, hconj]
    change ((Real.exp (-(ssprk3Tableau.nodes 0 * 1)) : ℝ) : ℂ) • factorDensity V₀ = _
    rw [ssprk3_node0, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul]
  have hE1 : kikDensityStage ssprk3Tableau Heff L 1 (factorDensity V₀) 1 =
      ((2 * Real.exp (-1) : ℝ) : ℂ) • factorDensity V₀ := by
    rw [show (1 : Fin 3) = ⟨0 + 1, by decide⟩ from rfl, kikDensityStage_succ_idx,
      real_smul_matrix 1, Fin.sum_univ_one]
    simp only [Fin.val_zero]
    rw [show (⟨0 + 1, by decide⟩ : Fin 3) = 1 from rfl,
      show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, hE0, hjump, ssprk3_node0, ssprk3_node1,
      ssprk3_a10]
    simp only [sub_zero, mul_one, hconj, Complex.ofReal_one, one_smul]
    rw [← add_smul]
    congr 1; push_cast; ring
  have hE2 : kikDensityStage ssprk3Tableau Heff L 1 (factorDensity V₀) 2 =
      (((5 / 4 : ℝ) * Real.exp (-(1 / 2)) +
          (1 / 2 : ℝ) * Real.exp (1 / 2) * Real.exp (-1) : ℝ) : ℂ) • factorDensity V₀ := by
    rw [show (2 : Fin 3) = ⟨1 + 1, by decide⟩ from rfl, kikDensityStage_succ_idx,
      real_smul_matrix 1, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    rw [show (⟨1 + 1, by decide⟩ : Fin 3) = 2 from rfl,
      show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, show (⟨1, by omega⟩ : Fin 3) = 1 from rfl,
      hE0, hE1, ssprk3_node0, ssprk3_node1, ssprk3_node2, ssprk3_a20, ssprk3_a21]
    simp only [mul_one, hjump, hconj, smul_smul, Complex.ofReal_one, one_smul]
    rw [← add_smul, ← add_smul]
    congr 1
    norm_num; ring
  have hLit : factorDensity (alg41LiteralFinalFactor ssprk3Tableau 1 0 ttSolve ttCompL ttComp V₀) =
      ((Real.exp (-1) + (1 / 6 : ℝ) * Real.exp (-1) + (1 / 6 : ℝ) +
          (2 / 3 : ℝ) * Real.exp (-(1 / 2)) *
            ((5 / 4 : ℝ) * Real.exp (-(1 / 2)) + (1 / 4 : ℝ) * Real.exp (1 / 2)) : ℝ) : ℂ) •
        factorDensity V₀ := by
    rw [alg41LiteralFinalFactor]
    dsimp only
    rw [concatFactorCols_density, Fin.sum_univ_three]
    have hif0 : ¬((0 : Fin 3).1 + 1 = 3) := by decide
    have hif1 : ¬((1 : Fin 3).1 + 1 = 3) := by decide
    have hif2 : ((2 : Fin 3).1 + 1 = 3) := by decide
    simp only [hif0, hif1, hif2, ↓reduceIte]
    dsimp only [ttSolve, ttCompL]
    have hW0' : factorDensity (alg41LiteralStageAux ssprk3Tableau 1 0
        (fun dt _ X ↦ ⟨X.1, schrodingerFlow dt Heff * X.2⟩) (fun _ X ↦ X) ttComp V₀ 0
        (by decide)).2 = factorDensity V₀ := hW0
    have hW1' : factorDensity (alg41LiteralStageAux ssprk3Tableau 1 0
        (fun dt _ X ↦ ⟨X.1, schrodingerFlow dt Heff * X.2⟩) (fun _ X ↦ X) ttComp V₀ 1
        (by decide)).2 = factorDensity V₀ := hW1
    have hL2' : factorDensity (alg41LiteralStageAux ssprk3Tableau 1 0
        (fun dt _ X ↦ ⟨X.1, schrodingerFlow dt Heff * X.2⟩) (fun _ X ↦ X) ttComp V₀ 2
        (by decide)).1 =
        (((5 / 4 : ℝ) * Real.exp (-(1 / 2)) + (1 / 4 : ℝ) * Real.exp (1 / 2) : ℝ) : ℂ) •
          factorDensity V₀ := hL2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hSolve0, factorDensity_scale,
      real_smul_matrix, hW0', hW1', hL2', ssprk3_node0, ssprk3_node1, ssprk3_node2,
      ssprk3_w0, ssprk3_w1, ssprk3_w2, mul_one,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 6),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3), hconj, smul_smul]
    rw [← add_smul, ← add_smul, ← add_smul]
    congr 1
    norm_num; ring
  have hEx : kikDensityStep ssprk3Tableau Heff L 1 (factorDensity V₀) =
      ((Real.exp (-1) + (1 / 6 : ℝ) * Real.exp (-1) + (1 / 6 : ℝ) * (2 * Real.exp (-1)) +
          (2 / 3 : ℝ) * Real.exp (-(1 / 2)) *
            ((5 / 4 : ℝ) * Real.exp (-(1 / 2)) +
              (1 / 2 : ℝ) * Real.exp (1 / 2) * Real.exp (-1)) : ℝ) : ℂ) •
        factorDensity V₀ := by
    rw [kikDensityStep_def, real_smul_matrix 1, Finset.smul_sum, Fin.sum_univ_three]
    simp only [hE0, hE1, hE2, ssprk3_node0, ssprk3_node1, ssprk3_node2,
      ssprk3_w0, ssprk3_w1, ssprk3_w2, Complex.ofReal_one, hjump, hconj, smul_smul]
    rw [← add_smul, ← add_smul, ← add_smul]
    congr 1
    norm_num; ring
  intro heq
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) heq
  rw [hLit, hEx, hρ₀_eq] at h00
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one,
    Complex.ofReal_re] at h00
  have hexp_cancel : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp_half : Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) = Real.exp (-1) := by
    rw [← Real.exp_add]; ring_nf
  have hgt : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hexp1_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hgt
  have hLit_val : Real.exp (-1) + (1 / 6 : ℝ) * Real.exp (-1) + (1 / 6 : ℝ) +
      (2 / 3 : ℝ) * Real.exp (-(1 / 2)) *
        ((5 / 4 : ℝ) * Real.exp (-(1 / 2)) + (1 / 4 : ℝ) * Real.exp (1 / 2)) =
      2 * Real.exp (-1) + 1 / 3 := by
    linear_combination (5 / 6 : ℝ) * hexp_half + (1 / 6 : ℝ) * hexp_cancel
  have hEx_val : Real.exp (-1) + (1 / 6 : ℝ) * Real.exp (-1) +
      (1 / 6 : ℝ) * (2 * Real.exp (-1)) +
      (2 / 3 : ℝ) * Real.exp (-(1 / 2)) *
        ((5 / 4 : ℝ) * Real.exp (-(1 / 2)) +
          (1 / 2 : ℝ) * Real.exp (1 / 2) * Real.exp (-1)) =
      (8 / 3 : ℝ) * Real.exp (-1) := by
    linear_combination (5 / 6 : ℝ) * hexp_half + ((1 / 3 : ℝ) * Real.exp (-1)) * hexp_cancel
  rw [hLit_val, hEx_val] at h00
  linarith

end Alg41LiteralIndexing

/-! ### 3. Intended-Domain Multi-Qubit Dissipative XX Chain Witnesses -/

section Witness

open NumericalAnalysis

private lemma heisenberg_allSpinDown_invariant (d : ℕ) :
    let H := heisenbergXXHamiltonian d
    let L := heisenbergJumpOp d 1
    let Heff := effectiveHamiltonian H L
    let ρ₀ := (allSpinDownFactor d).toDensityMatrix
    (∀ p : Fin d, L p * ρ₀ = 0) ∧ jumpSuperop L ρ₀ = 0 ∧
      ∀ c : ℝ, schrodingerConj c Heff ρ₀ = ρ₀ := by
  intro H L Heff ρ₀
  have hprops := allSpinDownFactor_state_props d
  have hL0 : ∀ p : Fin d, L p * ρ₀ = 0 := fun p ↦ by
    have hvec : L p *ᵥ (allSpinDownTT d).eval = 0 := heisenbergJumpOp_mulVec_allSpinDown d 1 p
    ext i k; rw [Matrix.mul_apply]
    simp only [ρ₀, TTFactorMatrix.toDensityMatrix_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, allSpinDownFactor_cols, ← mul_assoc,
      ← Finset.sum_mul]
    have hr : (∑ m, L p i m * (allSpinDownTT d).eval m) = (L p *ᵥ (allSpinDownTT d).eval) i := rfl
    rw [hr, hvec, Pi.zero_apply, zero_mul, Matrix.zero_apply]
  have hjump0 : jumpSuperop L ρ₀ = 0 := by
    rw [jumpSuperop_apply]; refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [hL0 p, Matrix.zero_mul]
  have hHeff_mul : (-Complex.I) • Heff * ρ₀ = 0 := by
    rw [neg_I_smul_effectiveHamiltonian, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul]
    have hH0 : H * ρ₀ = 0 := by
      have hvec : H *ᵥ (allSpinDownTT d).eval = 0 := heisenbergXXHamiltonian_mulVec_allSpinDown d
      ext i k; rw [Matrix.mul_apply]
      simp only [ρ₀, TTFactorMatrix.toDensityMatrix_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, allSpinDownFactor_cols, ← mul_assoc,
        ← Finset.sum_mul]
      have hr : (∑ m, H i m * (allSpinDownTT d).eval m) = (H *ᵥ (allSpinDownTT d).eval) i := rfl
      rw [hr, hvec, Pi.zero_apply, zero_mul, Matrix.zero_apply]
    have hQ0 : (∑ p : Fin d, (L p)ᴴ * L p) * ρ₀ = 0 := by
      rw [Finset.sum_mul]; refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [Matrix.mul_assoc, hL0 p, Matrix.mul_zero]
    rw [hH0, hQ0, smul_zero, smul_zero, sub_zero]
  refine ⟨hL0, hjump0, fun c ↦ ?_⟩
  let Φ : Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ →L[ℂ]
      Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ :=
    ContinuousLinearMap.mulLeftRight ℂ _ 1 ρ₀
  have hpow0 : ∀ m : ℕ, ((-Complex.I * (c : ℂ)) • Heff) ^ (m + 1) * ρ₀ = 0 := fun m ↦ by
    induction m with
    | zero =>
      rw [pow_one, show (-Complex.I * (c : ℂ)) • Heff = (c : ℂ) • ((-Complex.I) • Heff) by
        rw [smul_smul, mul_comm], Matrix.smul_mul, hHeff_mul, smul_zero]
    | succ m ih => rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_zero]
  have hhas : HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹) •
        (((-Complex.I * (c : ℂ)) • Heff) ^ m * ρ₀))
      (schrodingerFlow c Heff * ρ₀) := by
    have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
      ((-Complex.I * (c : ℂ)) • Heff)).mapL Φ
    have hlim : Φ (NormedSpace.exp ((-Complex.I * (c : ℂ)) • Heff)) =
        schrodingerFlow c Heff * ρ₀ := by
      simp [Φ, schrodingerFlow_def]
    rw [hlim] at h0
    refine h0.congr_fun fun m ↦ ?_
    dsimp only [Φ]
    rw [ContinuousLinearMap.mulLeftRight_apply, Matrix.one_mul, Matrix.smul_mul]
  have hhas' : HasSum (fun m : ℕ ↦ if m = 0 then ρ₀ else 0) ρ₀ := by
    have h0 := hasSum_single (0 : ℕ) (f := fun m : ℕ ↦ if m = 0 then ρ₀ else 0)
      fun m hm ↦ by simp [hm]
    simpa only [↓reduceIte] using h0
  have hterm_eq : ∀ m : ℕ, ((m.factorial : ℂ)⁻¹) • (((-Complex.I * (c : ℂ)) • Heff) ^ m * ρ₀) =
      if m = 0 then ρ₀ else 0 := fun m ↦ by
    cases m with
    | zero => simp
    | succ m => rw [hpow0 m, smul_zero]; simp
  simp_rw [hterm_eq] at hhas
  have hUρ : schrodingerFlow c Heff * ρ₀ = ρ₀ := hhas.unique hhas'
  rw [schrodingerConj_apply, hUρ]
  calc ρ₀ * (schrodingerFlow c Heff)ᴴ
      = (schrodingerFlow c Heff * ρ₀ᴴ)ᴴ := by simp
    _ = (schrodingerFlow c Heff * ρ₀)ᴴ := by rw [hprops.2.1.eq]
    _ = ρ₀ᴴ := by rw [hUρ]
    _ = ρ₀ := hprops.2.1.eq

/-- Non-degenerate 2-qubit dissipative XX Heisenberg chain witness (`d = 2`, `T_decay = 1`,
initial pure state `ρ₀ = |↓⟩⟨↓|^{⊗ 2}`) jointly instantiating `Matrix.IsDensityMatrix`,
`isCompletelyPositive_kikDensityMap`, `kikDensityStepNormalized_isDensityMatrix` for
`forwardEulerTableau` with `h = 1 / 4`, and exact invariance of the dark stationary state. -/
theorem heisenberg2_kik_euler_witness :
    let d := 2
    let H := heisenbergXXHamiltonian d
    let L := heisenbergJumpOp d 1
    let Heff := effectiveHamiltonian H L
    let ρ₀ := (allSpinDownFactor d).toDensityMatrix
    let h : ℝ := 1 / 4
    ρ₀.IsDensityMatrix ∧
      (kikDensityStepNormalized forwardEulerTableau Heff L h ρ₀).IsDensityMatrix ∧
      Matrix.IsCompletelyPositive (kikDensityMap forwardEulerTableau Heff L h) ∧
      Matrix.gklsGenerator H L ρ₀ = 0 ∧
      kikDensityStep forwardEulerTableau Heff L h ρ₀ = ρ₀ := by
  intro d H L Heff ρ₀ h
  have hρ₀ : ρ₀.IsDensityMatrix := isDensityMatrix_allSpinDownFactor d
  have ha : ∀ i j : Fin 1, 0 ≤ forwardEulerTableau.matrix i j := fun _ _ ↦ le_refl 0
  have hb : ∀ i : Fin 1, 0 ≤ forwardEulerTableau.weights i := fun _ ↦ zero_le_one
  have hinv := heisenberg_allSpinDown_invariant d
  refine ⟨hρ₀,
    kikDensityStepNormalized_isDensityMatrix forwardEulerTableau Heff L (by norm_num) ha hb hρ₀,
    (isCompletelyPositive_kikDensityMap forwardEulerTableau Heff L (by norm_num) ha hb).2,
    gklsGenerator_heisenbergXX_allSpinDownFactor d 1, ?_⟩
  rw [kikDensityStep_def, Fin.sum_univ_one]
  rw [show (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ from rfl, kikDensityStage_zero_idx]
  simp only [forwardEulerTableau_weights_apply, Complex.ofReal_one, one_smul,
    forwardEulerTableau_nodes_apply, sub_zero, one_mul, zero_mul, schrodingerConj_zero]
  rw [hinv.2.1, map_zero, smul_zero, add_zero]
  exact hinv.2.2 h

/-- Non-degenerate 2-qubit dissipative XX Heisenberg chain witness jointly instantiating the
2-stage `explicitMidpointTableau` Kraus-is-King CPTP integrator (`Sections 6.1–6.3`), second-order
local consistency `o(h^2)`, and stationary dark-state invariance. -/
theorem heisenberg2_kik_midpoint_witness :
    let d := 2
    let H := heisenbergXXHamiltonian d
    let L := heisenbergJumpOp d 1
    let Heff := effectiveHamiltonian H L
    let ρ₀ := (allSpinDownFactor d).toDensityMatrix
    let h : ℝ := 1 / 4
    (kikDensityStepNormalized explicitMidpointTableau Heff L h ρ₀).IsDensityMatrix ∧
      Matrix.IsCompletelyPositive (kikDensityMap explicitMidpointTableau Heff L h) ∧
      ((fun s : ℝ ↦ kikDensityStep explicitMidpointTableau Heff L s ρ₀ -
        Matrix.superopExp s (Matrix.gklsGenerator H L) ρ₀) =o[nhds 0] fun s : ℝ ↦ s ^ 2) ∧
      kikDensityStep explicitMidpointTableau Heff L h ρ₀ = ρ₀ := by
  intro d H L Heff ρ₀ h
  have hρ₀ : ρ₀.IsDensityMatrix := isDensityMatrix_allSpinDownFactor d
  have hH : H.IsHermitian := isHermitian_heisenbergXXHamiltonian d
  have hnn := explicitMidpointTableau_nonneg
  have hinv := heisenberg_allSpinDown_invariant d
  refine ⟨kikDensityStepNormalized_isDensityMatrix explicitMidpointTableau Heff L (by norm_num)
      hnn.1 hnn.2 hρ₀,
    (isCompletelyPositive_kikDensityMap explicitMidpointTableau Heff L (by norm_num)
      hnn.1 hnn.2).2,
    (kikDensityStep_explicitMidpoint_cp_and_order_two hH L ρ₀).2, ?_⟩
  have hst0 : kikDensityStage explicitMidpointTableau Heff L h ρ₀ 0 = ρ₀ := by
    rw [show (0 : Fin 2) = ⟨0, by decide⟩ from rfl, kikDensityStage_zero_idx]
    exact hinv.2.2 _
  have hst1 : kikDensityStage explicitMidpointTableau Heff L h ρ₀ 1 = ρ₀ := by
    rw [show (1 : Fin 2) = ⟨0 + 1, by decide⟩ from rfl, kikDensityStage_succ_idx, Fin.sum_univ_one]
    simp only [Fin.val_zero]
    rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, hst0, hinv.2.1, map_zero, smul_zero,
      smul_zero, add_zero, hinv.2.2]
  rw [kikDensityStep_def, Fin.sum_univ_two, hst0, hst1, hinv.2.1]
  simp only [map_zero, smul_zero, add_zero]
  exact hinv.2.2 h

private lemma explicitMidpoint_entries :
    explicitMidpointTableau.nodes 0 = 0 ∧ explicitMidpointTableau.nodes 1 = 1 / 2 ∧
      explicitMidpointTableau.weights 0 = 0 ∧ explicitMidpointTableau.weights 1 = 1 ∧
      explicitMidpointTableau.matrix 0 0 = 0 ∧ explicitMidpointTableau.matrix 0 1 = 0 ∧
      explicitMidpointTableau.matrix 1 0 = 1 / 2 ∧ explicitMidpointTableau.matrix 1 1 = 0 := by
  let T := explicitMidpointTableau
  have ha00 : T.matrix 0 0 = 0 := explicitMidpointTableau_isExplicit 0 0 le_rfl
  have ha01 : T.matrix 0 1 = 0 := explicitMidpointTableau_isExplicit 0 1 (by decide)
  have ha11 : T.matrix 1 1 = 0 := explicitMidpointTableau_isExplicit 1 1 le_rfl
  have hnc := ButcherTableau.isNodeConsistent_iff.mp explicitMidpointTableau_isNodeConsistent
  have hc0 : T.nodes 0 = 0 := by
    have h := hnc 0; rw [Fin.sum_univ_two, ha00, ha01, add_zero] at h; exact h
  have hc1 : T.nodes 1 = T.matrix 1 0 := by
    have h := hnc 1; rw [Fin.sum_univ_two, ha11, add_zero] at h; exact h
  obtain ⟨hb1, hbc⟩ := ButcherTableau.isOrderTwo_iff.mp explicitMidpointTableau_isOrderTwo
  have hbsum : T.weights 0 + T.weights 1 = 1 := by
    have h := ButcherTableau.isOrderOne_iff.mp hb1; rwa [Fin.sum_univ_two] at h
  have hbc' : T.weights 1 * T.nodes 1 = 1 / 2 := by
    rw [Fin.sum_univ_two, hc0, mul_zero, zero_add] at hbc; exact hbc
  have hc1_ne : T.nodes 1 ≠ 0 := fun h ↦ by rw [h, mul_zero] at hbc'; norm_num at hbc'
  let f : ℝ → ℝ := fun t ↦ if t = 0 then 1 else 0
  have hinc := rkmkExplicitInc_explicitMidpoint_one f 0 1
  rw [ButcherTableau.rkmkExplicitInc_def, Fin.sum_univ_two,
    ButcherTableau.rkmkStagesF_eq_dexpInvTrunc, ButcherTableau.rkmkStagesF_eq_dexpInvTrunc,
    dexpInvTrunc_one_order, dexpInvTrunc_one_order, magnus2Gen_apply] at hinc
  have hf0 : f (0 + 1 * T.nodes 0) = 1 := by simp [f, hc0]
  have hf1 : f (0 + 1 * T.nodes 1) = 0 := by simp [f, hc1_ne]
  have hf_mid : f (0 + 1 / 2) = 0 := by simp [f]
  change (1 : ℝ) • (T.weights 0 • f (0 + 1 * T.nodes 0) +
      T.weights 1 • f (0 + 1 * T.nodes 1)) = (1 : ℝ) • f (0 + 1 / 2) at hinc
  rw [hf0, hf1, hf_mid] at hinc
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at hinc
  have hb1_val : T.weights 1 = 1 := by linarith
  have hb0_val : T.weights 0 = 0 := by linarith
  have hc1_val : T.nodes 1 = 1 / 2 := by rw [hb1_val, one_mul] at hbc'; exact hbc'
  have ha10 : T.matrix 1 0 = 1 / 2 := hc1.symm.trans hc1_val
  exact ⟨hc0, hc1_val, hb0_val, hb1_val, ha00, ha01, ha10, ha11⟩

/-- Non-degenerate 2-qubit dissipative XX Heisenberg chain witness jointly instantiating
`Algorithm 4.1` (`alg41FinalDensity`, `alg41FinalDensityNormalized`,
`alg41_exact_eq_kikDensityStep`, `alg41_budget_step_error_le`, and
`alg41Literal_eq_kikDensityStep_twoStage`) with `explicitMidpointTableau` (`h = 1 / 4`,
`τ = 1 / 4`), proving `Matrix.IsDensityMatrix`, the `alg41_budget_step_error_le` step bound,
and exact preservation of the pure dark stationary state `ρ₀ = |↓⟩⟨↓|^{⊗ 2}`. -/
theorem heisenberg2_alg41_midpoint_witness :
    let d := 2
    let H := heisenbergXXHamiltonian d
    let L := heisenbergJumpOp d 1
    let Heff := effectiveHamiltonian H L
    let V₀ := (allSpinDownFactor d).toFactor
    let h : ℝ := 1 / 4
    let τ : ℝ := 1 / 4
    let M_U := ‖schrodingerFlow ((1 / 2 : ℝ) * h) Heff‖ ^ 2 + ‖schrodingerFlow h Heff‖ ^ 2
    let ttSolve : ℝ → ℝ → FactorMatrix (MultiIndex (fun _ : Fin d ↦ 2)) →
        FactorMatrix (MultiIndex (fun _ : Fin d ↦ 2)) :=
      fun dt _ X ↦ ⟨X.1, schrodingerFlow dt Heff * X.2⟩
    let ttCompL : ℝ → FactorMatrix (MultiIndex (fun _ : Fin d ↦ 2)) →
        FactorMatrix (MultiIndex (fun _ : Fin d ↦ 2)) :=
      fun _ X ↦ concatFactorCols ⟨0, 0⟩ (fun p : Fin d ↦ ⟨X.1, L p * X.2⟩)
    let ttComp : ℝ → FactorMatrix (MultiIndex (fun _ : Fin d ↦ 2)) →
        FactorMatrix (MultiIndex (fun _ : Fin d ↦ 2)) := fun _ X ↦ X
    (factorDensity V₀).IsDensityMatrix ∧
      (alg41FinalDensityNormalized explicitMidpointTableau h τ
        ttSolve ttCompL ttComp V₀).IsDensityMatrix ∧
      alg41FinalDensity explicitMidpointTableau h τ ttSolve ttCompL ttComp V₀ =
        factorDensity V₀ ∧
      ‖alg41FinalDensity explicitMidpointTableau h τ ttSolve ttCompL ttComp V₀ -
          kikDensityStep explicitMidpointTableau Heff L h (factorDensity V₀)‖ ≤
        (3 + (2 : ℝ) * h * 1 * M_U) * (τ / (3 * ((2 : ℝ) + 1))) *
          (1 + h * 1 * M_U * (∑ p : Fin d, ‖L p‖ ^ 2)) ^ 2 ∧
      factorDensity (alg41LiteralFinalFactor explicitMidpointTableau h τ
        ttSolve ttCompL ttComp V₀) = factorDensity V₀ := by
  intro d H L Heff V₀ h τ M_U ttSolve ttCompL ttComp
  have hρ₀ : (factorDensity V₀).IsDensityMatrix := by
    rw [factorDensity_toFactor]
    exact isDensityMatrix_allSpinDownFactor d
  have hSolve0 : ∀ dt X,
      factorDensity (⟨X.1, schrodingerFlow dt Heff * X.2⟩ :
        FactorMatrix (MultiIndex (fun _ : Fin d ↦ 2))) =
        schrodingerConj dt Heff (factorDensity X) := fun dt X ↦ by
    rw [schrodingerConj_apply]
    simp only [factorDensity_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hSolve : ∀ dt tol X,
      factorDensity (ttSolve dt tol X) = schrodingerConj dt Heff (factorDensity X) :=
    fun dt _ X ↦ hSolve0 dt X
  have hCompL0 : ∀ X,
      factorDensity (concatFactorCols ⟨0, 0⟩ (fun p : Fin d ↦ ⟨X.1, L p * X.2⟩)) =
        jumpSuperop L (factorDensity X) := fun X ↦ by
    rw [concatFactorCols_density, jumpSuperop_apply]
    have hzero : factorDensity (⟨0, (0 : Matrix _ (Fin 0) ℂ)⟩ :
        FactorMatrix (MultiIndex (fun _ : Fin d ↦ 2))) = 0 := by
      ext a b; simp [factorDensity_def]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [factorDensity_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hCompL : ∀ tol X, factorDensity (ttCompL tol X) = jumpSuperop L (factorDensity X) :=
    fun _ X ↦ hCompL0 X
  have hComp : ∀ tol X, factorDensity (ttComp tol X) = factorDensity X := fun _ _ ↦ rfl
  have hnn := explicitMidpointTableau_nonneg
  obtain ⟨hc0, hc1, hb0, hb1, ha00, ha01, ha10, ha11⟩ := explicitMidpoint_entries
  have hexact_full := alg41_exact_eq_kikDensityStep explicitMidpointTableau Heff L (h := h) τ
    (by norm_num) hnn.1 hnn.2 ttSolve ttCompL ttComp hSolve hCompL hComp V₀
  have hlit := alg41Literal_eq_kikDensityStep_twoStage explicitMidpointTableau Heff L (h := h) τ
    (by norm_num) hnn.1 hnn.2 hc0 hb0 ttSolve ttCompL ttComp hSolve hCompL hComp V₀
  have hkik := heisenberg2_kik_midpoint_witness.2.2.2
  have hEq : alg41FinalDensity explicitMidpointTableau h τ ttSolve ttCompL ttComp V₀ =
      factorDensity V₀ := by
    rw [hexact_full.2, factorDensity_toFactor]
    exact hkik
  have hV'_ne : (alg41FinalFactor explicitMidpointTableau h τ ttSolve ttCompL ttComp V₀).2 ≠ 0 := by
    intro hz
    have h0 : alg41FinalDensity explicitMidpointTableau h τ ttSolve ttCompL ttComp V₀ = 0 := by
      rw [alg41FinalDensity_def, factorDensity_def, hz, Matrix.zero_mul]
    rw [h0] at hEq
    have htr := (Matrix.isDensityMatrix_iff.mp hρ₀).2
    rw [← hEq, Matrix.trace_zero] at htr
    norm_num at htr
  have ha_le : ∀ i j : Fin 2, explicitMidpointTableau.matrix i j ≤ 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, ha00, ha01, ha10, ha11] <;>
      norm_num
  have hb_le : ∀ i : Fin 2, explicitMidpointTableau.weights i ≤ 1 := fun i ↦ by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, hb0, hb1] <;> norm_num
  have hU_st : ∀ (k : Fin 2) (j : Fin k.1),
      ‖schrodingerFlow ((explicitMidpointTableau.nodes k -
        explicitMidpointTableau.nodes ⟨j.1, by omega⟩) * h) Heff‖ ^ 2 ≤ M_U := fun k j ↦ by
    fin_cases k
    · exact Fin.elim0 j
    · fin_cases j
      dsimp only [M_U]
      have hsub : (explicitMidpointTableau.nodes ⟨1, by decide⟩ -
          explicitMidpointTableau.nodes ⟨0, by omega⟩) * h = (1 / 2 : ℝ) * h := by
        rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl,
          show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, hc1, hc0, sub_zero]
      rw [hsub]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hU_fin : ∀ i : Fin 2,
      ‖schrodingerFlow ((1 - explicitMidpointTableau.nodes i) * h) Heff‖ ^ 2 ≤ M_U := fun i ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, hc0, sub_zero, one_mul]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · simp only [Fin.mk_one, hc1]
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hbud := alg41_budget_step_error_le explicitMidpointTableau Heff L (h := h) (τ := τ)
    (M_a := 1) (M_U := M_U) (by norm_num) (by norm_num) zero_le_one
    (by dsimp only [M_U]; positivity) hnn.1 hnn.2 ha_le hb_le hU_st hU_fin
    ttSolve ttCompL ttComp V₀
    (fun k ↦ by dsimp only [ttSolve]; rw [hSolve0, sub_self, norm_zero]; positivity)
    (fun k j ↦ by dsimp only [ttSolve]; rw [hSolve0, sub_self, norm_zero]; positivity)
    (fun j ↦ by dsimp only [ttCompL]; rw [hCompL0, sub_self, norm_zero]; positivity)
    (fun k ↦ by
      have hst : alg41StageFactor explicitMidpointTableau h τ ttSolve ttCompL ttComp V₀ k =
          concatFactorCols
            (ttSolve (explicitMidpointTableau.nodes k * h) (τ / (3 * ((2 : ℝ) + 1))) V₀)
            (fun j : Fin k.1 ↦
              let τ_sub := τ / (3 * ((2 : ℝ) + 1))
              let V_j := alg41StageFactor explicitMidpointTableau h τ ttSolve ttCompL ttComp
                V₀ ⟨j.1, by omega⟩
              let W_j := ttCompL τ_sub V_j
              let α := Real.sqrt (explicitMidpointTableau.matrix k ⟨j.1, by omega⟩ * h)
              ttSolve ((explicitMidpointTableau.nodes k -
                explicitMidpointTableau.nodes ⟨j.1, by omega⟩) * h)
                (τ_sub / ((k.1 : ℝ) + 1)) (factorScale α W_j)) := by
        rw [alg41StageFactor_def]
        conv_lhs => rw [alg41StageFactorAux_def]
        rfl
      dsimp only
      rw [hst, sub_self, norm_zero]
      positivity)
    (by dsimp only [ttSolve]; rw [hSolve0, sub_self, norm_zero]; positivity)
    (fun i ↦ by dsimp only [ttSolve]; rw [hSolve0, sub_self, norm_zero]; positivity)
    (by
      have hfin : alg41FinalDensity explicitMidpointTableau h τ ttSolve ttCompL ttComp V₀ =
          factorDensity (concatFactorCols
            (ttSolve h (τ / (3 * ((2 : ℝ) + 1))) V₀)
            (fun i : Fin 2 ↦
              let τ_sub := τ / (3 * ((2 : ℝ) + 1))
              let V_i := alg41StageFactor explicitMidpointTableau h τ ttSolve ttCompL ttComp
                V₀ i
              let W_i := ttCompL τ_sub V_i
              let β := Real.sqrt (explicitMidpointTableau.weights i * h)
              ttSolve ((1 - explicitMidpointTableau.nodes i) * h) (τ_sub / (2 : ℝ))
                (factorScale β W_i))) := rfl
      dsimp only
      rw [hfin, sub_self, norm_zero]
      positivity)
  refine ⟨hρ₀,
    (alg41FinalDensityNormalized_isDensityMatrix explicitMidpointTableau h τ
      ttSolve ttCompL ttComp V₀ hV'_ne).2,
    hEq, hbud.2.1, ?_⟩
  rw [hlit, factorDensity_toFactor]
  exact hkik

end Witness

end Papers.arxiv_2605_01494

end
