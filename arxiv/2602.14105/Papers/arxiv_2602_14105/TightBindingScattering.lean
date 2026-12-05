module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, Gonzalo Ordonez,
   "Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem",
   arXiv:2602.14105 (v1), https://arxiv.org/abs/2602.14105v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2602_14105.TightBindingBasics

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Tight-Binding Siegert Resonances, Effective Hamiltonian & Table 1 (`arXiv:2602.14105`)

Formalization of the Siegert outgoing boundary condition, effective Hamiltonian reduction,
parity factorization, complex-conjugate resonance poles, Riemann-sheet classification, errata
disproofs/repairs (`eq600`, `L1019`, `L1056`, `L1073`), and Table 1 benchmark verification from
Hatano and Ordonez (`arXiv:2602.14105v1`), building on `TightBindingBasics.lean`.

## Main declarations

* `Papers.arxiv_2602_14105.siegertAnsatz`,
  `Papers.arxiv_2602_14105.siegert_eq550_imp_effectiveMatrix`,
  `Papers.arxiv_2602_14105.effectiveMatrix_imp_siegert_eq550`: Siegert outgoing ansatz and
  equivalence between connection equations `eq550` and `H_eff(λ) ψ = E(λ) ψ` (`eq560`--`eq580`).
* `Papers.arxiv_2602_14105.effectiveMatrix_sub_energy_det`,
  `Papers.arxiv_2602_14105.erratum_eq600_det_disproof`,
  `Papers.arxiv_2602_14105.erratum_eq600_pole_at_zero`: repaired determinant identity
  `det (H_eff(λ) - E(λ) I) = W² λ⁻² P(λ)` (`eq600`) and disproofs of literal `λ² P(λ)`.
* `Papers.arxiv_2602_14105.effectiveMatrix_even_iff`,
  `Papers.arxiv_2602_14105.effectiveMatrix_odd_iff`,
  `Papers.arxiv_2602_14105.tbEvenFactor_roots`, `Papers.arxiv_2602_14105.tbOddFactor_roots`:
  even/odd parity reduction (`eq620`, `eq630`) and quadratic roots (`eq530`).
* `Papers.arxiv_2602_14105.waveNumberOfLambda`, `Papers.arxiv_2602_14105.resonanceRoot`,
  `Papers.arxiv_2602_14105.norm_exp_I_mul_a`,
  `Papers.arxiv_2602_14105.energyOfLambda_secondSheet_im`: complex-conjugate resonance regime,
  Brillouin-zone mapping (`fig12`), and Riemann-sheet energy classification.
* `Papers.arxiv_2602_14105.tableOneLam₁`--`tableOneEnergy₄`,
  `Papers.arxiv_2602_14105.tableOneBenchmark_row1`--`tableOneBenchmark_row4`: full verification
  of all four rows of Table 1 (`tab1`).

## Source correspondence

* `RMP-Hatano-Ordonez.tex`, Sec. 2.6 (`subsec2-6`: `eq540`, `eq550`, `eq560`, `eq570`, `eq580`,
  `eq600`, `eq620`, `eq630`, `L1056`, `L1061`, `L1073`--`L1076`, `fig12`).
* `RMP-Hatano-Ordonez.tex`, Sec. 3.3 (`tab1`, L1701--1715).

## Formalization Notes

* `eq600` (`L1012`): `det (H_eff - E I) = W² λ⁻² P(λ)`, not `λ² P(λ)`; disproved both as a
  determinant identity at `λ = 2` (`erratum_eq600_det_disproof`) and via the double pole as
  `λ → 0` (`λ ≠ 0`) vs. the spurious zero of `λ² P(λ)` at `λ = 0` (`erratum_eq600_pole_at_zero`).
* `L1019`: Even parity in `eq550` gives `ψ₀ = ψ₁` and `B = C λ` (reflection around the bond
  midpoint `a / 2`), whereas `B = C` holds only when `λ = 1`
  (`erratum_L1019_even_amplitude_relation`).
* `L1056`: The complex-conjugate root pair has `Im λ = ∓ √(4 θ - (v₀ ± w₁)²) / (2 θ)` (both
  signs), not only `-` (`erratum_L1056_disproof`).
* `L1073`: The formula `(1 / a) arctan (√(4 θ - (v₀ ± w₁)²) / (v₀ - w₁))` has a hardcoded
  `v₀ - w₁` denominator, omits the `∓` sign on `Im λ`, and ignores the `± π` branch shift of
  `Complex.arg` when `Re λ ≤ 0` (`erratum_L1073_disproof`); repaired via `Complex.arg` across all
  quadrants.
-/

public section

namespace Papers.arxiv_2602_14105

open scoped Matrix

noncomputable section

/-! ### Siegert Boundary Condition, Effective Matrix, `eq600`, `L1056`/`L1073` & Table 1 -/

/-- Siegert outgoing-only boundary ansatz `ψ_n` obtained by omitting `A` in `scatteringAnsatz`
(`eq540`). -/
def siegertAnsatz (B ψ₀ ψ₁ C lam : ℂ) (n : ℤ) : ℂ :=
  scatteringAnsatz 0 B ψ₀ ψ₁ C lam n

theorem siegertAnsatz_def (B ψ₀ ψ₁ C lam : ℂ) (n : ℤ) :
    siegertAnsatz B ψ₀ ψ₁ C lam n = scatteringAnsatz 0 B ψ₀ ψ₁ C lam n := by rfl

theorem siegertAnsatz_of_le_neg_one (B ψ₀ ψ₁ C lam : ℂ) {n : ℤ} (hn : n ≤ -1) :
    siegertAnsatz B ψ₀ ψ₁ C lam n = B * lam ^ (-n) := by
  simp [siegertAnsatz_def, scatteringAnsatz_of_le_neg_one _ _ _ _ _ _ hn]

@[simp, grind =]
theorem siegertAnsatz_neg_one (B ψ₀ ψ₁ C lam : ℂ) :
    siegertAnsatz B ψ₀ ψ₁ C lam (-1) = B * lam := by simp [siegertAnsatz_def]

@[simp, grind =]
theorem siegertAnsatz_zero (B ψ₀ ψ₁ C lam : ℂ) :
    siegertAnsatz B ψ₀ ψ₁ C lam 0 = ψ₀ := by simp [siegertAnsatz_def]

@[simp, grind =]
theorem siegertAnsatz_one (B ψ₀ ψ₁ C lam : ℂ) :
    siegertAnsatz B ψ₀ ψ₁ C lam 1 = ψ₁ := by simp [siegertAnsatz_def]

@[simp, grind =]
theorem siegertAnsatz_two (B ψ₀ ψ₁ C lam : ℂ) :
    siegertAnsatz B ψ₀ ψ₁ C lam 2 = C * lam ^ 2 := by simp [siegertAnsatz_def]

theorem siegertAnsatz_of_two_le (B ψ₀ ψ₁ C lam : ℂ) {n : ℤ} (hn : 2 ≤ n) :
    siegertAnsatz B ψ₀ ψ₁ C lam n = C * lam ^ n := by
  simp [siegertAnsatz_def, scatteringAnsatz_of_two_le _ _ _ _ _ _ hn]

/-- Exponential representation `ψ_n = B e^{-i K n a}` (`n ≤ -1`), `C e^{i K n a}` (`n ≥ 2`)
(`eq540`). -/
theorem siegertAnsatz_eq_exp (a : ℝ) (B ψ₀ ψ₁ C K : ℂ) (n : ℤ) :
    siegertAnsatz B ψ₀ ψ₁ C (Complex.exp (Complex.I * K * (a : ℂ))) n =
      if n ≤ -1 then B * Complex.exp (-Complex.I * K * (n : ℂ) * (a : ℂ))
      else if n = 0 then ψ₀
      else if n = 1 then ψ₁
      else C * Complex.exp (Complex.I * K * (n : ℂ) * (a : ℂ)) := by
  simpa [siegertAnsatz_def] using scatteringAnsatz_eq_exp a 0 B ψ₀ ψ₁ C K n

/-- Connection equations `eq550` for the Siegert ansatz `siegertAnsatz` (`λ ≠ 0`). -/
theorem siegertAnsatz_conn_iff (tb : TightBindingImpurity) (B ψ₀ ψ₁ C lam : ℂ) (hlam : lam ≠ 0) :
    (tbDiffOp tb (siegertAnsatz B ψ₀ ψ₁ C lam) (-1) =
        tb.energyOfLambda lam * siegertAnsatz B ψ₀ ψ₁ C lam (-1) ∧
      tbDiffOp tb (siegertAnsatz B ψ₀ ψ₁ C lam) 0 =
        tb.energyOfLambda lam * siegertAnsatz B ψ₀ ψ₁ C lam 0 ∧
      tbDiffOp tb (siegertAnsatz B ψ₀ ψ₁ C lam) 1 =
        tb.energyOfLambda lam * siegertAnsatz B ψ₀ ψ₁ C lam 1 ∧
      tbDiffOp tb (siegertAnsatz B ψ₀ ψ₁ C lam) 2 =
        tb.energyOfLambda lam * siegertAnsatz B ψ₀ ψ₁ C lam 2) ↔
    (-(tb.W : ℂ) * B = -(tb.W₁ : ℂ) * ψ₀ ∧
      -(tb.W₁ : ℂ) * (B * lam + ψ₁) + (tb.V₀ : ℂ) * ψ₀ = tb.energyOfLambda lam * ψ₀ ∧
      -(tb.W₁ : ℂ) * (ψ₀ + C * lam ^ 2) + (tb.V₀ : ℂ) * ψ₁ = tb.energyOfLambda lam * ψ₁ ∧
      -(tb.W : ℂ) * C * lam = -(tb.W₁ : ℂ) * ψ₁) := by
  simpa [siegertAnsatz_def] using scatteringAnsatz_conn_iff tb 0 B ψ₀ ψ₁ C lam hlam

/-- Eliminating `B, C` from `eq550` gives `H_eff(λ) ψ = E(λ) ψ` (`eq560`--`eq580`). -/
theorem siegert_eq550_imp_effectiveMatrix (tb : TightBindingImpurity) (B ψ₀ ψ₁ C lam : ℂ)
    (h1 : -(tb.W : ℂ) * B = -(tb.W₁ : ℂ) * ψ₀)
    (h2 : -(tb.W₁ : ℂ) * (B * lam + ψ₁) + (tb.V₀ : ℂ) * ψ₀ = tb.energyOfLambda lam * ψ₀)
    (h3 : -(tb.W₁ : ℂ) * (ψ₀ + C * lam ^ 2) + (tb.V₀ : ℂ) * ψ₁ = tb.energyOfLambda lam * ψ₁)
    (h4 : -(tb.W : ℂ) * C * lam = -(tb.W₁ : ℂ) * ψ₁) :
    tb.effectiveMatrix lam *ᵥ ![ψ₀, ψ₁] = tb.energyOfLambda lam • ![ψ₀, ψ₁] := by
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  have hB : B = (tb.W₁ : ℂ) / (tb.W : ℂ) * ψ₀ := by
    rw [div_mul_eq_mul_div, eq_div_iff hW]
    calc B * (tb.W : ℂ) = -(-(tb.W : ℂ) * B) := by ring
      _ = -(-(tb.W₁ : ℂ) * ψ₀) := congrArg Neg.neg h1
      _ = (tb.W₁ : ℂ) * ψ₀ := by ring
  have hCl : C * lam = (tb.W₁ : ℂ) / (tb.W : ℂ) * ψ₁ := by
    rw [div_mul_eq_mul_div, eq_div_iff hW]
    calc C * lam * (tb.W : ℂ) = -(-(tb.W : ℂ) * C * lam) := by ring
      _ = -(-(tb.W₁ : ℂ) * ψ₁) := congrArg Neg.neg h4
      _ = (tb.W₁ : ℂ) * ψ₁ := by ring
  rw [funext_iff]
  simp only [Fin.forall_fin_two, TightBindingImpurity.effectiveMatrix_def,
    TightBindingImpurity.selfEnergy_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · have h2' := sub_eq_zero.mpr h2; rw [hB] at h2'
    rw [← sub_eq_zero, ← h2']; field_simp [hW]; ring
  · have h3' := sub_eq_zero.mpr h3
    rw [show C * lam ^ 2 = (C * lam) * lam by ring, hCl] at h3'
    rw [← sub_eq_zero, ← h3']; field_simp [hW]; ring

/-- Conversely, for `λ ≠ 0`, any solution of `H_eff(λ) ψ = E(λ) ψ` lifts to `eq550` via
`B = (W₁ / W) ψ₀` and `C = (W₁ / W) ψ₁ λ⁻¹` (`eq550`--`eq560`). -/
theorem effectiveMatrix_imp_siegert_eq550 (tb : TightBindingImpurity) (ψ₀ ψ₁ lam : ℂ)
    (hlam : lam ≠ 0)
    (hEff : tb.effectiveMatrix lam *ᵥ ![ψ₀, ψ₁] = tb.energyOfLambda lam • ![ψ₀, ψ₁]) :
    let B : ℂ := ((tb.W₁ : ℂ) / (tb.W : ℂ)) * ψ₀;
    let C : ℂ := ((tb.W₁ : ℂ) / (tb.W : ℂ)) * ψ₁ * lam⁻¹;
    -(tb.W : ℂ) * B = -(tb.W₁ : ℂ) * ψ₀ ∧
      -(tb.W₁ : ℂ) * (B * lam + ψ₁) + (tb.V₀ : ℂ) * ψ₀ = tb.energyOfLambda lam * ψ₀ ∧
      -(tb.W₁ : ℂ) * (ψ₀ + C * lam ^ 2) + (tb.V₀ : ℂ) * ψ₁ = tb.energyOfLambda lam * ψ₁ ∧
      -(tb.W : ℂ) * C * lam = -(tb.W₁ : ℂ) * ψ₁ := by
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  rw [funext_iff] at hEff
  simp only [Fin.forall_fin_two, TightBindingImpurity.effectiveMatrix_def,
    TightBindingImpurity.selfEnergy_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul] at hEff
  rcases hEff with ⟨he0, he1⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hW]
  · rw [← sub_eq_zero, ← sub_eq_zero.mpr he0]; field_simp [hW]; ring
  · rw [← sub_eq_zero, ← sub_eq_zero.mpr he1]; field_simp [hW, hlam]; ring
  · field_simp [hW, hlam]

/-- Exact determinant of `H_eff(λ) - E(λ) I` for `λ ≠ 0` (`eq600` repaired):
`det (H_eff(λ) - E(λ) I) = W² λ⁻² P(λ)`. -/
theorem effectiveMatrix_sub_energy_det (tb : TightBindingImpurity) {lam : ℂ} (hlam : lam ≠ 0) :
    (tb.effectiveMatrix lam -
        tb.energyOfLambda lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      (tb.W : ℂ) ^ 2 * lam⁻¹ ^ 2 * tbPoly tb lam := by
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  have h100 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by simp
  have h101 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by simp
  have h110 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by simp
  have h111 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by simp
  rw [TightBindingImpurity.effectiveMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h100, h101, h110, h111,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, TightBindingImpurity.selfEnergy_apply,
    TightBindingImpurity.energyOfLambda_apply, tbPoly_def, tbOddFactor_def, tbEvenFactor_def,
    TightBindingImpurity.theta_def, TightBindingImpurity.w₁_def, TightBindingImpurity.v₀_def]
  push_cast
  field_simp [hW, hlam]
  ring

/-- For `λ ≠ 0`, `det (H_eff(λ) - E(λ) I) = 0 ↔ P(λ) = 0` (`eq600`). -/
theorem effectiveMatrix_sub_energy_det_eq_zero_iff (tb : TightBindingImpurity) {lam : ℂ}
    (hlam : lam ≠ 0) :
    (tb.effectiveMatrix lam -
        tb.energyOfLambda lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 ↔ tbPoly tb lam = 0 := by
  rw [effectiveMatrix_sub_energy_det tb hlam]
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  have hfac : (tb.W : ℂ) ^ 2 * lam⁻¹ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hW) (pow_ne_zero 2 (inv_ne_zero hlam))
  exact mul_eq_zero_iff_left hfac

/-- Concrete Table 1 tight-binding parameters `W = 1, W₁ = 1 / 2, V₀ = 0, a = 1` (`tab1`). -/
def tableOneConfig : TightBindingImpurity where
  W := 1
  W₁ := 1 / 2
  V₀ := 0
  a := 1
  hW := zero_lt_one
  hW₁ := by norm_num
  ha := zero_lt_one

@[simp]
theorem tableOneConfig_W : tableOneConfig.W = 1 := by rfl

@[simp]
theorem tableOneConfig_W₁ : tableOneConfig.W₁ = 1 / 2 := by rfl

@[simp]
theorem tableOneConfig_V₀ : tableOneConfig.V₀ = 0 := by rfl

@[simp]
theorem tableOneConfig_a : tableOneConfig.a = 1 := by rfl

@[simp]
theorem tableOneConfig_w₁ : tableOneConfig.w₁ = 1 / 2 := by
  simp [TightBindingImpurity.w₁_def]

@[simp]
theorem tableOneConfig_v₀ : tableOneConfig.v₀ = 0 := by
  simp [TightBindingImpurity.v₀_def]

@[simp]
theorem tableOneConfig_theta : tableOneConfig.theta = 3 / 4 := by
  simp [TightBindingImpurity.theta_def]; norm_num

/-- **Erratum `eq600` (`L1012`)**: on `tableOneConfig` (`W = 1`) at `λ = 2`, the true determinant
is `15 / 4`, whereas literal `eq600` (`λ² P(λ)`) evaluates to `60`. -/
theorem erratum_eq600_det_disproof :
    let tb := tableOneConfig
    let lam : ℂ := 2
    (tb.effectiveMatrix lam - tb.energyOfLambda lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
        15 / 4 ∧
      lam ^ 2 * tbPoly tb lam = 60 ∧
      (tb.effectiveMatrix lam - tb.energyOfLambda lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠
        lam ^ 2 * tbPoly tb lam := by
  dsimp only
  have hP : tbPoly tableOneConfig 2 = 15 := by
    simp [tbPoly_def, tbOddFactor_def, tbEvenFactor_def]
    norm_num
  have hdet : (tableOneConfig.effectiveMatrix 2 -
      tableOneConfig.energyOfLambda 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 15 / 4 := by
    rw [effectiveMatrix_sub_energy_det _ (by norm_num), hP]
    simp
    norm_num
  have hlit : (2 : ℂ) ^ 2 * tbPoly tableOneConfig 2 = 60 := by
    rw [hP]; norm_num
  exact ⟨hdet, hlit, by rw [hdet, hlit]; norm_num⟩

/-- On `TightBindingImpurity.tableOneBenchmark`, `det(H_eff(2) - E(2) I) = W² · (15 / 4)` while
literal `2² P(2) = 60` (`eq600`). -/
theorem erratum_eq600_det_tableOneBenchmark :
    let tb := TightBindingImpurity.tableOneBenchmark
    let lam : ℂ := 2
    (tb.effectiveMatrix lam - tb.energyOfLambda lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
        (tb.W : ℂ) ^ 2 * (15 / 4) ∧
      lam ^ 2 * tbPoly tb lam = 60 := by
  dsimp only
  have hP : tbPoly TightBindingImpurity.tableOneBenchmark 2 = 15 := by
    simp only [tbPoly_def, tbOddFactor_def, tbEvenFactor_def,
      TightBindingImpurity.tableOneBenchmark_v₀, TightBindingImpurity.tableOneBenchmark_w₁,
      TightBindingImpurity.tableOneBenchmark_theta]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [effectiveMatrix_sub_energy_det _ (by norm_num), hP]; ring
  · rw [hP]; norm_num

/-- **Erratum `eq600` (`L1012`)**: literal `eq600` (`λ² P(λ)`) vanishes at `λ = 0` (introducing a
spurious zero, since `P(0) = 1`), whereas the true determinant
`det (H_eff(λ) - E(λ) I) = W² λ⁻² P(λ)` has a double pole as `λ → 0` (`λ ≠ 0`). -/
theorem erratum_eq600_pole_at_zero (tb : TightBindingImpurity) :
    (0 : ℂ) ^ 2 * tbPoly tb 0 = 0 ∧
      Filter.Tendsto
        (fun lam : ℂ ↦
          ‖(tb.effectiveMatrix lam -
            tb.energyOfLambda lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det‖)
        (nhdsWithin 0 {(0 : ℂ)}ᶜ) Filter.atTop := by
  refine ⟨by simp, ?_⟩
  have hP0 : tbPoly tb 0 = 1 := by simp [tbPoly_def, tbOddFactor_def, tbEvenFactor_def]
  have hcont : Continuous (fun lam : ℂ ↦ ‖(tb.W : ℂ) ^ 2 * tbPoly tb lam‖) := by
    simp only [tbPoly_def, tbOddFactor_def, tbEvenFactor_def]
    fun_prop
  have h1 : Filter.Tendsto (fun lam : ℂ ↦ ‖(tb.W : ℂ) ^ 2 * tbPoly tb lam‖)
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds ‖(tb.W : ℂ) ^ 2 * tbPoly tb 0‖) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : 0 < ‖(tb.W : ℂ) ^ 2 * tbPoly tb 0‖ :=
    norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr tb.hW.ne'))
      (by rw [hP0]; exact one_ne_zero))
  have hsq : Filter.Tendsto (fun lam : ℂ ↦ ‖lam‖ ^ 2)
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun lam : ℂ ↦ ‖lam‖ ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      have hlam' : lam ≠ 0 := hlam
      exact sq_pos_of_pos (norm_pos_iff.mpr hlam')
  have h2 : Filter.Tendsto (fun lam : ℂ ↦ (‖lam‖ ^ 2)⁻¹)
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) Filter.atTop :=
    Filter.Tendsto.inv_tendsto_nhdsGT_zero hsq
  refine (Filter.Tendsto.pos_mul_atTop hpos h1 h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hlam' : lam ≠ 0 := hlam
  rw [effectiveMatrix_sub_energy_det tb hlam']
  simp only [norm_mul, norm_pow, norm_inv, inv_pow]
  ring

/-- Concrete instantiation of `erratum_eq600_pole_at_zero` on `tableOneConfig` (where
`P(0) = 1 ≠ 0`). -/
theorem erratum_eq600_pole_at_zero_tableOneConfig :
    tbPoly tableOneConfig 0 = 1 ∧
      (0 : ℂ) ^ 2 * tbPoly tableOneConfig 0 = 0 ∧
      Filter.Tendsto
        (fun lam : ℂ ↦
          ‖(tableOneConfig.effectiveMatrix lam -
            tableOneConfig.energyOfLambda lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det‖)
        (nhdsWithin 0 {(0 : ℂ)}ᶜ) Filter.atTop :=
  ⟨by simp [tbPoly_def, tbOddFactor_def, tbEvenFactor_def],
    erratum_eq600_pole_at_zero tableOneConfig⟩

/-- Even-parity reduction `ψ₀ = ψ₁` (`eq620`): for `λ ≠ 0` and `ψ ≠ 0`, `![ψ, ψ]` is an
eigenvector of `H_eff(λ)` with energy `E(λ)` iff `tbEvenFactor tb λ = 0`. -/
theorem effectiveMatrix_even_iff (tb : TightBindingImpurity) (ψ lam : ℂ) (hlam : lam ≠ 0)
    (hψ : ψ ≠ 0) :
    tb.effectiveMatrix lam *ᵥ ![ψ, ψ] = tb.energyOfLambda lam • ![ψ, ψ] ↔
      tbEvenFactor tb lam = 0 := by
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  have hfac : (tb.W : ℂ) * lam⁻¹ ≠ 0 := mul_ne_zero hW (inv_ne_zero hlam)
  have hid0 : ((tb.V₀ : ℂ) + tb.selfEnergy lam) * ψ + -(tb.W₁ : ℂ) * ψ -
      tb.energyOfLambda lam * ψ = ((tb.W : ℂ) * lam⁻¹ * tbEvenFactor tb lam) * ψ := by
    simp only [TightBindingImpurity.selfEnergy_apply, TightBindingImpurity.energyOfLambda_apply,
      tbEvenFactor_def, TightBindingImpurity.theta_def, TightBindingImpurity.w₁_def,
      TightBindingImpurity.v₀_def]
    push_cast; field_simp [hW, hlam]; ring
  rw [funext_iff]
  simp only [Fin.forall_fin_two, TightBindingImpurity.effectiveMatrix_def, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
  rw [← sub_eq_zero (b := tb.energyOfLambda lam * ψ), hid0, mul_eq_zero_iff_right hψ,
    mul_eq_zero_iff_left hfac]
  constructor
  · intro h; exact h.1
  · intro h; refine ⟨h, ?_⟩
    rw [← sub_eq_zero, add_comm (-(tb.W₁ : ℂ) * ψ), hid0, h, mul_zero, zero_mul]

/-- Odd-parity reduction `ψ₀ = -ψ₁` (`eq630`): for `λ ≠ 0` and `ψ ≠ 0`, `![ψ, -ψ]` is an
eigenvector of `H_eff(λ)` with energy `E(λ)` iff `tbOddFactor tb λ = 0`. -/
theorem effectiveMatrix_odd_iff (tb : TightBindingImpurity) (ψ lam : ℂ) (hlam : lam ≠ 0)
    (hψ : ψ ≠ 0) :
    tb.effectiveMatrix lam *ᵥ ![ψ, -ψ] = tb.energyOfLambda lam • ![ψ, -ψ] ↔
      tbOddFactor tb lam = 0 := by
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  have hfac : (tb.W : ℂ) * lam⁻¹ ≠ 0 := mul_ne_zero hW (inv_ne_zero hlam)
  have hid0 : ((tb.V₀ : ℂ) + tb.selfEnergy lam) * ψ + -(tb.W₁ : ℂ) * (-ψ) -
      tb.energyOfLambda lam * ψ = ((tb.W : ℂ) * lam⁻¹ * tbOddFactor tb lam) * ψ := by
    simp only [TightBindingImpurity.selfEnergy_apply, TightBindingImpurity.energyOfLambda_apply,
      tbOddFactor_def, TightBindingImpurity.theta_def, TightBindingImpurity.w₁_def,
      TightBindingImpurity.v₀_def]
    push_cast; field_simp [hW, hlam]; ring
  rw [funext_iff]
  simp only [Fin.forall_fin_two, TightBindingImpurity.effectiveMatrix_def, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
  rw [← sub_eq_zero (b := tb.energyOfLambda lam * ψ), hid0, mul_eq_zero_iff_right hψ,
    mul_eq_zero_iff_left hfac]
  constructor
  · intro h; exact h.1
  · intro h; refine ⟨h, ?_⟩
    rw [← sub_eq_zero,
      show -(tb.W₁ : ℂ) * ψ + ((tb.V₀ : ℂ) + tb.selfEnergy lam) * (-ψ) -
        tb.energyOfLambda lam * (-ψ) =
        -(((tb.V₀ : ℂ) + tb.selfEnergy lam) * ψ + -(tb.W₁ : ℂ) * (-ψ) -
          tb.energyOfLambda lam * ψ) by ring,
      hid0, h, mul_zero, zero_mul, neg_zero]

/-- **Erratum `L1019`**: for even parity `ψ₀ = ψ₁`, `eq550b` and `eq550e` force `B = C λ`
(matching bond-midpoint reflection `n ↦ 1 - n`), whereas `B = C` holds only if `λ = 1` when
`ψ₀ ≠ 0`. -/
theorem erratum_L1019_even_amplitude_relation (tb : TightBindingImpurity) (B ψ₀ ψ₁ C lam : ℂ)
    (h1 : -(tb.W : ℂ) * B = -(tb.W₁ : ℂ) * ψ₀)
    (h4 : -(tb.W : ℂ) * C * lam = -(tb.W₁ : ℂ) * ψ₁) (heven : ψ₀ = ψ₁) :
    B = C * lam ∧ (ψ₀ ≠ 0 → (B = C ↔ lam = 1)) := by
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  have hW₁ : (tb.W₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW₁.ne'
  have hBC : B = C * lam := by
    apply mul_left_cancel₀ hW
    rw [← neg_inj, show -((tb.W : ℂ) * B) = -(tb.W : ℂ) * B by ring, h1, heven, ← h4]; ring
  refine ⟨hBC, fun hψ ↦ ?_⟩
  have hC : C ≠ 0 := fun hc ↦ by
    rw [hc, mul_zero, zero_mul] at h4
    exact mul_ne_zero (neg_ne_zero.mpr hW₁) hψ (heven ▸ h4.symm)
  rw [hBC]
  constructor
  · intro h
    have h' : C * lam = C * 1 := by simpa using h
    exact mul_left_cancel₀ hC h'
  · intro h; rw [h, mul_one]

/-- Bond-midpoint reflection symmetry `ψ_{1 - n} = ψ_n` of `siegertAnsatz` requires `B = C λ`
(`L1019` repaired). -/
theorem siegertAnsatz_even_symm (B ψ C lam : ℂ) (hlam : lam ≠ 0) (hB : B = C * lam) (n : ℤ) :
    siegertAnsatz B ψ ψ C lam (1 - n) = siegertAnsatz B ψ ψ C lam n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  rcases le_or_gt n (-1) with hle | hgt
  · rw [siegertAnsatz_of_two_le _ _ _ _ _ (show 2 ≤ 1 - n by omega),
      siegertAnsatz_of_le_neg_one _ _ _ _ _ hle, hB,
      show 1 - n = 1 + (-n) by omega, zpow_add₀ hlam, zpow_one, mul_assoc]
  · have hn2 : 2 ≤ n := by omega
    rw [siegertAnsatz_of_le_neg_one _ _ _ _ _ (show 1 - n ≤ -1 by omega),
      siegertAnsatz_of_two_le _ _ _ _ _ hn2, hB, show -(1 - n) = n - 1 by omega,
      mul_assoc, ← zpow_one_add₀ hlam, show 1 + (n - 1) = n by omega]

private lemma complex_quadratic_eq_zero_iff {a b c x s : ℂ} (ha : a ≠ 0)
    (hs : s ^ 2 = b ^ 2 - 4 * a * c) :
    a * x ^ 2 + b * x + c = 0 ↔ x = (-b + s) / (2 * a) ∨ x = (-b - s) / (2 * a) := by
  have h4a : (4 : ℂ) * a ≠ 0 := mul_ne_zero (by norm_num) ha
  have h2a : (2 : ℂ) * a ≠ 0 := mul_ne_zero (by norm_num) ha
  rw [← mul_left_inj' h4a, zero_mul,
    show (a * x ^ 2 + b * x + c) * (4 * a) = (2 * a * x + b) ^ 2 - (b ^ 2 - 4 * a * c) by ring,
    ← hs, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · left; refine (eq_div_iff h2a).mpr ?_; rw [← sub_eq_zero, ← sub_eq_zero.mpr h]; ring
    · right; refine (eq_div_iff h2a).mpr ?_; rw [← sub_eq_zero, ← sub_eq_zero.mpr h]; ring
  · rintro (rfl | rfl)
    · left; field_simp [h2a]; ring
    · right; field_simp [h2a]; ring

/-- Quadratic roots of the even-parity factor `tbEvenFactor` (`eq530` lower sign). -/
theorem tbEvenFactor_roots (tb : TightBindingImpurity) (lam s : ℂ) (hθ : tb.theta ≠ 0)
    (hs : s ^ 2 = ((tb.v₀ : ℂ) - (tb.w₁ : ℂ)) ^ 2 - 4 * (tb.theta : ℂ)) :
    tbEvenFactor tb lam = 0 ↔
      lam = (-((tb.v₀ : ℂ) - (tb.w₁ : ℂ)) + s) / (2 * (tb.theta : ℂ)) ∨
        lam = (-((tb.v₀ : ℂ) - (tb.w₁ : ℂ)) - s) / (2 * (tb.theta : ℂ)) := by
  rw [tbEvenFactor_def]
  exact complex_quadratic_eq_zero_iff (Complex.ofReal_ne_zero.mpr hθ) (by simpa using hs)

/-- Quadratic roots of the odd-parity factor `tbOddFactor` (`eq530` upper sign). -/
theorem tbOddFactor_roots (tb : TightBindingImpurity) (lam s : ℂ) (hθ : tb.theta ≠ 0)
    (hs : s ^ 2 = ((tb.v₀ : ℂ) + (tb.w₁ : ℂ)) ^ 2 - 4 * (tb.theta : ℂ)) :
    tbOddFactor tb lam = 0 ↔
      lam = (-((tb.v₀ : ℂ) + (tb.w₁ : ℂ)) + s) / (2 * (tb.theta : ℂ)) ∨
        lam = (-((tb.v₀ : ℂ) + (tb.w₁ : ℂ)) - s) / (2 * (tb.theta : ℂ)) := by
  rw [tbOddFactor_def]
  exact complex_quadratic_eq_zero_iff (Complex.ofReal_ne_zero.mpr hθ) (by simpa using hs)

/-- Principal-branch eigen-wave-number `K(λ) = -(i / a) log λ` (`eq535a`). -/
def waveNumberOfLambda (tb : TightBindingImpurity) (lam : ℂ) : ℂ :=
  -(Complex.I / (tb.a : ℂ)) * Complex.log lam

theorem waveNumberOfLambda_def (tb : TightBindingImpurity) (lam : ℂ) :
    waveNumberOfLambda tb lam = -(Complex.I / (tb.a : ℂ)) * Complex.log lam := by rfl

@[simp, grind =]
theorem waveNumberOfLambda_apply (tb : TightBindingImpurity) (lam : ℂ) :
    waveNumberOfLambda tb lam = -(Complex.I / (tb.a : ℂ)) * Complex.log lam := by rfl

/-- Real and imaginary parts of `K(λ) = (arg λ) / a - i (log ‖λ‖) / a` (`eq535a`). -/
theorem waveNumberOfLambda_re_im (tb : TightBindingImpurity) (lam : ℂ) :
    (waveNumberOfLambda tb lam).re = lam.arg / tb.a ∧
      (waveNumberOfLambda tb lam).im = -Real.log ‖lam‖ / tb.a := by
  rw [waveNumberOfLambda_apply, div_eq_mul_inv, ← Complex.ofReal_inv]
  simp only [neg_mul, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re,
    Complex.log_im]
  constructor <;> (rw [div_eq_mul_inv]; ring)

/-- Exponential identity `exp(i K(λ) a) = λ` for `λ ≠ 0` (`eq523`, `eq535a`). -/
theorem exp_waveNumberOfLambda (tb : TightBindingImpurity) {lam : ℂ} (hlam : lam ≠ 0) :
    Complex.exp (Complex.I * waveNumberOfLambda tb lam * (tb.a : ℂ)) = lam := by
  have ha : (tb.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.ha.ne'
  rw [waveNumberOfLambda_apply,
    show Complex.I * (-(Complex.I / (tb.a : ℂ)) * Complex.log lam) * (tb.a : ℂ) =
      -(Complex.I ^ 2) * ((tb.a : ℂ) / (tb.a : ℂ)) * Complex.log lam by ring,
    Complex.I_sq, div_self ha]
  simpa using Complex.exp_log hlam

/-- The principal branch of `K(λ)` always lies in the first Brillouin zone `(-π / a, π / a]`
(`fig12(a)`, `L1090`). -/
theorem waveNumberOfLambda_re_mem_brillouinZone (tb : TightBindingImpurity) (lam : ℂ) :
    -Real.pi / tb.a < (waveNumberOfLambda tb lam).re ∧
      (waveNumberOfLambda tb lam).re ≤ Real.pi / tb.a := by
  rw [(waveNumberOfLambda_re_im tb lam).1]
  refine ⟨?_, div_le_div_of_nonneg_right (Complex.arg_le_pi lam) tb.ha.le⟩
  exact div_lt_div_of_pos_right (Complex.neg_pi_lt_arg lam) tb.ha

/-- For real `λ` (`Im λ = 0`), states with `0 < λ` lie on `Re K = 0` (`L1079`) while states with
`λ < 0` lie on the zone boundary `Re K = π / a` (`L1091`, `fig12(a)`). -/
theorem waveNumberOfLambda_real_re (tb : TightBindingImpurity) {lam : ℂ} (him : lam.im = 0) :
    (0 < lam.re → (waveNumberOfLambda tb lam).re = 0) ∧
      (lam.re < 0 → (waveNumberOfLambda tb lam).re = Real.pi / tb.a) := by
  rw [(waveNumberOfLambda_re_im tb lam).1]
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · rw [Complex.arg_eq_zero_iff.mpr ⟨hpos.le, him⟩, zero_div]
  · rw [Complex.arg_eq_pi_iff.mpr ⟨hneg, him⟩]

/-- Complex-conjugate resonance root parameterized by `paritySign` (`-1` even, `+1` odd) and
`imSign` (`+1` upper half-plane, `-1` lower half-plane) (`eq530`, `L1055`--`L1056` repaired). -/
def resonanceRoot (tb : TightBindingImpurity) (paritySign imSign : ℝ) : ℂ :=
  ⟨-(tb.v₀ + paritySign * tb.w₁) / (2 * tb.theta),
    imSign * Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) / (2 * tb.theta)⟩

@[simp]
theorem resonanceRoot_re (tb : TightBindingImpurity) (paritySign imSign : ℝ) :
    (resonanceRoot tb paritySign imSign).re = -(tb.v₀ + paritySign * tb.w₁) / (2 * tb.theta) := by
  rfl

@[simp]
theorem resonanceRoot_im (tb : TightBindingImpurity) (paritySign imSign : ℝ) :
    (resonanceRoot tb paritySign imSign).im =
      imSign * Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) / (2 * tb.theta) := by
  rfl

/-- Squared modulus `‖λ‖² = θ⁻¹` in the complex-conjugate resonance regime (`L1069`). -/
theorem resonanceRoot_norm_sq (tb : TightBindingImpurity) (paritySign imSign : ℝ)
    (hθ : 0 < tb.theta) (hΔ : (tb.v₀ + paritySign * tb.w₁) ^ 2 ≤ 4 * tb.theta)
    (him : imSign ^ 2 = 1) :
    ‖resonanceRoot tb paritySign imSign‖ ^ 2 = tb.theta⁻¹ := by
  have hms : Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) *
      Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) =
      4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2 :=
    Real.mul_self_sqrt (sub_nonneg.mpr hΔ)
  have him2 : imSign * imSign = 1 := by simpa [sq] using him
  rw [Complex.sq_norm, Complex.normSq_apply, resonanceRoot_re, resonanceRoot_im,
    show imSign * Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) / (2 * tb.theta) *
      (imSign * Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) / (2 * tb.theta)) =
      (imSign * imSign) *
        (Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) *
          Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2)) /
        (4 * tb.theta ^ 2) by ring,
    him2, hms]
  field_simp [hθ.ne']
  ring

private lemma resonanceRoot_solves_factor (tb : TightBindingImpurity) (paritySign imSign : ℝ)
    (hθ : 0 < tb.theta) (hΔ : (tb.v₀ + paritySign * tb.w₁) ^ 2 ≤ 4 * tb.theta)
    (him : imSign ^ 2 = 1) :
    (tb.theta : ℂ) * (resonanceRoot tb paritySign imSign) ^ 2 +
      ((tb.v₀ : ℂ) + (paritySign : ℂ) * (tb.w₁ : ℂ)) * resonanceRoot tb paritySign imSign + 1 =
      0 := by
  have hms : Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) *
      Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) =
      4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2 :=
    Real.mul_self_sqrt (sub_nonneg.mpr hΔ)
  have him2 : imSign * imSign = 1 := by simpa [sq] using him
  have hcoeff : ((tb.v₀ : ℂ) + (paritySign : ℂ) * (tb.w₁ : ℂ)) =
      ((tb.v₀ + paritySign * tb.w₁ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcoeff, pow_two (resonanceRoot tb paritySign imSign)]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      resonanceRoot_re, resonanceRoot_im, zero_mul, sub_zero, Complex.zero_re]
    rw [show imSign * Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) / (2 * tb.theta) *
        (imSign * Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) /
          (2 * tb.theta)) =
        (imSign * imSign) *
          (Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) *
            Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2)) /
          (4 * tb.theta ^ 2) by ring,
      him2, hms]
    field_simp [hθ.ne']; ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_im,
      resonanceRoot_re, resonanceRoot_im, zero_mul, add_zero, Complex.zero_im]
    field_simp [hθ.ne']; ring

/-- `resonanceRoot tb (-1) imSign` solves the even-parity factor (`eq620`). -/
theorem resonanceRoot_solves_even (tb : TightBindingImpurity) (imSign : ℝ) (hθ : 0 < tb.theta)
    (hΔ : (tb.v₀ - tb.w₁) ^ 2 ≤ 4 * tb.theta) (him : imSign ^ 2 = 1) :
    tbEvenFactor tb (resonanceRoot tb (-1) imSign) = 0 := by
  have h := resonanceRoot_solves_factor tb (-1) imSign hθ (by simpa [sub_eq_add_neg] using hΔ) him
  simpa [tbEvenFactor_def, sub_eq_add_neg] using h

/-- `resonanceRoot tb 1 imSign` solves the odd-parity factor (`eq630`). -/
theorem resonanceRoot_solves_odd (tb : TightBindingImpurity) (imSign : ℝ) (hθ : 0 < tb.theta)
    (hΔ : (tb.v₀ + tb.w₁) ^ 2 ≤ 4 * tb.theta) (him : imSign ^ 2 = 1) :
    tbOddFactor tb (resonanceRoot tb 1 imSign) = 0 := by
  have h := resonanceRoot_solves_factor tb 1 imSign hθ (by simpa using hΔ) him
  simpa [tbOddFactor_def] using h

/-- Imaginary part `Im K = (1 / (2 a)) log θ` (`L1074`) and `Im K < 0` when `W₁ < W` (`L1076`). -/
theorem waveNumberOfLambda_resonanceRoot_im (tb : TightBindingImpurity) (paritySign imSign : ℝ)
    (hθ : 0 < tb.theta) (hΔ : (tb.v₀ + paritySign * tb.w₁) ^ 2 ≤ 4 * tb.theta)
    (him : imSign ^ 2 = 1) :
    (waveNumberOfLambda tb (resonanceRoot tb paritySign imSign)).im =
        (1 / (2 * tb.a)) * Real.log tb.theta ∧
      (tb.W₁ < tb.W → (waveNumberOfLambda tb (resonanceRoot tb paritySign imSign)).im < 0) := by
  have hnsq := resonanceRoot_norm_sq tb paritySign imSign hθ hΔ him
  have hn : ‖resonanceRoot tb paritySign imSign‖ = Real.sqrt tb.theta⁻¹ := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnsq]
  have him_eq : (waveNumberOfLambda tb (resonanceRoot tb paritySign imSign)).im =
      (1 / (2 * tb.a)) * Real.log tb.theta := by
    rw [(waveNumberOfLambda_re_im tb _).2, hn, Real.log_sqrt (inv_nonneg.mpr hθ.le), Real.log_inv]
    field_simp [tb.ha.ne']
  refine ⟨him_eq, fun hW₁ ↦ ?_⟩
  have hw₁_pos : 0 < tb.w₁ := by rw [TightBindingImpurity.w₁_def]; exact div_pos tb.hW₁ tb.hW
  have hw₁_lt : tb.w₁ < 1 := by
    rw [TightBindingImpurity.w₁_def]; exact (div_lt_one tb.hW).mpr hW₁
  have hθ_lt : tb.theta < 1 := by
    rw [TightBindingImpurity.theta_def]
    linarith [sq_pos_of_pos hw₁_pos]
  rw [him_eq]
  exact mul_neg_of_pos_of_neg (div_pos one_pos (by linarith [tb.ha])) (Real.log_neg hθ hθ_lt)

/-- Polar representation `λ = θ^{-1/2} exp(i (Re K) a)` (`L1061`). -/
theorem resonanceRoot_eq_polar (tb : TightBindingImpurity) (paritySign imSign : ℝ)
    (hθ : 0 < tb.theta) (hΔ : (tb.v₀ + paritySign * tb.w₁) ^ 2 ≤ 4 * tb.theta)
    (him : imSign ^ 2 = 1) :
    resonanceRoot tb paritySign imSign =
      ((Real.sqrt tb.theta)⁻¹ : ℂ) *
        Complex.exp
          (Complex.I * ((waveNumberOfLambda tb (resonanceRoot tb paritySign imSign)).re : ℂ) *
            (tb.a : ℂ)) := by
  let z := resonanceRoot tb paritySign imSign
  let K := waveNumberOfLambda tb z
  have hz_ne : z ≠ 0 := by
    intro h0
    have hnsq := resonanceRoot_norm_sq tb paritySign imSign hθ hΔ him
    rw [show resonanceRoot tb paritySign imSign = z from rfl, h0, norm_zero] at hnsq
    norm_num at hnsq
    exact hθ.ne' hnsq.symm
  have him_eq := (waveNumberOfLambda_resonanceRoot_im tb paritySign imSign hθ hΔ him).1
  have hIm : -(K.im * tb.a) = Real.log (Real.sqrt tb.theta)⁻¹ := by
    change -((waveNumberOfLambda tb z).im * tb.a) = _
    rw [him_eq, Real.log_inv, Real.log_sqrt hθ.le]
    field_simp [tb.ha.ne']
  have hre_exp : Complex.exp ((-(K.im * tb.a) : ℝ) : ℂ) = ((Real.sqrt tb.theta)⁻¹ : ℂ) := by
    rw [hIm, ← Complex.ofReal_exp, Real.exp_log (inv_pos.mpr (Real.sqrt_pos.mpr hθ)),
      Complex.ofReal_inv]
  calc
    z = Complex.exp (Complex.I * K * (tb.a : ℂ)) := (exp_waveNumberOfLambda tb hz_ne).symm
    _ = Complex.exp ((-(K.im * tb.a) : ℝ) + Complex.I * (K.re : ℂ) * (tb.a : ℂ)) := by
        congr 1
        conv_lhs => rw [← Complex.re_add_im K]
        push_cast
        rw [show Complex.I * ((K.re : ℂ) + (K.im : ℂ) * Complex.I) * (tb.a : ℂ) =
          (K.im : ℂ) * (tb.a : ℂ) * Complex.I ^ 2 + Complex.I * (K.re : ℂ) * (tb.a : ℂ) by ring,
          Complex.I_sq]
        ring
    _ = Complex.exp ((-(K.im * tb.a) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (K.re : ℂ) * (tb.a : ℂ)) := Complex.exp_add _ _
    _ = ((Real.sqrt tb.theta)⁻¹ : ℂ) * Complex.exp (Complex.I * (K.re : ℂ) * (tb.a : ℂ)) := by
        rw [hre_exp]

private lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) :=
  (Real.arctan_eq_of_tan_eq (Complex.tan_arg z)
    ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hz),
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz)⟩).symm

/-- Exact quadrant-1/4 formula for `Re K` when `v₀ + paritySign * w₁ < 0` (`Re λ > 0`)
(`L1073` repaired). -/
theorem waveNumberOfLambda_resonanceRoot_re_of_neg (tb : TightBindingImpurity)
    (paritySign imSign : ℝ) (hθ : 0 < tb.theta) (hs : tb.v₀ + paritySign * tb.w₁ < 0) :
    (waveNumberOfLambda tb (resonanceRoot tb paritySign imSign)).re =
      (1 / tb.a) * Real.arctan (imSign *
        Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) /
        (-(tb.v₀ + paritySign * tb.w₁))) := by
  have hz_re : 0 < (resonanceRoot tb paritySign imSign).re := by
    rw [resonanceRoot_re]; exact div_pos (neg_pos.mpr hs) (by linarith)
  rw [(waveNumberOfLambda_re_im tb _).1, arg_eq_arctan_of_re_pos hz_re, resonanceRoot_im,
    resonanceRoot_re]
  have hs_ne : -(tb.v₀ + paritySign * tb.w₁) ≠ 0 := neg_ne_zero.mpr hs.ne
  rw [show imSign * Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) /
      (2 * tb.theta) / (-(tb.v₀ + paritySign * tb.w₁) / (2 * tb.theta)) =
      imSign * Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) /
      (-(tb.v₀ + paritySign * tb.w₁)) by field_simp [hθ.ne', hs_ne],
    one_div_mul_eq_div]

/-- Exact imaginary-axis formula for `Re K` when `v₀ + paritySign * w₁ = 0` (`Re λ = 0`)
(`L1073` repaired). -/
theorem waveNumberOfLambda_resonanceRoot_re_of_zero (tb : TightBindingImpurity)
    (paritySign imSign : ℝ) (hθ : 0 < tb.theta) (hs : tb.v₀ + paritySign * tb.w₁ = 0)
    (him : imSign = 1 ∨ imSign = -1) :
    (waveNumberOfLambda tb (resonanceRoot tb paritySign imSign)).re =
      imSign * Real.pi / (2 * tb.a) := by
  have hΔ : 0 < Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) := by
    rw [hs, zero_pow (by norm_num), sub_zero]
    exact Real.sqrt_pos.mpr (by linarith)
  have hz_re : (resonanceRoot tb paritySign imSign).re = 0 := by
    rw [resonanceRoot_re, hs, neg_zero, zero_div]
  rw [(waveNumberOfLambda_re_im tb _).1]
  rcases him with rfl | rfl
  · have hz_im : 0 < (resonanceRoot tb paritySign 1).im := by
      rw [resonanceRoot_im, one_mul]; exact div_pos hΔ (by linarith)
    rw [Complex.arg_eq_pi_div_two_iff.mpr ⟨hz_re, hz_im⟩, one_mul]
    field_simp [tb.ha.ne']
  · have hz_im : (resonanceRoot tb paritySign (-1)).im < 0 := by
      rw [resonanceRoot_im]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    rw [Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hz_re, hz_im⟩]
    field_simp [tb.ha.ne']

/-- Exact quadrant-2/3 formula for `Re K` when `0 < v₀ + paritySign * w₁` (`Re λ < 0`)
(`L1073` repaired). -/
theorem waveNumberOfLambda_resonanceRoot_re_of_pos (tb : TightBindingImpurity)
    (paritySign imSign : ℝ) (hθ : 0 < tb.theta) (hs : 0 < tb.v₀ + paritySign * tb.w₁)
    (hΔ : (tb.v₀ + paritySign * tb.w₁) ^ 2 < 4 * tb.theta) (him : imSign = 1 ∨ imSign = -1) :
    (waveNumberOfLambda tb (resonanceRoot tb paritySign imSign)).re =
      (1 / tb.a) * (imSign * Real.pi - imSign * Real.arctan
        (Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) /
          (tb.v₀ + paritySign * tb.w₁))) := by
  have hΔ_pos : 0 < Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hΔ)
  let z := resonanceRoot tb paritySign imSign
  have hneg_re : 0 < (-z).re := by
    rw [Complex.neg_re, resonanceRoot_re, neg_div, neg_neg]
    exact div_pos hs (by linarith)
  have hneg_arg : (-z).arg = Real.arctan ((-imSign) *
      Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) /
      (tb.v₀ + paritySign * tb.w₁)) := by
    rw [arg_eq_arctan_of_re_pos hneg_re, Complex.neg_im, Complex.neg_re, resonanceRoot_im,
      resonanceRoot_re]
    congr 1
    field_simp [hθ.ne', hs.ne']
  rw [(waveNumberOfLambda_re_im tb z).1]
  rcases him with rfl | rfl
  · have hz_im : 0 < z.im := by
      rw [show z.im = (resonanceRoot tb paritySign 1).im from rfl, resonanceRoot_im, one_mul]
      exact div_pos hΔ_pos (by linarith)
    have hsub := Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz_im
    rw [hneg_arg, neg_one_mul, neg_div, Real.arctan_neg] at hsub
    have harg : z.arg = Real.pi - Real.arctan
        (Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) /
          (tb.v₀ + paritySign * tb.w₁)) := by linarith
    rw [harg]; field_simp [tb.ha.ne']
  · have hz_im : z.im < 0 := by
      rw [show z.im = (resonanceRoot tb paritySign (-1)).im from rfl, resonanceRoot_im]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hadd := Complex.arg_neg_eq_arg_add_pi_of_im_neg hz_im
    rw [hneg_arg, neg_neg, one_mul] at hadd
    have harg : z.arg = Real.arctan
        (Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) /
          (tb.v₀ + paritySign * tb.w₁)) - Real.pi := by linarith
    rw [harg]; field_simp [tb.ha.ne']; ring

/-- Literal expression written at `L1073` with hardcoded `v₀ - w₁` denominator and `arctan`. -/
def literalL1073ReK (tb : TightBindingImpurity) (paritySign : ℝ) : ℝ :=
  (1 / tb.a) * Real.arctan
    (Real.sqrt (4 * tb.theta - (tb.v₀ + paritySign * tb.w₁) ^ 2) / (tb.v₀ - tb.w₁))

/-- **Erratum `L1056`**: in the complex-conjugate regime on
`TightBindingImpurity.tableOneBenchmark`, the even and odd resonant roots `resonanceRoot tb (-1) 1`
and `resonanceRoot tb 1 1` have strictly positive imaginary part `+√11 / 3`, refuting `L1056`'s
minus-only formula. -/
theorem erratum_L1056_disproof :
    let tb := TightBindingImpurity.tableOneBenchmark
    let lam₁ := resonanceRoot tb (-1) 1
    let lam₃ := resonanceRoot tb 1 1
    tbEvenFactor tb lam₁ = 0 ∧ tbOddFactor tb lam₃ = 0 ∧
      0 < lam₁.im ∧ 0 < lam₃.im ∧
      lam₁.im ≠ -Real.sqrt (4 * tb.theta - (tb.v₀ - tb.w₁) ^ 2) / (2 * tb.theta) ∧
      lam₃.im ≠ -Real.sqrt (4 * tb.theta - (tb.v₀ + tb.w₁) ^ 2) / (2 * tb.theta) := by
  dsimp only
  have he : tbEvenFactor TightBindingImpurity.tableOneBenchmark
      (resonanceRoot TightBindingImpurity.tableOneBenchmark (-1) 1) = 0 :=
    resonanceRoot_solves_even _ 1
      (by simp only [TightBindingImpurity.tableOneBenchmark_theta]; norm_num)
      (by
        simp only [TightBindingImpurity.tableOneBenchmark_v₀,
          TightBindingImpurity.tableOneBenchmark_w₁, TightBindingImpurity.tableOneBenchmark_theta]
        norm_num)
      (by norm_num)
  have ho : tbOddFactor TightBindingImpurity.tableOneBenchmark
      (resonanceRoot TightBindingImpurity.tableOneBenchmark 1 1) = 0 :=
    resonanceRoot_solves_odd _ 1
      (by simp only [TightBindingImpurity.tableOneBenchmark_theta]; norm_num)
      (by
        simp only [TightBindingImpurity.tableOneBenchmark_v₀,
          TightBindingImpurity.tableOneBenchmark_w₁, TightBindingImpurity.tableOneBenchmark_theta]
        norm_num)
      (by norm_num)
  have him1 : 0 < (resonanceRoot TightBindingImpurity.tableOneBenchmark (-1) 1).im := by
    simp only [resonanceRoot_im, TightBindingImpurity.tableOneBenchmark_v₀,
      TightBindingImpurity.tableOneBenchmark_w₁, TightBindingImpurity.tableOneBenchmark_theta]
    norm_num
  have him3 : 0 < (resonanceRoot TightBindingImpurity.tableOneBenchmark 1 1).im := by
    simp only [resonanceRoot_im, TightBindingImpurity.tableOneBenchmark_v₀,
      TightBindingImpurity.tableOneBenchmark_w₁, TightBindingImpurity.tableOneBenchmark_theta]
    norm_num
  refine ⟨he, ho, him1, him3, ?_, ?_⟩
  · intro h
    simp only [resonanceRoot_im, TightBindingImpurity.tableOneBenchmark_v₀,
      TightBindingImpurity.tableOneBenchmark_w₁, TightBindingImpurity.tableOneBenchmark_theta] at h
    norm_num at h
    have hpos : (0 : ℝ) < Real.sqrt 11 / Real.sqrt 4 := by positivity
    linarith
  · intro h
    simp only [resonanceRoot_im, TightBindingImpurity.tableOneBenchmark_v₀,
      TightBindingImpurity.tableOneBenchmark_w₁, TightBindingImpurity.tableOneBenchmark_theta,
      one_mul] at h
    norm_num at h
    have hpos : (0 : ℝ) < Real.sqrt 11 / Real.sqrt 4 := by positivity
    linarith

/-- **Erratum `L1073`**: on `tableOneConfig` (`W = 1, W₁ = 1/2, V₀ = 0, a = 1`), literal `L1073`
returns `-arctan √11 < 0` on both branches, refuting `Re K₁ = arctan √11 > 0` (`L1056` sign
omission) and `Re K₃ = π - arctan √11 > π / 2` (both hardcoded `v₀ - w₁` denominator and
`arctan` range `(-π / 2, π / 2)`). -/
theorem erratum_L1073_disproof :
    let tb := tableOneConfig
    let lam₁ := resonanceRoot tb (-1) 1
    let lam₃ := resonanceRoot tb 1 1
    (waveNumberOfLambda tb lam₁).re = Real.arctan (Real.sqrt 11) ∧
      literalL1073ReK tb (-1) = -Real.arctan (Real.sqrt 11) ∧
      (waveNumberOfLambda tb lam₁).re ≠ literalL1073ReK tb (-1) ∧
      (waveNumberOfLambda tb lam₃).re = Real.pi - Real.arctan (Real.sqrt 11) ∧
      Real.pi / 2 < (waveNumberOfLambda tb lam₃).re ∧
      literalL1073ReK tb 1 < Real.pi / 2 ∧
      (1 / tb.a) * Real.arctan (Real.sqrt (4 * tb.theta - (tb.v₀ + tb.w₁) ^ 2) /
        (tb.v₀ + tb.w₁)) < Real.pi / 2 := by
  dsimp only
  have hs11 : Real.sqrt (4 * tableOneConfig.theta -
      (tableOneConfig.v₀ + (-1 : ℝ) * tableOneConfig.w₁) ^ 2) /
      (-(tableOneConfig.v₀ + (-1 : ℝ) * tableOneConfig.w₁)) = Real.sqrt 11 := by
    simp only [tableOneConfig_v₀, tableOneConfig_w₁, tableOneConfig_theta]
    rw [show (4 : ℝ) * (3 / 4) - (0 + -1 * (1 / 2)) ^ 2 = 11 * (1 / 2) ^ 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hs11' : Real.sqrt (4 * tableOneConfig.theta -
      (tableOneConfig.v₀ + (1 : ℝ) * tableOneConfig.w₁) ^ 2) /
      (tableOneConfig.v₀ + (1 : ℝ) * tableOneConfig.w₁) = Real.sqrt 11 := by
    simp only [tableOneConfig_v₀, tableOneConfig_w₁, tableOneConfig_theta]
    rw [show (4 : ℝ) * (3 / 4) - (0 + 1 * (1 / 2)) ^ 2 = 11 * (1 / 2) ^ 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hk1 : (waveNumberOfLambda tableOneConfig (resonanceRoot tableOneConfig (-1) 1)).re =
      Real.arctan (Real.sqrt 11) := by
    rw [waveNumberOfLambda_resonanceRoot_re_of_neg _ (-1) 1 (by simp) (by simp), one_mul, hs11]
    simp
  have hlit1 : literalL1073ReK tableOneConfig (-1) = -Real.arctan (Real.sqrt 11) := by
    simp only [literalL1073ReK, tableOneConfig_a, tableOneConfig_theta, tableOneConfig_v₀,
      tableOneConfig_w₁]
    rw [show (4 * (3 / 4) - (0 + (-1 : ℝ) * (1 / 2)) ^ 2 : ℝ) = 11 * (1 / 2) ^ 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
      show Real.sqrt 11 * (1 / 2) / (0 - 1 / 2) = -Real.sqrt 11 by ring, Real.arctan_neg]
    ring
  have hne1 : (waveNumberOfLambda tableOneConfig (resonanceRoot tableOneConfig (-1) 1)).re ≠
      literalL1073ReK tableOneConfig (-1) := by
    rw [hk1, hlit1]
    have hpos : 0 < Real.arctan (Real.sqrt 11) := by
      rw [← Real.arctan_zero]
      exact Real.arctan_strictMono (Real.sqrt_pos.mpr (by norm_num))
    linarith
  have hk3 : (waveNumberOfLambda tableOneConfig (resonanceRoot tableOneConfig 1 1)).re =
      Real.pi - Real.arctan (Real.sqrt 11) := by
    rw [waveNumberOfLambda_resonanceRoot_re_of_pos _ 1 1 (by simp) (by simp) (by simp; norm_num)
      (Or.inl rfl), hs11']
    simp
  have hpi3 : Real.pi / 2 <
      (waveNumberOfLambda tableOneConfig (resonanceRoot tableOneConfig 1 1)).re := by
    rw [hk3]; linarith [Real.arctan_lt_pi_div_two (Real.sqrt 11)]
  have hlit3 : literalL1073ReK tableOneConfig 1 < Real.pi / 2 := by
    simp only [literalL1073ReK, tableOneConfig_a, one_div, inv_one, one_mul]
    exact Real.arctan_lt_pi_div_two _
  have hcor3 : (1 / tableOneConfig.a) * Real.arctan
      (Real.sqrt (4 * tableOneConfig.theta - (tableOneConfig.v₀ + tableOneConfig.w₁) ^ 2) /
        (tableOneConfig.v₀ + tableOneConfig.w₁)) < Real.pi / 2 := by
    simp only [tableOneConfig_a, one_div, inv_one, one_mul]
    exact Real.arctan_lt_pi_div_two _
  exact ⟨hk1, hlit1, hne1, hk3, hpi3, hlit3, hcor3⟩

/-- `a`-scaled `L1073` check directly on `TightBindingImpurity.tableOneBenchmark`. -/
theorem erratum_L1073_tableOneBenchmark_re :
    let tb := TightBindingImpurity.tableOneBenchmark
    let lam₁ := resonanceRoot tb (-1) 1
    let lam₃ := resonanceRoot tb 1 1
    (waveNumberOfLambda tb lam₁).re = (1 / tb.a) * Real.arctan (Real.sqrt 11) ∧
      literalL1073ReK tb (-1) = -(1 / tb.a) * Real.arctan (Real.sqrt 11) ∧
      (waveNumberOfLambda tb lam₁).re ≠ literalL1073ReK tb (-1) ∧
      (waveNumberOfLambda tb lam₃).re =
        (1 / tb.a) * (Real.pi - Real.arctan (Real.sqrt 11)) := by
  dsimp only
  have hs11 : Real.sqrt (4 * TightBindingImpurity.tableOneBenchmark.theta -
      (TightBindingImpurity.tableOneBenchmark.v₀ +
        (-1 : ℝ) * TightBindingImpurity.tableOneBenchmark.w₁) ^ 2) /
      (-(TightBindingImpurity.tableOneBenchmark.v₀ +
        (-1 : ℝ) * TightBindingImpurity.tableOneBenchmark.w₁)) = Real.sqrt 11 := by
    simp only [TightBindingImpurity.tableOneBenchmark_v₀,
      TightBindingImpurity.tableOneBenchmark_w₁, TightBindingImpurity.tableOneBenchmark_theta]
    rw [show (4 : ℝ) * (3 / 4) - (0 + -1 * (1 / 2)) ^ 2 = 11 * (1 / 2) ^ 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hs11' : Real.sqrt (4 * TightBindingImpurity.tableOneBenchmark.theta -
      (TightBindingImpurity.tableOneBenchmark.v₀ +
        (1 : ℝ) * TightBindingImpurity.tableOneBenchmark.w₁) ^ 2) /
      (TightBindingImpurity.tableOneBenchmark.v₀ +
        (1 : ℝ) * TightBindingImpurity.tableOneBenchmark.w₁) = Real.sqrt 11 := by
    simp only [TightBindingImpurity.tableOneBenchmark_v₀,
      TightBindingImpurity.tableOneBenchmark_w₁, TightBindingImpurity.tableOneBenchmark_theta]
    rw [show (4 : ℝ) * (3 / 4) - (0 + 1 * (1 / 2)) ^ 2 = 11 * (1 / 2) ^ 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hk1 : (waveNumberOfLambda TightBindingImpurity.tableOneBenchmark
      (resonanceRoot TightBindingImpurity.tableOneBenchmark (-1) 1)).re =
      (1 / TightBindingImpurity.tableOneBenchmark.a) * Real.arctan (Real.sqrt 11) := by
    rw [waveNumberOfLambda_resonanceRoot_re_of_neg _ (-1) 1
      (by simp only [TightBindingImpurity.tableOneBenchmark_theta]; norm_num)
      (by
        simp only [TightBindingImpurity.tableOneBenchmark_v₀,
          TightBindingImpurity.tableOneBenchmark_w₁]
        norm_num),
      one_mul, hs11]
  have hlit1 : literalL1073ReK TightBindingImpurity.tableOneBenchmark (-1) =
      -(1 / TightBindingImpurity.tableOneBenchmark.a) * Real.arctan (Real.sqrt 11) := by
    simp only [literalL1073ReK, TightBindingImpurity.tableOneBenchmark_theta,
      TightBindingImpurity.tableOneBenchmark_v₀, TightBindingImpurity.tableOneBenchmark_w₁]
    rw [show (4 * (3 / 4) - (0 + -1 * (1 / 2)) ^ 2 : ℝ) = 11 * (1 / 2) ^ 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
      show Real.sqrt 11 * (1 / 2) / (0 - 1 / 2) = -Real.sqrt 11 by ring,
      Real.arctan_neg, mul_neg, neg_mul]
  have hne1 : (waveNumberOfLambda TightBindingImpurity.tableOneBenchmark
      (resonanceRoot TightBindingImpurity.tableOneBenchmark (-1) 1)).re ≠
      literalL1073ReK TightBindingImpurity.tableOneBenchmark (-1) := by
    rw [hk1, hlit1]
    have hpos : 0 < (1 / TightBindingImpurity.tableOneBenchmark.a) *
        Real.arctan (Real.sqrt 11) := by
      refine mul_pos (div_pos one_pos TightBindingImpurity.tableOneBenchmark.ha) ?_
      rw [← Real.arctan_zero]
      exact Real.arctan_strictMono (Real.sqrt_pos.mpr (by norm_num))
    linarith
  have hk3 : (waveNumberOfLambda TightBindingImpurity.tableOneBenchmark
      (resonanceRoot TightBindingImpurity.tableOneBenchmark 1 1)).re =
      (1 / TightBindingImpurity.tableOneBenchmark.a) *
        (Real.pi - Real.arctan (Real.sqrt 11)) := by
    rw [waveNumberOfLambda_resonanceRoot_re_of_pos _ 1 1
      (by simp only [TightBindingImpurity.tableOneBenchmark_theta]; norm_num)
      (by
        simp only [TightBindingImpurity.tableOneBenchmark_v₀,
          TightBindingImpurity.tableOneBenchmark_w₁]
        norm_num)
      (by
        simp only [TightBindingImpurity.tableOneBenchmark_v₀,
          TightBindingImpurity.tableOneBenchmark_w₁, TightBindingImpurity.tableOneBenchmark_theta]
        norm_num)
      (Or.inl rfl), hs11']
    simp only [one_mul]
  exact ⟨hk1, hlit1, hne1, hk3⟩

/-- Sheet norm `‖exp(i K a)‖ = exp(-Im K · a)` classifying bound (`‖λ‖ < 1`), scattering
(`‖λ‖ = 1`), and second-sheet (`‖λ‖ > 1`) states (`fig12`). -/
theorem norm_exp_I_mul_a (tb : TightBindingImpurity) (K : ℂ) :
    ‖Complex.exp (Complex.I * K * (tb.a : ℂ))‖ = Real.exp (-K.im * tb.a) ∧
      (0 < K.im ↔ ‖Complex.exp (Complex.I * K * (tb.a : ℂ))‖ < 1) ∧
      (K.im = 0 ↔ ‖Complex.exp (Complex.I * K * (tb.a : ℂ))‖ = 1) ∧
      (K.im < 0 ↔ 1 < ‖Complex.exp (Complex.I * K * (tb.a : ℂ))‖) := by
  have hnorm : ‖Complex.exp (Complex.I * K * (tb.a : ℂ))‖ = Real.exp (-K.im * tb.a) := by
    rw [Complex.norm_exp]
    simp [mul_assoc]
  refine ⟨hnorm, ?_, ?_, ?_⟩
  · rw [hnorm, Real.exp_lt_one_iff, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_right tb.ha]
  · rw [hnorm, Real.exp_eq_one_iff, neg_mul, neg_eq_zero, mul_eq_zero]
    simp [tb.ha.ne']
  · rw [hnorm, Real.one_lt_exp_iff, neg_mul, neg_pos]
    constructor <;> intro h <;> nlinarith [tb.ha]

/-- Real and imaginary parts of `E(λ) = -W (λ + λ⁻¹)` (`fig12(b)`). -/
theorem energyOfLambda_re_im (tb : TightBindingImpurity) {lam : ℂ} (hlam : lam ≠ 0) :
    (tb.energyOfLambda lam).re = -tb.W * lam.re * (1 + 1 / ‖lam‖ ^ 2) ∧
      (tb.energyOfLambda lam).im = -tb.W * lam.im * (‖lam‖ ^ 2 - 1) / ‖lam‖ ^ 2 := by
  have hnsq : ‖lam‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hlam)
  rw [TightBindingImpurity.energyOfLambda_apply, Complex.inv_def, Complex.sq_norm,
    Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
  constructor <;> (field_simp [hnsq]; ring)

/-- On the second Riemann sheet (`1 < ‖λ‖`), `Im E < 0 ↔ Im λ > 0` (resonant poles in the lower
half `E`-plane) and `Im E > 0 ↔ Im λ < 0` (anti-resonant poles in the upper half `E`-plane)
(`fig12(b)`). -/
theorem energyOfLambda_secondSheet_im (tb : TightBindingImpurity) {lam : ℂ} (hlam : 1 < ‖lam‖) :
    ((tb.energyOfLambda lam).im < 0 ↔ 0 < lam.im) ∧
      (0 < (tb.energyOfLambda lam).im ↔ lam.im < 0) := by
  have hne : lam ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hnsq_pos : 0 < ‖lam‖ ^ 2 := sq_pos_of_pos (by linarith)
  have hsub_pos : 0 < ‖lam‖ ^ 2 - 1 := by nlinarith
  rw [(energyOfLambda_re_im tb hne).2]
  have hpos : 0 < tb.W * (‖lam‖ ^ 2 - 1) / ‖lam‖ ^ 2 :=
    div_pos (mul_pos tb.hW hsub_pos) hnsq_pos
  have heq : -tb.W * lam.im * (‖lam‖ ^ 2 - 1) / ‖lam‖ ^ 2 =
      -(tb.W * (‖lam‖ ^ 2 - 1) / ‖lam‖ ^ 2 * lam.im) := by ring
  rw [heq, neg_lt_zero, neg_pos]
  exact ⟨mul_pos_iff_of_pos_left hpos, ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hpos h⟩⟩

/-- Real-`λ` bound and anti-bound energies lie outside the scattering band `[-2W, 2W]`
(`fig12(b)`). -/
theorem energyOfLambda_real_axis (tb : TightBindingImpurity) {lam : ℂ} (hlam : lam ≠ 0)
    (him : lam.im = 0) :
    (tb.energyOfLambda lam).im = 0 ∧
      (0 < lam.re ∧ lam ≠ 1 → (tb.energyOfLambda lam).re < -2 * tb.W) ∧
      (lam.re < 0 ∧ lam ≠ -1 → 2 * tb.W < (tb.energyOfLambda lam).re) := by
  have hnsq : ‖lam‖ ^ 2 = lam.re ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, him, mul_zero, add_zero, sq]
  obtain ⟨hre, himE⟩ := energyOfLambda_re_im tb hlam
  rw [him, mul_zero, zero_mul, zero_div] at himE
  refine ⟨himE, ?_, ?_⟩
  · rintro ⟨hpos, hne1⟩
    have hre_ne1 : lam.re ≠ 1 := fun h ↦ hne1 (Complex.ext h him)
    have hsq_pos : 0 < (lam.re - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hre_ne1)
    rw [hre, hnsq]
    have hgt : 2 < lam.re * (1 + 1 / lam.re ^ 2) := by
      have : lam.re * (1 + 1 / lam.re ^ 2) - 2 = (lam.re - 1) ^ 2 / lam.re := by
        field_simp [hpos.ne']; ring
      linarith [div_pos hsq_pos hpos]
    nlinarith [tb.hW]
  · rintro ⟨hneg, hnem1⟩
    have hre_nem1 : lam.re ≠ -1 := fun h ↦ hnem1 (Complex.ext h (by simpa using him))
    have hsq_pos : 0 < (lam.re + 1) ^ 2 := sq_pos_of_ne_zero (by intro h; apply hre_nem1; linarith)
    rw [hre, hnsq]
    have hlt : lam.re * (1 + 1 / lam.re ^ 2) < -2 := by
      have hdiv : lam.re * (1 / lam.re ^ 2) = 1 / lam.re := by
        rw [sq, one_div, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hneg.ne, one_mul, one_div]
      have : lam.re * (1 + 1 / lam.re ^ 2) + 2 = (lam.re + 1) ^ 2 / lam.re := by
        rw [mul_add, mul_one, hdiv]; field_simp [hneg.ne]; ring
      linarith [div_neg_of_pos_of_neg hsq_pos hneg]
    nlinarith [tb.hW]

/-- Table 1 root `λ₁ = (1 + i √11) / 3` (`tab1`, row 1). -/
def tableOneLam₁ : ℂ := ⟨1 / 3, Real.sqrt 11 / 3⟩

/-- Table 1 root `λ₂ = (1 - i √11) / 3` (`tab1`, row 2). -/
def tableOneLam₂ : ℂ := ⟨1 / 3, -Real.sqrt 11 / 3⟩

/-- Table 1 root `λ₃ = (-1 + i √11) / 3` (`tab1`, row 3). -/
def tableOneLam₃ : ℂ := ⟨-(1 / 3), Real.sqrt 11 / 3⟩

/-- Table 1 root `λ₄ = (-1 - i √11) / 3` (`tab1`, row 4). -/
def tableOneLam₄ : ℂ := ⟨-(1 / 3), -Real.sqrt 11 / 3⟩

/-- Table 1 energy `E₁ = (-7 - i √11) / 12` (`tab1`, row 1). -/
def tableOneEnergy₁ : ℂ := ⟨-(7 / 12), -Real.sqrt 11 / 12⟩

/-- Table 1 energy `E₂ = (-7 + i √11) / 12` (`tab1`, row 2). -/
def tableOneEnergy₂ : ℂ := ⟨-(7 / 12), Real.sqrt 11 / 12⟩

/-- Table 1 energy `E₃ = (+7 - i √11) / 12` (`tab1`, row 3). -/
def tableOneEnergy₃ : ℂ := ⟨7 / 12, -Real.sqrt 11 / 12⟩

/-- Table 1 energy `E₄ = (+7 + i √11) / 12` (`tab1`, row 4). -/
def tableOneEnergy₄ : ℂ := ⟨7 / 12, Real.sqrt 11 / 12⟩

private lemma tableOne_dimless_of_params (tb : TightBindingImpurity) (hW : tb.W = 1)
    (hW₁ : tb.W₁ = 1 / 2) (hV₀ : tb.V₀ = 0) :
    tb.w₁ = 1 / 2 ∧ tb.v₀ = 0 ∧ tb.theta = 3 / 4 := by
  have hw₁ : tb.w₁ = 1 / 2 := by simp [TightBindingImpurity.w₁_def, hW, hW₁]
  have hv₀ : tb.v₀ = 0 := by simp [TightBindingImpurity.v₀_def, hW, hV₀]
  have hθ : tb.theta = 3 / 4 := by simp [TightBindingImpurity.theta_def, hw₁]; norm_num
  exact ⟨hw₁, hv₀, hθ⟩

private lemma tableOne_sqrt11_of {tb : TightBindingImpurity} (hv₀ : tb.v₀ = 0)
    (hw₁ : tb.w₁ = 1 / 2) (hθ : tb.theta = 3 / 4) :
    Real.sqrt (4 * tb.theta - (tb.v₀ + (-1 : ℝ) * tb.w₁) ^ 2) = Real.sqrt 11 / 2 ∧
      Real.sqrt (4 * tb.theta - (tb.v₀ + (1 : ℝ) * tb.w₁) ^ 2) = Real.sqrt 11 / 2 := by
  rw [hv₀, hw₁, hθ]
  have h1 : (4 * (3 / 4) - (0 + -1 * (1 / 2)) ^ 2 : ℝ) = 11 * (1 / 2) ^ 2 := by norm_num
  have h2 : (4 * (3 / 4) - (0 + 1 * (1 / 2)) ^ 2 : ℝ) = 11 * (1 / 2) ^ 2 := by norm_num
  constructor
  · rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  · rw [h2, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring

private lemma tableOne_normSq (lam : ℂ) (hre : lam.re = 1 / 3 ∨ lam.re = -(1 / 3))
    (him : lam.im = Real.sqrt 11 / 3 ∨ lam.im = -Real.sqrt 11 / 3) :
    Complex.normSq lam = 4 / 3 := by
  rw [Complex.normSq_apply]
  have h11 : Real.sqrt 11 * Real.sqrt 11 = 11 := Real.mul_self_sqrt (by norm_num)
  rcases hre with hr | hr <;> rcases him with hi | hi <;> rw [hr, hi]
  · ring_nf; rw [show (Real.sqrt 11) ^ 2 = 11 by rw [sq, h11]]; norm_num
  · ring_nf; rw [show (Real.sqrt 11) ^ 2 = 11 by rw [sq, h11]]; norm_num
  · ring_nf; rw [show (Real.sqrt 11) ^ 2 = 11 by rw [sq, h11]]; norm_num
  · ring_nf; rw [show (Real.sqrt 11) ^ 2 = 11 by rw [sq, h11]]; norm_num

/-- All four Table 1 eigenvalues `λ₁..λ₄` match `resonanceRoot` and solve `eq620`/`eq630` with
`‖λ‖² = 4 / 3` directly on `TightBindingImpurity.tableOneBenchmark`. -/
theorem tableOneBenchmark_roots_tab1 :
    let tb := TightBindingImpurity.tableOneBenchmark
    (tableOneLam₁ = resonanceRoot tb (-1) 1 ∧ tbEvenFactor tb tableOneLam₁ = 0 ∧
        ‖tableOneLam₁‖ ^ 2 = 4 / 3) ∧
      (tableOneLam₂ = resonanceRoot tb (-1) (-1) ∧ tbEvenFactor tb tableOneLam₂ = 0 ∧
        ‖tableOneLam₂‖ ^ 2 = 4 / 3) ∧
      (tableOneLam₃ = resonanceRoot tb 1 1 ∧ tbOddFactor tb tableOneLam₃ = 0 ∧
        ‖tableOneLam₃‖ ^ 2 = 4 / 3) ∧
      (tableOneLam₄ = resonanceRoot tb 1 (-1) ∧ tbOddFactor tb tableOneLam₄ = 0 ∧
        ‖tableOneLam₄‖ ^ 2 = 4 / 3) := by
  dsimp only
  have hs := tableOne_sqrt11_of TightBindingImpurity.tableOneBenchmark_v₀
    TightBindingImpurity.tableOneBenchmark_w₁ TightBindingImpurity.tableOneBenchmark_theta
  have h1 : tableOneLam₁ = resonanceRoot TightBindingImpurity.tableOneBenchmark (-1) 1 := by
    apply Complex.ext
    · simp [tableOneLam₁, resonanceRoot, TightBindingImpurity.tableOneBenchmark_v₀,
        TightBindingImpurity.tableOneBenchmark_w₁, TightBindingImpurity.tableOneBenchmark_theta]
      norm_num
    · simp only [tableOneLam₁, resonanceRoot_im]
      rw [hs.1, TightBindingImpurity.tableOneBenchmark_theta]
      ring
  have h2 : tableOneLam₂ = resonanceRoot TightBindingImpurity.tableOneBenchmark (-1) (-1) := by
    apply Complex.ext
    · simp [tableOneLam₂, resonanceRoot, TightBindingImpurity.tableOneBenchmark_v₀,
        TightBindingImpurity.tableOneBenchmark_w₁, TightBindingImpurity.tableOneBenchmark_theta]
      norm_num
    · simp only [tableOneLam₂, resonanceRoot_im]
      rw [hs.1, TightBindingImpurity.tableOneBenchmark_theta]
      ring
  have h3 : tableOneLam₃ = resonanceRoot TightBindingImpurity.tableOneBenchmark 1 1 := by
    apply Complex.ext
    · simp [tableOneLam₃, resonanceRoot, TightBindingImpurity.tableOneBenchmark_v₀,
        TightBindingImpurity.tableOneBenchmark_w₁, TightBindingImpurity.tableOneBenchmark_theta]
      norm_num
    · simp only [tableOneLam₃, resonanceRoot_im]
      rw [hs.2, TightBindingImpurity.tableOneBenchmark_theta]
      ring
  have h4 : tableOneLam₄ = resonanceRoot TightBindingImpurity.tableOneBenchmark 1 (-1) := by
    apply Complex.ext
    · simp [tableOneLam₄, resonanceRoot, TightBindingImpurity.tableOneBenchmark_v₀,
        TightBindingImpurity.tableOneBenchmark_w₁, TightBindingImpurity.tableOneBenchmark_theta]
      norm_num
    · simp only [tableOneLam₄, resonanceRoot_im]
      rw [hs.2, TightBindingImpurity.tableOneBenchmark_theta]
      ring
  have hθ : 0 < TightBindingImpurity.tableOneBenchmark.theta := by
    rw [TightBindingImpurity.tableOneBenchmark_theta]; norm_num
  have hΔe : (TightBindingImpurity.tableOneBenchmark.v₀ -
      TightBindingImpurity.tableOneBenchmark.w₁) ^ 2 ≤
      4 * TightBindingImpurity.tableOneBenchmark.theta := by
    rw [TightBindingImpurity.tableOneBenchmark_v₀, TightBindingImpurity.tableOneBenchmark_w₁,
      TightBindingImpurity.tableOneBenchmark_theta]
    norm_num
  have hΔo : (TightBindingImpurity.tableOneBenchmark.v₀ +
      TightBindingImpurity.tableOneBenchmark.w₁) ^ 2 ≤
      4 * TightBindingImpurity.tableOneBenchmark.theta := by
    rw [TightBindingImpurity.tableOneBenchmark_v₀, TightBindingImpurity.tableOneBenchmark_w₁,
      TightBindingImpurity.tableOneBenchmark_theta]
    norm_num
  refine ⟨⟨h1, h1 ▸ resonanceRoot_solves_even _ 1 hθ hΔe (by norm_num), ?_⟩,
    ⟨h2, h2 ▸ resonanceRoot_solves_even _ (-1) hθ hΔe (by norm_num), ?_⟩,
    ⟨h3, h3 ▸ resonanceRoot_solves_odd _ 1 hθ hΔo (by norm_num), ?_⟩,
    ⟨h4, h4 ▸ resonanceRoot_solves_odd _ (-1) hθ hΔo (by norm_num), ?_⟩⟩
  · rw [Complex.sq_norm]; exact tableOne_normSq tableOneLam₁ (Or.inl rfl) (Or.inl rfl)
  · rw [Complex.sq_norm]; exact tableOne_normSq tableOneLam₂ (Or.inl rfl) (Or.inr rfl)
  · rw [Complex.sq_norm]; exact tableOne_normSq tableOneLam₃ (Or.inr rfl) (Or.inl rfl)
  · rw [Complex.sq_norm]; exact tableOne_normSq tableOneLam₄ (Or.inr rfl) (Or.inr rfl)

/-- Parametric **Table 1, Row 1** (`tab1`) for any `tb` with `W = 1, W₁ = 1 / 2, V₀ = 0, a = 1`. -/
theorem tableOneRow1_of_params (tb : TightBindingImpurity) (hW : tb.W = 1) (hW₁ : tb.W₁ = 1 / 2)
    (hV₀ : tb.V₀ = 0) (ha : tb.a = 1) :
    let lam := tableOneLam₁
    let E := tableOneEnergy₁
    let K := waveNumberOfLambda tb lam
    lam = resonanceRoot tb (-1) 1 ∧
      tbEvenFactor tb lam = 0 ∧
      tb.energyOfLambda lam = E ∧
      tb.effectiveMatrix lam *ᵥ ![1, 1] = E • ![1, 1] ∧
      ‖lam‖ ^ 2 = 4 / 3 ∧
      K.re = Real.arctan (Real.sqrt 11) ∧
      Real.pi / 3 < K.re ∧ K.re < Real.pi / 2 ∧
      K.im = (1 / 2) * Real.log (3 / 4) ∧ K.im < 0 := by
  dsimp only
  obtain ⟨hw₁, hv₀, hθ⟩ := tableOne_dimless_of_params tb hW hW₁ hV₀
  have hs := tableOne_sqrt11_of hv₀ hw₁ hθ
  have hlam : tableOneLam₁ = resonanceRoot tb (-1) 1 := by
    apply Complex.ext
    · simp [tableOneLam₁, resonanceRoot, hv₀, hw₁, hθ]; norm_num
    · simp only [tableOneLam₁, resonanceRoot_im]; rw [hs.1, hθ]; ring
  have hE : tb.energyOfLambda tableOneLam₁ = tableOneEnergy₁ := by
    have hns := tableOne_normSq tableOneLam₁ (Or.inl rfl) (Or.inl rfl)
    rw [TightBindingImpurity.energyOfLambda_apply, Complex.inv_def, hns]
    apply Complex.ext <;> simp [tableOneLam₁, tableOneEnergy₁, hW] <;> ring
  have heven : tbEvenFactor tb tableOneLam₁ = 0 := by
    rw [hlam]
    exact resonanceRoot_solves_even _ 1 (by linarith) (by rw [hv₀, hw₁, hθ]; norm_num) (by norm_num)
  have hne : tableOneLam₁ ≠ 0 := by intro h; simpa [tableOneLam₁] using congrArg Complex.re h
  have heff : tb.effectiveMatrix tableOneLam₁ *ᵥ ![1, 1] = tableOneEnergy₁ • ![1, 1] := by
    rw [← hE]; exact (effectiveMatrix_even_iff _ 1 tableOneLam₁ hne one_ne_zero).mpr heven
  have hnorm : ‖tableOneLam₁‖ ^ 2 = 4 / 3 := by
    rw [Complex.sq_norm]; exact tableOne_normSq tableOneLam₁ (Or.inl rfl) (Or.inl rfl)
  have hk_re : (waveNumberOfLambda tb tableOneLam₁).re = Real.arctan (Real.sqrt 11) := by
    rw [hlam, waveNumberOfLambda_resonanceRoot_re_of_neg _ (-1) 1 (by linarith)
      (by rw [hv₀, hw₁]; norm_num), one_mul, hs.1, ha, hv₀, hw₁]
    norm_num; ring
  have hk_im : (waveNumberOfLambda tb tableOneLam₁).im = (1 / 2) * Real.log (3 / 4) ∧
      (waveNumberOfLambda tb tableOneLam₁).im < 0 := by
    rw [hlam]
    have hm := waveNumberOfLambda_resonanceRoot_im tb (-1) 1 (by linarith)
      (by rw [hv₀, hw₁, hθ]; norm_num) (by norm_num)
    refine ⟨?_, hm.2 (by rw [hW, hW₁]; norm_num)⟩
    rw [hm.1, ha, hθ]; norm_num
  have h3lt11 : Real.sqrt 3 < Real.sqrt 11 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hlam, heven, hE, heff, hnorm, hk_re, ?_, ?_, hk_im.1, hk_im.2⟩
  · rw [hk_re, ← Real.arctan_sqrt_three]; exact Real.arctan_strictMono h3lt11
  · rw [hk_re]; exact Real.arctan_lt_pi_div_two _

/-- Parametric **Table 1, Row 2** (`tab1`) for any `tb` with `W = 1, W₁ = 1 / 2, V₀ = 0, a = 1`. -/
theorem tableOneRow2_of_params (tb : TightBindingImpurity) (hW : tb.W = 1) (hW₁ : tb.W₁ = 1 / 2)
    (hV₀ : tb.V₀ = 0) (ha : tb.a = 1) :
    let lam := tableOneLam₂
    let E := tableOneEnergy₂
    let K := waveNumberOfLambda tb lam
    lam = resonanceRoot tb (-1) (-1) ∧
      tbEvenFactor tb lam = 0 ∧
      tb.energyOfLambda lam = E ∧
      tb.effectiveMatrix lam *ᵥ ![1, 1] = E • ![1, 1] ∧
      ‖lam‖ ^ 2 = 4 / 3 ∧
      K.re = -Real.arctan (Real.sqrt 11) ∧
      -(Real.pi / 2) < K.re ∧ K.re < -(Real.pi / 3) ∧
      K.im = (1 / 2) * Real.log (3 / 4) ∧ K.im < 0 := by
  dsimp only
  obtain ⟨hw₁, hv₀, hθ⟩ := tableOne_dimless_of_params tb hW hW₁ hV₀
  have hs := tableOne_sqrt11_of hv₀ hw₁ hθ
  have hlam : tableOneLam₂ = resonanceRoot tb (-1) (-1) := by
    apply Complex.ext
    · simp [tableOneLam₂, resonanceRoot, hv₀, hw₁, hθ]; norm_num
    · simp only [tableOneLam₂, resonanceRoot_im]; rw [hs.1, hθ]; ring
  have hE : tb.energyOfLambda tableOneLam₂ = tableOneEnergy₂ := by
    have hns := tableOne_normSq tableOneLam₂ (Or.inl rfl) (Or.inr rfl)
    rw [TightBindingImpurity.energyOfLambda_apply, Complex.inv_def, hns]
    apply Complex.ext <;> simp [tableOneLam₂, tableOneEnergy₂, hW] <;> ring
  have heven : tbEvenFactor tb tableOneLam₂ = 0 := by
    rw [hlam]
    exact resonanceRoot_solves_even _ (-1) (by linarith) (by rw [hv₀, hw₁, hθ]; norm_num)
      (by norm_num)
  have hne : tableOneLam₂ ≠ 0 := by intro h; simpa [tableOneLam₂] using congrArg Complex.re h
  have heff : tb.effectiveMatrix tableOneLam₂ *ᵥ ![1, 1] = tableOneEnergy₂ • ![1, 1] := by
    rw [← hE]; exact (effectiveMatrix_even_iff _ 1 tableOneLam₂ hne one_ne_zero).mpr heven
  have hnorm : ‖tableOneLam₂‖ ^ 2 = 4 / 3 := by
    rw [Complex.sq_norm]; exact tableOne_normSq tableOneLam₂ (Or.inl rfl) (Or.inr rfl)
  have hk_re : (waveNumberOfLambda tb tableOneLam₂).re = -Real.arctan (Real.sqrt 11) := by
    rw [hlam, waveNumberOfLambda_resonanceRoot_re_of_neg _ (-1) (-1) (by linarith)
      (by rw [hv₀, hw₁]; norm_num), hs.1, ha, hv₀, hw₁]
    rw [show (-1 : ℝ) * (Real.sqrt 11 / 2) / -(0 + -1 * (1 / 2)) = -Real.sqrt 11 by ring,
      Real.arctan_neg]
    ring
  have hk_im : (waveNumberOfLambda tb tableOneLam₂).im = (1 / 2) * Real.log (3 / 4) ∧
      (waveNumberOfLambda tb tableOneLam₂).im < 0 := by
    rw [hlam]
    have hm := waveNumberOfLambda_resonanceRoot_im tb (-1) (-1) (by linarith)
      (by rw [hv₀, hw₁, hθ]; norm_num) (by norm_num)
    refine ⟨?_, hm.2 (by rw [hW, hW₁]; norm_num)⟩
    rw [hm.1, ha, hθ]; norm_num
  have h3lt11 : Real.sqrt 3 < Real.sqrt 11 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hlam, heven, hE, heff, hnorm, hk_re, ?_, ?_, hk_im.1, hk_im.2⟩
  · rw [hk_re]; linarith [Real.arctan_lt_pi_div_two (Real.sqrt 11)]
  · rw [hk_re, ← Real.arctan_sqrt_three]; linarith [Real.arctan_strictMono h3lt11]

/-- Parametric **Table 1, Row 3** (`tab1`) for any `tb` with `W = 1, W₁ = 1 / 2, V₀ = 0, a = 1`. -/
theorem tableOneRow3_of_params (tb : TightBindingImpurity) (hW : tb.W = 1) (hW₁ : tb.W₁ = 1 / 2)
    (hV₀ : tb.V₀ = 0) (ha : tb.a = 1) :
    let lam := tableOneLam₃
    let E := tableOneEnergy₃
    let K := waveNumberOfLambda tb lam
    lam = resonanceRoot tb 1 1 ∧
      tbOddFactor tb lam = 0 ∧
      tb.energyOfLambda lam = E ∧
      tb.effectiveMatrix lam *ᵥ ![1, -1] = E • ![1, -1] ∧
      ‖lam‖ ^ 2 = 4 / 3 ∧
      K.re = Real.pi - Real.arctan (Real.sqrt 11) ∧
      Real.pi / 2 < K.re ∧ K.re < 2 * Real.pi / 3 ∧
      K.im = (1 / 2) * Real.log (3 / 4) ∧ K.im < 0 := by
  dsimp only
  obtain ⟨hw₁, hv₀, hθ⟩ := tableOne_dimless_of_params tb hW hW₁ hV₀
  have hs := tableOne_sqrt11_of hv₀ hw₁ hθ
  have hlam : tableOneLam₃ = resonanceRoot tb 1 1 := by
    apply Complex.ext
    · simp [tableOneLam₃, resonanceRoot, hv₀, hw₁, hθ]; norm_num
    · simp only [tableOneLam₃, resonanceRoot_im]; rw [hs.2, hθ]; ring
  have hE : tb.energyOfLambda tableOneLam₃ = tableOneEnergy₃ := by
    have hns := tableOne_normSq tableOneLam₃ (Or.inr rfl) (Or.inl rfl)
    rw [TightBindingImpurity.energyOfLambda_apply, Complex.inv_def, hns]
    apply Complex.ext <;> simp [tableOneLam₃, tableOneEnergy₃, hW] <;> ring
  have hodd : tbOddFactor tb tableOneLam₃ = 0 := by
    rw [hlam]
    exact resonanceRoot_solves_odd _ 1 (by linarith) (by rw [hv₀, hw₁, hθ]; norm_num) (by norm_num)
  have hne : tableOneLam₃ ≠ 0 := by intro h; simpa [tableOneLam₃] using congrArg Complex.re h
  have heff : tb.effectiveMatrix tableOneLam₃ *ᵥ ![1, -1] = tableOneEnergy₃ • ![1, -1] := by
    rw [← hE]; exact (effectiveMatrix_odd_iff _ 1 tableOneLam₃ hne one_ne_zero).mpr hodd
  have hnorm : ‖tableOneLam₃‖ ^ 2 = 4 / 3 := by
    rw [Complex.sq_norm]; exact tableOne_normSq tableOneLam₃ (Or.inr rfl) (Or.inl rfl)
  have hk_re : (waveNumberOfLambda tb tableOneLam₃).re = Real.pi - Real.arctan (Real.sqrt 11) := by
    rw [hlam, waveNumberOfLambda_resonanceRoot_re_of_pos _ 1 1 (by linarith)
      (by rw [hv₀, hw₁]; norm_num) (by rw [hv₀, hw₁, hθ]; norm_num) (Or.inl rfl),
      hs.2, ha, hv₀, hw₁]
    norm_num; ring
  have hk_im : (waveNumberOfLambda tb tableOneLam₃).im = (1 / 2) * Real.log (3 / 4) ∧
      (waveNumberOfLambda tb tableOneLam₃).im < 0 := by
    rw [hlam]
    have hm := waveNumberOfLambda_resonanceRoot_im tb 1 1 (by linarith)
      (by rw [hv₀, hw₁, hθ]; norm_num) (by norm_num)
    refine ⟨?_, hm.2 (by rw [hW, hW₁]; norm_num)⟩
    rw [hm.1, ha, hθ]; norm_num
  have h3lt11 : Real.sqrt 3 < Real.sqrt 11 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hlam, hodd, hE, heff, hnorm, hk_re, ?_, ?_, hk_im.1, hk_im.2⟩
  · rw [hk_re]; linarith [Real.arctan_lt_pi_div_two (Real.sqrt 11)]
  · rw [hk_re]; linarith [Real.arctan_sqrt_three ▸ Real.arctan_strictMono h3lt11]

/-- Parametric **Table 1, Row 4** (`tab1`) for any `tb` with `W = 1, W₁ = 1 / 2, V₀ = 0, a = 1`. -/
theorem tableOneRow4_of_params (tb : TightBindingImpurity) (hW : tb.W = 1) (hW₁ : tb.W₁ = 1 / 2)
    (hV₀ : tb.V₀ = 0) (ha : tb.a = 1) :
    let lam := tableOneLam₄
    let E := tableOneEnergy₄
    let K := waveNumberOfLambda tb lam
    lam = resonanceRoot tb 1 (-1) ∧
      tbOddFactor tb lam = 0 ∧
      tb.energyOfLambda lam = E ∧
      tb.effectiveMatrix lam *ᵥ ![1, -1] = E • ![1, -1] ∧
      ‖lam‖ ^ 2 = 4 / 3 ∧
      K.re = Real.arctan (Real.sqrt 11) - Real.pi ∧
      -(2 * Real.pi / 3) < K.re ∧ K.re < -(Real.pi / 2) ∧
      K.im = (1 / 2) * Real.log (3 / 4) ∧ K.im < 0 := by
  dsimp only
  obtain ⟨hw₁, hv₀, hθ⟩ := tableOne_dimless_of_params tb hW hW₁ hV₀
  have hs := tableOne_sqrt11_of hv₀ hw₁ hθ
  have hlam : tableOneLam₄ = resonanceRoot tb 1 (-1) := by
    apply Complex.ext
    · simp [tableOneLam₄, resonanceRoot, hv₀, hw₁, hθ]; norm_num
    · simp only [tableOneLam₄, resonanceRoot_im]; rw [hs.2, hθ]; ring
  have hE : tb.energyOfLambda tableOneLam₄ = tableOneEnergy₄ := by
    have hns := tableOne_normSq tableOneLam₄ (Or.inr rfl) (Or.inr rfl)
    rw [TightBindingImpurity.energyOfLambda_apply, Complex.inv_def, hns]
    apply Complex.ext <;> simp [tableOneLam₄, tableOneEnergy₄, hW] <;> ring
  have hodd : tbOddFactor tb tableOneLam₄ = 0 := by
    rw [hlam]
    exact resonanceRoot_solves_odd _ (-1) (by linarith) (by rw [hv₀, hw₁, hθ]; norm_num)
      (by norm_num)
  have hne : tableOneLam₄ ≠ 0 := by intro h; simpa [tableOneLam₄] using congrArg Complex.re h
  have heff : tb.effectiveMatrix tableOneLam₄ *ᵥ ![1, -1] = tableOneEnergy₄ • ![1, -1] := by
    rw [← hE]; exact (effectiveMatrix_odd_iff _ 1 tableOneLam₄ hne one_ne_zero).mpr hodd
  have hnorm : ‖tableOneLam₄‖ ^ 2 = 4 / 3 := by
    rw [Complex.sq_norm]; exact tableOne_normSq tableOneLam₄ (Or.inr rfl) (Or.inr rfl)
  have hk_re : (waveNumberOfLambda tb tableOneLam₄).re = Real.arctan (Real.sqrt 11) - Real.pi := by
    rw [hlam, waveNumberOfLambda_resonanceRoot_re_of_pos _ 1 (-1) (by linarith)
      (by rw [hv₀, hw₁]; norm_num) (by rw [hv₀, hw₁, hθ]; norm_num) (Or.inr rfl),
      hs.2, ha, hv₀, hw₁]
    rw [show Real.sqrt 11 / 2 / (0 + 1 * (1 / 2)) = Real.sqrt 11 by ring]
    ring
  have hk_im : (waveNumberOfLambda tb tableOneLam₄).im = (1 / 2) * Real.log (3 / 4) ∧
      (waveNumberOfLambda tb tableOneLam₄).im < 0 := by
    rw [hlam]
    have hm := waveNumberOfLambda_resonanceRoot_im tb 1 (-1) (by linarith)
      (by rw [hv₀, hw₁, hθ]; norm_num) (by norm_num)
    refine ⟨?_, hm.2 (by rw [hW, hW₁]; norm_num)⟩
    rw [hm.1, ha, hθ]; norm_num
  have h3lt11 : Real.sqrt 3 < Real.sqrt 11 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hlam, hodd, hE, heff, hnorm, hk_re, ?_, ?_, hk_im.1, hk_im.2⟩
  · rw [hk_re]; linarith [Real.arctan_sqrt_three ▸ Real.arctan_strictMono h3lt11]
  · rw [hk_re]; linarith [Real.arctan_lt_pi_div_two (Real.sqrt 11)]

/-- **Table 1, Row 1** (`tab1`): resonant even-parity state `n = 1` on `tableOneConfig`. -/
theorem tableOneBenchmark_row1 :
    let tb := tableOneConfig
    let lam := tableOneLam₁
    let E := tableOneEnergy₁
    let K := waveNumberOfLambda tb lam
    lam = resonanceRoot tb (-1) 1 ∧
      tbEvenFactor tb lam = 0 ∧
      tb.energyOfLambda lam = E ∧
      tb.effectiveMatrix lam *ᵥ ![1, 1] = E • ![1, 1] ∧
      ‖lam‖ ^ 2 = 4 / 3 ∧
      K.re = Real.arctan (Real.sqrt 11) ∧
      Real.pi / 3 < K.re ∧ K.re < Real.pi / 2 ∧
      K.im = (1 / 2) * Real.log (3 / 4) ∧ K.im < 0 :=
  tableOneRow1_of_params tableOneConfig rfl rfl rfl rfl

/-- **Table 1, Row 2** (`tab1`): anti-resonant even-parity state `n = 2` on `tableOneConfig`. -/
theorem tableOneBenchmark_row2 :
    let tb := tableOneConfig
    let lam := tableOneLam₂
    let E := tableOneEnergy₂
    let K := waveNumberOfLambda tb lam
    lam = resonanceRoot tb (-1) (-1) ∧
      tbEvenFactor tb lam = 0 ∧
      tb.energyOfLambda lam = E ∧
      tb.effectiveMatrix lam *ᵥ ![1, 1] = E • ![1, 1] ∧
      ‖lam‖ ^ 2 = 4 / 3 ∧
      K.re = -Real.arctan (Real.sqrt 11) ∧
      -(Real.pi / 2) < K.re ∧ K.re < -(Real.pi / 3) ∧
      K.im = (1 / 2) * Real.log (3 / 4) ∧ K.im < 0 :=
  tableOneRow2_of_params tableOneConfig rfl rfl rfl rfl

/-- **Table 1, Row 3** (`tab1`): resonant odd-parity state `n = 3` on `tableOneConfig`. -/
theorem tableOneBenchmark_row3 :
    let tb := tableOneConfig
    let lam := tableOneLam₃
    let E := tableOneEnergy₃
    let K := waveNumberOfLambda tb lam
    lam = resonanceRoot tb 1 1 ∧
      tbOddFactor tb lam = 0 ∧
      tb.energyOfLambda lam = E ∧
      tb.effectiveMatrix lam *ᵥ ![1, -1] = E • ![1, -1] ∧
      ‖lam‖ ^ 2 = 4 / 3 ∧
      K.re = Real.pi - Real.arctan (Real.sqrt 11) ∧
      Real.pi / 2 < K.re ∧ K.re < 2 * Real.pi / 3 ∧
      K.im = (1 / 2) * Real.log (3 / 4) ∧ K.im < 0 :=
  tableOneRow3_of_params tableOneConfig rfl rfl rfl rfl

/-- **Table 1, Row 4** (`tab1`): anti-resonant odd-parity state `n = 4` on `tableOneConfig`. -/
theorem tableOneBenchmark_row4 :
    let tb := tableOneConfig
    let lam := tableOneLam₄
    let E := tableOneEnergy₄
    let K := waveNumberOfLambda tb lam
    lam = resonanceRoot tb 1 (-1) ∧
      tbOddFactor tb lam = 0 ∧
      tb.energyOfLambda lam = E ∧
      tb.effectiveMatrix lam *ᵥ ![1, -1] = E • ![1, -1] ∧
      ‖lam‖ ^ 2 = 4 / 3 ∧
      K.re = Real.arctan (Real.sqrt 11) - Real.pi ∧
      -(2 * Real.pi / 3) < K.re ∧ K.re < -(Real.pi / 2) ∧
      K.im = (1 / 2) * Real.log (3 / 4) ∧ K.im < 0 :=
  tableOneRow4_of_params tableOneConfig rfl rfl rfl rfl

end
end Papers.arxiv_2602_14105

