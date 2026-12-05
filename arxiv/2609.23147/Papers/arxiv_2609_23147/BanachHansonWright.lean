module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafal Martynek, Rafal
   Meller, "A Gaussian Chain Rule Proof of the Banach Space Hanson Wright Bound",
   arXiv:2609.23147, https://arxiv.org/abs/2609.23147. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23147.CompactMatrixFamily
public import Papers.arxiv_2609_23147.QuadraticDuality

import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Banach-Space Hanson-Wright Moment Inequality (ALM Conjecture 2)

Formalizes Theorem 4.1 (`\label{thm:banach}`, Conjecture 2 of Adamczak, Latała, and Meller) and
explicit non-vacuity witnesses (including an infinite-dimensional `ℓ^∞(ℕ)` Banach-space witness) in
standard Lean axioms for Witold Bednorz, Rafal Martynek, and Rafal Meller,
*A Gaussian Chain-Rule Proof of the Banach-Space Hanson-Wright Bound* (`arXiv:2609.23147`,
Section 4).

## Main declarations

- `Papers.arxiv_2609_23147.banachGaussianWidth_le_frob_add_offDiag_add_sqrt`: intermediate
  linear width bound `W_F ≤ C (B_0 + 2 H_F + √(D_F M))`.
- `Papers.arxiv_2609_23147.banachHansonWrightConst`,
  `Papers.arxiv_2609_23147.banach_hanson_wright_moment`,
  `Papers.arxiv_2609_23147.exists_banach_hanson_wright_moment`: Theorem 4.1 (`\label{thm:banach}`,
  `\eqref{eq:banach}`, Conjecture 2 of `[ALM]`),
  `(𝔼 ‖X(g)‖_F^p)^(1/p) ≤ C (M + √p B_0 + √p H_F + p D_F)` for all `p ≥ 1` and all real normed
  spaces `F : Type u`.
- `Papers.arxiv_2609_23147.nonvacuity_matrix_family_main_bound`,
  `Papers.arxiv_2609_23147.nonvacuity_banach_hanson_wright_infDim`: joint-hypothesis
  non-vacuity witnesses on concrete `2 × 2` matrix families and on the infinite-dimensional
  Banach space `ℓ^∞(ℕ)`.

## Source correspondence

- `arXiv:2609.23147`, Section 4 (`\label{thm:banach}`, `\eqref{eq:WF}`, `\eqref{eq:banach}`):
  `banachGaussianWidth_le_frob_add_offDiag_add_sqrt`, `banach_hanson_wright_moment`,
  `exists_banach_hanson_wright_moment`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace
  Topology

namespace Papers.arxiv_2609_23147

section BanachHansonWright

/-- Universal constant in Theorem 4.1 (`\label{thm:banach}`, `\eqref{eq:banach}`). -/
def banachHansonWrightConst : ℝ := momentConst * (1 + 2 * matrixMainConst)

theorem banachHansonWrightConst_def :
    banachHansonWrightConst = momentConst * (1 + 2 * matrixMainConst) := by rfl

theorem banachHansonWrightConst_pos : 0 < banachHansonWrightConst := by
  rw [banachHansonWrightConst_def]
  have hm := momentConst_pos
  have hc := matrixMainConst_pos
  positivity

/-- Intermediate linear width bound `W_F ≤ matrixMainConst * (B_0 + 2 H_F + √(D_F M))`
obtained by applying Theorem 1.1 to the compact dual-unit-ball matrix family (`\eqref{eq:WF}`). -/
theorem banachGaussianWidth_le_frob_add_offDiag_add_sqrt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ} (a : Fin n → Fin n → F) (ha : ∀ i j, a i j = a j i) :
    banachGaussianWidth a ≤
      matrixMainConst *
        (banachOffDiagWidth a + 2 * banachFrobNorm a +
          Real.sqrt (banachOpNorm a * banachChaosMean a)) := by
  have hmain := matrix_family_main_bound_isCompact (isCompact_dualUnitBallMatrices a)
    (dualUnitBallMatrices_nonempty a)
  rw [matrixGaussianWidth_dualUnitBallMatrices, matrixFrobRadius_dualUnitBallMatrices,
    fixedInputWidth_dualUnitBallMatrices, matrixOpRadius_dualUnitBallMatrices,
    decoupledChaosSup_dualUnitBallMatrices] at hmain
  have hS : banachDecoupledSup a ≤ banachChaosMean a :=
    banachDecoupledSup_le_banachChaosMean a ha
  have hB : banachFixedWidth a ≤ banachOffDiagWidth a + banachFrobNorm a :=
    banachFixedWidth_le_offDiag_add_frob a
  have hsqrt : Real.sqrt (banachOpNorm a * banachDecoupledSup a) ≤
      Real.sqrt (banachOpNorm a * banachChaosMean a) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hS (banachOpNorm_nonneg a))
  refine hmain.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ matrixMainConst_pos.le
  linarith

/-- **Theorem 4.1 (`\label{thm:banach}`, Conjecture 2 of `[ALM]`, `\eqref{eq:banach}`).**
For any real normed space `F`, any symmetric array `a_{i j} = a_{j i} ∈ F` (`1 ≤ i, j ≤ n`), and
every `p ≥ 1`,
`(𝔼_g ‖∑_{i, j} (g_i g_j - δ_{i j}) a_{i j}‖_F^p)^(1/p) ≤ C (M + √p B_0 + √p H_F + p D_F)`
with a universal constant `C` independent of `F`, `n`, and `p`. -/
theorem banach_hanson_wright_moment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (a : Fin n → Fin n → F) (ha : ∀ i j, a i j = a j i) {p : ℝ} (hp : 1 ≤ p) :
    (∫ g, ‖banachQuadChaos a g‖ ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / p) ≤
      banachHansonWrightConst *
        (banachChaosMean a + Real.sqrt p * banachOffDiagWidth a +
          Real.sqrt p * banachFrobNorm a + p * banachOpNorm a) := by
  have hp_pos : 0 < p := by linarith
  have hsp_ge_one : 1 ≤ Real.sqrt p := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hp
  have hsp_nn : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hM_nn : 0 ≤ banachChaosMean a := banachChaosMean_nonneg a
  have hB0_nn : 0 ≤ banachOffDiagWidth a := banachOffDiagWidth_nonneg a
  have hHF_nn : 0 ≤ banachFrobNorm a := banachFrobNorm_nonneg a
  have hDF_nn : 0 ≤ banachOpNorm a := banachOpNorm_nonneg a
  have hmom := banachQuadChaos_lp_le_moment a ha hp
  have hWF := banachGaussianWidth_le_frob_add_offDiag_add_sqrt a ha
  have hamgm : Real.sqrt p * Real.sqrt (banachOpNorm a * banachChaosMean a) ≤
      (1 / 2 : ℝ) * (banachChaosMean a + p * banachOpNorm a) := by
    have hprod : Real.sqrt p * Real.sqrt (banachOpNorm a * banachChaosMean a) =
        Real.sqrt ((p * banachOpNorm a) * banachChaosMean a) := by
      rw [← Real.sqrt_mul hp_pos.le]
      congr 1; ring
    rw [hprod]
    have hsq : Real.sqrt ((p * banachOpNorm a) * banachChaosMean a) ^ 2 ≤
        ((1 / 2 : ℝ) * (banachChaosMean a + p * banachOpNorm a)) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg (mul_nonneg hp_pos.le hDF_nn) hM_nn)]
      nlinarith [sq_nonneg (banachChaosMean a - p * banachOpNorm a)]
    nlinarith [Real.sqrt_nonneg ((p * banachOpNorm a) * banachChaosMean a),
      (by positivity : 0 ≤ (1 / 2 : ℝ) * (banachChaosMean a + p * banachOpNorm a))]
  have hWF_scaled : Real.sqrt p * banachGaussianWidth a ≤
      matrixMainConst *
        (Real.sqrt p * banachOffDiagWidth a + 2 * (Real.sqrt p * banachFrobNorm a) +
          (1 / 2 : ℝ) * (banachChaosMean a + p * banachOpNorm a)) := by
    calc Real.sqrt p * banachGaussianWidth a
        ≤ Real.sqrt p * (matrixMainConst *
            (banachOffDiagWidth a + 2 * banachFrobNorm a +
              Real.sqrt (banachOpNorm a * banachChaosMean a))) :=
          mul_le_mul_of_nonneg_left hWF hsp_nn
      _ = matrixMainConst *
            (Real.sqrt p * banachOffDiagWidth a + 2 * (Real.sqrt p * banachFrobNorm a) +
              Real.sqrt p * Real.sqrt (banachOpNorm a * banachChaosMean a)) := by ring
      _ ≤ matrixMainConst *
            (Real.sqrt p * banachOffDiagWidth a + 2 * (Real.sqrt p * banachFrobNorm a) +
              (1 / 2 : ℝ) * (banachChaosMean a + p * banachOpNorm a)) :=
          mul_le_mul_of_nonneg_left (by linarith) matrixMainConst_pos.le
  have hC_pos : 0 < matrixMainConst := matrixMainConst_pos
  have hinner : banachChaosMean a + Real.sqrt p * banachGaussianWidth a + p * banachOpNorm a ≤
      (1 + 2 * matrixMainConst) *
        (banachChaosMean a + Real.sqrt p * banachOffDiagWidth a +
          Real.sqrt p * banachFrobNorm a + p * banachOpNorm a) := by
    have hB0_term : matrixMainConst * (Real.sqrt p * banachOffDiagWidth a) ≤
        (1 + 2 * matrixMainConst) * (Real.sqrt p * banachOffDiagWidth a) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hsp_nn hB0_nn)
    have hHF_term : 2 * matrixMainConst * (Real.sqrt p * banachFrobNorm a) ≤
        (1 + 2 * matrixMainConst) * (Real.sqrt p * banachFrobNorm a) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hsp_nn hHF_nn)
    have hM_term : (1 + (1 / 2 : ℝ) * matrixMainConst) * banachChaosMean a ≤
        (1 + 2 * matrixMainConst) * banachChaosMean a :=
      mul_le_mul_of_nonneg_right (by linarith) hM_nn
    have hD_term : (1 + (1 / 2 : ℝ) * matrixMainConst) * (p * banachOpNorm a) ≤
        (1 + 2 * matrixMainConst) * (p * banachOpNorm a) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hp_pos.le hDF_nn)
    linarith [hWF_scaled]
  rw [banachHansonWrightConst_def, mul_assoc]
  exact hmom.trans (mul_le_mul_of_nonneg_left hinner momentConst_pos.le)

/-- Existential universal-constant formulation of Theorem 4.1. -/
theorem exists_banach_hanson_wright_moment.{u} :
    ∃ C > (0 : ℝ), ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
      (a : Fin n → Fin n → F), (∀ i j, a i j = a j i) → ∀ {p : ℝ}, 1 ≤ p →
      (∫ g, ‖banachQuadChaos a g‖ ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / p) ≤
        C * (banachChaosMean a + Real.sqrt p * banachOffDiagWidth a +
          Real.sqrt p * banachFrobNorm a + p * banachOpNorm a) :=
  ⟨banachHansonWrightConst, banachHansonWrightConst_pos,
    fun a ha _ hp ↦ banach_hanson_wright_moment a ha hp⟩

/-! ### Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-vacuity witness for Theorem 1.1 (`matrix_family_main_bound_finset`) on a concrete
nonempty family of `2 × 2` real matrices (`{I₂, J₂}`). -/
theorem nonvacuity_matrix_family_main_bound :
    ∃ (cA : Finset (Matrix (Fin 2) (Fin 2) ℝ)) (_hcA : cA.Nonempty),
      0 < ProbabilityTheory.matrixOpRadius (cA : Set (Matrix (Fin 2) (Fin 2) ℝ)) ∧
      matrixGaussianWidth (cA : Set (Matrix (Fin 2) (Fin 2) ℝ)) ≤
        matrixMainConst *
          (ProbabilityTheory.matrixFrobRadius (cA : Set (Matrix (Fin 2) (Fin 2) ℝ)) +
            fixedInputWidth (cA : Set (Matrix (Fin 2) (Fin 2) ℝ)) +
            Real.sqrt
              (ProbabilityTheory.matrixOpRadius (cA : Set (Matrix (Fin 2) (Fin 2) ℝ)) *
                decoupledChaosSup (cA : Set (Matrix (Fin 2) (Fin 2) ℝ)))) := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  let cA : Finset (Matrix (Fin 2) (Fin 2) ℝ) := {A₀, A₁}
  have hcA : cA.Nonempty := ⟨A₀, Finset.mem_insert_self A₀ _⟩
  refine ⟨cA, hcA, ?_, matrix_family_main_bound_finset hcA⟩
  have h1_mem : A₀ ∈ (cA : Set (Matrix (Fin 2) (Fin 2) ℝ)) :=
    Finset.mem_coe.mpr (Finset.mem_insert_self A₀ _)
  let e₀ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hA₀e₀ : A₀.toEuclideanLin e₀ = e₀ := by
    ext i; change (Matrix.mulVec 1 e₀.ofLp) i = e₀.ofLp i; simp
  have hop1 : 1 ≤ ‖A₀‖ := by
    have hle := ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 2)).trans
      LinearMap.toContinuousLinearMap A₀).le_opNorm e₀
    rw [← Matrix.l2_opNorm_def] at hle
    change ‖A₀.toEuclideanLin e₀‖ ≤ ‖A₀‖ * ‖e₀‖ at hle
    rw [hA₀e₀, he₀, mul_one] at hle
    exact hle
  calc (0 : ℝ) < 1 := zero_lt_one
    _ ≤ ‖A₀‖ := hop1
    _ ≤ ProbabilityTheory.matrixOpRadius (cA : Set (Matrix (Fin 2) (Fin 2) ℝ)) :=
        ProbabilityTheory.l2_opNorm_le_matrixOpRadius cA.finite_toSet.isBounded h1_mem

/-- Non-vacuity witness for Theorem 4.1 (`banach_hanson_wright_moment`) in the infinite-dimensional
Banach space `ℓ^∞(ℕ) = lp (fun _ : ℕ ↦ ℝ) ⊤` with symmetric nonzero coefficients and `p = 2`. -/
theorem nonvacuity_banach_hanson_wright_infDim :
    ∃ (a : Fin 2 → Fin 2 → lp (fun _ : ℕ ↦ ℝ) ⊤),
      (∀ i j, a i j = a j i) ∧
      0 < banachOpNorm a ∧
      (∫ g, ‖banachQuadChaos a g‖ ^ (2 : ℝ) ∂stdGaussian (EuclideanSpace ℝ (Fin 2))) ^
          (1 / (2 : ℝ)) ≤
        banachHansonWrightConst *
          (banachChaosMean a + Real.sqrt 2 * banachOffDiagWidth a +
            Real.sqrt 2 * banachFrobNorm a + 2 * banachOpNorm a) := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) ⊤ := lp.single ⊤ 0 1
  let e₁ : lp (fun _ : ℕ ↦ ℝ) ⊤ := lp.single ⊤ 1 1
  let e₂ : lp (fun _ : ℕ ↦ ℝ) ⊤ := lp.single ⊤ 2 1
  let a : Fin 2 → Fin 2 → lp (fun _ : ℕ ↦ ℝ) ⊤ :=
    ![![e₀, e₂], ![e₂, e₁]]
  have ha : ∀ i j, a i j = a j i := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨a, ha, ?_, banach_hanson_wright_moment a ha one_le_two⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 0 1
  have hx₀ : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [x₀, PiLp.norm_single]
  have hnorm_e₀ : ‖a 0 0‖ = 1 := by
    change ‖e₀‖ = 1
    simp [e₀, lp.norm_single]
  have hle_op : ‖a 0 0‖ ≤ banachOpNorm a := by
    have heval : (∑ i : Fin 2, ∑ j : Fin 2, (x₀ i * x₀ j) • a i j) = a 0 0 := by
      simp [x₀]
    rw [banachOpNorm_def, ← heval]
    exact le_csSup (bddAbove_banachOpNorm_image a) ⟨(x₀, x₀), ⟨hx₀, hx₀⟩, rfl⟩
  linarith

end BanachHansonWright

end Papers.arxiv_2609_23147
