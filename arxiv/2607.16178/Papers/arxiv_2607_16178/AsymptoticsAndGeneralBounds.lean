module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Samberg, YoonHaeng Hur, Yuehaw
   Khoo, Nir Sharon, "Cluster-Aware Matching via Laplacian Optimal Transport", arXiv:2607.16178
   (v1), https://arxiv.org/abs/2607.16178. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16178.ApplicationsAndRSC
public import Papers.arxiv_2607_16178.ProjectionBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Asymptotic Regularization Limits, General Laplacian Bounds, and Non-Vacuity Witnesses

Formalizes Proposition 1 (large-regularization limits as $\lambda_x \to \infty$, $\lambda_y \to
\infty$, and $(\lambda_x, \lambda_y) \to (\infty, \infty)$) and Proposition 2
(`\label{prop:proj_second_bound}`, general-graph and connected-graph spectral projection bounds
and the two-sided Frobenius bound) of Samberg, Hur, Khoo, and Sharon, *"Cluster-Aware Matching via
Laplacian Optimal Transport"*, `arXiv:2607.16178v1`, under standard Lean axioms, together with
4-vertex non-vacuity witnesses verifying joint satisfiability of all main hypotheses.

## Main declarations

- **Asymptotic limits (Proposition 1, `main.tex` L380–449)**:
  `lapOTMinimizer_zero_left_isMinOn`, `lapOTMinimizer_zero_right_isMinOn`,
  `lapOTMinimizer_zero_zero_isMinOn`, `tendsto_lapOTMinimizer_atTop_left`,
  `tendsto_lamX_mul_rowLaplacianQuad_atTop_left`, `tendsto_lapOTValue_atTop_left`,
  `tendsto_lapOTMinimizer_atTop_right`, `tendsto_lamY_mul_colLaplacianQuad_atTop_right`,
  `tendsto_lapOTValue_atTop_right`, `tendsto_lapOTMinimizer_atTop_both`,
  `tendsto_lapOTValue_atTop_both`.
- **General Laplacian bounds (Proposition 2,
  `main.tex` L454–526)**:
  `entropicOTValue_le_lapOTValue`, `laplacian_quad_sum_le_lapOTValue_sub_entropicOTValue`,
  `mul_eig_mul_norm_sq_sub_spectralProj_mul_le`, `mul_eig_mul_norm_sq_sub_mul_spectralProj_le`,
  `norm_sq_lapOTMinimizer_sub_spectralProj_mul_le_valueGap`,
  `norm_sq_lapOTMinimizer_sub_mul_spectralProj_le_valueGap`, `lapOTMinimizer_proj_second_bound`,
  `norm_lapOTMinimizer_sub_twoSided_spectralProj_le`, `lapOTMinimizer_connected_proj_second_bound`.
- **Joint non-vacuity witnesses (`Fin 4`)**:
  `twoBlockSim4`, `twoBlockPartition4`, `twoBlockEigenBasis4`, `twoBlockEigenvalues4`,
  `twoBlockMarginal4`, `joint_main_hypotheses_witness`, `cycle4Sim`,
  `connected_proj_second_bound_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16178

open Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

/-! ### 1. Reduced-Objective Characterizations and Spectral Projection Fixed-Point Lemmas -/

/-- When $\lambda_x = 0$, `lapOTObjective 0 lamY lam C' L_X L_Y P` simplifies to the reduced
objective $\langle P, C' \rangle + \lambda_y \langle P, P L_Y \rangle - \lambda H(P)$. -/
theorem lapOTMinimizer_zero_left_isMinOn {ι κ : Type*} [Fintype ι] [Fintype κ]
    {lamY lam : ℝ} (hlamY : 0 ≤ lamY) (hlam : 0 < lam) {a : ι → ℝ} {b : κ → ℝ}
    (hne : (Matrix.transportPolytope a b).Nonempty) (C' : Matrix ι κ ℝ)
    {L_X : Matrix ι ι ℝ} {L_Y : Matrix κ κ ℝ} (hLX : L_X.PosSemidef) (hLY : L_Y.PosSemidef) :
    let P_inf := lapOTMinimizer 0 lamY lam a b C' L_X L_Y
    P_inf ∈ Matrix.transportPolytope a b ∧
      IsMinOn (fun P ↦ ⟪P, C'⟫ + lamY * colLaplacianQuad L_Y P - lam * matrixEntropy P)
        (Matrix.transportPolytope a b) P_inf := by
  have hobj : (fun P ↦ ⟪P, C'⟫ + lamY * colLaplacianQuad L_Y P - lam * matrixEntropy P) =
      lapOTObjective 0 lamY lam C' L_X L_Y :=
    funext fun P ↦ by simp [lapOTObjective_def]
  rw [hobj]
  exact ⟨lapOTMinimizer_mem le_rfl hlamY hlam hne C' hLX hLY,
    isMinOn_lapOTMinimizer le_rfl hlamY hlam hne C' hLX hLY⟩

/-- When $\lambda_y = 0$, `lapOTObjective lamX 0 lam C' L_X L_Y P` simplifies to the reduced
objective $\langle P, C' \rangle + \lambda_x \langle P, L_X P \rangle - \lambda H(P)$. -/
theorem lapOTMinimizer_zero_right_isMinOn {ι κ : Type*} [Fintype ι] [Fintype κ]
    {lamX lam : ℝ} (hlamX : 0 ≤ lamX) (hlam : 0 < lam) {a : ι → ℝ} {b : κ → ℝ}
    (hne : (Matrix.transportPolytope a b).Nonempty) (C' : Matrix ι κ ℝ)
    {L_X : Matrix ι ι ℝ} {L_Y : Matrix κ κ ℝ} (hLX : L_X.PosSemidef) (hLY : L_Y.PosSemidef) :
    let P_inf := lapOTMinimizer lamX 0 lam a b C' L_X L_Y
    P_inf ∈ Matrix.transportPolytope a b ∧
      IsMinOn (fun P ↦ ⟪P, C'⟫ + lamX * rowLaplacianQuad L_X P - lam * matrixEntropy P)
        (Matrix.transportPolytope a b) P_inf := by
  have hobj : (fun P ↦ ⟪P, C'⟫ + lamX * rowLaplacianQuad L_X P - lam * matrixEntropy P) =
      lapOTObjective lamX 0 lam C' L_X L_Y :=
    funext fun P ↦ by simp [lapOTObjective_def]
  rw [hobj]
  exact ⟨lapOTMinimizer_mem hlamX le_rfl hlam hne C' hLX hLY,
    isMinOn_lapOTMinimizer hlamX le_rfl hlam hne C' hLX hLY⟩

/-- When $\lambda_x = \lambda_y = 0$, `lapOTObjective 0 0 lam C' L_X L_Y` equals
`entropicOTObjective lam C'`. -/
theorem lapOTMinimizer_zero_zero_isMinOn {ι κ : Type*} [Fintype ι] [Fintype κ]
    {lam : ℝ} (hlam : 0 < lam) {a : ι → ℝ} {b : κ → ℝ}
    (hne : (Matrix.transportPolytope a b).Nonempty) (C' : Matrix ι κ ℝ)
    {L_X : Matrix ι ι ℝ} {L_Y : Matrix κ κ ℝ} (hLX : L_X.PosSemidef) (hLY : L_Y.PosSemidef) :
    let P_inf := lapOTMinimizer 0 0 lam a b C' L_X L_Y
    P_inf ∈ Matrix.transportPolytope a b ∧
      IsMinOn (entropicOTObjective lam C') (Matrix.transportPolytope a b) P_inf ∧
      entropicOTValue lam a b C' = lapOTObjective 0 0 lam C' L_X L_Y P_inf := by
  have hobj : entropicOTObjective lam C' = lapOTObjective 0 0 lam C' L_X L_Y :=
    funext fun P ↦ (lapOTObjective_zero_reg lam C' L_X L_Y P).symm
  have h1 := lapOTMinimizer_mem le_rfl le_rfl hlam hne C' hLX hLY
  have h2 := isMinOn_lapOTMinimizer le_rfl le_rfl hlam hne C' hLX hLY
  have h2' : IsMinOn (entropicOTObjective lam C') (Matrix.transportPolytope a b)
      (lapOTMinimizer 0 0 lam a b C' L_X L_Y) := by
    rwa [← hobj] at h2
  refine ⟨h1, h2', ?_⟩
  rw [entropicOTValue_def, hobj]
  refine IsLeast.csInf_eq ⟨⟨_, h1, rfl⟩, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact isMinOn_iff.mp h2 Q hQ

private lemma isFixed_left_limit_minimizer {n r : ℕ} {κ : Type*} [Fintype κ]
    {lamY lam : ℝ} (hlamY : 0 ≤ lamY) (hlam : 0 < lam) {a : Fin n → ℝ} {b : κ → ℝ}
    (hne : (Matrix.transportPolytope a b).Nonempty) (C : Matrix (Fin n) κ ℝ)
    {K_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ} {L_Y : Matrix κ κ ℝ}
    (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix) (hLY : L_Y.PosSemidef)
    {A : Fin r → Finset (Fin n)} (hA : IsComponentPartition (similarityGraph K_X) A)
    (ha_bc : IsBlockConstant A a) (hEigX : IsAscendingEigenDecomp K_X.outLaplacian Φ_X μ_X)
    (hr : r ≤ n) :
    let P_X := spectralProj Φ_X hr
    let P_inf := lapOTMinimizer 0 lamY lam a b (P_X * C) K_X.outLaplacian L_Y
    P_X * P_inf = P_inf ∧ rowLaplacianQuad K_X.outLaplacian P_inf = 0 := by
  intro P_X P_inf
  have hLX : K_X.outLaplacian.PosSemidef := posSemidef_outLaplacian hKXsym hKXnn
  have hmem := lapOTMinimizer_mem le_rfl hlamY hlam hne (P_X * C) hLX hLY
  have hmem' : P_X * P_inf ∈ Matrix.transportPolytope a b := by
    rw [spectralProj_mul_eq_rowBlockAvg hKXsym hKXnn hA hEigX hr P_inf]
    exact rowBlockAvg_mem_transportPolytope hA.isIndexPartition ha_bc hmem
  have hent : matrixEntropy P_inf ≤ matrixEntropy (P_X * P_inf) := by
    rw [spectralProj_mul_eq_rowBlockAvg hKXsym hKXnn hA hEigX hr P_inf]
    exact matrixEntropy_le_rowBlockAvg hA.isIndexPartition (Matrix.mem_transportPolytope.mp hmem).1
  have hcol := colLaplacianQuad_spectralProj_mul_le hEigX.orth hr hLY P_inf
  have hinner : ⟪P_X * P_inf, P_X * C⟫ = ⟪P_inf, P_X * C⟫ := by
    rw [inner_spectralProj_mul_left Φ_X hr P_inf (P_X * C), ← Matrix.mul_assoc,
      spectralProj_mul_self hEigX.orth hr]
  have hle : lapOTObjective 0 lamY lam (P_X * C) K_X.outLaplacian L_Y (P_X * P_inf) ≤
      lapOTObjective 0 lamY lam (P_X * C) K_X.outLaplacian L_Y P_inf := by
    simp only [lapOTObjective_def, zero_mul, add_zero, hinner]
    nlinarith
  have hmin' : IsMinOn (lapOTObjective 0 lamY lam (P_X * C) K_X.outLaplacian L_Y)
      (Matrix.transportPolytope a b) (P_X * P_inf) := fun Q hQ ↦
    hle.trans (isMinOn_iff.mp (isMinOn_lapOTMinimizer le_rfl hlamY hlam hne (P_X * C) hLX hLY) Q hQ)
  have hfix : P_X * P_inf = P_inf :=
    (eq_lapOTMinimizer_iff le_rfl hlamY hlam (P_X * C) hLX hLY hmem').mpr hmin'
  have hquad : rowLaplacianQuad K_X.outLaplacian P_inf = 0 := by
    rw [← hfix, rowLaplacianQuad_def, ← Matrix.mul_assoc,
      outLaplacian_mul_spectralProj_eq_zero hKXsym hKXnn hA hEigX le_rfl hr,
      Matrix.zero_mul, inner_zero_right]
  exact ⟨hfix, hquad⟩

private lemma isFixed_both_limit_minimizer {n m r s : ℕ}
    {lam : ℝ} (hlam : 0 < lam) {a : Fin n → ℝ} {b : Fin m → ℝ}
    (hne : (Matrix.transportPolytope a b).Nonempty) (C : Matrix (Fin n) (Fin m) ℝ)
    {K_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ}
    {K_Y Φ_Y : Matrix (Fin m) (Fin m) ℝ} {μ_Y : Fin m → ℝ}
    (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix)
    (hKYsym : K_Y.IsSymm) (hKYnn : K_Y.IsNonnegWeightMatrix)
    {A : Fin r → Finset (Fin n)} (hA : IsComponentPartition (similarityGraph K_X) A)
    {B : Fin s → Finset (Fin m)} (hB : IsComponentPartition (similarityGraph K_Y) B)
    (ha_bc : IsBlockConstant A a) (hb_bc : IsBlockConstant B b)
    (hEigX : IsAscendingEigenDecomp K_X.outLaplacian Φ_X μ_X)
    (hEigY : IsAscendingEigenDecomp K_Y.outLaplacian Φ_Y μ_Y) (hr : r ≤ n) (hs : s ≤ m) :
    let P_X := spectralProj Φ_X hr
    let P_Y := spectralProj Φ_Y hs
    let P_inf := lapOTMinimizer 0 0 lam a b (P_X * C * P_Y) K_X.outLaplacian K_Y.outLaplacian
    P_X * P_inf * P_Y = P_inf ∧
      rowLaplacianQuad K_X.outLaplacian P_inf = 0 ∧
      colLaplacianQuad K_Y.outLaplacian P_inf = 0 := by
  intro P_X P_Y P_inf
  have hLX := posSemidef_outLaplacian hKXsym hKXnn
  have hLY := posSemidef_outLaplacian hKYsym hKYnn
  have hmem := lapOTMinimizer_mem le_rfl le_rfl hlam hne (P_X * C * P_Y) hLX hLY
  have hmemX : P_X * P_inf ∈ Matrix.transportPolytope a b := by
    rw [spectralProj_mul_eq_rowBlockAvg hKXsym hKXnn hA hEigX hr P_inf]
    exact rowBlockAvg_mem_transportPolytope hA.isIndexPartition ha_bc hmem
  have hmemXY : P_X * P_inf * P_Y ∈ Matrix.transportPolytope a b := by
    rw [mul_spectralProj_eq_colBlockAvg hKYsym hKYnn hB hEigY hs (P_X * P_inf)]
    exact colBlockAvg_mem_transportPolytope hB.isIndexPartition hb_bc hmemX
  have hentX : matrixEntropy P_inf ≤ matrixEntropy (P_X * P_inf) := by
    rw [spectralProj_mul_eq_rowBlockAvg hKXsym hKXnn hA hEigX hr P_inf]
    exact matrixEntropy_le_rowBlockAvg hA.isIndexPartition (Matrix.mem_transportPolytope.mp hmem).1
  have hentXY : matrixEntropy (P_X * P_inf) ≤ matrixEntropy (P_X * P_inf * P_Y) := by
    rw [mul_spectralProj_eq_colBlockAvg hKYsym hKYnn hB hEigY hs (P_X * P_inf)]
    exact matrixEntropy_le_colBlockAvg hB.isIndexPartition (Matrix.mem_transportPolytope.mp hmemX).1
  have hinner : ⟪P_X * P_inf * P_Y, P_X * C * P_Y⟫ = ⟪P_inf, P_X * C * P_Y⟫ := by
    calc ⟪P_X * P_inf * P_Y, P_X * C * P_Y⟫
        = ⟪P_X * P_inf, (P_X * C * P_Y) * P_Y⟫ :=
          inner_mul_spectralProj_left Φ_Y hs (P_X * P_inf) (P_X * C * P_Y)
      _ = ⟪P_X * P_inf, P_X * C * P_Y⟫ := by
          rw [Matrix.mul_assoc (P_X * C) P_Y P_Y,
            show P_Y * P_Y = P_Y from spectralProj_mul_self hEigY.orth hs]
      _ = ⟪P_inf, P_X * (P_X * C * P_Y)⟫ :=
          inner_spectralProj_mul_left Φ_X hr P_inf (P_X * C * P_Y)
      _ = ⟪P_inf, P_X * C * P_Y⟫ := by
          simp only [← Matrix.mul_assoc,
            show P_X * P_X = P_X from spectralProj_mul_self hEigX.orth hr]
  have hle : lapOTObjective 0 0 lam (P_X * C * P_Y) K_X.outLaplacian K_Y.outLaplacian
        (P_X * P_inf * P_Y) ≤
      lapOTObjective 0 0 lam (P_X * C * P_Y) K_X.outLaplacian K_Y.outLaplacian P_inf := by
    simp only [lapOTObjective_def, zero_mul, add_zero, hinner]
    nlinarith [hentX.trans hentXY]
  have hmin' : IsMinOn (lapOTObjective 0 0 lam (P_X * C * P_Y) K_X.outLaplacian K_Y.outLaplacian)
      (Matrix.transportPolytope a b) (P_X * P_inf * P_Y) := fun Q hQ ↦
    hle.trans (isMinOn_iff.mp
      (isMinOn_lapOTMinimizer le_rfl le_rfl hlam hne (P_X * C * P_Y) hLX hLY) Q hQ)
  have hfix : P_X * P_inf * P_Y = P_inf :=
    (eq_lapOTMinimizer_iff le_rfl le_rfl hlam (P_X * C * P_Y) hLX hLY hmemXY).mpr hmin'
  have hPX_fix : P_X * P_inf = P_inf := by
    calc P_X * P_inf = P_X * (P_X * P_inf * P_Y) := by rw [hfix]
      _ = (P_X * P_X) * P_inf * P_Y := by simp only [Matrix.mul_assoc]
      _ = P_X * P_inf * P_Y := by rw [spectralProj_mul_self hEigX.orth hr]
      _ = P_inf := hfix
  have hPY_fix : P_inf * P_Y = P_inf := by
    calc P_inf * P_Y = (P_X * P_inf * P_Y) * P_Y := by rw [hfix]
      _ = P_X * P_inf * (P_Y * P_Y) := by simp only [Matrix.mul_assoc]
      _ = P_X * P_inf * P_Y := by rw [spectralProj_mul_self hEigY.orth hs]
      _ = P_inf := hfix
  have hquadX : rowLaplacianQuad K_X.outLaplacian P_inf = 0 := by
    rw [← hPX_fix, rowLaplacianQuad_def, ← Matrix.mul_assoc,
      outLaplacian_mul_spectralProj_eq_zero hKXsym hKXnn hA hEigX le_rfl hr,
      Matrix.zero_mul, inner_zero_right]
  have hquadY : colLaplacianQuad K_Y.outLaplacian P_inf = 0 := by
    rw [← hPY_fix, colLaplacianQuad_eq_rowLaplacianQuad_transpose
        ((Matrix.isSymm_outLaplacian_iff _).mpr hKYsym),
      Matrix.transpose_mul, (isSymm_spectralProj Φ_Y hs).eq, rowLaplacianQuad_def,
      ← Matrix.mul_assoc, outLaplacian_mul_spectralProj_eq_zero hKYsym hKYnn hB hEigY le_rfl hs,
      Matrix.zero_mul, inner_zero_right]
  exact ⟨hfix, hquadX, hquadY⟩

/-! ### 2. Asymptotic Limits as Regularization Parameters Tend to Infinity (Proposition 1) -/

private lemma tendsto_zero_of_frobenius_norm_sq_tendsto_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : Type*} {F : Filter α} {f : α → Matrix ι κ ℝ}
    (hsq : Filter.Tendsto (fun x ↦ ‖f x‖ ^ 2) F (nhds 0)) :
    Filter.Tendsto f F (nhds 0) := by
  have hnorm : Filter.Tendsto (fun x ↦ ‖f x‖) F (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Function.comp_def, Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun x ↦ Real.sqrt_sq (norm_nonneg (f x))
  have hentry : ∀ (M : Matrix ι κ ℝ) (i : ι) (j : κ), ‖M i j‖ ≤ ‖M‖ := fun M i j ↦ by
    have hsqM : M i j ^ 2 ≤ ‖M‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, sq]
      refine (Finset.single_le_sum (fun j' _ ↦ mul_self_nonneg (M i j'))
        (Finset.mem_univ j)).trans ?_
      exact Finset.single_le_sum
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ mul_self_nonneg (M i' j')) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    exact (sq_le_sq.mp hsqM).trans_eq (abs_of_nonneg (norm_nonneg M))
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  exact squeeze_zero_norm' (Filter.Eventually.of_forall fun x ↦ hentry (f x) i j) hnorm

private lemma tendsto_spectralProj_mul_lapOTMinimizer_sub_zero {n r : ℕ} {κ : Type*} [Fintype κ]
    {lamY lam : ℝ} (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : κ → ℝ} (ha : a ∈ probSimplex (Fin n)) (hb : b ∈ probSimplex κ)
    (C : Matrix (Fin n) κ ℝ) {K_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ}
    {L_Y : Matrix κ κ ℝ} (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix)
    (hLY : L_Y.PosSemidef) {A : Fin r → Finset (Fin n)}
    (hA : IsComponentPartition (similarityGraph K_X) A) (ha_bc : IsBlockConstant A a)
    (hEigX : IsAscendingEigenDecomp K_X.outLaplacian Φ_X μ_X) (hr : r ≤ n) :
    Filter.Tendsto
      (fun lamX ↦ spectralProj Φ_X hr *
          lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian L_Y -
        lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian L_Y)
      Filter.atTop (nhds 0) := by
  rcases lt_or_eq_of_le hr with hr_lt | rfl
  · have hμ : 0 < μ_X ⟨r, hr_lt⟩ := eigenvalue_pos_of_lt hKXsym hKXnn hA hEigX hr_lt
    have hsq : Filter.Tendsto
        (fun lamX ↦ ‖spectralProj Φ_X hr *
            lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian L_Y -
          lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian L_Y‖ ^ 2)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero' (g := fun lamX ↦
          ‖fun i j ↦ (spectralProj Φ_X hr_lt.le * C - C) i j‖ / (lamX * μ_X ⟨r, hr_lt⟩))
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ ?_
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lamX hlamX
        rw [norm_sub_rev]
        exact norm_sq_lapOTMinimizer_sub_spectralProj_mul_le hlamX hlamY hlam ha hb C
          hKXsym hKXnn hLY hA ha_bc hEigX hr_lt
      · have hden : Filter.Tendsto (fun lamX : ℝ ↦ lamX * μ_X ⟨r, hr_lt⟩)
            Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_mul_const hμ Filter.tendsto_id
        simpa using tendsto_const_nhds.div_atTop hden
    exact tendsto_zero_of_frobenius_norm_sq_tendsto_zero hsq
  · simp [spectralProj_self hEigX.orth]

private noncomputable def reducedLeftObj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lamY lam : ℝ) (C : Matrix ι κ ℝ) (L_Y : Matrix κ κ ℝ) (P : Matrix ι κ ℝ) : ℝ :=
  ⟪P, C⟫ + lamY * colLaplacianQuad L_Y P - lam * matrixEntropy P

private lemma continuous_reducedLeftObj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lamY lam : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ) :
    Continuous (reducedLeftObj lamY lam C L_Y) := by
  have heq : reducedLeftObj lamY lam C L_Y = lapOTObjective 0 lamY lam C L_X L_Y :=
    funext fun P ↦ by simp [reducedLeftObj, lapOTObjective_def]
  rw [heq]
  exact continuous_lapOTObjective 0 lamY lam C L_X L_Y

/-- Proposition 1(i) (`main.tex` L383–386): as $\lambda_x \to \infty$, `lapOTMinimizer` converges
to $\argmin_{\pi \in \Pi_{a,b}} \langle \pi, P_{X,r} C \rangle + \lambda_y \langle \pi, \pi L_Y
\rangle - \lambda H(\pi)$. -/
theorem tendsto_lapOTMinimizer_atTop_left {n r : ℕ} {κ : Type*} [Fintype κ]
    {lamY lam : ℝ} (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : κ → ℝ} (ha : a ∈ probSimplex (Fin n)) (hb : b ∈ probSimplex κ)
    (C : Matrix (Fin n) κ ℝ) {K_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ}
    {L_Y : Matrix κ κ ℝ} (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix)
    (hLY : L_Y.PosSemidef) {A : Fin r → Finset (Fin n)}
    (hA : IsComponentPartition (similarityGraph K_X) A) (ha_bc : IsBlockConstant A a)
    (hEigX : IsAscendingEigenDecomp K_X.outLaplacian Φ_X μ_X) (hr : r ≤ n) :
    Filter.Tendsto
      (fun lamX ↦ lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian L_Y)
      Filter.atTop
      (nhds (lapOTMinimizer 0 lamY lam a b (spectralProj Φ_X hr * C)
        K_X.outLaplacian L_Y)) := by
  let P_X := spectralProj Φ_X hr
  let P_inf := lapOTMinimizer 0 lamY lam a b (P_X * C) K_X.outLaplacian L_Y
  let f : ℝ → Matrix (Fin n) κ ℝ :=
    fun lamX ↦ lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian L_Y
  have hLX := posSemidef_outLaplacian hKXsym hKXnn
  have hne := transportPolytope_nonempty ha hb
  have hmem_inf := lapOTMinimizer_mem le_rfl hlamY hlam hne (P_X * C) hLX hLY
  rcases isFixed_left_limit_minimizer hlamY hlam hne C hKXsym hKXnn hLY hA ha_bc hEigX hr with
    ⟨hfix_inf, hquad_inf⟩
  have hmem_ev : ∀ᶠ lamX in Filter.atTop, f lamX ∈ Matrix.transportPolytope a b := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lamX hlamX
    exact lapOTMinimizer_mem hlamX hlamY hlam hne C hLX hLY
  refine (isCompact_transportPolytope a b).tendsto_nhds_of_unique_mapClusterPt hmem_ev ?_
  intro x hx hcl
  let F : Filter ℝ := Filter.atTop ⊓ Filter.comap f (nhds x)
  have hFne : F.NeBot := Filter.neBot_iff.mpr fun hF ↦ hcl.ne (by
    rw [inf_comm]
    change Filter.map f Filter.atTop ⊓ nhds x = ⊥
    rw [← Filter.push_pull]
    exact (congrArg (Filter.map f) hF).trans Filter.map_bot)
  have hFx : Filter.Tendsto f F (nhds x) := Filter.tendsto_comap.mono_left inf_le_right
  have hFtop : F ≤ Filter.atTop := inf_le_left
  have hsub0 : Filter.Tendsto (fun lamX ↦ P_X * f lamX - f lamX) F (nhds 0) :=
    (tendsto_spectralProj_mul_lapOTMinimizer_sub_zero hlamY hlam ha hb C hKXsym hKXnn hLY hA
      ha_bc hEigX hr).mono_left hFtop
  have hmul : Filter.Tendsto (fun lamX ↦ P_X * f lamX) F (nhds (P_X * x)) :=
    (Continuous.matrix_mul continuous_const continuous_id).continuousAt.tendsto.comp hFx
  have hmul' : Filter.Tendsto (fun lamX ↦ P_X * f lamX) F (nhds x) := by
    simpa using hsub0.add hFx
  have hPx : P_X * x = x := tendsto_nhds_unique hmul hmul'
  have hxC : ⟪x, C⟫ = ⟪x, P_X * C⟫ := by
    calc ⟪x, C⟫ = ⟪P_X * x, C⟫ := by rw [hPx]
      _ = ⟪x, P_X * C⟫ := inner_spectralProj_mul_left Φ_X hr x C
  have hinfC : ⟪P_inf, C⟫ = ⟪P_inf, P_X * C⟫ := by
    calc ⟪P_inf, C⟫ = ⟪P_X * P_inf, C⟫ := by rw [show P_X * P_inf = P_inf from hfix_inf]
      _ = ⟪P_inf, P_X * C⟫ := inner_spectralProj_mul_left Φ_X hr P_inf C
  let g := reducedLeftObj lamY lam C L_Y
  have hg_cont := continuous_reducedLeftObj lamY lam C K_X.outLaplacian L_Y
  have hle_ev : ∀ᶠ lamX in F, g (f lamX) ≤ g P_inf := by
    filter_upwards [(Filter.eventually_ge_atTop (0 : ℝ)).filter_mono hFtop] with lamX hlamX
    have hq_inf : rowLaplacianQuad K_X.outLaplacian P_inf = 0 := hquad_inf
    have hopt := isMinOn_iff.mp (isMinOn_lapOTMinimizer hlamX hlamY hlam hne C hLX hLY)
      P_inf hmem_inf
    rw [lapOTObjective_def, lapOTObjective_def, hq_inf, mul_zero, add_zero] at hopt
    have hquad_nn : 0 ≤ lamX * rowLaplacianQuad K_X.outLaplacian (f lamX) :=
      mul_nonneg hlamX (rowLaplacianQuad_nonneg hLX _)
    dsimp only [g, reducedLeftObj] at hopt ⊢
    linarith
  have hgx : g x ≤ g P_inf :=
    le_of_tendsto_of_tendsto (hg_cont.continuousAt.tendsto.comp hFx) tendsto_const_nhds hle_ev
  have hobj_le : lapOTObjective 0 lamY lam (P_X * C) K_X.outLaplacian L_Y x ≤
      lapOTObjective 0 lamY lam (P_X * C) K_X.outLaplacian L_Y P_inf := by
    simp only [lapOTObjective_def, zero_mul, add_zero]
    simpa only [g, reducedLeftObj, hxC, hinfC] using hgx
  exact (eq_lapOTMinimizer_iff le_rfl hlamY hlam (P_X * C) hLX hLY hx).mpr fun Q hQ ↦
    hobj_le.trans (isMinOn_iff.mp (isMinOn_lapOTMinimizer le_rfl hlamY hlam hne (P_X * C)
      hLX hLY) Q hQ)

/-- Vanishing penalty limit `\eqref{eq:limit_temp3}` (`main.tex` L440):
$\lim_{\lambda_x \to \infty} \lambda_x \langle \pi^\star, L_X \pi^\star \rangle = 0$. -/
theorem tendsto_lamX_mul_rowLaplacianQuad_atTop_left {n r : ℕ} {κ : Type*} [Fintype κ]
    {lamY lam : ℝ} (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : κ → ℝ} (ha : a ∈ probSimplex (Fin n)) (hb : b ∈ probSimplex κ)
    (C : Matrix (Fin n) κ ℝ) {K_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ}
    {L_Y : Matrix κ κ ℝ} (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix)
    (hLY : L_Y.PosSemidef) {A : Fin r → Finset (Fin n)}
    (hA : IsComponentPartition (similarityGraph K_X) A) (ha_bc : IsBlockConstant A a)
    (hEigX : IsAscendingEigenDecomp K_X.outLaplacian Φ_X μ_X) (hr : r ≤ n) :
    Filter.Tendsto
      (fun lamX ↦ lamX * rowLaplacianQuad K_X.outLaplacian
        (lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian L_Y))
      Filter.atTop (nhds 0) := by
  let P_X := spectralProj Φ_X hr
  let P_inf := lapOTMinimizer 0 lamY lam a b (P_X * C) K_X.outLaplacian L_Y
  let f : ℝ → Matrix (Fin n) κ ℝ :=
    fun lamX ↦ lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian L_Y
  have hLX := posSemidef_outLaplacian hKXsym hKXnn
  have hne := transportPolytope_nonempty ha hb
  rcases isFixed_left_limit_minimizer hlamY hlam hne C hKXsym hKXnn hLY hA ha_bc hEigX hr with
    ⟨hfix_inf, _⟩
  have hlim : Filter.Tendsto f Filter.atTop (nhds P_inf) :=
    tendsto_lapOTMinimizer_atTop_left hlamY hlam ha hb C hKXsym hKXnn hLY hA ha_bc hEigX hr
  have hPlim : Filter.Tendsto (fun lamX ↦ P_X * f lamX) Filter.atTop (nhds P_inf) := by
    have hmul : Filter.Tendsto (fun lamX ↦ P_X * f lamX) Filter.atTop (nhds (P_X * P_inf)) :=
      (Continuous.matrix_mul continuous_const continuous_id).continuousAt.tendsto.comp hlim
    rwa [hfix_inf] at hmul
  have hg_cont := continuous_reducedLeftObj lamY lam C K_X.outLaplacian L_Y
  have hrhs0 : Filter.Tendsto
      (fun lamX ↦ reducedLeftObj lamY lam C L_Y (P_X * f lamX) -
        reducedLeftObj lamY lam C L_Y (f lamX))
      Filter.atTop (nhds 0) := by
    have h1 := hg_cont.continuousAt.tendsto.comp hPlim
    have h2 := hg_cont.continuousAt.tendsto.comp hlim
    simpa [sub_self] using h1.sub h2
  refine squeeze_zero' ?_ ?_ hrhs0
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lamX hlamX
    exact mul_nonneg hlamX (rowLaplacianQuad_nonneg hLX _)
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lamX hlamX
    have hobj := lamX_mul_rowLaplacianQuad_lapOTMinimizer_le_obj_diff hlamX hlamY hlam hne C
      hKXsym hKXnn hLY hA ha_bc hEigX hr
    dsimp only at hobj
    have hinner : ⟪f lamX, P_X * C - C⟫ = ⟪P_X * f lamX, C⟫ - ⟪f lamX, C⟫ := by
      rw [inner_sub_right, inner_spectralProj_mul_left Φ_X hr (f lamX) C]
    simp only [reducedLeftObj]
    linarith

/-- Objective-value convergence `\eqref{eq:limit_objective}` (`main.tex` L417): as $\lambda_x \to
\infty$, `lapOTValue` converges to `lapOTValue 0 lamY lam a b (P_{X,r} C) L_X L_Y`. -/
theorem tendsto_lapOTValue_atTop_left {n r : ℕ} {κ : Type*} [Fintype κ]
    {lamY lam : ℝ} (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : κ → ℝ} (ha : a ∈ probSimplex (Fin n)) (hb : b ∈ probSimplex κ)
    (C : Matrix (Fin n) κ ℝ) {K_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ}
    {L_Y : Matrix κ κ ℝ} (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix)
    (hLY : L_Y.PosSemidef) {A : Fin r → Finset (Fin n)}
    (hA : IsComponentPartition (similarityGraph K_X) A) (ha_bc : IsBlockConstant A a)
    (hEigX : IsAscendingEigenDecomp K_X.outLaplacian Φ_X μ_X) (hr : r ≤ n) :
    Filter.Tendsto
      (fun lamX ↦ lapOTValue lamX lamY lam a b C K_X.outLaplacian L_Y)
      Filter.atTop
      (nhds (lapOTValue 0 lamY lam a b (spectralProj Φ_X hr * C)
        K_X.outLaplacian L_Y)) := by
  let P_X := spectralProj Φ_X hr
  let P_inf := lapOTMinimizer 0 lamY lam a b (P_X * C) K_X.outLaplacian L_Y
  have hLX := posSemidef_outLaplacian hKXsym hKXnn
  have hne := transportPolytope_nonempty ha hb
  rcases isFixed_left_limit_minimizer hlamY hlam hne C hKXsym hKXnn hLY hA ha_bc hEigX hr with
    ⟨hfix_inf, hquad_inf⟩
  have hval_inf : lapOTValue 0 lamY lam a b (P_X * C) K_X.outLaplacian L_Y =
      ⟪P_inf, C⟫ + lamY * colLaplacianQuad L_Y P_inf - lam * matrixEntropy P_inf := by
    rw [lapOTValue_eq_lapOTObjective_of_isMinOn 0 lamY lam (P_X * C) K_X.outLaplacian L_Y
      (lapOTMinimizer_mem le_rfl hlamY hlam hne (P_X * C) hLX hLY)
      (isMinOn_lapOTMinimizer le_rfl hlamY hlam hne (P_X * C) hLX hLY)]
    simp only [lapOTObjective_def, zero_mul, add_zero]
    rw [← inner_spectralProj_mul_left Φ_X hr P_inf C, show P_X * P_inf = P_inf from hfix_inf]
  have hg_cont := continuous_reducedLeftObj lamY lam C K_X.outLaplacian L_Y
  have hlim := tendsto_lapOTMinimizer_atTop_left hlamY hlam ha hb C hKXsym hKXnn hLY hA
    ha_bc hEigX hr
  have hpen := tendsto_lamX_mul_rowLaplacianQuad_atTop_left hlamY hlam ha hb C hKXsym hKXnn hLY
    hA ha_bc hEigX hr
  have hsum : Filter.Tendsto
      (fun lamX ↦ reducedLeftObj lamY lam C L_Y
          (lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian L_Y) +
        lamX * rowLaplacianQuad K_X.outLaplacian
          (lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian L_Y))
      Filter.atTop (nhds (reducedLeftObj lamY lam C L_Y P_inf + 0)) :=
    (hg_cont.continuousAt.tendsto.comp hlim).add hpen
  dsimp only [reducedLeftObj] at hsum
  rw [add_zero, ← hval_inf] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lamX hlamX
  rw [lapOTValue_eq_lapOTObjective_of_isMinOn lamX lamY lam C K_X.outLaplacian L_Y
    (lapOTMinimizer_mem hlamX hlamY hlam hne C hLX hLY)
    (isMinOn_lapOTMinimizer hlamX hlamY hlam hne C hLX hLY)]
  simp only [lapOTObjective_def]
  ring

/-- Proposition 1(ii) (`main.tex` L387–390): as $\lambda_y \to \infty$, `lapOTMinimizer` converges
to $\argmin_{\pi \in \Pi_{a,b}} \langle \pi, C P_{Y,s} \rangle + \lambda_x \langle \pi, L_X \pi
\rangle - \lambda H(\pi)$. -/
theorem tendsto_lapOTMinimizer_atTop_right {ι : Type*} [Fintype ι] {m s : ℕ}
    {lamX lam : ℝ} (hlamX : 0 ≤ lamX) (hlam : 0 < lam)
    {a : ι → ℝ} {b : Fin m → ℝ} (ha : a ∈ probSimplex ι) (hb : b ∈ probSimplex (Fin m))
    (C : Matrix ι (Fin m) ℝ) {L_X : Matrix ι ι ℝ} (hLX : L_X.PosSemidef)
    {K_Y Φ_Y : Matrix (Fin m) (Fin m) ℝ} {μ_Y : Fin m → ℝ}
    (hKYsym : K_Y.IsSymm) (hKYnn : K_Y.IsNonnegWeightMatrix)
    {B : Fin s → Finset (Fin m)} (hB : IsComponentPartition (similarityGraph K_Y) B)
    (hb_bc : IsBlockConstant B b) (hEigY : IsAscendingEigenDecomp K_Y.outLaplacian Φ_Y μ_Y)
    (hs : s ≤ m) :
    Filter.Tendsto
      (fun lamY ↦ lapOTMinimizer lamX lamY lam a b C L_X K_Y.outLaplacian)
      Filter.atTop
      (nhds (lapOTMinimizer lamX 0 lam a b (C * spectralProj Φ_Y hs)
        L_X K_Y.outLaplacian)) := by
  have hLY := posSemidef_outLaplacian hKYsym hKYnn
  have hne := transportPolytope_nonempty ha hb
  have hT := tendsto_lapOTMinimizer_atTop_left hlamX hlam hb ha Cᵀ hKYsym hKYnn hLX hB
    hb_bc hEigY hs
  have hcont : Continuous
      (Matrix.transpose : Matrix (Fin m) ι ℝ → Matrix ι (Fin m) ℝ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
  have hT' := hcont.continuousAt.tendsto.comp hT
  have hlim_eq :
      (lapOTMinimizer 0 lamX lam b a (spectralProj Φ_Y hs * Cᵀ) K_Y.outLaplacian L_X)ᵀ =
        lapOTMinimizer lamX 0 lam a b (C * spectralProj Φ_Y hs) L_X K_Y.outLaplacian := by
    have hCT : (spectralProj Φ_Y hs * Cᵀ)ᵀ = C * spectralProj Φ_Y hs := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, (isSymm_spectralProj Φ_Y hs).eq]
    rw [transpose_lapOTMinimizer le_rfl hlamX hlam (transportPolytope_nonempty hb ha)
      (spectralProj Φ_Y hs * Cᵀ) hLY hLX, hCT]
  rw [hlim_eq] at hT'
  refine hT'.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lamY hlamY
  have heq := transpose_lapOTMinimizer hlamX hlamY hlam hne C hLX hLY
  exact congrArg Matrix.transpose heq.symm

/-- Vanishing penalty limit as $\lambda_y \to \infty$:
$\lim_{\lambda_y \to \infty} \lambda_y \langle \pi^\star, \pi^\star L_Y \rangle = 0$. -/
theorem tendsto_lamY_mul_colLaplacianQuad_atTop_right {ι : Type*} [Fintype ι] {m s : ℕ}
    {lamX lam : ℝ} (hlamX : 0 ≤ lamX) (hlam : 0 < lam)
    {a : ι → ℝ} {b : Fin m → ℝ} (ha : a ∈ probSimplex ι) (hb : b ∈ probSimplex (Fin m))
    (C : Matrix ι (Fin m) ℝ) {L_X : Matrix ι ι ℝ} (hLX : L_X.PosSemidef)
    {K_Y Φ_Y : Matrix (Fin m) (Fin m) ℝ} {μ_Y : Fin m → ℝ}
    (hKYsym : K_Y.IsSymm) (hKYnn : K_Y.IsNonnegWeightMatrix)
    {B : Fin s → Finset (Fin m)} (hB : IsComponentPartition (similarityGraph K_Y) B)
    (hb_bc : IsBlockConstant B b) (hEigY : IsAscendingEigenDecomp K_Y.outLaplacian Φ_Y μ_Y)
    (hs : s ≤ m) :
    Filter.Tendsto
      (fun lamY ↦ lamY * colLaplacianQuad K_Y.outLaplacian
        (lapOTMinimizer lamX lamY lam a b C L_X K_Y.outLaplacian))
      Filter.atTop (nhds 0) := by
  have hLY := posSemidef_outLaplacian hKYsym hKYnn
  have hLYsym : K_Y.outLaplacian.IsSymm := (Matrix.isSymm_outLaplacian_iff _).mpr hKYsym
  have hne := transportPolytope_nonempty ha hb
  have hpen := tendsto_lamX_mul_rowLaplacianQuad_atTop_left hlamX hlam hb ha Cᵀ hKYsym hKYnn
    hLX hB hb_bc hEigY hs
  refine hpen.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lamY hlamY
  rw [← transpose_lapOTMinimizer hlamX hlamY hlam hne C hLX hLY,
    colLaplacianQuad_eq_rowLaplacianQuad_transpose hLYsym]

private lemma lapOTValue_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lamX lamY lam : ℝ) (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ)
    {L_X : Matrix ι ι ℝ} {L_Y : Matrix κ κ ℝ} (hLX : L_X.IsSymm) (hLY : L_Y.IsSymm) :
    lapOTValue lamY lamX lam b a Cᵀ L_Y L_X = lapOTValue lamX lamY lam a b C L_X L_Y := by
  have hset : lapOTObjective lamY lamX lam Cᵀ L_Y L_X '' Matrix.transportPolytope b a =
      lapOTObjective lamX lamY lam C L_X L_Y '' Matrix.transportPolytope a b := by
    ext y; constructor
    · rintro ⟨Q, hQ, rfl⟩
      have hQ0 : ∀ j i, 0 ≤ Q j i := (mem_transportPolytope_iff_mulVec_one.mp hQ).1
      have hQb : Q *ᵥ 1 = b := (mem_transportPolytope_iff_mulVec_one.mp hQ).2.1
      have hQa : Qᵀ *ᵥ 1 = a := (mem_transportPolytope_iff_mulVec_one.mp hQ).2.2
      have hQT : Qᵀ ∈ Matrix.transportPolytope a b :=
        mem_transportPolytope_iff_mulVec_one.mpr ⟨fun i j ↦ hQ0 j i, hQa, hQb⟩
      refine ⟨Qᵀ, hQT, ?_⟩
      have hinner : ⟪Qᵀ, C⟫ = ⟪Q, Cᵀ⟫ := by
        rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
          Finset.sum_comm]; simp [Matrix.transpose_apply]
      rw [lapOTObjective_def, lapOTObjective_def, hinner,
        ← colLaplacianQuad_eq_rowLaplacianQuad_transpose hLX Q,
        colLaplacianQuad_eq_rowLaplacianQuad_transpose hLY Qᵀ, Matrix.transpose_transpose,
        matrixEntropy_transpose]; ring
    · rintro ⟨P, hP, rfl⟩
      have hP0 : ∀ i j, 0 ≤ P i j := (mem_transportPolytope_iff_mulVec_one.mp hP).1
      have hPa : P *ᵥ 1 = a := (mem_transportPolytope_iff_mulVec_one.mp hP).2.1
      have hPb : Pᵀ *ᵥ 1 = b := (mem_transportPolytope_iff_mulVec_one.mp hP).2.2
      have hPT : Pᵀ ∈ Matrix.transportPolytope b a :=
        mem_transportPolytope_iff_mulVec_one.mpr ⟨fun j i ↦ hP0 i j, hPb, hPa⟩
      refine ⟨Pᵀ, hPT, ?_⟩
      have hinner : ⟪Pᵀ, Cᵀ⟫ = ⟪P, C⟫ := by
        rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
          Finset.sum_comm]; simp [Matrix.transpose_apply]
      rw [lapOTObjective_def, lapOTObjective_def, hinner,
        ← colLaplacianQuad_eq_rowLaplacianQuad_transpose hLY P,
        colLaplacianQuad_eq_rowLaplacianQuad_transpose hLX Pᵀ, Matrix.transpose_transpose,
        matrixEntropy_transpose]; ring
  rw [lapOTValue_def, lapOTValue_def, hset]

/-- Objective-value convergence as $\lambda_y \to \infty$: `lapOTValue` converges to
`lapOTValue lamX 0 lam a b (C * P_{Y,s}) L_X L_Y`. -/
theorem tendsto_lapOTValue_atTop_right {ι : Type*} [Fintype ι] {m s : ℕ}
    {lamX lam : ℝ} (hlamX : 0 ≤ lamX) (hlam : 0 < lam)
    {a : ι → ℝ} {b : Fin m → ℝ} (ha : a ∈ probSimplex ι) (hb : b ∈ probSimplex (Fin m))
    (C : Matrix ι (Fin m) ℝ) {L_X : Matrix ι ι ℝ} (hLX : L_X.PosSemidef)
    {K_Y Φ_Y : Matrix (Fin m) (Fin m) ℝ} {μ_Y : Fin m → ℝ}
    (hKYsym : K_Y.IsSymm) (hKYnn : K_Y.IsNonnegWeightMatrix)
    {B : Fin s → Finset (Fin m)} (hB : IsComponentPartition (similarityGraph K_Y) B)
    (hb_bc : IsBlockConstant B b) (hEigY : IsAscendingEigenDecomp K_Y.outLaplacian Φ_Y μ_Y)
    (hs : s ≤ m) :
    Filter.Tendsto
      (fun lamY ↦ lapOTValue lamX lamY lam a b C L_X K_Y.outLaplacian)
      Filter.atTop
      (nhds (lapOTValue lamX 0 lam a b (C * spectralProj Φ_Y hs)
        L_X K_Y.outLaplacian)) := by
  have hLXsym : L_X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hLX.isHermitian
  have hLYsym : K_Y.outLaplacian.IsSymm := (Matrix.isSymm_outLaplacian_iff _).mpr hKYsym
  have hval := tendsto_lapOTValue_atTop_left hlamX hlam hb ha Cᵀ hKYsym hKYnn hLX hB hb_bc hEigY hs
  have hCT : spectralProj Φ_Y hs * Cᵀ = (C * spectralProj Φ_Y hs)ᵀ := by
    rw [Matrix.transpose_mul, (isSymm_spectralProj Φ_Y hs).eq]
  rw [hCT, lapOTValue_transpose lamX 0 lam a b (C * spectralProj Φ_Y hs) hLXsym hLYsym] at hval
  refine hval.congr fun lamY ↦ ?_
  exact lapOTValue_transpose lamX lamY lam a b C hLXsym hLYsym

/-- Proposition 1(iii) (`main.tex` L391–394): as $(\lambda_x, \lambda_y) \to (\infty, \infty)$,
`lapOTMinimizer` converges to
$\argmin_{\pi \in \Pi_{a,b}} \langle \pi, P_{X,r} C P_{Y,s} \rangle - \lambda H(\pi)$. -/
theorem tendsto_lapOTMinimizer_atTop_both {n m r s : ℕ}
    {lam : ℝ} (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : Fin m → ℝ} (ha : a ∈ probSimplex (Fin n)) (hb : b ∈ probSimplex (Fin m))
    (C : Matrix (Fin n) (Fin m) ℝ)
    {K_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ}
    {K_Y Φ_Y : Matrix (Fin m) (Fin m) ℝ} {μ_Y : Fin m → ℝ}
    (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix)
    (hKYsym : K_Y.IsSymm) (hKYnn : K_Y.IsNonnegWeightMatrix)
    {A : Fin r → Finset (Fin n)} (hA : IsComponentPartition (similarityGraph K_X) A)
    {B : Fin s → Finset (Fin m)} (hB : IsComponentPartition (similarityGraph K_Y) B)
    (ha_bc : IsBlockConstant A a) (hb_bc : IsBlockConstant B b)
    (hEigX : IsAscendingEigenDecomp K_X.outLaplacian Φ_X μ_X)
    (hEigY : IsAscendingEigenDecomp K_Y.outLaplacian Φ_Y μ_Y) (hr : r ≤ n) (hs : s ≤ m) :
    Filter.Tendsto
      (fun p : ℝ × ℝ ↦ lapOTMinimizer p.1 p.2 lam a b C K_X.outLaplacian K_Y.outLaplacian)
      (Filter.atTop ×ˢ Filter.atTop)
      (nhds (lapOTMinimizer 0 0 lam a b (spectralProj Φ_X hr * C * spectralProj Φ_Y hs)
        K_X.outLaplacian K_Y.outLaplacian)) := by
  let P_X := spectralProj Φ_X hr
  let P_Y := spectralProj Φ_Y hs
  let P_inf := lapOTMinimizer 0 0 lam a b (P_X * C * P_Y) K_X.outLaplacian K_Y.outLaplacian
  let f : ℝ × ℝ → Matrix (Fin n) (Fin m) ℝ :=
    fun p ↦ lapOTMinimizer p.1 p.2 lam a b C K_X.outLaplacian K_Y.outLaplacian
  have hLX := posSemidef_outLaplacian hKXsym hKXnn
  have hLY := posSemidef_outLaplacian hKYsym hKYnn
  have hne := transportPolytope_nonempty ha hb
  have hmem_inf := lapOTMinimizer_mem le_rfl le_rfl hlam hne (P_X * C * P_Y) hLX hLY
  rcases isFixed_both_limit_minimizer hlam hne C hKXsym hKXnn hKYsym hKYnn hA hB ha_bc hb_bc
      hEigX hEigY hr hs with
    ⟨hfix_inf, hquadX_inf, hquadY_inf⟩
  have hmem_ev : ∀ᶠ p in (Filter.atTop ×ˢ Filter.atTop : Filter (ℝ × ℝ)),
      f p ∈ Matrix.transportPolytope a b := by
    have h1 : ∀ᶠ p : ℝ × ℝ in Filter.atTop ×ˢ Filter.atTop, 0 ≤ p.1 :=
      Filter.tendsto_fst.eventually (Filter.eventually_ge_atTop 0)
    have h2 : ∀ᶠ p : ℝ × ℝ in Filter.atTop ×ˢ Filter.atTop, 0 ≤ p.2 :=
      Filter.tendsto_snd.eventually (Filter.eventually_ge_atTop 0)
    filter_upwards [h1, h2] with p hp1 hp2
    exact lapOTMinimizer_mem hp1 hp2 hlam hne C hLX hLY
  refine (isCompact_transportPolytope a b).tendsto_nhds_of_unique_mapClusterPt hmem_ev ?_
  intro x hx hcl
  let F : Filter (ℝ × ℝ) := (Filter.atTop ×ˢ Filter.atTop) ⊓ Filter.comap f (nhds x)
  have hFne : F.NeBot := Filter.neBot_iff.mpr fun hF ↦ hcl.ne (by
    rw [inf_comm]
    change Filter.map f (Filter.atTop ×ˢ Filter.atTop) ⊓ nhds x = ⊥
    rw [← Filter.push_pull]
    exact (congrArg (Filter.map f) hF).trans Filter.map_bot)
  have hFx : Filter.Tendsto f F (nhds x) := Filter.tendsto_comap.mono_left inf_le_right
  have hFtop : F ≤ Filter.atTop ×ˢ Filter.atTop := inf_le_left
  have hF1 : Filter.Tendsto Prod.fst F Filter.atTop := Filter.tendsto_fst.mono_left hFtop
  have hF2 : Filter.Tendsto Prod.snd F Filter.atTop := Filter.tendsto_snd.mono_left hFtop
  have hsubX : Filter.Tendsto (fun p ↦ P_X * f p - f p) F (nhds 0) := by
    rcases lt_or_eq_of_le hr with hr_lt | rfl
    · have hμ : 0 < μ_X ⟨r, hr_lt⟩ := eigenvalue_pos_of_lt hKXsym hKXnn hA hEigX hr_lt
      have hsq : Filter.Tendsto (fun p : ℝ × ℝ ↦ ‖P_X * f p - f p‖ ^ 2) F (nhds 0) := by
        refine squeeze_zero' (g := fun p : ℝ × ℝ ↦
            ‖fun i j ↦ (spectralProj Φ_X hr_lt.le * C - C) i j‖ / (p.1 * μ_X ⟨r, hr_lt⟩))
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ ?_
        · have hp1 : ∀ᶠ p in F, 0 < p.1 := hF1.eventually (Filter.eventually_gt_atTop 0)
          have hp2 : ∀ᶠ p in F, 0 ≤ p.2 := hF2.eventually (Filter.eventually_ge_atTop 0)
          filter_upwards [hp1, hp2] with p hp1 hp2
          rw [norm_sub_rev]
          exact norm_sq_lapOTMinimizer_sub_spectralProj_mul_le hp1 hp2 hlam ha hb C
            hKXsym hKXnn hLY hA ha_bc hEigX hr_lt
        · have hden : Filter.Tendsto (fun p : ℝ × ℝ ↦ p.1 * μ_X ⟨r, hr_lt⟩) F Filter.atTop :=
            Filter.Tendsto.atTop_mul_const hμ hF1
          simpa using tendsto_const_nhds.div_atTop hden
      exact tendsto_zero_of_frobenius_norm_sq_tendsto_zero hsq
    · simp [P_X, spectralProj_self hEigX.orth]
  have hsubY : Filter.Tendsto (fun p ↦ f p * P_Y - f p) F (nhds 0) := by
    rcases lt_or_eq_of_le hs with hs_lt | rfl
    · have hμ : 0 < μ_Y ⟨s, hs_lt⟩ := eigenvalue_pos_of_lt hKYsym hKYnn hB hEigY hs_lt
      have hsq : Filter.Tendsto (fun p : ℝ × ℝ ↦ ‖f p * P_Y - f p‖ ^ 2) F (nhds 0) := by
        refine squeeze_zero' (g := fun p : ℝ × ℝ ↦
            ‖fun i j ↦ (C * spectralProj Φ_Y hs_lt.le - C) i j‖ / (p.2 * μ_Y ⟨s, hs_lt⟩))
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ ?_
        · have hp1 : ∀ᶠ p in F, 0 ≤ p.1 := hF1.eventually (Filter.eventually_ge_atTop 0)
          have hp2 : ∀ᶠ p in F, 0 < p.2 := hF2.eventually (Filter.eventually_gt_atTop 0)
          filter_upwards [hp1, hp2] with p hp1 hp2
          rw [norm_sub_rev]
          exact norm_sq_lapOTMinimizer_sub_mul_spectralProj_le hp1 hp2 hlam ha hb C
            hLX hKYsym hKYnn hB hb_bc hEigY hs_lt
        · have hden : Filter.Tendsto (fun p : ℝ × ℝ ↦ p.2 * μ_Y ⟨s, hs_lt⟩) F Filter.atTop :=
            Filter.Tendsto.atTop_mul_const hμ hF2
          simpa using tendsto_const_nhds.div_atTop hden
      exact tendsto_zero_of_frobenius_norm_sq_tendsto_zero hsq
    · simp [P_Y, spectralProj_self hEigY.orth]
  have hPx : P_X * x = x := tendsto_nhds_unique
    ((Continuous.matrix_mul continuous_const continuous_id).continuousAt.tendsto.comp hFx)
    (show Filter.Tendsto (fun p ↦ P_X * f p) F (nhds x) from by simpa using hsubX.add hFx)
  have hxP : x * P_Y = x := tendsto_nhds_unique
    ((Continuous.matrix_mul continuous_id continuous_const).continuousAt.tendsto.comp hFx)
    (show Filter.Tendsto (fun p ↦ f p * P_Y) F (nhds x) from by simpa using hsubY.add hFx)
  have hPxy : P_X * x * P_Y = x := by rw [hPx, hxP]
  have hxC : ⟪x, C⟫ = ⟪x, P_X * C * P_Y⟫ := by
    calc ⟪x, C⟫ = ⟪P_X * x * P_Y, C⟫ := by rw [hPxy]
      _ = ⟪P_X * x, C * P_Y⟫ := inner_mul_spectralProj_left Φ_Y hs (P_X * x) C
      _ = ⟪x, P_X * (C * P_Y)⟫ := inner_spectralProj_mul_left Φ_X hr x (C * P_Y)
      _ = ⟪x, P_X * C * P_Y⟫ := by rw [← Matrix.mul_assoc]
  have hinfC : ⟪P_inf, C⟫ = ⟪P_inf, P_X * C * P_Y⟫ := by
    calc ⟪P_inf, C⟫ = ⟪P_X * P_inf * P_Y, C⟫ := by
          rw [show P_X * P_inf * P_Y = P_inf from hfix_inf]
      _ = ⟪P_X * P_inf, C * P_Y⟫ := inner_mul_spectralProj_left Φ_Y hs (P_X * P_inf) C
      _ = ⟪P_inf, P_X * (C * P_Y)⟫ := inner_spectralProj_mul_left Φ_X hr P_inf (C * P_Y)
      _ = ⟪P_inf, P_X * C * P_Y⟫ := by rw [← Matrix.mul_assoc]
  let g : Matrix (Fin n) (Fin m) ℝ → ℝ := fun P ↦ ⟪P, C⟫ - lam * matrixEntropy P
  have hg_cont : Continuous g :=
    (continuous_id.inner continuous_const).sub (continuous_const.mul continuous_matrixEntropy)
  have hle_ev : ∀ᶠ p in F, g (f p) ≤ g P_inf := by
    have hp1 : ∀ᶠ p in F, 0 ≤ p.1 := hF1.eventually (Filter.eventually_ge_atTop 0)
    have hp2 : ∀ᶠ p in F, 0 ≤ p.2 := hF2.eventually (Filter.eventually_ge_atTop 0)
    filter_upwards [hp1, hp2] with p hp1 hp2
    have hqX : rowLaplacianQuad K_X.outLaplacian P_inf = 0 := hquadX_inf
    have hqY : colLaplacianQuad K_Y.outLaplacian P_inf = 0 := hquadY_inf
    have hopt := isMinOn_iff.mp (isMinOn_lapOTMinimizer hp1 hp2 hlam hne C hLX hLY)
      P_inf hmem_inf
    rw [lapOTObjective_def, lapOTObjective_def, hqX, hqY, mul_zero, mul_zero, add_zero, add_zero]
      at hopt
    have hq1 : 0 ≤ p.1 * rowLaplacianQuad K_X.outLaplacian (f p) :=
      mul_nonneg hp1 (rowLaplacianQuad_nonneg hLX _)
    have hq2 : 0 ≤ p.2 * colLaplacianQuad K_Y.outLaplacian (f p) :=
      mul_nonneg hp2 (colLaplacianQuad_nonneg hLY _)
    simp only [g] at hopt ⊢
    linarith
  have hgx : g x ≤ g P_inf :=
    le_of_tendsto_of_tendsto (hg_cont.continuousAt.tendsto.comp hFx) tendsto_const_nhds hle_ev
  have hobj_le : lapOTObjective 0 0 lam (P_X * C * P_Y) K_X.outLaplacian K_Y.outLaplacian x ≤
      lapOTObjective 0 0 lam (P_X * C * P_Y) K_X.outLaplacian K_Y.outLaplacian P_inf := by
    simp only [lapOTObjective_def, zero_mul, add_zero]
    simpa only [g, hxC, hinfC] using hgx
  exact (eq_lapOTMinimizer_iff le_rfl le_rfl hlam (P_X * C * P_Y) hLX hLY hx).mpr fun Q hQ ↦
    hobj_le.trans (isMinOn_iff.mp
      (isMinOn_lapOTMinimizer le_rfl le_rfl hlam hne (P_X * C * P_Y) hLX hLY) Q hQ)

/-- Objective-value convergence as $(\lambda_x, \lambda_y) \to (\infty, \infty)$:
`lapOTValue` converges to `entropicOTValue lam a b (P_{X,r} * C * P_{Y,s})`. -/
theorem tendsto_lapOTValue_atTop_both {n m r s : ℕ}
    {lam : ℝ} (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : Fin m → ℝ} (ha : a ∈ probSimplex (Fin n)) (hb : b ∈ probSimplex (Fin m))
    (C : Matrix (Fin n) (Fin m) ℝ)
    {K_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ}
    {K_Y Φ_Y : Matrix (Fin m) (Fin m) ℝ} {μ_Y : Fin m → ℝ}
    (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix)
    (hKYsym : K_Y.IsSymm) (hKYnn : K_Y.IsNonnegWeightMatrix)
    {A : Fin r → Finset (Fin n)} (hA : IsComponentPartition (similarityGraph K_X) A)
    {B : Fin s → Finset (Fin m)} (hB : IsComponentPartition (similarityGraph K_Y) B)
    (ha_bc : IsBlockConstant A a) (hb_bc : IsBlockConstant B b)
    (hEigX : IsAscendingEigenDecomp K_X.outLaplacian Φ_X μ_X)
    (hEigY : IsAscendingEigenDecomp K_Y.outLaplacian Φ_Y μ_Y) (hr : r ≤ n) (hs : s ≤ m) :
    Filter.Tendsto
      (fun p : ℝ × ℝ ↦ lapOTValue p.1 p.2 lam a b C K_X.outLaplacian K_Y.outLaplacian)
      (Filter.atTop ×ˢ Filter.atTop)
      (nhds (entropicOTValue lam a b (spectralProj Φ_X hr * C * spectralProj Φ_Y hs))) := by
  let P_X := spectralProj Φ_X hr
  let P_Y := spectralProj Φ_Y hs
  let P_inf := lapOTMinimizer 0 0 lam a b (P_X * C * P_Y) K_X.outLaplacian K_Y.outLaplacian
  have hLX := posSemidef_outLaplacian hKXsym hKXnn
  have hLY := posSemidef_outLaplacian hKYsym hKYnn
  have hne := transportPolytope_nonempty ha hb
  have hlim := tendsto_lapOTMinimizer_atTop_both hlam ha hb C hKXsym hKXnn hKYsym hKYnn hA hB
    ha_bc hb_bc hEigX hEigY hr hs
  rcases isFixed_both_limit_minimizer hlam hne C hKXsym hKXnn hKYsym hKYnn hA hB ha_bc hb_bc
      hEigX hEigY hr hs with
    ⟨hfix_inf, hquadX_inf, hquadY_inf⟩
  have hmem_inf := lapOTMinimizer_mem le_rfl le_rfl hlam hne (P_X * C * P_Y) hLX hLY
  have hval_inf : entropicOTValue lam a b (P_X * C * P_Y) =
      ⟪P_inf, C⟫ - lam * matrixEntropy P_inf := by
    have hzz := (lapOTMinimizer_zero_zero_isMinOn hlam hne (P_X * C * P_Y) hLX hLY).2.2
    rw [hzz]
    simp only [lapOTObjective_def, zero_mul, add_zero]
    have hinfC : ⟪P_inf, C⟫ = ⟪P_inf, P_X * C * P_Y⟫ := by
      calc ⟪P_inf, C⟫ = ⟪P_X * P_inf * P_Y, C⟫ := by
            rw [show P_X * P_inf * P_Y = P_inf from hfix_inf]
        _ = ⟪P_X * P_inf, C * P_Y⟫ := inner_mul_spectralProj_left Φ_Y hs (P_X * P_inf) C
        _ = ⟪P_inf, P_X * (C * P_Y)⟫ := inner_spectralProj_mul_left Φ_X hr P_inf (C * P_Y)
        _ = ⟪P_inf, P_X * C * P_Y⟫ := by rw [← Matrix.mul_assoc]
    rw [hinfC]
  let g : Matrix (Fin n) (Fin m) ℝ → ℝ := fun P ↦ ⟪P, C⟫ - lam * matrixEntropy P
  have hg_cont : Continuous g :=
    (continuous_id.inner continuous_const).sub (continuous_const.mul continuous_matrixEntropy)
  have hlower : ∀ᶠ p : ℝ × ℝ in Filter.atTop ×ˢ Filter.atTop,
      g (lapOTMinimizer p.1 p.2 lam a b C K_X.outLaplacian K_Y.outLaplacian) ≤
        lapOTValue p.1 p.2 lam a b C K_X.outLaplacian K_Y.outLaplacian := by
    have h1 : ∀ᶠ p : ℝ × ℝ in Filter.atTop ×ˢ Filter.atTop, 0 ≤ p.1 :=
      Filter.tendsto_fst.eventually (Filter.eventually_ge_atTop 0)
    have h2 : ∀ᶠ p : ℝ × ℝ in Filter.atTop ×ˢ Filter.atTop, 0 ≤ p.2 :=
      Filter.tendsto_snd.eventually (Filter.eventually_ge_atTop 0)
    filter_upwards [h1, h2] with p hp1 hp2
    rw [lapOTValue_eq_lapOTObjective_of_isMinOn p.1 p.2 lam C K_X.outLaplacian K_Y.outLaplacian
      (lapOTMinimizer_mem hp1 hp2 hlam hne C hLX hLY)
      (isMinOn_lapOTMinimizer hp1 hp2 hlam hne C hLX hLY)]
    simp only [g, lapOTObjective_def]
    linarith [mul_nonneg hp1 (rowLaplacianQuad_nonneg hLX
        (lapOTMinimizer p.1 p.2 lam a b C K_X.outLaplacian K_Y.outLaplacian)),
      mul_nonneg hp2 (colLaplacianQuad_nonneg hLY
        (lapOTMinimizer p.1 p.2 lam a b C K_X.outLaplacian K_Y.outLaplacian))]
  have hupper : ∀ᶠ p : ℝ × ℝ in Filter.atTop ×ˢ Filter.atTop,
      lapOTValue p.1 p.2 lam a b C K_X.outLaplacian K_Y.outLaplacian ≤ g P_inf := by
    have h1 : ∀ᶠ p : ℝ × ℝ in Filter.atTop ×ˢ Filter.atTop, 0 ≤ p.1 :=
      Filter.tendsto_fst.eventually (Filter.eventually_ge_atTop 0)
    have h2 : ∀ᶠ p : ℝ × ℝ in Filter.atTop ×ˢ Filter.atTop, 0 ≤ p.2 :=
      Filter.tendsto_snd.eventually (Filter.eventually_ge_atTop 0)
    filter_upwards [h1, h2] with p hp1 hp2
    rw [lapOTValue_eq_lapOTObjective_of_isMinOn p.1 p.2 lam C K_X.outLaplacian K_Y.outLaplacian
      (lapOTMinimizer_mem hp1 hp2 hlam hne C hLX hLY)
      (isMinOn_lapOTMinimizer hp1 hp2 hlam hne C hLX hLY), lapOTObjective_def]
    have hqX : rowLaplacianQuad K_X.outLaplacian P_inf = 0 := hquadX_inf
    have hqY : colLaplacianQuad K_Y.outLaplacian P_inf = 0 := hquadY_inf
    have hopt := isMinOn_iff.mp (isMinOn_lapOTMinimizer hp1 hp2 hlam hne C hLX hLY)
      P_inf hmem_inf
    rw [lapOTObjective_def, lapOTObjective_def, hqX, hqY, mul_zero, mul_zero, add_zero, add_zero]
      at hopt
    simpa only [g] using hopt
  rw [hval_inf]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hg_cont.continuousAt.tendsto.comp hlim)
    tendsto_const_nhds hlower hupper

/-! ### 3. General Graph Laplacian Bounds (Proposition 2) -/

/-- Nonnegativity of the LapOT-to-entropic-OT value gap (`main.tex` L525):
$\tau_\lambda(C) \le \mathsf{LapOT}_{\lambda_x, \lambda_y, \lambda}(a, b, C, L_X, L_Y)$. -/
theorem entropicOTValue_le_lapOTValue {ι κ : Type*} [Fintype ι] [Fintype κ]
    {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : ι → ℝ} {b : κ → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix ι κ ℝ) {L_X : Matrix ι ι ℝ} {L_Y : Matrix κ κ ℝ}
    (hLX : L_X.PosSemidef) (hLY : L_Y.PosSemidef) :
    entropicOTValue lam a b C ≤ lapOTValue lamX lamY lam a b C L_X L_Y := by
  let P := lapOTMinimizer lamX lamY lam a b C L_X L_Y
  have hP := lapOTMinimizer_mem hlamX hlamY hlam hne C hLX hLY
  rw [lapOTValue_eq_lapOTObjective_of_isMinOn lamX lamY lam C L_X L_Y hP
    (isMinOn_lapOTMinimizer hlamX hlamY hlam hne C hLX hLY), lapOTObjective_def]
  have htau := entropicOTValue_le_of_mem lam C hP
  rw [entropicOTObjective_def] at htau
  linarith [mul_nonneg hlamX (rowLaplacianQuad_nonneg hLX P),
    mul_nonneg hlamY (colLaplacianQuad_nonneg hLY P)]

/-- Laplacian energy bound (`main.tex` L487–492):
$\lambda_x \langle \pi^\star, L_X \pi^\star \rangle + \lambda_y \langle \pi^\star, \pi^\star L_Y
\rangle \le F(\pi^\star) - \tau_\lambda(C)$. -/
theorem laplacian_quad_sum_le_lapOTValue_sub_entropicOTValue {ι κ : Type*} [Fintype ι]
    [Fintype κ] {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : ι → ℝ} {b : κ → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix ι κ ℝ) {L_X : Matrix ι ι ℝ} {L_Y : Matrix κ κ ℝ}
    (hLX : L_X.PosSemidef) (hLY : L_Y.PosSemidef) :
    let P := lapOTMinimizer lamX lamY lam a b C L_X L_Y
    lamX * rowLaplacianQuad L_X P + lamY * colLaplacianQuad L_Y P ≤
      lapOTValue lamX lamY lam a b C L_X L_Y - entropicOTValue lam a b C := by
  intro P
  have hP := lapOTMinimizer_mem hlamX hlamY hlam hne C hLX hLY
  rw [lapOTValue_eq_lapOTObjective_of_isMinOn lamX lamY lam C L_X L_Y hP
    (isMinOn_lapOTMinimizer hlamX hlamY hlam hne C hLX hLY), lapOTObjective_def]
  have htau := entropicOTValue_le_of_mem lam C hP
  rw [entropicOTObjective_def] at htau
  linarith

/-- Unconditional multiplicative left spectral projection bound (`main.tex` L495–503):
$\lambda_x \mu_{\ell+1}^X \|\pi^\star - P_{X,\ell} \pi^\star\|_{\mathrm{F}}^2 \le
F(\pi^\star) - \tau_\lambda(C)$ for any PSD matrix $L_X$ and $\ell < n$. -/
theorem mul_eig_mul_norm_sq_sub_spectralProj_mul_le {n ℓ : ℕ} {κ : Type*} [Fintype κ]
    {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : κ → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix (Fin n) κ ℝ) {L_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ}
    {L_Y : Matrix κ κ ℝ} (hLX : L_X.PosSemidef) (hLY : L_Y.PosSemidef)
    (hEigX : IsAscendingEigenDecomp L_X Φ_X μ_X) (hℓ : ℓ < n) :
    let P := lapOTMinimizer lamX lamY lam a b C L_X L_Y
    lamX * μ_X ⟨ℓ, hℓ⟩ * ‖P - spectralProj Φ_X hℓ.le * P‖ ^ 2 ≤
      lapOTObjective lamX lamY lam C L_X L_Y P - entropicOTValue lam a b C := by
  intro P
  have hP := lapOTMinimizer_mem hlamX hlamY hlam hne C hLX hLY
  have hsum := laplacian_quad_sum_le_lapOTValue_sub_entropicOTValue hlamX hlamY hlam hne C hLX hLY
  dsimp only at hsum
  rw [lapOTValue_eq_lapOTObjective_of_isMinOn lamX lamY lam C L_X L_Y hP
    (isMinOn_lapOTMinimizer hlamX hlamY hlam hne C hLX hLY)] at hsum
  have hray := rayleigh_tail_le_rowLaplacianQuad hEigX hLX hℓ P
  have hqY : 0 ≤ lamY * colLaplacianQuad L_Y P := mul_nonneg hlamY (colLaplacianQuad_nonneg hLY P)
  calc lamX * μ_X ⟨ℓ, hℓ⟩ * ‖P - spectralProj Φ_X hℓ.le * P‖ ^ 2
        = lamX * (μ_X ⟨ℓ, hℓ⟩ * ‖P - spectralProj Φ_X hℓ.le * P‖ ^ 2) := by ring
    _ ≤ lamX * rowLaplacianQuad L_X P := mul_le_mul_of_nonneg_left hray hlamX
    _ ≤ lapOTObjective lamX lamY lam C L_X L_Y P - entropicOTValue lam a b C := by linarith

/-- Unconditional multiplicative right spectral projection bound (`main.tex` L495–505):
$\lambda_y \mu_{h+1}^Y \|\pi^\star - \pi^\star P_{Y,h}\|_{\mathrm{F}}^2 \le
F(\pi^\star) - \tau_\lambda(C)$ for any PSD matrix $L_Y$ and $h < m$. -/
theorem mul_eig_mul_norm_sq_sub_mul_spectralProj_le {ι : Type*} [Fintype ι] {m h : ℕ}
    {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : ι → ℝ} {b : Fin m → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix ι (Fin m) ℝ) {L_X : Matrix ι ι ℝ}
    {L_Y Φ_Y : Matrix (Fin m) (Fin m) ℝ} {μ_Y : Fin m → ℝ}
    (hLX : L_X.PosSemidef) (hLY : L_Y.PosSemidef)
    (hEigY : IsAscendingEigenDecomp L_Y Φ_Y μ_Y) (hh : h < m) :
    let P := lapOTMinimizer lamX lamY lam a b C L_X L_Y
    lamY * μ_Y ⟨h, hh⟩ * ‖P - P * spectralProj Φ_Y hh.le‖ ^ 2 ≤
      lapOTObjective lamX lamY lam C L_X L_Y P - entropicOTValue lam a b C := by
  intro P
  have hP := lapOTMinimizer_mem hlamX hlamY hlam hne C hLX hLY
  have hsum := laplacian_quad_sum_le_lapOTValue_sub_entropicOTValue hlamX hlamY hlam hne C hLX hLY
  dsimp only at hsum
  rw [lapOTValue_eq_lapOTObjective_of_isMinOn lamX lamY lam C L_X L_Y hP
    (isMinOn_lapOTMinimizer hlamX hlamY hlam hne C hLX hLY)] at hsum
  have hray := rayleigh_tail_le_colLaplacianQuad hEigY hLY hh P
  have hqX : 0 ≤ lamX * rowLaplacianQuad L_X P := mul_nonneg hlamX (rowLaplacianQuad_nonneg hLX P)
  calc lamY * μ_Y ⟨h, hh⟩ * ‖P - P * spectralProj Φ_Y hh.le‖ ^ 2
        = lamY * (μ_Y ⟨h, hh⟩ * ‖P - P * spectralProj Φ_Y hh.le‖ ^ 2) := by ring
    _ ≤ lamY * colLaplacianQuad L_Y P := mul_le_mul_of_nonneg_left hray hlamY
    _ ≤ lapOTObjective lamX lamY lam C L_X L_Y P - entropicOTValue lam a b C := by linarith

/-- Proposition 2 (`prop:proj_second_bound`, left bound, `main.tex` L464–466):
$\|\pi^\star - P_{X,\ell}\pi^\star\|_{\mathrm{F}}^2 \le (F(\pi^\star) - \tau_\lambda(C)) /
(\lambda_x \mu_{\ell+1}^X)$ whenever $\lambda_x > 0$ and $\mu_{\ell+1}^X > 0$. -/
theorem norm_sq_lapOTMinimizer_sub_spectralProj_mul_le_valueGap {n ℓ : ℕ} {κ : Type*} [Fintype κ]
    {lamX lamY lam : ℝ} (hlamX : 0 < lamX) (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : κ → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix (Fin n) κ ℝ) {L_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ}
    {L_Y : Matrix κ κ ℝ} (hLX : L_X.PosSemidef) (hLY : L_Y.PosSemidef)
    (hEigX : IsAscendingEigenDecomp L_X Φ_X μ_X) (hℓ : ℓ < n) (hμ : 0 < μ_X ⟨ℓ, hℓ⟩) :
    let P := lapOTMinimizer lamX lamY lam a b C L_X L_Y
    ‖P - spectralProj Φ_X hℓ.le * P‖ ^ 2 ≤
      (lapOTObjective lamX lamY lam C L_X L_Y P - entropicOTValue lam a b C) /
        (lamX * μ_X ⟨ℓ, hℓ⟩) := by
  intro P
  rw [le_div_iff₀ (mul_pos hlamX hμ), mul_comm]
  exact mul_eig_mul_norm_sq_sub_spectralProj_mul_le hlamX.le hlamY hlam hne C hLX hLY hEigX hℓ

/-- Proposition 2 (`prop:proj_second_bound`, right bound, `main.tex` L470–472):
$\|\pi^\star - \pi^\star P_{Y,h}\|_{\mathrm{F}}^2 \le (F(\pi^\star) - \tau_\lambda(C)) /
(\lambda_y \mu_{h+1}^Y)$ whenever $\lambda_y > 0$ and $\mu_{h+1}^Y > 0$. -/
theorem norm_sq_lapOTMinimizer_sub_mul_spectralProj_le_valueGap {ι : Type*} [Fintype ι] {m h : ℕ}
    {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 < lamY) (hlam : 0 < lam)
    {a : ι → ℝ} {b : Fin m → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix ι (Fin m) ℝ) {L_X : Matrix ι ι ℝ}
    {L_Y Φ_Y : Matrix (Fin m) (Fin m) ℝ} {μ_Y : Fin m → ℝ}
    (hLX : L_X.PosSemidef) (hLY : L_Y.PosSemidef)
    (hEigY : IsAscendingEigenDecomp L_Y Φ_Y μ_Y) (hh : h < m) (hμ : 0 < μ_Y ⟨h, hh⟩) :
    let P := lapOTMinimizer lamX lamY lam a b C L_X L_Y
    ‖P - P * spectralProj Φ_Y hh.le‖ ^ 2 ≤
      (lapOTObjective lamX lamY lam C L_X L_Y P - entropicOTValue lam a b C) /
        (lamY * μ_Y ⟨h, hh⟩) := by
  intro P
  rw [le_div_iff₀ (mul_pos hlamY hμ), mul_comm]
  exact mul_eig_mul_norm_sq_sub_mul_spectralProj_le hlamX hlamY.le hlam hne C hLX hLY hEigY hh

/-- Full Proposition 2 (`\label{prop:proj_second_bound}`, `main.tex` L454–475): simultaneous
one-sided Frobenius bounds for arbitrary positive semidefinite graph Laplacians $L_X, L_Y$. -/
theorem lapOTMinimizer_proj_second_bound {n m ℓ h : ℕ}
    {lamX lamY lam : ℝ} (hlamX : 0 < lamX) (hlamY : 0 < lamY) (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : Fin m → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix (Fin n) (Fin m) ℝ)
    {L_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ}
    {L_Y Φ_Y : Matrix (Fin m) (Fin m) ℝ} {μ_Y : Fin m → ℝ}
    (hLX : L_X.PosSemidef) (hLY : L_Y.PosSemidef)
    (hEigX : IsAscendingEigenDecomp L_X Φ_X μ_X) (hEigY : IsAscendingEigenDecomp L_Y Φ_Y μ_Y)
    (hℓ : ℓ < n) (hh : h < m) (hμX : 0 < μ_X ⟨ℓ, hℓ⟩) (hμY : 0 < μ_Y ⟨h, hh⟩) :
    let P := lapOTMinimizer lamX lamY lam a b C L_X L_Y
    ‖P - spectralProj Φ_X hℓ.le * P‖ ^ 2 ≤
        (lapOTObjective lamX lamY lam C L_X L_Y P - entropicOTValue lam a b C) /
          (lamX * μ_X ⟨ℓ, hℓ⟩) ∧
      ‖P - P * spectralProj Φ_Y hh.le‖ ^ 2 ≤
        (lapOTObjective lamX lamY lam C L_X L_Y P - entropicOTValue lam a b C) /
          (lamY * μ_Y ⟨h, hh⟩) :=
  ⟨norm_sq_lapOTMinimizer_sub_spectralProj_mul_le_valueGap hlamX hlamY.le hlam hne C hLX hLY
      hEigX hℓ hμX,
    norm_sq_lapOTMinimizer_sub_mul_spectralProj_le_valueGap hlamX.le hlamY hlam hne C hLX hLY
      hEigY hh hμY⟩

/-- Two-sided Frobenius projection bound (`main.tex` L507–523):
$\|\pi^\star - P_{X,\ell}\pi^\star P_{Y,h}\|_{\mathrm{F}} \le
\sqrt{(F(\pi^\star) - \tau_\lambda(C)) / (\lambda_x \mu_{\ell+1}^X)} +
\sqrt{(F(\pi^\star) - \tau_\lambda(C)) / (\lambda_y \mu_{h+1}^Y)}$. -/
theorem norm_lapOTMinimizer_sub_twoSided_spectralProj_le {n m ℓ h : ℕ}
    {lamX lamY lam : ℝ} (hlamX : 0 < lamX) (hlamY : 0 < lamY) (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : Fin m → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix (Fin n) (Fin m) ℝ)
    {L_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ}
    {L_Y Φ_Y : Matrix (Fin m) (Fin m) ℝ} {μ_Y : Fin m → ℝ}
    (hLX : L_X.PosSemidef) (hLY : L_Y.PosSemidef)
    (hEigX : IsAscendingEigenDecomp L_X Φ_X μ_X) (hEigY : IsAscendingEigenDecomp L_Y Φ_Y μ_Y)
    (hℓ : ℓ < n) (hh : h < m) (hμX : 0 < μ_X ⟨ℓ, hℓ⟩) (hμY : 0 < μ_Y ⟨h, hh⟩) :
    let P := lapOTMinimizer lamX lamY lam a b C L_X L_Y
    ‖P - spectralProj Φ_X hℓ.le * P * spectralProj Φ_Y hh.le‖ ≤
      Real.sqrt ((lapOTObjective lamX lamY lam C L_X L_Y P - entropicOTValue lam a b C) /
        (lamX * μ_X ⟨ℓ, hℓ⟩)) +
      Real.sqrt ((lapOTObjective lamX lamY lam C L_X L_Y P - entropicOTValue lam a b C) /
        (lamY * μ_Y ⟨h, hh⟩)) := by
  intro P
  have hdecomp : P - spectralProj Φ_X hℓ.le * P * spectralProj Φ_Y hh.le =
      (P - spectralProj Φ_X hℓ.le * P) +
        spectralProj Φ_X hℓ.le * (P - P * spectralProj Φ_Y hh.le) := by
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hbd := lapOTMinimizer_proj_second_bound hlamX hlamY hlam hne C hLX hLY hEigX hEigY hℓ hh
    hμX hμY
  dsimp only at hbd
  have h1 : ‖P - spectralProj Φ_X hℓ.le * P‖ ≤
      Real.sqrt ((lapOTObjective lamX lamY lam C L_X L_Y P - entropicOTValue lam a b C) /
        (lamX * μ_X ⟨ℓ, hℓ⟩)) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hbd.1
  have h2 : ‖spectralProj Φ_X hℓ.le * (P - P * spectralProj Φ_Y hh.le)‖ ≤
      Real.sqrt ((lapOTObjective lamX lamY lam C L_X L_Y P - entropicOTValue lam a b C) /
        (lamY * μ_Y ⟨h, hh⟩)) := by
    refine (frobenius_norm_spectralProj_mul_le hEigX.orth hℓ.le _).trans ?_
    simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hbd.2
  rw [hdecomp]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Connected-graph specialization of Proposition 2 (`main.tex` L451–452, L525, L700): when
`similarityGraph K_X` and `similarityGraph K_Y` are connected, positive spectral gaps hold
automatically for all `1 ≤ ℓ < n` and `1 ≤ h < m`, yielding both one-sided bounds and the
two-sided Frobenius bound unconditionally. -/
theorem lapOTMinimizer_connected_proj_second_bound {n m ℓ h : ℕ}
    {lamX lamY lam : ℝ} (hlamX : 0 < lamX) (hlamY : 0 < lamY) (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : Fin m → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix (Fin n) (Fin m) ℝ)
    {K_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ}
    {K_Y Φ_Y : Matrix (Fin m) (Fin m) ℝ} {μ_Y : Fin m → ℝ}
    (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix)
    (hKYsym : K_Y.IsSymm) (hKYnn : K_Y.IsNonnegWeightMatrix)
    (hconnX : (similarityGraph K_X).Connected) (hconnY : (similarityGraph K_Y).Connected)
    (hEigX : IsAscendingEigenDecomp K_X.outLaplacian Φ_X μ_X)
    (hEigY : IsAscendingEigenDecomp K_Y.outLaplacian Φ_Y μ_Y)
    (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ < n) (hh1 : 1 ≤ h) (hh : h < m) :
    let P := lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian K_Y.outLaplacian
    ‖P - spectralProj Φ_X hℓ.le * P‖ ^ 2 ≤
        (lapOTObjective lamX lamY lam C K_X.outLaplacian K_Y.outLaplacian P -
          entropicOTValue lam a b C) / (lamX * μ_X ⟨ℓ, hℓ⟩) ∧
      ‖P - P * spectralProj Φ_Y hh.le‖ ^ 2 ≤
        (lapOTObjective lamX lamY lam C K_X.outLaplacian K_Y.outLaplacian P -
          entropicOTValue lam a b C) / (lamY * μ_Y ⟨h, hh⟩) ∧
      ‖P - spectralProj Φ_X hℓ.le * P * spectralProj Φ_Y hh.le‖ ≤
        Real.sqrt ((lapOTObjective lamX lamY lam C K_X.outLaplacian K_Y.outLaplacian P -
          entropicOTValue lam a b C) / (lamX * μ_X ⟨ℓ, hℓ⟩)) +
        Real.sqrt ((lapOTObjective lamX lamY lam C K_X.outLaplacian K_Y.outLaplacian P -
          entropicOTValue lam a b C) / (lamY * μ_Y ⟨h, hh⟩)) := by
  have hn : 1 < n := lt_of_le_of_lt hℓ1 hℓ
  have hm : 1 < m := lt_of_le_of_lt hh1 hh
  have hμX : 0 < μ_X ⟨ℓ, hℓ⟩ := lt_of_lt_of_le
    (eigenvalue_one_pos_of_connected hKXsym hKXnn hconnX hEigX hn)
    (hEigX.mono (Fin.mk_le_mk.mpr hℓ1))
  have hμY : 0 < μ_Y ⟨h, hh⟩ := lt_of_lt_of_le
    (eigenvalue_one_pos_of_connected hKYsym hKYnn hconnY hEigY hm)
    (hEigY.mono (Fin.mk_le_mk.mpr hh1))
  have hLX := posSemidef_outLaplacian hKXsym hKXnn
  have hLY := posSemidef_outLaplacian hKYsym hKYnn
  exact ⟨norm_sq_lapOTMinimizer_sub_spectralProj_mul_le_valueGap hlamX hlamY.le hlam hne C
      hLX hLY hEigX hℓ hμX,
    norm_sq_lapOTMinimizer_sub_mul_spectralProj_le_valueGap hlamX.le hlamY hlam hne C
      hLX hLY hEigY hh hμY,
    norm_lapOTMinimizer_sub_twoSided_spectralProj_le hlamX hlamY hlam hne C hLX hLY
      hEigX hEigY hℓ hh hμX hμY⟩

/-! ### 4. Joint Non-Vacuity Witnesses on `Fin 4` -/

/-- Similarity matrix on `Fin 4` consisting of two disconnected unit edges `(0, 1)` and `(2, 3)`. -/
def twoBlockSim4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]]

/-- Partition of `Fin 4` into `{0, 1}` and `{2, 3}`. -/
def twoBlockPartition4 : Fin 2 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {2, 3}

/-- Explicit orthogonal eigenbasis of `twoBlockSim4.outLaplacian`. -/
noncomputable def twoBlockEigenBasis4 : Matrix (Fin 4) (Fin 4) ℝ :=
  ((Real.sqrt 2)⁻¹) • Matrix.of ![![1, 0, 1, 0], ![1, 0, -1, 0], ![0, 1, 0, 1], ![0, 1, 0, -1]]

/-- Ascending eigenvalues `![0, 0, 2, 2]` of `twoBlockSim4.outLaplacian`. -/
def twoBlockEigenvalues4 : Fin 4 → ℝ := ![0, 0, 2, 2]

/-- Non-uniform block-constant probability marginal `(1/6, 1/6, 1/3, 1/3)` on `Fin 4`. -/
noncomputable def twoBlockMarginal4 : Fin 4 → ℝ := ![1 / 6, 1 / 6, 1 / 3, 1 / 3]

/-- Joint non-vacuity witness for Theorem 1, Corollary 1(iii), Proposition 1, and Proposition 2:
constructs a non-uniform marginal, two-component 4-vertex similarity graph, explicit ascending
eigendecomposition, and block-constant cost matrix satisfying all hypotheses simultaneously. -/
theorem joint_main_hypotheses_witness :
    twoBlockSim4.IsSymm ∧ twoBlockSim4.IsNonnegWeightMatrix ∧
      IsComponentPartition (similarityGraph twoBlockSim4) twoBlockPartition4 ∧
      twoBlockMarginal4 ∈ probSimplex (Fin 4) ∧
      IsBlockConstant twoBlockPartition4 twoBlockMarginal4 ∧
      IsAscendingEigenDecomp twoBlockSim4.outLaplacian twoBlockEigenBasis4 twoBlockEigenvalues4 ∧
      0 < twoBlockEigenvalues4 ⟨2, by decide⟩ ∧
      ∃ C : Matrix (Fin 4) (Fin 4) ℝ, C ≠ 0 ∧
        spectralProj twoBlockEigenBasis4 (by decide : 2 ≤ 4) * C *
          spectralProj twoBlockEigenBasis4 (by decide : 2 ≤ 4) = C := by
  have hsym : twoBlockSim4.IsSymm := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rfl
  have hnn : twoBlockSim4.IsNonnegWeightMatrix := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [twoBlockSim4]
  have hA : IsComponentPartition (similarityGraph twoBlockSim4) twoBlockPartition4 := by
    let G := similarityGraph twoBlockSim4
    have h01 : G.Adj 0 1 := (similarityGraph_adj_of_isSymm hsym 0 1).mpr
      ⟨by decide, by simp [twoBlockSim4]⟩
    have h23 : G.Adj 2 3 := (similarityGraph_adj_of_isSymm hsym 2 3).mpr
      ⟨by decide, by simp [twoBlockSim4]⟩
    have hc_adj : ∀ u v : Fin 4, G.Adj u v →
        (if u = 0 ∨ u = 1 then (0 : Fin 2) else 1) =
          (if v = 0 ∨ v = 1 then 0 else 1) := fun u v huv ↦ by
      have hpos := ((similarityGraph_adj_of_isSymm hsym u v).mp huv).2
      fin_cases u <;> fin_cases v <;> simp_all [twoBlockSim4]
    have hc_reach : ∀ u v : Fin 4, G.Reachable u v →
        (if u = 0 ∨ u = 1 then (0 : Fin 2) else 1) =
          (if v = 0 ∨ v = 1 then 0 else 1) := by
      rintro u v ⟨w⟩
      induction w with
      | nil => rfl
      | @cons x y z hxy _ ih => exact (hc_adj x y hxy).trans ih
    let c₀ := G.connectedComponentMk 0
    let c₁ := G.connectedComponentMk 2
    let toCC : Fin 2 → G.ConnectedComponent
      | 0 => c₀
      | 1 => c₁
    let invCC : G.ConnectedComponent → Fin 2 := SimpleGraph.ConnectedComponent.lift
      (fun i : Fin 4 ↦ if i = 0 ∨ i = 1 then 0 else 1) (fun u v p _ ↦ hc_reach u v p.reachable)
    have hleft : ∀ α : Fin 2, invCC (toCC α) = α := fun α ↦ by fin_cases α <;> rfl
    have hright : ∀ c : G.ConnectedComponent, toCC (invCC c) = c :=
      SimpleGraph.ConnectedComponent.ind fun i ↦ by
        fin_cases i
        · rfl
        · change c₀ = G.connectedComponentMk 1
          exact SimpleGraph.ConnectedComponent.eq.mpr h01.reachable
        · rfl
        · change c₁ = G.connectedComponentMk 3
          exact SimpleGraph.ConnectedComponent.eq.mpr h23.reachable
    rw [isComponentPartition_iff]
    refine ⟨⟨toCC, invCC, hleft, hright⟩, fun α ↦ ?_⟩
    ext i
    rw [Finset.mem_coe, SimpleGraph.ConnectedComponent.mem_supp_iff]
    change i ∈ twoBlockPartition4 α ↔ G.connectedComponentMk i = toCC α
    fin_cases α <;> fin_cases i <;> dsimp only [toCC, c₀, c₁] <;>
      rw [SimpleGraph.ConnectedComponent.eq]
    · exact iff_of_true (by decide) (SimpleGraph.Reachable.refl _)
    · exact iff_of_true (by decide) (by simpa using h01.reachable.symm)
    · exact iff_of_false (by decide) fun hr ↦ by have := hc_reach _ _ hr; simp at this
    · exact iff_of_false (by decide) fun hr ↦ by have := hc_reach _ _ hr; simp at this
    · exact iff_of_false (by decide) fun hr ↦ by have := hc_reach _ _ hr; simp at this
    · exact iff_of_false (by decide) fun hr ↦ by have := hc_reach _ _ hr; simp at this
    · exact iff_of_true (by decide) (SimpleGraph.Reachable.refl _)
    · exact iff_of_true (by decide) (by simpa using h23.reachable.symm)
  have ha_mem : twoBlockMarginal4 ∈ probSimplex (Fin 4) := by
    rw [mem_probSimplex_iff]
    refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_four, twoBlockMarginal4]; norm_num⟩
    fin_cases i <;> norm_num [twoBlockMarginal4]
  have ha_bc : IsBlockConstant twoBlockPartition4 twoBlockMarginal4 := by
    rw [isBlockConstant_iff]
    intro α i hi i' hi'
    fin_cases α <;>
      simp only [twoBlockPartition4, Finset.mem_insert, Finset.mem_singleton] at hi hi' <;>
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;> simp [twoBlockMarginal4]
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  let Q4 : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, 0, 1, 0], ![1, 0, -1, 0], ![0, 1, 0, 1], ![0, 1, 0, -1]]
  have hbasis : twoBlockEigenBasis4 = (Real.sqrt 2)⁻¹ • Q4 := rfl
  have horthQ : (2 : ℝ)⁻¹ • (Q4 * Q4ᵀ) = 1 := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [Q4] <;> norm_num
  have horth : twoBlockEigenBasis4 ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, hbasis]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2]
    exact horthQ
  have hmono : Monotone twoBlockEigenvalues4 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | norm_num [twoBlockEigenvalues4]
  have hfacQ : (2 : ℝ)⁻¹ • (Q4 * Matrix.diagonal twoBlockEigenvalues4 * Q4ᵀ) =
      twoBlockSim4.outLaplacian := by
    have hqd : ∀ i k, (Q4 * Matrix.diagonal twoBlockEigenvalues4) i k =
        Q4 i k * twoBlockEigenvalues4 k := fun i k ↦ by rw [Matrix.mul_diagonal]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, hqd, Matrix.transpose_apply,
      Matrix.outLaplacian_apply, Matrix.outWeight_def, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [twoBlockSim4, Q4, twoBlockEigenvalues4]
  have hfac : twoBlockSim4.outLaplacian =
      twoBlockEigenBasis4 * Matrix.diagonal twoBlockEigenvalues4 * twoBlockEigenBasis4ᵀ := by
    symm
    rw [hbasis]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2]
    exact hfacQ
  have hEig4 : IsAscendingEigenDecomp twoBlockSim4.outLaplacian
      twoBlockEigenBasis4 twoBlockEigenvalues4 := ⟨horth, hmono, hfac⟩
  let C : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    if (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) then 1 else 2
  have hCne : C ≠ 0 := fun h ↦ by
    have h00 := congrFun₂ h 0 0; norm_num [C] at h00
  have hC_row : spectralProj twoBlockEigenBasis4 (by decide : 2 ≤ 4) * C = C := by
    refine (spectralProj_mul_eq_self_iff_isBlockConstant hsym hnn hA hEig4 (by decide) C).mpr
      (isBlockConstant_iff.mpr fun α i hi i' hi' ↦ funext fun j ↦ ?_)
    fin_cases α <;>
      simp only [twoBlockPartition4, Finset.mem_insert, Finset.mem_singleton] at hi hi' <;>
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;> simp [C]
  have hC_col : C * spectralProj twoBlockEigenBasis4 (by decide : 2 ≤ 4) = C := by
    refine (mul_spectralProj_eq_self_iff_isBlockConstant hsym hnn hA hEig4 (by decide) C).mpr
      (isBlockConstant_iff.mpr fun β j hj j' hj' ↦ funext fun i ↦ ?_)
    fin_cases β <;>
      simp only [twoBlockPartition4, Finset.mem_insert, Finset.mem_singleton] at hj hj' <;>
      rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp [C]
  have hCfix : spectralProj twoBlockEigenBasis4 (by decide : 2 ≤ 4) * C *
      spectralProj twoBlockEigenBasis4 (by decide : 2 ≤ 4) = C := by
    rw [hC_row, hC_col]
  exact ⟨hsym, hnn, hA, ha_mem, ha_bc, hEig4, by simp [twoBlockEigenvalues4], C, hCne, hCfix⟩

/-- Connected 4-cycle similarity matrix on `Fin 4`. -/
def cycle4Sim : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, 0, 1], ![1, 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 1, 0]]

/-- Connected-graph witness for `lapOTMinimizer_connected_proj_second_bound` on `Fin 4`:
verifies symmetry, nonnegativity, graph connectivity, uniform simplex membership, and positive
algebraic connectivity on the 4-cycle. -/
theorem connected_proj_second_bound_witness :
    cycle4Sim.IsSymm ∧ cycle4Sim.IsNonnegWeightMatrix ∧
      (similarityGraph cycle4Sim).Connected ∧
      uniformProb 4 ∈ probSimplex (Fin 4) ∧
      ∃ Φ μ, IsAscendingEigenDecomp cycle4Sim.outLaplacian Φ μ ∧ 0 < μ ⟨1, by decide⟩ := by
  have hsym : cycle4Sim.IsSymm := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rfl
  have hnn : cycle4Sim.IsNonnegWeightMatrix := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [cycle4Sim]
  have hconn : (similarityGraph cycle4Sim).Connected := by
    let G := similarityGraph cycle4Sim
    have h01 : G.Adj 0 1 := (similarityGraph_adj_of_isSymm hsym 0 1).mpr
      ⟨by decide, by simp [cycle4Sim]⟩
    have h12 : G.Adj 1 2 := (similarityGraph_adj_of_isSymm hsym 1 2).mpr
      ⟨by decide, by simp [cycle4Sim]⟩
    have h23 : G.Adj 2 3 := (similarityGraph_adj_of_isSymm hsym 2 3).mpr
      ⟨by decide, by simp [cycle4Sim]⟩
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ x : Fin 4, G.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    exact (h0 u).symm.trans (h0 v)
  rcases exists_isAscendingEigenDecomp ((Matrix.isSymm_outLaplacian_iff _).mpr hsym) with
    ⟨Φ, μ, hEig⟩
  exact ⟨hsym, hnn, hconn, uniformProb_mem_probSimplex (by decide), Φ, μ, hEig,
    eigenvalue_one_pos_of_connected hsym hnn hconn hEig (by decide)⟩

end Papers.arxiv_2607_16178
