module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deniz Sezer, Shanukie Vithana, Sara
   Hastings-Simon, Souren Iwazian, "A Static Mean Field Game for Optimal Renewable Energy
   Investment", arXiv:2607.03976, https://arxiv.org/abs/2607.03976. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2607_03976.Defs
public import Papers.arxiv_2607_03976.FarkasLifting
public import Papers.arxiv_2607_03976.NashLimit
public import Papers.arxiv_2607_03976.PotentialGame
public import Papers.arxiv_2607_03976.WindAndCovariance
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2607_03976.VariationalIneq

/-!
# Source Discrepancy Counterexamples for the Static Renewable Investment MFG

This module formalizes explicit counterexamples documenting five mathematical discrepancies in
`StaticMFG.tex` (`arXiv:2607.03976`), proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on canonical Mathlib, TauCeti, and paper carriers with all
standing assumptions preserved.

## Main declarations

- `Papers.arxiv_2607_03976.not_posSemidef_dampenedOscKernel_twoD`,
  `not_isPositiveDefiniteSub_dampenedOscKernel_twoD`, `not_posSemidef_hybridFullCov_twoD`,
  `not_posSemidef_hybridFullCov_twoD_nontrivial_pca`,
  `not_posSemidef_dampenedOscKernel_twoD_of_lt_log_two`: $\mathbb{R}^2$ counterexamples to the
  Bochner positive-definiteness claim for `dampenedOscKernel` (`StaticMFG.tex:1032`,
  `\eqref{eq:covariance_kernel}`) and `hybridFullCov` (`StaticMFG.tex:1050`).
- `Papers.arxiv_2607_03976.theorem2_literal_without_density_false`: literal Theorem 2
  (`StaticMFG.tex:350-355`) fails without `IsFeasibleDensity cap cMax m`.
- `Papers.arxiv_2607_03976.mfe_proof_strict_gap_false`: refutes the strict gap claim
  $\inf_{X_{\max}} \tilde{F} - \sup_{X_{\max}^c} \tilde{F} > 0$ at `StaticMFG.tex:1665`.
- `Papers.arxiv_2607_03976.theorem3_uniqueness_false_of_posSemidef_singular`,
  `theorem3_optimality_false_of_neg_sig`: Theorem 3 (`StaticMFG.tex:444-455`) fails uniqueness
  for singular PSD covariance and optimality for
  $\sigma < 0$ (`StaticMFG.tex:1162`).
- `Papers.arxiv_2607_03976.theorem1_proof_delta_threshold_insufficient`: refutes the fixed-$N$
  $\delta$-neighborhood feasibility claim in the proof of Theorem 1 (`StaticMFG.tex:1579-1584`).
-/

public section

open scoped BigOperators Matrix ENNReal ComplexOrder
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2607_03976

section Kernel2DCounterexamples

private noncomputable def unitTrianglePoint : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![1, 0]
  | 2 => WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]

private noncomputable def scaledEquilateralTriangle (r : ℝ) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ r • unitTrianglePoint i

private lemma dist_unitTrianglePoint {i j : Fin 3} (hij : i ≠ j) :
    dist (unitTrianglePoint i) (unitTrianglePoint j) = 1 := by
  have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h01 : dist (unitTrianglePoint 0) (unitTrianglePoint 1) = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [unitTrianglePoint]
  have h02 : dist (unitTrianglePoint 0) (unitTrianglePoint 2) = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [unitTrianglePoint, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.dist_eq, zero_sub, abs_neg, sq_abs]
    rw [show ((1 / 2 : ℝ)) ^ 2 = 1 / 4 by norm_num, div_pow, hsqrt3]; norm_num
  have h12 : dist (unitTrianglePoint 1) (unitTrianglePoint 2) = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [unitTrianglePoint, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.dist_eq, zero_sub, abs_neg, sq_abs]
    rw [show ((1 : ℝ) - 1 / 2) ^ 2 = 1 / 4 by norm_num, div_pow, hsqrt3]; norm_num
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | exact h01 | exact h02 | exact h12 |
      exact (dist_comm _ _).trans h01 | exact (dist_comm _ _).trans h02 |
      exact (dist_comm _ _).trans h12

private lemma dist_scaledEquilateralTriangle {r : ℝ} (hr : 0 ≤ r) {i j : Fin 3} (hij : i ≠ j) :
    dist (scaledEquilateralTriangle r i) (scaledEquilateralTriangle r j) = r := by
  rw [scaledEquilateralTriangle, scaledEquilateralTriangle, dist_eq_norm, ← smul_sub,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, ← dist_eq_norm, dist_unitTrianglePoint hij,
    mul_one]

private lemma not_posSemidef_dampenedOscKernel_scaledEquilateral {lam theta : ℝ}
    (htheta : 0 < theta) (hexp : (1 / 2 : ℝ) < Real.exp (-(lam * Real.pi / theta))) :
    ¬ (Matrix.of fun i j : Fin 3 ↦
        dampenedOscKernel lam theta
          (dist (scaledEquilateralTriangle (Real.pi / theta) i)
            (scaledEquilateralTriangle (Real.pi / theta) j))).PosSemidef := by
  intro hK
  let r : ℝ := Real.pi / theta
  have hr : 0 ≤ r := (div_pos Real.pi_pos htheta).le
  let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
    dampenedOscKernel lam theta
      (dist (scaledEquilateralTriangle r i) (scaledEquilateralTriangle r j))
  have hdiag (i : Fin 3) : K i i = 1 := by simp [K, dist_self, dampenedOscKernel_zero]
  have hoff {i j : Fin 3} (hij : i ≠ j) :
      K i j = -Real.exp (-(lam * Real.pi / theta)) := by
    simp only [K, Matrix.of_apply, dist_scaledEquilateralTriangle hr hij, dampenedOscKernel_def]
    have harg1 : -lam * r = -(lam * Real.pi / theta) := by simp only [r]; ring
    have harg2 : theta * r = Real.pi := by simp only [r]; exact mul_div_cancel₀ _ htheta.ne'
    rw [harg1, harg2, Real.cos_pi, mul_neg_one]
  let v : Fin 3 → ℝ := ![1, 1, 1]
  have hnonneg : 0 ≤ star v ⬝ᵥ (K *ᵥ v) := hK.dotProduct_mulVec_nonneg v
  have hquad : star v ⬝ᵥ (K *ᵥ v) = 3 - 6 * Real.exp (-(lam * Real.pi / theta)) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, one_mul, mul_one]
    rw [hdiag 0, hdiag 1, hdiag 2,
      hoff (by decide : (0 : Fin 3) ≠ 1), hoff (by decide : (0 : Fin 3) ≠ 2),
      hoff (by decide : (1 : Fin 3) ≠ 0), hoff (by decide : (1 : Fin 3) ≠ 2),
      hoff (by decide : (2 : Fin 3) ≠ 0), hoff (by decide : (2 : Fin 3) ≠ 1)]
    ring
  linarith

/-- Counterexample to the 2D Bochner positive-definiteness claim (`StaticMFG.tex:1032`,
`\eqref{eq:covariance_kernel}`): on a unit equilateral triangle in $\mathbb{R}^2$ with
$\lambda = 1/10$ and $\theta = \pi$, the distance-kernel matrix fails `PosSemidef`. -/
theorem not_posSemidef_dampenedOscKernel_twoD :
    ∃ X : Fin 3 → EuclideanSpace ℝ (Fin 2),
      (∀ i j : Fin 3, i ≠ j → dist (X i) (X j) = 1) ∧
      ¬ (Matrix.of fun i j : Fin 3 ↦
        dampenedOscKernel (1 / 10) Real.pi (dist (X i) (X j))).PosSemidef := by
  have hexp_pow : (Real.exp (1 / 10)) ^ (10 : ℕ) < (2 : ℝ) ^ (10 : ℕ) := by
    calc (Real.exp (1 / 10)) ^ (10 : ℕ) = Real.exp ((10 : ℕ) * (1 / 10 : ℝ)) :=
          (Real.exp_nat_mul (1 / 10) 10).symm
      _ = Real.exp 1 := by norm_num
      _ < 3 := Real.exp_one_lt_three
      _ < (2 : ℝ) ^ (10 : ℕ) := by norm_num
  have hexp_lt : Real.exp (1 / 10) < 2 :=
    (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : (10 : ℕ) ≠ 0)).mp
      hexp_pow
  have hexp : (1 / 2 : ℝ) < Real.exp (-((1 / 10 : ℝ) * Real.pi / Real.pi)) := by
    have hpi : (1 / 10 : ℝ) * Real.pi / Real.pi = 1 / 10 :=
      mul_div_cancel_right₀ _ Real.pi_ne_zero
    rw [hpi, Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr hexp_lt
  have hpi_div : Real.pi / Real.pi = 1 := div_self Real.pi_ne_zero
  refine ⟨scaledEquilateralTriangle (Real.pi / Real.pi), fun i j hij ↦ ?_,
    not_posSemidef_dampenedOscKernel_scaledEquilateral Real.pi_pos hexp⟩
  rw [hpi_div, dist_scaledEquilateralTriangle zero_le_one hij]

/-- The radial dampened oscillation kernel $p \mapsto \exp(-\frac{1}{10}\|p\|)\cos(\pi\|p\|)$
fails `TauCeti.IsPositiveDefiniteSub` on $\mathbb{R}^2$ (`StaticMFG.tex:1032`). -/
theorem not_isPositiveDefiniteSub_dampenedOscKernel_twoD :
    ¬ TauCeti.IsPositiveDefiniteSub
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (dampenedOscKernel (1 / 10) Real.pi ‖p‖ : ℂ)) := by
  intro hPD
  obtain ⟨X, -, hnot⟩ := not_posSemidef_dampenedOscKernel_twoD
  have hsub := (TauCeti.isPositiveDefiniteSub_iff_posSemidef.mp hPD).submatrix X
  have heq : (Matrix.of fun i j : Fin 3 ↦
      (dampenedOscKernel (1 / 10) Real.pi (dist (X i) (X j)) : ℂ)) =
      Matrix.submatrix (fun a b : EuclideanSpace ℝ (Fin 2) ↦
        (dampenedOscKernel (1 / 10) Real.pi ‖a - b‖ : ℂ)) X X := by
    ext i j; rw [Matrix.of_apply, dist_eq_norm]; rfl
  exact hnot (Matrix.posSemidef_ofReal_iff.mp (heq ▸ hsub))

/-- Counterexample showing `hybridFullCov` (`StaticMFG.tex:1050`) fails `PosSemidef` in
$\mathbb{R}^2$ under valid parameters (`Phi = 0`, `eigVals = 0`, `residualVar = 1`, `0 < lam`,
`0 < theta`). -/
theorem not_posSemidef_hybridFullCov_twoD :
    ∃ (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (Phi : Matrix (Fin 3) (Fin 3) ℝ)
      (eigVals : Fin 3 → ℝ) (lam theta : ℝ),
      0 < lam ∧ 0 < theta ∧
      (∀ k : Fin 3, 0 ≤ eigVals k) ∧
      (∀ i : Fin 3, residualVar Phi eigVals i = 1) ∧
      ¬ (hybridFullCov Phi eigVals X lam theta).PosSemidef := by
  obtain ⟨X, -, hnot⟩ := not_posSemidef_dampenedOscKernel_twoD
  refine ⟨X, 0, 0, 1 / 10, Real.pi, by norm_num, Real.pi_pos, fun _ ↦ le_rfl,
    fun i ↦ by simp [residualVar_def], ?_⟩
  have heq : hybridFullCov (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 X (1 / 10) Real.pi =
      Matrix.of fun i j : Fin 3 ↦ dampenedOscKernel (1 / 10) Real.pi (dist (X i) (X j)) := by
    ext i j
    simp [hybridFullCov_apply, pcaRank3Cov_apply, hybridResidualCov_apply, residualVar_def]
  rw [heq]
  exact hnot

private noncomputable def pcaCounterexampleBasis : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if j = 0 then
      if i = 0 then 1 / Real.sqrt 2 else if i = 1 then -(1 / Real.sqrt 2) else 0
    else if j = 1 then
      if i = 0 then 1 / Real.sqrt 6
      else if i = 1 then 1 / Real.sqrt 6
      else if i = 2 then -(2 / Real.sqrt 6) else 0
    else if j = 2 then
      if i = 3 then 1 else 0
    else
      if i = 3 then 0 else 1 / Real.sqrt 3

/-- Stronger 2D counterexample showing `hybridFullCov` (`StaticMFG.tex:1050`) fails `PosSemidef`
even when `Phi` and `eigVals` come from the top-3 spatial eigenmodes of a genuine positive-definite
correlation matrix `C = Psi * diagonal allEigVals * Psiᵀ` (`C i i = 1`, `Psiᵀ * Psi = 1`,
top-3 modes explaining 87.5% of total trace variance, and pairwise distinct site locations `X`). -/
theorem not_posSemidef_hybridFullCov_twoD_nontrivial_pca :
    ∃ (X : Fin 4 → EuclideanSpace ℝ (Fin 2)) (C Psi : Matrix (Fin 4) (Fin 4) ℝ)
      (allEigVals : Fin 4 → ℝ) (Phi : Matrix (Fin 4) (Fin 3) ℝ) (eigVals : Fin 3 → ℝ)
      (lam theta : ℝ),
      0 < lam ∧ 0 < theta ∧ Function.Injective X ∧
      C.PosDef ∧ (∀ i : Fin 4, C i i = 1) ∧ Psiᵀ * Psi = 1 ∧
      C = Psi * Matrix.diagonal allEigVals * Psiᵀ ∧
      (∀ m : Fin 4, 0 < allEigVals m) ∧
      (∀ (k : Fin 3) (m : Fin 4), m.1 ≥ 3 → allEigVals m ≤ eigVals k) ∧
      (∀ i (k : Fin 3), Phi i k = Psi i k.castSucc) ∧
      (∀ k : Fin 3, eigVals k = allEigVals k.castSucc) ∧
      (∀ i : Fin 4, 0 ≤ residualVar Phi eigVals i) ∧
      ¬ (hybridFullCov Phi eigVals X lam theta).PosSemidef := by
  let X : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i = 0 then unitTrianglePoint 0
    else if i = 1 then unitTrianglePoint 1
    else if i = 2 then unitTrianglePoint 2
    else WithLp.toLp 2 ![2, 0]
  let Psi : Matrix (Fin 4) (Fin 4) ℝ := pcaCounterexampleBasis
  let allEigVals : Fin 4 → ℝ := fun m ↦
    if m = 0 then 5 / 4 else if m = 1 then 5 / 4 else if m = 2 then 1 else 1 / 2
  let C : Matrix (Fin 4) (Fin 4) ℝ := Psi * Matrix.diagonal allEigVals * Psiᵀ
  let Phi : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i k ↦ Psi i k.castSucc
  let eigVals : Fin 3 → ℝ := fun k ↦ allEigVals k.castSucc
  have h2i : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h3i : (Real.sqrt 3)⁻¹ ^ 2 = 1 / 3 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h6i : (Real.sqrt 6)⁻¹ ^ 2 = 1 / 6 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hPsi_orth : Psiᵀ * Psi = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp [Matrix.transpose_apply, Psi, pcaCounterexampleBasis, Fin.sum_univ_four] <;>
      ring_nf <;> simp only [h2i, h3i, h6i] <;> norm_num
  have hPsi_left : Psi * Psiᵀ = 1 := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp [Matrix.transpose_apply, Psi, pcaCounterexampleBasis, Fin.sum_univ_four] <;>
      ring_nf <;> simp only [h2i, h3i, h6i] <;> norm_num
  have hall_pos : ∀ m : Fin 4, 0 < allEigVals m := fun m ↦ by
    fin_cases m <;> norm_num [allEigVals]
  have hC_symm : C.IsSymm := by
    simp only [Matrix.IsSymm, C, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hC_pd : C.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hC_symm fun v hv ↦ ?_
    let u : Fin 4 → ℝ := Psiᵀ *ᵥ v
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hv0 : v = 0 := by
        calc v = (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
          _ = (Psi * Psiᵀ) *ᵥ v := by rw [hPsi_left]
          _ = Psi *ᵥ u := (Matrix.mulVec_mulVec v Psi Psiᵀ).symm
          _ = 0 := by rw [hu0, Matrix.mulVec_zero]
      exact hv hv0
    have hquad : star v ⬝ᵥ (C *ᵥ v) = ∑ m : Fin 4, allEigVals m * u m ^ 2 := by
      have hmul : C *ᵥ v = Psi *ᵥ (Matrix.diagonal allEigVals *ᵥ u) := by
        simp only [C, u, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      have hvec : v ᵥ* Psi = u := by
        ext m; simp [u, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [hmul, star_trivial, Matrix.dotProduct_mulVec, hvec]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hquad]
    obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hu_ne
    have hterm : 0 < allEigVals m₀ * u m₀ ^ 2 := mul_pos (hall_pos m₀) (sq_pos_of_ne_zero hm₀)
    have hle : allEigVals m₀ * u m₀ ^ 2 ≤ ∑ m : Fin 4, allEigVals m * u m ^ 2 :=
      Finset.single_le_sum (fun m _ ↦ mul_nonneg (hall_pos m).le (sq_nonneg _))
        (Finset.mem_univ m₀)
    linarith
  have hC_diag : ∀ i : Fin 4, C i i = 1 := by
    intro i
    rw [show C i i = ∑ m : Fin 4, Psi i m ^ 2 * allEigVals m by
      simp only [C, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [Matrix.diagonal_apply]; ring]
    fin_cases i <;>
      simp [Fin.sum_univ_four, Psi, pcaCounterexampleBasis, allEigVals] <;>
      ring_nf; simp only [h6i]; norm_num
  have hX0 : X 0 = unitTrianglePoint 0 := by simp [X]
  have hX1 : X 1 = unitTrianglePoint 1 := by simp [X]
  have hX2 : X 2 = unitTrianglePoint 2 := by simp [X]
  have hX3 : X 3 = WithLp.toLp 2 ![2, 0] := by simp [X]
  have hX_inj : Function.Injective X := by
    intro i j hij
    by_contra hne
    have h01 : unitTrianglePoint 0 ≠ unitTrianglePoint 1 := fun h ↦ by
      have hd := dist_unitTrianglePoint (by decide : (0 : Fin 3) ≠ 1)
      rw [h, dist_self] at hd; norm_num at hd
    have h02 : unitTrianglePoint 0 ≠ unitTrianglePoint 2 := fun h ↦ by
      have hd := dist_unitTrianglePoint (by decide : (0 : Fin 3) ≠ 2)
      rw [h, dist_self] at hd; norm_num at hd
    have h12 : unitTrianglePoint 1 ≠ unitTrianglePoint 2 := fun h ↦ by
      have hd := dist_unitTrianglePoint (by decide : (1 : Fin 3) ≠ 2)
      rw [h, dist_self] at hd; norm_num at hd
    have h3 : ∀ k : Fin 3, unitTrianglePoint k ≠ WithLp.toLp 2 ![2, 0] := fun k hk ↦ by
      have hc := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 0) hk
      fin_cases k <;> simp [unitTrianglePoint] at hc; norm_num at hc
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hne
    all_goals simp only [hX0, hX1, hX2, hX3] at hij
    all_goals first | exact h01 hij | exact h01 hij.symm |
      exact h02 hij | exact h02 hij.symm | exact h12 hij | exact h12 hij.symm |
      exact h3 _ hij | exact h3 _ hij.symm
  have hres_nonneg : ∀ i : Fin 4, 0 ≤ residualVar Phi eigVals i := fun i ↦
    residualVar_nonneg_of_spectral_decomp (le_refl 3 |>.trans (by decide)) Phi eigVals C Psi
      allEigVals (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun m ↦ (hall_pos m).le) rfl (hC_diag i)
  have hr0 : residualVar Phi eigVals 0 = 1 / 6 := by
    rw [residualVar_def, Fin.sum_univ_three]
    simp [Phi, eigVals, Psi, pcaCounterexampleBasis, allEigVals]
    ring_nf
  have hr1 : residualVar Phi eigVals 1 = 1 / 6 := by
    rw [residualVar_def, Fin.sum_univ_three]
    simp [Phi, eigVals, Psi, pcaCounterexampleBasis, allEigVals]
    ring_nf
  have hr2 : residualVar Phi eigVals 2 = 1 / 6 := by
    rw [residualVar_def, Fin.sum_univ_three]
    simp [Phi, eigVals, Psi, pcaCounterexampleBasis, allEigVals]
    ring_nf; simp only [h6i]; norm_num
  have hexp_pow : (Real.exp (1 / 10)) ^ (10 : ℕ) < (2 : ℝ) ^ (10 : ℕ) := by
    calc (Real.exp (1 / 10)) ^ (10 : ℕ) = Real.exp ((10 : ℕ) * (1 / 10 : ℝ)) :=
          (Real.exp_nat_mul (1 / 10) 10).symm
      _ = Real.exp 1 := by norm_num
      _ < 3 := Real.exp_one_lt_three
      _ < (2 : ℝ) ^ (10 : ℕ) := by norm_num
  have hexp_lt : Real.exp (1 / 10) < 2 :=
    (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : (10 : ℕ) ≠ 0)).mp
      hexp_pow
  have hexp : (1 / 2 : ℝ) < Real.exp (-(1 / 10 : ℝ)) := by
    rw [Real.exp_neg, one_div]; exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr hexp_lt
  refine ⟨X, C, Psi, allEigVals, Phi, eigVals, 1 / 10, Real.pi, by norm_num, Real.pi_pos,
    hX_inj, hC_pd, hC_diag, hPsi_orth, rfl, hall_pos, ?_, fun _ _ ↦ rfl, fun _ ↦ rfl,
    hres_nonneg, ?_⟩
  · intro k m hm
    fin_cases m <;> simp at hm
    fin_cases k <;> norm_num [eigVals, allEigVals]
  · intro hPD
    let v : Fin 4 → ℝ := fun i ↦ if i = 3 then 0 else 1
    have hnonneg : 0 ≤ star v ⬝ᵥ (hybridFullCov Phi eigVals X (1 / 10) Real.pi *ᵥ v) :=
      hPD.dotProduct_mulVec_nonneg v
    have hpca0 : star v ⬝ᵥ (pcaRank3Cov Phi eigVals *ᵥ v) = 0 := by
      have horth : ∀ k : Fin 3, ∑ i : Fin 4, v i * Phi i k = 0 := fun k ↦ by
        fin_cases k <;> simp [Fin.sum_univ_four, v, Phi, Psi, pcaCounterexampleBasis]; ring
      have hquad : star v ⬝ᵥ (pcaRank3Cov Phi eigVals *ᵥ v) =
          ∑ k : Fin 3, eigVals k * (∑ i : Fin 4, v i * Phi i k) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, pcaRank3Cov_apply]
        calc ∑ i : Fin 4, v i * ∑ j : Fin 4, (∑ k : Fin 3, Phi i k * Phi j k * eigVals k) * v j
            = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 3,
                eigVals k * (v i * Phi i k) * (v j * Phi j k) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ∑ i : Fin 4, ∑ k : Fin 3, ∑ j : Fin 4,
                eigVals k * (v i * Phi i k) * (v j * Phi j k) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ k : Fin 3, ∑ i : Fin 4, ∑ j : Fin 4,
                eigVals k * (v i * Phi i k) * (v j * Phi j k) := Finset.sum_comm
          _ = ∑ k : Fin 3, eigVals k * (∑ i : Fin 4, v i * Phi i k) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hquad]; simp only [horth, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Finset.sum_const_zero]
    have hoff3 {i j : Fin 3} (hij : i ≠ j) : dampenedOscKernel (1 / 10) Real.pi
        (dist (unitTrianglePoint i) (unitTrianglePoint j)) = -Real.exp (-(1 / 10)) := by
      rw [dist_unitTrianglePoint hij, dampenedOscKernel_def, mul_one, mul_one, Real.cos_pi]; ring
    have hsq : Real.sqrt ((1 / 6 : ℝ) * (1 / 6)) = 1 / 6 := Real.sqrt_mul_self (by norm_num)
    have hres_quad : star v ⬝ᵥ (hybridResidualCov Phi eigVals X (1 / 10) Real.pi *ᵥ v) =
        (3 - 6 * Real.exp (-(1 / 10))) / 6 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, star_trivial,
        hybridResidualCov_apply, v, hr0, hr1, hr2, hsq, hX0, hX1, hX2, dist_self,
        dampenedOscKernel_zero]
      simp only [Fin.reduceEq, ↓reduceIte, mul_one, zero_mul, mul_zero, add_zero, one_mul,
        hoff3 (by decide : (0 : Fin 3) ≠ 1), hoff3 (by decide : (0 : Fin 3) ≠ 2),
        hoff3 (by decide : (1 : Fin 3) ≠ 0), hoff3 (by decide : (1 : Fin 3) ≠ 2),
        hoff3 (by decide : (2 : Fin 3) ≠ 0), hoff3 (by decide : (2 : Fin 3) ≠ 1)]
      ring
    have hsplit : star v ⬝ᵥ (hybridFullCov Phi eigVals X (1 / 10) Real.pi *ᵥ v) =
        star v ⬝ᵥ (pcaRank3Cov Phi eigVals *ᵥ v) +
          star v ⬝ᵥ (hybridResidualCov Phi eigVals X (1 / 10) Real.pi *ᵥ v) := by
      rw [hybridFullCov_def, Matrix.add_mulVec, dotProduct_add]
    linarith [hsplit, hpca0, hres_quad]

/-- General 2D Bochner counterexample (`StaticMFG.tex:1032`): for any parameters `0 ≤ lam` and
`0 < theta` with `lam * π / theta < log 2`, a scaled equilateral triangle in $\mathbb{R}^2$ gives
a bounded correlation matrix (`|K i j| ≤ 1`) failing `PosSemidef`. -/
theorem not_posSemidef_dampenedOscKernel_twoD_of_lt_log_two
    {lam theta : ℝ} (hlam : 0 ≤ lam) (htheta : 0 < theta)
    (hlt : lam * Real.pi / theta < Real.log 2) :
    ∃ X : Fin 3 → EuclideanSpace ℝ (Fin 2),
      (∀ i j : Fin 3, i ≠ j → dist (X i) (X j) = Real.pi / theta) ∧
      (∀ i j : Fin 3, |dampenedOscKernel lam theta (dist (X i) (X j))| ≤ 1) ∧
      ¬ (Matrix.of fun i j : Fin 3 ↦
        dampenedOscKernel lam theta (dist (X i) (X j))).PosSemidef := by
  have hexp_lt : Real.exp (lam * Real.pi / theta) < 2 := by
    calc Real.exp (lam * Real.pi / theta) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hlt
      _ = 2 := Real.exp_log (by norm_num)
  have hexp : (1 / 2 : ℝ) < Real.exp (-(lam * Real.pi / theta)) := by
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr hexp_lt
  refine ⟨scaledEquilateralTriangle (Real.pi / theta),
    fun i j hij ↦ dist_scaledEquilateralTriangle (div_pos Real.pi_pos htheta).le hij,
    fun i j ↦ abs_dampenedOscKernel_le_one theta hlam dist_nonneg,
    not_posSemidef_dampenedOscKernel_scaledEquilateral htheta hexp⟩

end Kernel2DCounterexamples

section UniformMeasureHelpers

private noncomputable def uniformFinMeasure (n : ℕ) : Measure (Fin n) :=
  (n : ℝ≥0∞)⁻¹ • ∑ ω : Fin n, Measure.dirac ω

private lemma isProbabilityMeasure_uniformFinMeasure {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (uniformFinMeasure n) := by
  refine ⟨?_⟩
  rw [uniformFinMeasure, ← Measure.sum_fintype, smul_apply,
    Measure.sum_apply _ MeasurableSet.univ, smul_eq_mul, tsum_fintype]
  simp only [measure_univ, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)

private lemma uniformFinMeasure_singleton (n : ℕ) (ω : Fin n) :
    MeasurableSet ({ω} : Set (Fin n)) ∧ uniformFinMeasure n {ω} = (n : ℝ≥0∞)⁻¹ := by
  refine ⟨measurableSet_singleton ω, ?_⟩
  rw [uniformFinMeasure, ← Measure.sum_fintype, smul_apply,
    Measure.sum_apply _ (measurableSet_singleton ω), smul_eq_mul, tsum_fintype]
  have hsum : (∑ ω' : Fin n, Measure.dirac ω' {ω}) = 1 := by
    rw [Finset.sum_eq_single_of_mem ω (Finset.mem_univ ω)]
    · simp [Measure.dirac_apply' _ (measurableSet_singleton ω)]
    · intro ω' _ hne; simp [Measure.dirac_apply' _ (measurableSet_singleton ω), Ne.symm hne]
  rw [hsum, mul_one]

private lemma memLp_fin {n : ℕ} (P : Measure (Fin n)) [IsFiniteMeasure P] (f : Fin n → ℝ) :
    MemLp f 2 P :=
  MemLp.of_bound (Measurable.of_discrete (f := f)).aestronglyMeasurable (∑ ω : Fin n, |f ω|)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun ω ↦ |f ω|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ ω))

private lemma integral_finset_dirac {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℝ) :
    ∫ ω, f ω ∂(∑ ω' ∈ s, Measure.dirac ω') = ∑ ω' ∈ s, f ω' := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfin : IsFiniteMeasure (∑ ω' ∈ s, Measure.dirac ω') := inferInstance
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure ((memLp_fin _ f).integrable one_le_two)
        ((memLp_fin _ f).integrable one_le_two), integral_dirac, ih]

private lemma integral_uniformFinMeasure {n : ℕ} (f : Fin n → ℝ) :
    ∫ ω, f ω ∂(uniformFinMeasure n) = (n : ℝ)⁻¹ * ∑ ω : Fin n, f ω := by
  rw [uniformFinMeasure, integral_smul_measure, integral_finset_dirac,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

private lemma expectedCF_uniformFinMeasure {ιX : Type*} {n : ℕ}
    (W : ιX → Fin n → ℝ) (x : ιX) :
    expectedCF (uniformFinMeasure n) W x = (n : ℝ)⁻¹ * ∑ ω : Fin n, W x ω := by
  rw [expectedCF_def, integral_uniformFinMeasure]

private lemma windCovMatrix_uniformFinMeasure {ιX : Type*} {n : ℕ} (hn : 0 < n)
    (W : ιX → Fin n → ℝ) (x y : ιX) :
    windCovMatrix (uniformFinMeasure n) W x y =
      (n : ℝ)⁻¹ * (∑ ω : Fin n, W x ω * W y ω) -
        ((n : ℝ)⁻¹ * ∑ ω : Fin n, W x ω) * ((n : ℝ)⁻¹ * ∑ ω : Fin n, W y ω) := by
  have hprob : IsProbabilityMeasure (uniformFinMeasure n) :=
    isProbabilityMeasure_uniformFinMeasure hn
  rw [windCovMatrix_apply, covariance_eq_sub (memLp_fin _ (W x)) (memLp_fin _ (W y)),
    integral_uniformFinMeasure, integral_uniformFinMeasure, integral_uniformFinMeasure]
  simp only [Pi.mul_apply]

end UniformMeasureHelpers

section GameAndPotentialCounterexamples

private lemma isProbDist_twoPoint {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbDist (fun p : Fin 2 × Fin 2 ↦
      if p = (1, 0) then a else if p = (1, 1) then b else 0) :=
  isProbDist_iff.mpr ⟨fun ⟨i, x⟩ ↦ by fin_cases i <;> fin_cases x <;> simp [ha, hb],
    by simp [Fintype.sum_prod_type, Fin.sum_univ_two, hab]⟩

private lemma fin3DiagWind_props {a : ℝ} (ha : a ≠ 0) :
    ∃ (P : Measure (Fin 3)) (W : Fin 2 → Fin 3 → ℝ),
      IsProbabilityMeasure P ∧
      (∀ ω : Fin 3, MeasurableSet ({ω} : Set (Fin 3)) ∧ P {ω} = (3 : ℝ≥0∞)⁻¹) ∧
      (∀ x, MemLp (W x) 2 P) ∧ expectedCF P W 0 = a / 3 ∧ expectedCF P W 1 = 1 / 3 ∧
      windCovMatrix P W 0 0 = 2 * a ^ 2 / 9 ∧ windCovMatrix P W 0 1 = -a / 9 ∧
      windCovMatrix P W 1 0 = -a / 9 ∧ windCovMatrix P W 1 1 = 2 / 9 ∧
      (windCovMatrix P W).PosDef := by
  let P : Measure (Fin 3) := uniformFinMeasure 3
  let W : Fin 2 → Fin 3 → ℝ := fun x ↦ if x = 0 then ![a, 0, 0] else ![0, 1, 0]
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_uniformFinMeasure (by norm_num)
  have hmemLp : ∀ x, MemLp (W x) 2 P := fun x ↦ memLp_fin P (W x)
  have hE0 : expectedCF P W 0 = a / 3 := by
    rw [expectedCF_uniformFinMeasure]; simp [W, Fin.sum_univ_three]; ring
  have hE1 : expectedCF P W 1 = 1 / 3 := by
    rw [expectedCF_uniformFinMeasure]; simp [W, Fin.sum_univ_three]
  have hC00 : windCovMatrix P W 0 0 = 2 * a ^ 2 / 9 := by
    rw [windCovMatrix_uniformFinMeasure (by norm_num)]; simp [W, Fin.sum_univ_three]; ring
  have hC01 : windCovMatrix P W 0 1 = -a / 9 := by
    rw [windCovMatrix_uniformFinMeasure (by norm_num)]; simp [W, Fin.sum_univ_three]; ring
  have hC10 : windCovMatrix P W 1 0 = -a / 9 :=
    ((windCovMatrix_isSymm P W).apply 1 0).symm.trans hC01
  have hC11 : windCovMatrix P W 1 1 = 2 / 9 := by
    rw [windCovMatrix_uniformFinMeasure (by norm_num)]; simp [W, Fin.sum_univ_three]; norm_num
  have hC_pd : (windCovMatrix P W).PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos (windCovMatrix_isSymm P W) fun v hv ↦ by
      rw [show star v ⬝ᵥ (windCovMatrix P W *ᵥ v) =
          ((2 * a * v 0 - v 1) ^ 2 + 3 * v 1 ^ 2) / 18 by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
          hC00, hC01, hC10, hC11]; ring]
      by_cases hv1 : v 1 = 0
      · rw [hv1]
        have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> simp [h0, hv1])
        have hpos : 0 < (2 * a * v 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (by simp [ha]) hv0)
        nlinarith
      · nlinarith [sq_nonneg (2 * a * v 0 - v 1), sq_pos_of_ne_zero hv1]
  exact ⟨P, W, hP, uniformFinMeasure_singleton 3, hmemLp, hE0, hE1, hC00, hC01, hC10, hC11, hC_pd⟩

/-- Counterexample to the literal statement of Theorem 2 (`StaticMFG.tex:350-355`): without
enforcing the site density constraint `IsFeasibleDensity cap cMax m`,
a distribution `m` satisfying the total capacity constraint `eq:Total_capacity_constraint` can
strictly beat the MFG equilibrium `μ` even when `windCovMatrix P W` is `PosDef`. -/
theorem theorem2_literal_without_density_false :
    ∃ (P : Measure (Fin 3)) (W : Fin 2 → Fin 3 → ℝ) (cap : Fin 2 → ℝ)
      (lam sig cMax cMin cMaxCap : ℝ) (μ m : Fin 2 × Fin 2 → ℝ),
      IsProbabilityMeasure P ∧
      (∀ ω : Fin 3, MeasurableSet ({ω} : Set (Fin 3)) ∧ P {ω} = (3 : ℝ≥0∞)⁻¹) ∧
      (∀ x, MemLp (W x) 2 P) ∧ (windCovMatrix P W).PosDef ∧
      0 < lam ∧ 0 < sig ∧ 0 < cMin ∧ cMin < cMaxCap ∧ 0 < cMax ∧
      cMin ∈ Set.range cap ∧ cMaxCap ∈ Set.range cap ∧
      (∀ i, cap i ∈ Set.Icc cMin cMaxCap) ∧ (∀ i, 0 < cap i) ∧
      IsMFGSolution P W cap lam sig cMax μ ∧ IsProbDist m ∧
      (∑ x : Fin 2, tildeMu cap m x ∈ Set.Icc cMin cMaxCap) ∧
      ∑ x : Fin 2, tildeMu cap m x = ∑ x : Fin 2, tildeMu cap μ x ∧
      ∑ p : Fin 2 × Fin 2, payoffF P W cap lam sig p μ * μ p <
        ∑ p : Fin 2 × Fin 2, payoffF P W cap lam sig p μ * m p := by
  obtain ⟨P, W, hP_prob, hP_single, hmemLp, hE0, hE1, hC00, hC01, hC10, hC11, hC_pd⟩ :=
    fin3DiagWind_props (a := 6) (by norm_num)
  let cap : Fin 2 → ℝ := ![1, 2]; let lam : ℝ := 10; let sig : ℝ := 1
  let cMax : ℝ := 4 / 3; let cMin : ℝ := 1; let cMaxCap : ℝ := 2
  let μ : Fin 2 × Fin 2 → ℝ :=
    fun p ↦ if p = (1, 0) then 2 / 3 else if p = (1, 1) then 1 / 3 else 0
  let m : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (1, 0) then 1 else 0
  have hμ_prob : IsProbDist μ := isProbDist_twoPoint (by norm_num) (by norm_num) (by norm_num)
  have hm_prob : IsProbDist m :=
    isProbDist_iff.mpr ⟨fun ⟨i, x⟩ ↦ by fin_cases i <;> fin_cases x <;> simp [m], by simp [m]⟩
  have hμ0 : tildeMu cap μ 0 = 4 / 3 := by simp [tildeMu_apply, cap, μ]; norm_num
  have hμ1 : tildeMu cap μ 1 = 2 / 3 := by simp [tildeMu_apply, cap, μ]; norm_num
  have hm0 : tildeMu cap m 0 = 2 := by simp [tildeMu_apply, cap, m]
  have hm1 : tildeMu cap m 1 = 0 := by simp [tildeMu_apply, cap, m]
  have hF0 : tildeF P W lam sig (tildeMu cap μ) 0 = 88 / 9 := by
    simp only [tildeF_apply, Fin.sum_univ_two, hE0, hC00, hC01, hμ0, hμ1, lam, sig]; norm_num
  have hF1 : tildeF P W lam sig (tildeMu cap μ) 1 = 110 / 27 := by
    simp only [tildeF_apply, Fin.sum_univ_two, hE1, hC10, hC11, hμ0, hμ1, lam, sig]; norm_num
  have hμ_pos {i x : Fin 2} (h : 0 < μ (i, x)) : i = 1 := by
    revert i h; rw [Fin.forall_fin_two]; exact ⟨fun h ↦ by simp [μ] at h, fun _ ↦ rfl⟩
  have hsat {x : Fin 2} (h : tildeMu cap μ x = cMax) : x = 0 := by
    revert x h; rw [Fin.forall_fin_two, hμ0, hμ1]; exact ⟨fun _ ↦ rfl, fun h ↦ by linarith⟩
  have hunsat {y : Fin 2} (h : tildeMu cap μ y < cMax) : y = 1 := by
    revert y h; rw [Fin.forall_fin_two, hμ0, hμ1]; exact ⟨fun h ↦ by linarith, fun _ ↦ rfl⟩
  have hMFG : IsMFGSolution P W cap lam sig cMax μ := by
    rw [isMFGSolution_iff]
    refine ⟨hμ_prob, by rw [Fin.forall_fin_two, hμ0, hμ1]; constructor <;> norm_num [cMax],
      fun x hx i hi ↦ ⟨fun j y hy ↦ ?_, fun j _ ↦ ?_⟩, fun x hx i hi j y hy ↦ ?_⟩
    · obtain rfl := hsat hx; obtain rfl := hμ_pos hi; obtain rfl := hunsat hy
      revert j; rw [Fin.forall_fin_two]; simp only [payoffF_apply, hF0, hF1, cap]
      constructor <;> norm_num
    · obtain rfl := hsat hx; obtain rfl := hμ_pos hi
      revert j; rw [Fin.forall_fin_two]; simp only [payoffF_apply, hF0, cap]
      constructor <;> intro _ <;> norm_num
    · obtain rfl := hunsat hx; obtain rfl := hμ_pos hi; obtain rfl := hunsat hy
      revert j; rw [Fin.forall_fin_two]; simp only [payoffF_apply, hF1, cap]
      constructor <;> norm_num
  have hlt : ∑ p : Fin 2 × Fin 2, payoffF P W cap lam sig p μ * μ p <
      ∑ p : Fin 2 × Fin 2, payoffF P W cap lam sig p μ * m p := by
    rw [sum_payoffF_mul_eq_sum_tildeF_mul, sum_payoffF_mul_eq_sum_tildeF_mul]
    simp only [Fin.sum_univ_two, hF0, hF1, hμ0, hμ1, hm0, hm1]; norm_num
  refine ⟨P, W, cap, lam, sig, cMax, cMin, cMaxCap, μ, m, hP_prob, hP_single, hmemLp, hC_pd,
    by norm_num [lam], by norm_num [sig], by norm_num [cMin], by norm_num [cMin, cMaxCap],
    by norm_num [cMax], ⟨0, rfl⟩, ⟨1, rfl⟩, fun i ↦ by fin_cases i <;> simp [cap, cMin, cMaxCap],
    fun i ↦ by fin_cases i <;> norm_num [cap], hMFG, hm_prob,
    by rw [Fin.sum_univ_two, hm0, hm1]; constructor <;> norm_num [cMin, cMaxCap],
    by rw [Fin.sum_univ_two, Fin.sum_univ_two, hm0, hm1, hμ0, hμ1]; norm_num, hlt⟩

private lemma commonSingularFin2Setup :
    ∃ (P : Measure (Fin 2)) (W : Fin 2 → Fin 2 → ℝ) (cap : Fin 2 → ℝ)
      (lam sig cMax cMin cMaxCap : ℝ) (μ : Fin 2 × Fin 2 → ℝ),
      IsProbabilityMeasure P ∧
      (∀ ω : Fin 2, MeasurableSet ({ω} : Set (Fin 2)) ∧ P {ω} = (2 : ℝ≥0∞)⁻¹) ∧
      (∀ x, MemLp (W x) 2 P) ∧
      lam = 10 ∧ sig = 1 ∧ cMax = 4 / 3 ∧ cMin = 1 ∧ cMaxCap = 2 ∧ cap = ![1, 2] ∧
      tildeMu cap μ = ![4 / 3, 2 / 3] ∧
      (∀ x : Fin 2, tildeF P W lam sig (tildeMu cap μ) x = 9 / 2) ∧
      (∀ w : Fin 2 → ℝ, ∑ x : Fin 2, w x = 2 → reducedPotential P W lam sig w = 19 / 2) ∧
      IsMFGSolution P W cap lam sig cMax μ := by
  let P : Measure (Fin 2) := uniformFinMeasure 2
  let W : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let cap : Fin 2 → ℝ := ![1, 2]; let lam : ℝ := 10; let sig : ℝ := 1
  let cMax : ℝ := 4 / 3; let cMin : ℝ := 1; let cMaxCap : ℝ := 2
  let μ : Fin 2 × Fin 2 → ℝ :=
    fun p ↦ if p = (1, 0) then 2 / 3 else if p = (1, 1) then 1 / 3 else 0
  have hE (x : Fin 2) : expectedCF P W x = 1 / 2 := by
    rw [expectedCF_uniformFinMeasure]; simp [W, Fin.sum_univ_two]
  have hC (x y : Fin 2) : windCovMatrix P W x y = 1 / 4 := by
    rw [windCovMatrix_uniformFinMeasure (by norm_num)]; simp [W, Fin.sum_univ_two]; norm_num
  have hμ_prob : IsProbDist μ := isProbDist_twoPoint (by norm_num) (by norm_num) (by norm_num)
  have hμ0 : tildeMu cap μ 0 = 4 / 3 := by simp [tildeMu_apply, cap, μ]; norm_num
  have hμ1 : tildeMu cap μ 1 = 2 / 3 := by simp [tildeMu_apply, cap, μ]; norm_num
  have htilde : tildeMu cap μ = ![4 / 3, 2 / 3] :=
    funext fun x ↦ by revert x; rw [Fin.forall_fin_two]; exact ⟨hμ0, hμ1⟩
  have hF (x : Fin 2) : tildeF P W lam sig (tildeMu cap μ) x = 9 / 2 := by
    simp only [tildeF_apply, Fin.sum_univ_two, hE, hC, hμ0, hμ1, lam, sig]; norm_num
  have hG : ∀ w : Fin 2 → ℝ, ∑ x : Fin 2, w x = 2 →
      reducedPotential P W lam sig w = 19 / 2 := by
    intro w hw; rw [Fin.sum_univ_two] at hw
    simp only [reducedPotential_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hE, hC,
      lam, sig]
    have hq : w 0 * ((1 / 4 : ℝ) * w 0 + (1 / 4 : ℝ) * w 1) +
        w 1 * ((1 / 4 : ℝ) * w 0 + (1 / 4 : ℝ) * w 1) = (w 0 + w 1) ^ 2 / 4 ∧
        (1 / 2 : ℝ) * w 0 + (1 / 2 : ℝ) * w 1 = (w 0 + w 1) / 2 := ⟨by ring, by ring⟩
    rw [hq.1, hq.2, hw]; norm_num
  have hμ_pos {i x : Fin 2} (h : 0 < μ (i, x)) : i = 1 := by
    revert i h; rw [Fin.forall_fin_two]; exact ⟨fun h ↦ by simp [μ] at h, fun _ ↦ rfl⟩
  have hMFG : IsMFGSolution P W cap lam sig cMax μ := by
    rw [isMFGSolution_iff]
    refine ⟨hμ_prob, by rw [Fin.forall_fin_two, hμ0, hμ1]; constructor <;> norm_num [cMax],
      fun x _ i hi ↦ ⟨fun j y _ ↦ ?_, fun j _ ↦ ?_⟩, fun x _ i hi j y _ ↦ ?_⟩
    · obtain rfl := hμ_pos hi; revert j; rw [Fin.forall_fin_two]
      simp only [payoffF_apply, hF, cap]; constructor <;> norm_num
    · obtain rfl := hμ_pos hi; revert j; rw [Fin.forall_fin_two]
      simp only [payoffF_apply, hF, cap]; constructor <;> intro _ <;> norm_num
    · obtain rfl := hμ_pos hi; revert j; rw [Fin.forall_fin_two]
      simp only [payoffF_apply, hF, cap]; constructor <;> norm_num
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_uniformFinMeasure (by norm_num)
  exact ⟨P, W, cap, lam, sig, cMax, cMin, cMaxCap, μ, hP_prob, uniformFinMeasure_singleton 2,
    fun x ↦ memLp_fin P (W x), rfl, rfl, rfl, rfl, rfl, rfl, htilde, hF, hG, hMFG⟩

/-- Counterexample to the strict gap claim $\inf_{X_{\max}} \tilde{F} - \sup_{X_{\max}^c}
\tilde{F} > 0$ in the proof of Theorem 2 (`StaticMFG.tex:1665`). -/
theorem mfe_proof_strict_gap_false :
    ∃ (P : Measure (Fin 2)) (W : Fin 2 → Fin 2 → ℝ) (cap : Fin 2 → ℝ)
      (lam sig cMax cMin cMaxCap : ℝ) (μ : Fin 2 × Fin 2 → ℝ),
      IsProbabilityMeasure P ∧
      (∀ ω : Fin 2, MeasurableSet ({ω} : Set (Fin 2)) ∧ P {ω} = (2 : ℝ≥0∞)⁻¹) ∧
      (∀ x, MemLp (W x) 2 P) ∧ 0 < lam ∧ 0 < sig ∧ 0 < cMin ∧ cMin < cMaxCap ∧ 0 < cMax ∧
      cMin ∈ Set.range cap ∧ cMaxCap ∈ Set.range cap ∧ (∀ i, cap i ∈ Set.Icc cMin cMaxCap) ∧
      IsMFGSolution P W cap lam sig cMax μ ∧ (0 : Fin 2) ∈ saturatedSites cap cMax μ ∧
      (1 : Fin 2) ∉ saturatedSites cap cMax μ ∧
      (∀ x : Fin 2, 0 < tildeF P W lam sig (tildeMu cap μ) x) ∧
      sInf (tildeF P W lam sig (tildeMu cap μ) '' saturatedSites cap cMax μ) -
        sSup (tildeF P W lam sig (tildeMu cap μ) '' (saturatedSites cap cMax μ)ᶜ) = 0 := by
  obtain ⟨P, W, cap, lam, sig, cMax, cMin, cMaxCap, μ, hP_prob, hP_single, hmemLp,
    rfl, rfl, rfl, rfl, rfl, rfl, htilde, hF, _, hMFG⟩ := commonSingularFin2Setup
  have hsat_eq : saturatedSites (![1, 2] : Fin 2 → ℝ) (4 / 3) μ = ({0} : Set (Fin 2)) := by
    ext x; rw [mem_saturatedSites_iff, htilde]; fin_cases x <;> simp
  have hcomp_eq : (saturatedSites (![1, 2] : Fin 2 → ℝ) (4 / 3) μ)ᶜ = ({1} : Set (Fin 2)) := by
    rw [hsat_eq]; ext x; fin_cases x <;> simp
  have hgap : sInf (tildeF P W 10 1 (tildeMu ![1, 2] μ) ''
        saturatedSites (![1, 2] : Fin 2 → ℝ) (4 / 3) μ) -
      sSup (tildeF P W 10 1 (tildeMu ![1, 2] μ) ''
        (saturatedSites (![1, 2] : Fin 2 → ℝ) (4 / 3) μ)ᶜ) = 0 := by
    rw [hcomp_eq, hsat_eq, Set.image_singleton, Set.image_singleton, hF 0, hF 1,
      csInf_singleton, csSup_singleton, sub_self]
  refine ⟨P, W, ![1, 2], 10, 1, 4 / 3, 1, 2, μ, hP_prob, hP_single, hmemLp, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ⟨0, rfl⟩, ⟨1, rfl⟩,
    fun i ↦ by fin_cases i <;> simp, hMFG, by rw [hsat_eq]; simp, by rw [hsat_eq]; simp,
    fun x ↦ by rw [hF x]; norm_num, hgap⟩

/-- Counterexample showing Theorem 3 (`StaticMFG.tex:444-455`) fails
uniqueness when the wind covariance matrix is singular positive semidefinite rather than
positive definite. -/
theorem theorem3_uniqueness_false_of_posSemidef_singular :
    ∃ (P : Measure (Fin 2)) (W : Fin 2 → Fin 2 → ℝ) (cap : Fin 2 → ℝ)
      (lam sig cMax cMin cMaxCap C : ℝ) (μ : Fin 2 × Fin 2 → ℝ) (w₁ w₂ : Fin 2 → ℝ),
      IsProbabilityMeasure P ∧
      (∀ ω : Fin 2, MeasurableSet ({ω} : Set (Fin 2)) ∧ P {ω} = (2 : ℝ≥0∞)⁻¹) ∧
      (∀ x, MemLp (W x) 2 P) ∧ 0 < lam ∧ 0 < sig ∧ 0 < cMin ∧ cMin < cMaxCap ∧ 0 < cMax ∧
      cMin ∈ Set.range cap ∧ cMaxCap ∈ Set.range cap ∧ (∀ i, cap i ∈ Set.Icc cMin cMaxCap) ∧
      ∑ x : Fin 2, tildeMu cap μ x = C ∧ C ∈ Set.Icc cMin cMaxCap ∧
      IsMFGSolution P W cap lam sig cMax μ ∧
      (∀ x ∈ saturatedSites cap cMax μ, 0 ≤ tildeF P W lam sig (tildeMu cap μ) x) ∧
      w₁ ∈ feasibleSiteCapacitySet (Fin 2) cMax C ∧
      w₂ ∈ feasibleSiteCapacitySet (Fin 2) cMax C ∧ w₁ = tildeMu cap μ ∧ w₁ ≠ w₂ ∧
      IsMaxOn (reducedPotential P W lam sig) (feasibleSiteCapacitySet (Fin 2) cMax C) w₁ ∧
      IsMaxOn (reducedPotential P W lam sig) (feasibleSiteCapacitySet (Fin 2) cMax C) w₂ := by
  obtain ⟨P, W, cap, lam, sig, cMax, cMin, cMaxCap, μ, hP_prob, hP_single, hmemLp,
    rfl, rfl, rfl, rfl, rfl, rfl, htilde, hF, hG, hMFG⟩ := commonSingularFin2Setup
  let w₁ : Fin 2 → ℝ := tildeMu ![1, 2] μ; let w₂ : Fin 2 → ℝ := ![2 / 3, 4 / 3]
  have hw₁_mem : w₁ ∈ feasibleSiteCapacitySet (Fin 2) (4 / 3) 2 := by
    dsimp only [w₁]; rw [mem_feasibleSiteCapacitySet_iff, htilde]
    exact ⟨fun x ↦ by fin_cases x <;> constructor <;> norm_num,
      by simp [Fin.sum_univ_two]; norm_num⟩
  have hw₂_mem : w₂ ∈ feasibleSiteCapacitySet (Fin 2) (4 / 3) 2 := by
    rw [mem_feasibleSiteCapacitySet_iff]
    exact ⟨fun x ↦ by fin_cases x <;> constructor <;> simp [w₂] <;> norm_num,
      by simp [w₂, Fin.sum_univ_two]; norm_num⟩
  have hne : w₁ ≠ w₂ := fun h ↦ by
    have h0 := congrFun h 0; dsimp only [w₁] at h0; rw [htilde] at h0; norm_num [w₂] at h0
  have hmax₁ : IsMaxOn (reducedPotential P W 10 1)
      (feasibleSiteCapacitySet (Fin 2) (4 / 3) 2) w₁ := fun w hw ↦ by
    change reducedPotential P W 10 1 w ≤ reducedPotential P W 10 1 w₁
    rw [hG w (mem_feasibleSiteCapacitySet_iff.mp hw).2,
      hG w₁ (mem_feasibleSiteCapacitySet_iff.mp hw₁_mem).2]
  have hmax₂ : IsMaxOn (reducedPotential P W 10 1)
      (feasibleSiteCapacitySet (Fin 2) (4 / 3) 2) w₂ := fun w hw ↦ by
    change reducedPotential P W 10 1 w ≤ reducedPotential P W 10 1 w₂
    rw [hG w (mem_feasibleSiteCapacitySet_iff.mp hw).2,
      hG w₂ (mem_feasibleSiteCapacitySet_iff.mp hw₂_mem).2]
  refine ⟨P, W, ![1, 2], 10, 1, 4 / 3, 1, 2, 2, μ, w₁, w₂, hP_prob, hP_single, hmemLp,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨0, rfl⟩, ⟨1, rfl⟩,
    fun i ↦ by fin_cases i <;> simp, by rw [htilde]; simp [Fin.sum_univ_two]; norm_num,
    by constructor <;> norm_num, hMFG, fun x _ ↦ by rw [hF x]; norm_num, hw₁_mem, hw₂_mem, rfl,
    hne, hmax₁, hmax₂⟩

/-- Counterexample showing Theorem 3 (`StaticMFG.tex:444-455`) fails
optimality when $\sigma < 0$ (as in the sign typo $\hat{\sigma} = -5.901$ at
`StaticMFG.tex:1162`), even with a positive-definite wind covariance matrix and strictly
positive $\tilde{F}$ everywhere. -/
theorem theorem3_optimality_false_of_neg_sig :
    ∃ (P : Measure (Fin 3)) (W : Fin 2 → Fin 3 → ℝ) (cap : Fin 2 → ℝ)
      (lam sig cMax cMin cMaxCap C : ℝ) (μ : Fin 2 × Fin 2 → ℝ) (w' : Fin 2 → ℝ),
      IsProbabilityMeasure P ∧
      (∀ ω : Fin 3, MeasurableSet ({ω} : Set (Fin 3)) ∧ P {ω} = (3 : ℝ≥0∞)⁻¹) ∧
      (∀ x, MemLp (W x) 2 P) ∧ (windCovMatrix P W).PosDef ∧
      0 < lam ∧ sig < 0 ∧ 0 < cMin ∧ cMin < cMaxCap ∧ 0 < cMax ∧
      cMin ∈ Set.range cap ∧ cMaxCap ∈ Set.range cap ∧ (∀ i, cap i ∈ Set.Icc cMin cMaxCap) ∧
      ∑ x : Fin 2, tildeMu cap μ x = C ∧ C ∈ Set.Icc cMin cMaxCap ∧
      IsMFGSolution P W cap lam sig cMax μ ∧
      (∀ x : Fin 2, 0 ≤ tildeF P W lam sig (tildeMu cap μ) x) ∧
      tildeMu cap μ ∈ feasibleSiteCapacitySet (Fin 2) cMax C ∧
      w' ∈ feasibleSiteCapacitySet (Fin 2) cMax C ∧
      reducedPotential P W lam sig (tildeMu cap μ) < reducedPotential P W lam sig w' := by
  obtain ⟨P, W, hP_prob, hP_single, hmemLp, hE0, hE1, hC00, hC01, hC10, hC11, hC_pd⟩ :=
    fin3DiagWind_props (a := 1) (by norm_num)
  let cap : Fin 2 → ℝ := ![1, 2]; let lam : ℝ := 10; let sig : ℝ := -1; let cMax : ℝ := 2
  let cMin : ℝ := 1; let cMaxCap : ℝ := 2; let C : ℝ := 2
  let μ : Fin 2 × Fin 2 → ℝ :=
    fun p ↦ if p = (1, 0) then 1 / 2 else if p = (1, 1) then 1 / 2 else 0
  let w' : Fin 2 → ℝ := ![2, 0]
  have hμ_prob : IsProbDist μ := isProbDist_twoPoint (by norm_num) (by norm_num) (by norm_num)
  have hμ0 : tildeMu cap μ 0 = 1 := by simp [tildeMu_apply, cap, μ]
  have hμ1 : tildeMu cap μ 1 = 1 := by simp [tildeMu_apply, cap, μ]
  have hF0 : tildeF P W lam sig (tildeMu cap μ) 0 = 31 / 9 := by
    simp only [tildeF_apply, Fin.sum_univ_two, hE0, hC00, hC01, hμ0, hμ1, lam, sig]; norm_num
  have hF1 : tildeF P W lam sig (tildeMu cap μ) 1 = 31 / 9 := by
    simp only [tildeF_apply, Fin.sum_univ_two, hE1, hC10, hC11, hμ0, hμ1, lam, sig]; norm_num
  have hF (x : Fin 2) : tildeF P W lam sig (tildeMu cap μ) x = 31 / 9 := by
    revert x; rw [Fin.forall_fin_two]; exact ⟨hF0, hF1⟩
  have hμ_pos {i x : Fin 2} (h : 0 < μ (i, x)) : i = 1 := by
    revert i h; rw [Fin.forall_fin_two]; exact ⟨fun h ↦ by simp [μ] at h, fun _ ↦ rfl⟩
  have hMFG : IsMFGSolution P W cap lam sig cMax μ := by
    rw [isMFGSolution_iff]
    refine ⟨hμ_prob, by rw [Fin.forall_fin_two, hμ0, hμ1]; constructor <;> norm_num [cMax],
      ?_, fun x _ i hi j y _ ↦ ?_⟩
    · rw [Fin.forall_fin_two, hμ0, hμ1]; constructor <;> intro h <;> norm_num [cMax] at h
    · obtain rfl := hμ_pos hi; revert j; rw [Fin.forall_fin_two]
      simp only [payoffF_apply, hF, cap]; constructor <;> norm_num
  have hG_lt : reducedPotential P W lam sig (tildeMu cap μ) <
      reducedPotential P W lam sig w' := by
    simp only [reducedPotential_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      hE0, hE1, hC00, hC01, hC10, hC11, hμ0, hμ1, w', lam, sig]; norm_num
  have hμ_mem : tildeMu cap μ ∈ feasibleSiteCapacitySet (Fin 2) cMax C := by
    rw [mem_feasibleSiteCapacitySet_iff]
    exact ⟨by rw [Fin.forall_fin_two, hμ0, hμ1]; constructor <;> constructor <;> norm_num [cMax],
      by rw [Fin.sum_univ_two, hμ0, hμ1]; norm_num [C]⟩
  refine ⟨P, W, cap, lam, sig, cMax, cMin, cMaxCap, C, μ, w', hP_prob, hP_single, hmemLp,
    hC_pd, by norm_num [lam], by norm_num [sig], by norm_num [cMin], by norm_num [cMin, cMaxCap],
    by norm_num [cMax], ⟨0, rfl⟩, ⟨1, rfl⟩, fun i ↦ by fin_cases i <;> simp [cap, cMin, cMaxCap],
    by rw [Fin.sum_univ_two, hμ0, hμ1]; norm_num [C],
    by constructor <;> norm_num [cMin, cMaxCap, C], hMFG, fun x ↦ by rw [hF x]; norm_num, hμ_mem,
    by rw [mem_feasibleSiteCapacitySet_iff]; exact ⟨fun x ↦ by fin_cases x <;> simp [w', cMax],
      by simp [w', C]⟩, hG_lt⟩

/-- Counterexample to the fixed-$N$ $\delta$-neighborhood feasibility claim in the proof of
Theorem 1 (`StaticMFG.tex:1579-1584`): `y ∉ A_N` (`tildeMu < cMax - delta / N`) does not imply
`IsFeasibleDensity cap cMax (replaceDist a p (j, y))`. -/
theorem theorem1_proof_delta_threshold_insufficient :
    ∃ (cap : Fin 2 → ℝ) (cMin cMaxCap cMax : ℝ) (a : Fin 4 → Fin 2 × Fin 2)
      (p : Fin 4) (b : Fin 2 × Fin 2),
      0 < cMin ∧ cMin < cMaxCap ∧ 0 < cMax ∧ cMin ∈ Set.range cap ∧ cMaxCap ∈ Set.range cap ∧
      (∀ i, cap i ∈ Set.Icc cMin cMaxCap) ∧ (∀ i, 0 < cap i) ∧
      ∑ q : Fin 4, agentCap cap a q ∈ Set.Icc cMin cMaxCap ∧
      IsFeasibleDensity cap cMax (empiricalDist a) ∧
      tildeMu cap (empiricalDist a) b.2 < cMax - min cMin ((cMaxCap - cMin) / 2) / 4 ∧
      (a p).2 ≠ b.2 ∧ ¬ IsFeasibleDensity cap cMax (replaceDist a p b) := by
  let cap : Fin 2 → ℝ := ![1, 3]; let cMin : ℝ := 1; let cMaxCap : ℝ := 3; let cMax : ℝ := 2
  let a : Fin 4 → Fin 2 × Fin 2 := ![(1, 0), (1, 0), (0, 1), (0, 1)]
  let p : Fin 4 := 2; let b : Fin 2 × Fin 2 := (1, 0)
  have ha0 : tildeMu cap (empiricalDist a) 0 = 3 / 2 := by
    rw [tildeMu_empiricalDist_eq, Fin.sum_univ_four]; simp [a, cap]; norm_num
  have ha1 : tildeMu cap (empiricalDist a) 1 = 1 / 2 := by
    rw [tildeMu_empiricalDist_eq, Fin.sum_univ_four]; simp [a, cap]; norm_num
  have hfeas : IsFeasibleDensity cap cMax (empiricalDist a) := by
    rw [isFeasibleDensity_iff, Fin.forall_fin_two, ha0, ha1]; constructor <;> norm_num [cMax]
  have hlt : tildeMu cap (empiricalDist a) b.2 < cMax - min cMin ((cMaxCap - cMin) / 2) / 4 := by
    simp only [b, ha0, cMax, cMin, cMaxCap]; norm_num
  have hnot : ¬ IsFeasibleDensity cap cMax (replaceDist a p b) := fun h ↦ by
    have h0 := isFeasibleDensity_iff.mp h 0
    rw [tildeMu_replaceDist_apply, show (a p).2 = 1 from rfl, show b.2 = 0 from rfl,
      show cap b.1 = 3 from rfl, ha0] at h0
    norm_num [cMax] at h0
  refine ⟨cap, cMin, cMaxCap, cMax, a, p, b, by norm_num [cMin], by norm_num [cMin, cMaxCap],
    by norm_num [cMax], ⟨0, rfl⟩, ⟨1, rfl⟩, fun i ↦ by fin_cases i <;> simp [cap, cMin, cMaxCap],
    fun i ↦ by fin_cases i <;> norm_num [cap],
    by simp [Fin.sum_univ_four, a, cap]; constructor <;> norm_num [cMin, cMaxCap],
    hfeas, hlt, by decide, hnot⟩

end GameAndPotentialCounterexamples

end Papers.arxiv_2607_03976
