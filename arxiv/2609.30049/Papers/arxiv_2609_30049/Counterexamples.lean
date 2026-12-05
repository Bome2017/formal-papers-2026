module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Wang, Gideon Simpson, Jaroslaw Knap,
   "Optimal Recovery for Solving Variational Problems", arXiv:2609.30049 (v1),
   https://arxiv.org/abs/2609.30049. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_30049.MatrixKernels
public import Papers.arxiv_2609_30049.OptimalRecovery

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases

/-!
# Counterexamples for Source Discrepancies in `arXiv:2609.30049v1`

This module formalizes compiling counterexamples on genuine canonical carriers (matrices, `vRKHS`,
scalar `RKHS` via `Matrix.PosSemidef.rkhs`, Vandermonde Gram matrices, `ContDiffBump`, Lebesgue
and interval integrals, and trigonometric PDEs) disproving nine typographical or mathematical
discrepancies in Wang, Simpson, and Knap (*Optimal Recovery for Solving Variational Problems*,
`arXiv:2609.30049v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Appendix A Eq. `(A.1)` (`GP_VAR_0923.tex:2788`)**: `c_iᵀ K(x_i, x_j) c_i` fails positivity for
   the genuine PSD matrix kernel `K(x, y) = Real.cos (x - y) • (1 : Matrix (Fin 2) (Fin 2) ℝ)`.
2. **Appendix A representer formula (`GP_VAR_0923.tex:2828`)**: omitting the inverse on
   `K(x, x)` violates interpolation (`4 ≠ 1` at `M = 1`, `d = 1`, `K = 2`, `z = 1`).
3. **Section 4.2 Eq. `(4.1)` (`eqn:link-U-cov`, `GP_VAR_0923.tex:1107`)**: omitting `|·|` on the
   conditional covariance numerator breaks equality for negatively correlated Gaussian pairs.
4. **Section 4.2 Eq. `(4.3)` (`eqn:lengths`) & Figure 1 (`fig:grid`, lines 1133, 1225)**:
   rank-index `l_j` vs node-index `l_{P(j)}` mismatch (`P(4) = 21`, `l_4 = 1 ≠ 1/4 = l_{21}`),
   and `grid.pdf` right-panel `Q`-length swap (`l'_2 = √2/2 ≠ 1/2`, `l'_6 = 1/4 ≠ √2/2`).
5. **Section 4.3 Theorem 4.1 (`thm:kernel-H`, lines 1351–1364)**: well-definedness on the set
   `{z_1, ..., z_{M_Ω}}` fails when `z_1 = z_2`, and positive definiteness fails when `Ω = ∅`.
6. **Section 5.1 Lemma 5.1 (`lem:quadratic-estimate`, lines 1644–1651)**: fails when
   `M_{∂Ω} = 0` with constant positive-definite kernel `K(x, y) = 1` on `(0, 1)`.
7. **Section 5.1 Theorem 5.1 proof (`GP_VAR_0923.tex:1796–1799`)**: the claimed Jensen inequality
   reverses for `1 < p < 2` (`p = 3/2` on `(0, 1)`), with ratio tending to `0` on `x^k`.
8. **Section 5.2 Theorem 5.2 proof (`GP_VAR_0923.tex:2069`)**: `C_c^∞(Ω) ⊂ U` does not follow
   from `K ∈ C^{2s}` and `U ↪ W^{1,p}(Ω)` (`K(x, y) = 1 + x * y` on `(0, 1)`).
9. **Section 6.4 linear elasticity forcing (`GP_VAR_0923.tex:2407–2412`)**: `2π` vs `π` discrepancy
   in `f(x^1, x^2)` for the manufactured solution `(6.3)` at `κ_0 = 1`.
-/

public section

namespace Papers.arxiv_2609_30049

open MeasureTheory Set
open scoped Matrix InnerProductSpace

noncomputable section

/-! ## 1. Appendix A Eq. `(A.1)`: `c_iᵀ K(x_i, x_j) c_i` Positivity Failure -/

section CounterexampleAppAPSD

/-- Genuine matrix-valued kernel `K(x, y) = cos(x - y) • I₂` on `ℝ` (`Appendix A`). -/
def appACosKernel (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cos (x - y) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional unfolding of `appACosKernel`. -/
theorem appACosKernel_def (x y : ℝ) :
    appACosKernel x y = Real.cos (x - y) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  unfold appACosKernel; rfl

/-- Entrywise evaluation of `appACosKernel`. -/
@[simp]
theorem appACosKernel_apply (x y : ℝ) (a b : Fin 2) :
    appACosKernel x y a b = if a = b then Real.cos (x - y) else 0 := by
  simp [appACosKernel, Matrix.one_apply]

/-- `appACosKernel` is a genuine symmetric positive-semidefinite matrix-valued kernel in the sense
of `IsMatrixValuedKernel` (Appendix A Definition A.1). -/
theorem isMatrixValuedKernel_appACosKernel : IsMatrixValuedKernel appACosKernel := by
  refine ⟨fun x y ↦ ?_, fun n x c ↦ ?_⟩
  · ext a b
    simp [Real.cos_sub, mul_comm, eq_comm]
  · have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 2, ∑ b : Fin 2,
          c i a * appACosKernel (x i) (x j) a b * c j b) =
          ∑ a : Fin 2,
            ((∑ i : Fin n, c i a * Real.cos (x i)) ^ 2 +
              (∑ i : Fin n, c i a * Real.sin (x i)) ^ 2) := by
      have hinner (i j : Fin n) :
          (∑ a : Fin 2, ∑ b : Fin 2, c i a * appACosKernel (x i) (x j) a b * c j b) =
            ∑ a : Fin 2, c i a * Real.cos (x i - x j) * c j a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp
      simp_rw [hinner]
      rw [Finset.sum_comm]
      have hswap :
          (∑ y : Fin n, ∑ i : Fin n, ∑ a : Fin 2, c i a * Real.cos (x i - x y) * c y a) =
            ∑ y : Fin n, ∑ a : Fin 2, ∑ i : Fin n, c i a * Real.cos (x i - x y) * c y a :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Real.cos_sub, sq, Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hexp]
    exact Finset.sum_nonneg fun a _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- **Counterexample 1 (`GP_VAR_0923.tex:2788`)**: For the genuine matrix-valued kernel
`K(x, y) = cos(x - y) • I₂`, the misprinted expression `∑ i j, c_iᵀ K(x_i, x_j) c_i` evaluates to
`-1 < 0` at `n = 3`, `x = ![0, π, π]`, and `c = ![ ![1, 0], ![0, 0], ![0, 0] ]`. -/
theorem counterexample_appA_psd_typo :
    let x : Fin 3 → ℝ := ![0, Real.pi, Real.pi]
    let c : Fin 3 → Fin 2 → ℝ := ![ ![1, 0], ![0, 0], ![0, 0] ]
    IsMatrixValuedKernel appACosKernel ∧
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 2, ∑ b : Fin 2,
        c i a * appACosKernel (x i) (x j) a b * c i b) = -1 ∧
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 2, ∑ b : Fin 2,
        c i a * appACosKernel (x i) (x j) a b * c i b) < 0 := by
  intro x c
  refine ⟨isMatrixValuedKernel_appACosKernel, ?_, ?_⟩
  · simp [Fin.sum_univ_three, Fin.sum_univ_two, x, c, Real.cos_pi]
  · simp [Fin.sum_univ_three, Fin.sum_univ_two, x, c, Real.cos_pi]

end CounterexampleAppAPSD

/-! ## 2. Appendix A Representer Formula Missing Inverse on `K(x, x)` -/

section CounterexampleAppARepresenter

/-- **Counterexample 2 (`GP_VAR_0923.tex:2828`)**: Omitting the matrix inverse on
`K(x_nodes, x_nodes)` in the vector representer formula fails interpolation at `M = 1, d = 1`,
`K(x, y) = 2 I₁`, and `z = ![ ![1] ]` (giving `4 ≠ 1`), whereas `vectorOptimalRecovery` interpolates
`1`. -/
theorem counterexample_appA_representer_missing_inv :
    let K : ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ (2 : ℝ) • 1
    let x : Fin 1 → ℝ := ![0]
    let z : Fin 1 → Fin 1 → ℝ := ![ ![1] ]
    IsMatrixValuedKernel K ∧
      (blockGramMatrix K x).PosDef ∧
      ((fun j ↦ K 0 (x j)) 0 0 0 * ((blockGramMatrix K x) *ᵥ Function.uncurry z) (0, 0)) = 4 ∧
      ((fun j ↦ K 0 (x j)) 0 0 0 * ((blockGramMatrix K x) *ᵥ Function.uncurry z) (0, 0)) ≠
        z 0 0 := by
  intro K x z
  have hK : IsMatrixValuedKernel K := by
    refine ⟨fun _ _ ↦ by ext a b; fin_cases a; fin_cases b; simp [K], fun n xn cn ↦ ?_⟩
    have hsum :
        (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 1, ∑ b : Fin 1,
          cn i a * K (xn i) (xn j) a b * cn j b) =
          2 * (∑ i : Fin n, cn i 0) ^ 2 := by
      simp only [Fin.sum_univ_one, K, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    positivity
  have hG : (blockGramMatrix K x).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · ext p q; fin_cases p; fin_cases q; rfl
    · have hv0 : v (0, 0) ≠ 0 := fun h0 ↦ hv (funext fun p ↦ by fin_cases p; exact h0)
      have hquad :
          star v ⬝ᵥ (blockGramMatrix K x *ᵥ v) = 2 * v (0, 0) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, K]
        ring
      rw [hquad]
      positivity
  refine ⟨hK, hG, ?_, ?_⟩
  · simp [K, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, z]
    norm_num
  · simp [K, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, z]
    norm_num

end CounterexampleAppARepresenter

/-! ## 3. Section 4.2 Eq. `(4.1)`: Missing Absolute Value on Conditional Covariance Numerator -/

section CounterexampleLinkUCov

/-- **Counterexample 3 (`GP_VAR_0923.tex:1107`)**: In Eq. `(4.1)` (`eqn:link-U-cov`), taking
`ΣMat = ![![1, -1/2], ![-1/2, 1]]` (`PosDef`), its precision `ΣMat⁻¹ = U * Uᵀ` has upper triangular
Cholesky factor `U = ![![1, 1 / √3], ![0, 2 / √3]]` with `0 < U j j`, so `|U 0 1 / U 1 1| = 1 / 2`
while the unsigned RHS `Cov(g_0, g_1) / Var(g_0) = ΣMat 0 1 / ΣMat 0 0 = -1 / 2 < 0`. -/
theorem counterexample_link_U_cov_missing_abs :
    let SigmaMat : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![1, -(1 / 2 : ℝ)], ![-(1 / 2 : ℝ), 1]]
    let U : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![1, 1 / Real.sqrt 3], ![0, 2 / Real.sqrt 3]]
    SigmaMat.PosDef ∧ U.IsUpperTriangular ∧ (∀ j : Fin 2, 0 < U j j) ∧
      SigmaMat⁻¹ = U * Uᵀ ∧
      |U 0 1 / U 1 1| = (1 / 2 : ℝ) ∧
      SigmaMat 0 1 / SigmaMat 0 0 = -(1 / 2 : ℝ) ∧
      |U 0 1 / U 1 1| ≠ SigmaMat 0 1 / SigmaMat 0 0 := by
  intro SigmaMat U
  have hSigma : SigmaMat.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [SigmaMat]
    · have hquad : star v ⬝ᵥ (SigmaMat *ᵥ v) =
          (v 0 - (1 / 2 : ℝ) * v 1) ^ 2 + (3 / 4 : ℝ) * v 1 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, SigmaMat]
        ring
      rw [hquad]
      by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
        rw [hv1]
        nlinarith [sq_pos_of_ne_zero hv0]
      · have hsq1 : 0 < (3 / 4 : ℝ) * v 1 ^ 2 := by positivity
        nlinarith [sq_nonneg (v 0 - (1 / 2 : ℝ) * v 1)]
  have hU_tri : U.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [U]
  have hU_pos : ∀ j : Fin 2, 0 < U j j := by
    intro j
    fin_cases j
    · simp [U]
    · simp [U]
  have hinv_check : SigmaMat * (U * Uᵀ) = 1 := by
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hsqrt_ne : Real.sqrt 3 ≠ 0 := by positivity
    have hU00 : U 0 0 = 1 := rfl
    have hU01 : U 0 1 = 1 / Real.sqrt 3 := rfl
    have hU10 : U 1 0 = 0 := rfl
    have hU11 : U 1 1 = 2 / Real.sqrt 3 := rfl
    have hS00 : SigmaMat 0 0 = 1 := rfl
    have hS01 : SigmaMat 0 1 = -(1 / 2 : ℝ) := rfl
    have hS10 : SigmaMat 1 0 = -(1 / 2 : ℝ) := rfl
    have hS11 : SigmaMat 1 1 = 1 := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        hU00, hU01, hU10, hU11, hS00, hS01, hS10, hS11] <;>
      · field_simp [hsqrt_ne]
        nlinarith [h3]
  have hdet_Sigma : IsUnit SigmaMat.det := (Matrix.isUnit_iff_isUnit_det SigmaMat).mp hSigma.isUnit
  have hSigma_inv : SigmaMat⁻¹ = U * Uᵀ := by
    calc SigmaMat⁻¹ = SigmaMat⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = SigmaMat⁻¹ * (SigmaMat * (U * Uᵀ)) := by rw [hinv_check]
      _ = (SigmaMat⁻¹ * SigmaMat) * (U * Uᵀ) := by rw [Matrix.mul_assoc]
      _ = 1 * (U * Uᵀ) := by rw [Matrix.nonsing_inv_mul _ hdet_Sigma]
      _ = U * Uᵀ := Matrix.one_mul _
  have hratio : |U 0 1 / U 1 1| = (1 / 2 : ℝ) := by
    have hsqrt_ne : Real.sqrt 3 ≠ 0 := by positivity
    have heq : U 0 1 / U 1 1 = (1 / 2 : ℝ) := by
      simp [U]
      field_simp [hsqrt_ne]
    rw [heq, abs_of_nonneg (by norm_num)]
  have hcov : SigmaMat 0 1 / SigmaMat 0 0 = -(1 / 2 : ℝ) := by
    simp [SigmaMat]
  refine ⟨hSigma, hU_tri, hU_pos, hSigma_inv, hratio, hcov, ?_⟩
  rw [hratio, hcov]
  norm_num

end CounterexampleLinkUCov

/-! ## 4. Section 4.2 Eq. `(4.3)` Rank-Index vs Node-Index & Figure 1 `Q` Lengths -/

section CounterexampleGridLengths

/-- 0-based coordinates on the `5 × 5` uniform grid on `[0, 1]^2` ordered left-to-right,
bottom-to-top (`Example 4.1`, `fig:grid`). -/
def grid5x5Point (idx : Fin 25) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![((idx.1 % 5 : ℕ) : ℝ) / 4, ((idx.1 / 5 : ℕ) : ℝ) / 4]

/-- Exact permutation `P` on `Fin 25` (`P(1)=1, P(2)=25, P(3)=5, P(4)=21, P(5)=13, ...` shifted
to 0-based `Fin 25`) from Figure 1 (`fig:grid`, left). -/
def grid5x5PermVec : Fin 25 → Fin 25 :=
  ![0, 24, 4, 20, 12, 2, 10, 14, 22, 6, 8, 16, 18, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23]

/-- 0-based coordinates on the `3 × 3` interior grid on `{1/4, 1/2, 3/4}^2` ordered left-to-right,
bottom-to-top (`fig:grid`, right). -/
def grid3x3Point (idx : Fin 9) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![(((idx.1 % 3 : ℕ) + 1 : ℕ) : ℝ) / 4, (((idx.1 / 3 : ℕ) + 1 : ℕ) : ℝ) / 4]

/-- Exact permutation `Q` on `Fin 9` (`Q(1)=1, Q(2)=9, Q(3)=3, Q(4)=7, Q(5)=5, ...` shifted to
0-based `Fin 9`) from Figure 1 (`fig:grid`, right). -/
def grid3x3PermVec : Fin 9 → Fin 9 :=
  ![0, 8, 2, 6, 4, 1, 3, 5, 7]

private lemma dist_fin2_eq {x y : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hd : 0 ≤ d)
    (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = d ^ 2) : dist x y = d := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_eq_sq (by positivity) hd]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  exact h

private lemma le_dist_fin2_of_le_sq {x y : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (h : d ^ 2 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) : d ≤ dist x y := by
  rw [EuclideanSpace.dist_eq]
  refine Real.le_sqrt_of_sq_le ?_
  simpa [Fin.sum_univ_two, Real.dist_eq, sq_abs] using h

/-- **Counterexample 4 (`GP_VAR_0923.tex:1133, 1225`, `grid.pdf`)**:
1. On the `5 × 5` grid, rank `4` (0-based `3`) selects node `21` (0-based `20`, at `(0, 1)`), with
   rank-indexed maximin length `l_4 = 1`, whereas rank `21` (0-based `20`) selects node `16`
   (0-based `15`, at `(0, 3/4)`), whose maximin length is `l_{21} = 1/4 ≠ 1`. Thus node-indexed
   `l_{P(j)}` differs from rank-indexed `l_j` of Eq. `(4.3)`.
2. In Figure 1 (`grid.pdf`, right panel), the printed interior lengths `l'_2 = 1/2` (at
   `Q(2) = 9`, `(3/4, 3/4)`) and `l'_6 = √2/2` (at `Q(6) = 2`, `(1/2, 1/4)`) contradict the true
   Euclidean distances `l'_2 = √2 / 2 ≠ 1/2` and `l'_6 = 1/4 ≠ √2 / 2`. -/
theorem counterexample_grid_lengths_and_fig1_Q :
    (grid5x5PermVec 3 = 20 ∧
      dist (grid5x5Point (grid5x5PermVec 3)) (grid5x5Point (grid5x5PermVec 0)) = 1 ∧
      (∀ i : Fin 3, 1 ≤ dist (grid5x5Point (grid5x5PermVec 3))
        (grid5x5Point (grid5x5PermVec (i.castLE (by norm_num))))) ∧
      grid5x5PermVec 20 = 15 ∧
      dist (grid5x5Point (grid5x5PermVec 20)) (grid5x5Point (grid5x5PermVec 6)) = (1 / 4 : ℝ) ∧
      dist (grid5x5Point (grid5x5PermVec 20)) (grid5x5Point (grid5x5PermVec 6)) ≠ 1) ∧
    (grid3x3PermVec 1 = 8 ∧
      dist (grid3x3Point (grid3x3PermVec 1)) (grid3x3Point (grid3x3PermVec 0)) =
        Real.sqrt 2 / 2 ∧
      Real.sqrt 2 / 2 ≠ (1 / 2 : ℝ) ∧
      grid3x3PermVec 5 = 1 ∧
      dist (grid3x3Point (grid3x3PermVec 5)) (grid3x3Point (grid3x3PermVec 0)) = (1 / 4 : ℝ) ∧
      (1 / 4 : ℝ) ≠ Real.sqrt 2 / 2) := by
  have h5_rank3_node0 :
      dist (grid5x5Point (grid5x5PermVec 3)) (grid5x5Point (grid5x5PermVec 0)) = 1 :=
    dist_fin2_eq (by norm_num) (by simp [grid5x5Point, grid5x5PermVec])
  have h5_rank3_all : ∀ i : Fin 3,
      1 ≤ dist (grid5x5Point (grid5x5PermVec 3))
        (grid5x5Point (grid5x5PermVec (i.castLE (by norm_num)))) := by
    intro i
    fin_cases i
    · exact le_dist_fin2_of_le_sq (by simp [grid5x5Point, grid5x5PermVec])
    · exact le_dist_fin2_of_le_sq (by simp [grid5x5Point, grid5x5PermVec])
    · exact le_dist_fin2_of_le_sq (by simp [grid5x5Point, grid5x5PermVec])
  have h5_rank20_node6 :
      dist (grid5x5Point (grid5x5PermVec 20)) (grid5x5Point (grid5x5PermVec 6)) = (1 / 4 : ℝ) :=
    dist_fin2_eq (by norm_num) (by simp [grid5x5Point, grid5x5PermVec]; norm_num)
  have h3_rank1_node0 :
      dist (grid3x3Point (grid3x3PermVec 1)) (grid3x3Point (grid3x3PermVec 0)) =
        Real.sqrt 2 / 2 :=
    dist_fin2_eq (by positivity) (by
      simp only [grid3x3Point, grid3x3PermVec]
      norm_num
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num)
  have h3_rank5_node0 :
      dist (grid3x3Point (grid3x3PermVec 5)) (grid3x3Point (grid3x3PermVec 0)) = (1 / 4 : ℝ) :=
    dist_fin2_eq (by norm_num) (by simp [grid3x3Point, grid3x3PermVec]; norm_num)
  have hsqrt_ne : Real.sqrt 2 / 2 ≠ (1 / 2 : ℝ) := by
    intro h
    have hsq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) ^ 2 := congrArg (· ^ 2) h
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  have hquarter_ne : (1 / 4 : ℝ) ≠ Real.sqrt 2 / 2 := by
    intro h
    have hsq : (1 / 4 : ℝ) ^ 2 = (Real.sqrt 2 / 2) ^ 2 := congrArg (· ^ 2) h
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  refine ⟨⟨rfl, h5_rank3_node0, h5_rank3_all, rfl, h5_rank20_node6, by linarith⟩,
    ⟨rfl, h3_rank1_node0, hsqrt_ne, rfl, h3_rank5_node0, hquarter_ne⟩⟩

end CounterexampleGridLengths

/-! ## 5. Section 4.3 Theorem 4.1 (`thm:kernel-H`): Distinct `z_i` & Nonempty `Ω` -/

section CounterexampleThmKernelH

/-- Explicit cubic polynomial kernel `K(x, y) = ∑ k : Fin 4, (x 0 * y 0) ^ k.1` on
`EuclideanSpace ℝ (Fin 1)`. -/
def cubicPolyKernel (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ∑ k : Fin 4, (x 0 * y 0) ^ k.1

/-- Evaluation of `cubicPolyKernel`. -/
@[simp]
theorem cubicPolyKernel_apply (x y : EuclideanSpace ℝ (Fin 1)) :
    cubicPolyKernel x y = ∑ k : Fin 4, (x 0 * y 0) ^ k.1 := by
  unfold cubicPolyKernel; rfl

/-- Explicit cubic Lagrange interpolant on `{0, 1/3, 2/3, 1}` satisfying `ψ₀(1/3) = 1` and
`ψ₀(0) = ψ₀(2/3) = ψ₀(1) = 0`. -/
def cubicBasis0 (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (27 / 2 : ℝ) * x 0 * (x 0 - 2 / 3) * (x 0 - 1)

/-- Explicit cubic Lagrange interpolant on `{0, 1/3, 2/3, 1}` satisfying `ψ₁(2/3) = 1` and
`ψ₁(0) = ψ₁(1/3) = ψ₁(1) = 0`. -/
def cubicBasis1 (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(27 / 2 : ℝ) * x 0 * (x 0 - 1 / 3) * (x 0 - 1)

private lemma hasDerivAt_coord0_eval (f : ℝ → ℝ) {f' : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hf : HasDerivAt f f' (x 0)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) x (EuclideanSpace.single 0 1) = f' := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
  have hL : HasFDerivAt L L x := L.hasFDerivAt
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (L y)) (f' • L) x :=
    (hf.hasFDerivAt).comp x hL |>.congr_fderiv (by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, smul_apply]
      ring)
  have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (L y)) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0) := by
    ext y; rfl
  rw [← heq, hcomp.fderiv]
  have hL1 : L (EuclideanSpace.single 0 1) = 1 := by
    simp [L]
  simp [hL1]

private lemma cubicBasis0_eq_poly (x : EuclideanSpace ℝ (Fin 1)) :
    cubicBasis0 x =
      9 * (x 0) - (45 / 2 : ℝ) * (x 0) ^ 2 + (27 / 2 : ℝ) * (x 0) ^ 3 := by
  unfold cubicBasis0; ring

private lemma cubicBasis1_eq_poly (x : EuclideanSpace ℝ (Fin 1)) :
    cubicBasis1 x =
      -(9 / 2 : ℝ) * (x 0) + 18 * (x 0) ^ 2 - (27 / 2 : ℝ) * (x 0) ^ 3 := by
  unfold cubicBasis1; ring

private lemma fderiv_cubicBasis0 (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ cubicBasis0 x (EuclideanSpace.single 0 1) =
      9 - 45 * (x 0) + (81 / 2 : ℝ) * (x 0) ^ 2 := by
  have heq : cubicBasis0 = fun y ↦
      9 * (y 0) - (45 / 2 : ℝ) * (y 0) ^ 2 + (27 / 2 : ℝ) * (y 0) ^ 3 :=
    funext cubicBasis0_eq_poly
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ ↦ 9 * t - (45 / 2 : ℝ) * t ^ 2 + (27 / 2 : ℝ) * t ^ 3)
      (9 - 45 * (x 0) + (81 / 2 : ℝ) * (x 0) ^ 2) (x 0) := by
    have h1 := (hasDerivAt_id (x 0)).const_mul 9
    have h2 := ((hasDerivAt_pow 2 (x 0)).const_mul (45 / 2 : ℝ))
    have h3 := ((hasDerivAt_pow 3 (x 0)).const_mul (27 / 2 : ℝ))
    exact ((h1.sub h2).add h3).congr_deriv (by ring)
  exact hasDerivAt_coord0_eval _ hd

private lemma fderiv_cubicBasis1 (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ cubicBasis1 x (EuclideanSpace.single 0 1) =
      -(9 / 2 : ℝ) + 36 * (x 0) - (81 / 2 : ℝ) * (x 0) ^ 2 := by
  have heq : cubicBasis1 = fun y ↦
      -(9 / 2 : ℝ) * (y 0) + 18 * (y 0) ^ 2 - (27 / 2 : ℝ) * (y 0) ^ 3 :=
    funext cubicBasis1_eq_poly
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ ↦ -(9 / 2 : ℝ) * t + 18 * t ^ 2 - (27 / 2 : ℝ) * t ^ 3)
      (-(9 / 2 : ℝ) + 36 * (x 0) - (81 / 2 : ℝ) * (x 0) ^ 2) (x 0) := by
    have h1 := (hasDerivAt_id (x 0)).const_mul (-(9 / 2 : ℝ))
    have h2 := ((hasDerivAt_pow 2 (x 0)).const_mul (18 : ℝ))
    have h3 := ((hasDerivAt_pow 3 (x 0)).const_mul (27 / 2 : ℝ))
    exact ((h1.add h2).sub h3).congr_deriv (by ring)
  exact hasDerivAt_coord0_eval _ hd

private lemma measurePreserving_euclideanFin1 :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) (volume : Measure ℝ) := by
  have h1 : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ))
      volume volume := PiLp.volume_preserving_ofLp (Fin 1)
  have h2 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  exact h2.comp h1

private lemma integral_Ioo_fin1 (g : ℝ → ℝ) :
    (∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo (0 : ℝ) 1}, g (x 0)) =
      ∫ t in (0 : ℝ)..1, g t := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving e volume volume := measurePreserving_euclideanFin1
  have hpre : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo (0 : ℝ) 1} = e ⁻¹' Ioo (0 : ℝ) 1 := rfl
  have he_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) = fun x ↦ g (e x) := rfl
  rw [hpre, he_eq, hmp.setIntegral_preimage_emb e.measurableEmbedding g (Ioo (0 : ℝ) 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc

private lemma integral_poly6 (c0 c1 c2 c3 c4 c5 c6 : ℝ) :
    (∫ t in (0 : ℝ)..1,
      c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5 + c6 * t ^ 6) =
      c0 + c1 / 2 + c2 / 3 + c3 / 4 + c4 / 5 + c5 / 6 + c6 / 7 := by
  have hi : ∀ k : ℕ, IntervalIntegrable (fun t : ℝ ↦ t ^ k) volume 0 1 := fun k ↦
    (continuous_pow k).intervalIntegrable 0 1
  have hc : ∀ (k : ℕ) (a : ℝ), IntervalIntegrable (fun t : ℝ ↦ a * t ^ k) volume 0 1 :=
    fun k a ↦ (hi k).const_mul a
  have h1 : IntervalIntegrable (fun t : ℝ ↦ c1 * t) volume 0 1 := by
    simpa using hc 1 c1
  have h01 : IntervalIntegrable (fun t : ℝ ↦ c0 + c1 * t) volume 0 1 :=
    intervalIntegrable_const.add h1
  have h02 : IntervalIntegrable (fun t : ℝ ↦ c0 + c1 * t + c2 * t ^ 2) volume 0 1 :=
    h01.add (hc 2 c2)
  have h03 : IntervalIntegrable (fun t : ℝ ↦ c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3)
      volume 0 1 := h02.add (hc 3 c3)
  have h04 : IntervalIntegrable (fun t : ℝ ↦ c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 +
      c4 * t ^ 4) volume 0 1 := h03.add (hc 4 c4)
  have h05 : IntervalIntegrable (fun t : ℝ ↦ c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 +
      c4 * t ^ 4 + c5 * t ^ 5) volume 0 1 := h04.add (hc 5 c5)
  rw [intervalIntegral.integral_add h05 (hc 6 c6),
    intervalIntegral.integral_add h04 (hc 5 c5),
    intervalIntegral.integral_add h03 (hc 4 c4),
    intervalIntegral.integral_add h02 (hc 3 c3),
    intervalIntegral.integral_add h01 (hc 2 c2),
    intervalIntegral.integral_add intervalIntegrable_const h1,
    intervalIntegral.integral_const,
    show (∫ x in (0 : ℝ)..1, c1 * x) = ∫ x in (0 : ℝ)..1, c1 * x ^ 1 by simp]
  simp only [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow_eq,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
  norm_num
  ring

/-- **Counterexample 5a (`GP_VAR_0923.tex:1351–1364`, `thm:kernel-H`, non-distinct `z_i`)**:
For the strongly convex quadratic density `G(x, u, ξ) = (1/2) (ξ₀ ^ 2 + u ^ 2)` on `Ω = (0, 1)`
with `M_Ω = 2`, interior nodes `xΩ = ![1/3, 2/3]`, boundary nodes `xb = ![0, 1]`, and the
cubic polynomial kernel `cubicPolyKernel` (whose `4 × 4` Gram matrix on `{1/3, 2/3, 0, 1}` is
Vandermonde `V * Vᵀ` and positive definite, and whose Lagrange cardinal basis is
`(cubicBasis0, cubicBasis1)`), at `z = ![0, 0]` (`z_0 = z_1`), the Hessian satisfies
`H_{0,0}(0) = 783 / 70 ≠ -837 / 112 = H_{0,1}(0)`, so `H(z_i, z_j) := ∂_{z_i, z_j}^2 I(z)` is
not well-defined as a function on the set `{z_0, z_1} = {0}`. -/
theorem counterexample_kernelH_non_distinct_z :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
    let xNodes : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
      fun k ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm ![((k.1 : ℝ) / 3)]
    let KMat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ cubicPolyKernel (xNodes i) (xNodes j)
    let H00 : ℝ := ∫ x in Ω,
      cubicBasis0 x * cubicBasis0 x +
        fderiv ℝ cubicBasis0 x (EuclideanSpace.single 0 1) *
          fderiv ℝ cubicBasis0 x (EuclideanSpace.single 0 1)
    let H01 : ℝ := ∫ x in Ω,
      cubicBasis0 x * cubicBasis1 x +
        fderiv ℝ cubicBasis0 x (EuclideanSpace.single 0 1) *
          fderiv ℝ cubicBasis1 x (EuclideanSpace.single 0 1)
    KMat.PosDef ∧
      cubicBasis0 ((EuclideanSpace.equiv (Fin 1) ℝ).symm ![1 / 3]) = 1 ∧
      cubicBasis0 ((EuclideanSpace.equiv (Fin 1) ℝ).symm ![2 / 3]) = 0 ∧
      cubicBasis0 ((EuclideanSpace.equiv (Fin 1) ℝ).symm ![0]) = 0 ∧
      cubicBasis0 ((EuclideanSpace.equiv (Fin 1) ℝ).symm ![1]) = 0 ∧
      cubicBasis1 ((EuclideanSpace.equiv (Fin 1) ℝ).symm ![1 / 3]) = 0 ∧
      cubicBasis1 ((EuclideanSpace.equiv (Fin 1) ℝ).symm ![2 / 3]) = 1 ∧
      cubicBasis1 ((EuclideanSpace.equiv (Fin 1) ℝ).symm ![0]) = 0 ∧
      cubicBasis1 ((EuclideanSpace.equiv (Fin 1) ℝ).symm ![1]) = 0 ∧
      H00 = (783 / 70 : ℝ) ∧ H01 = -(837 / 112 : ℝ) ∧ H00 ≠ H01 := by
  intro Ω xNodes KMat H00 H01
  have hKMat_eq : KMat = Matrix.vandermonde (fun k : Fin 4 ↦ (k.1 : ℝ) / 3) *
      (Matrix.vandermonde (fun k : Fin 4 ↦ (k.1 : ℝ) / 3))ᵀ := by
    ext i j
    simp only [KMat, Matrix.of_apply, cubicPolyKernel_apply,
      Matrix.vandermonde_mul_vandermonde_transpose]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [xNodes, mul_pow]
  have hKMat_posDef : KMat.PosDef := by
    let V : Matrix (Fin 4) (Fin 4) ℝ := Matrix.vandermonde fun k : Fin 4 ↦ (k.1 : ℝ) / 3
    have hV_inj : Function.Injective (fun k : Fin 4 ↦ (k.1 : ℝ) / 3) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij
    have hV_det : V.det ≠ 0 := (Matrix.det_vandermonde_ne_zero_iff).mpr hV_inj
    have hV_unit : IsUnit V.det := isUnit_iff_ne_zero.mpr hV_det
    rw [hKMat_eq]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc ↦ ?_
    · ext i j
      simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
    · have hc0 : Vᵀ *ᵥ c ≠ 0 := fun h0 ↦ hc (by
        have hVt : IsUnit (Vᵀ).det := by rwa [Matrix.det_transpose]
        calc c = (Vᵀ)⁻¹ *ᵥ (Vᵀ *ᵥ c) := by
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hVt, Matrix.one_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero])
      have hquad : star c ⬝ᵥ ((V * Vᵀ) *ᵥ c) = (Vᵀ *ᵥ c) ⬝ᵥ (Vᵀ *ᵥ c) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial]
        simp [dotProduct, Matrix.mulVec, Matrix.vecMul, mul_comm]
      rw [hquad]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc0
      refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hH00 : H00 = (783 / 70 : ℝ) := by
    let g : ℝ → ℝ := fun t ↦
      81 + (-810) * t + 2835 * t ^ 2 + (-4050) * t ^ 3 + (4779 / 2 : ℝ) * t ^ 4 +
        (-(1215 / 2 : ℝ)) * t ^ 5 + (729 / 4 : ℝ) * t ^ 6
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        cubicBasis0 x * cubicBasis0 x +
          fderiv ℝ cubicBasis0 x (EuclideanSpace.single 0 1) *
            fderiv ℝ cubicBasis0 x (EuclideanSpace.single 0 1)) = fun x ↦ g (x 0) := by
      ext x
      rw [cubicBasis0_eq_poly, fderiv_cubicBasis0]
      dsimp only [g]
      ring
    change (∫ x in Ω, cubicBasis0 x * cubicBasis0 x +
      fderiv ℝ cubicBasis0 x (EuclideanSpace.single 0 1) *
        fderiv ℝ cubicBasis0 x (EuclideanSpace.single 0 1)) = 783 / 70
    rw [hfun, integral_Ioo_fin1 g]
    dsimp only [g]
    rw [integral_poly6]
    norm_num
  have hH01 : H01 = -(837 / 112 : ℝ) := by
    let g : ℝ → ℝ := fun t ↦
      -(81 / 2 : ℝ) + (1053 / 2 : ℝ) * t + (-(8829 / 4 : ℝ)) * t ^ 2 +
        (14175 / 4 : ℝ) * t ^ 3 + (-(4455 / 2 : ℝ)) * t ^ 4 + (2187 / 4 : ℝ) * t ^ 5 +
        (-(729 / 4 : ℝ)) * t ^ 6
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        cubicBasis0 x * cubicBasis1 x +
          fderiv ℝ cubicBasis0 x (EuclideanSpace.single 0 1) *
            fderiv ℝ cubicBasis1 x (EuclideanSpace.single 0 1)) = fun x ↦ g (x 0) := by
      ext x
      rw [cubicBasis0_eq_poly, cubicBasis1_eq_poly, fderiv_cubicBasis0, fderiv_cubicBasis1]
      dsimp only [g]
      ring
    change (∫ x in Ω, cubicBasis0 x * cubicBasis1 x +
      fderiv ℝ cubicBasis0 x (EuclideanSpace.single 0 1) *
        fderiv ℝ cubicBasis1 x (EuclideanSpace.single 0 1)) = -(837 / 112 : ℝ)
    rw [hfun, integral_Ioo_fin1 g]
    dsimp only [g]
    rw [integral_poly6]
    norm_num
  refine ⟨hKMat_posDef, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hH00, hH01, ?_⟩
  · simp [cubicBasis0]; norm_num
  · simp [cubicBasis0]
  · simp [cubicBasis0]
  · simp [cubicBasis0]
  · simp [cubicBasis1]
  · simp [cubicBasis1]; norm_num
  · simp [cubicBasis1]
  · simp [cubicBasis1]
  · linarith

/-- **Counterexample 5b (`GP_VAR_0923.tex:1351–1364`, `thm:kernel-H`, empty `Ω`)**:
When `Ω = ∅`, the integral Hessian matrix `H = ∫_{Ω} ... dx` vanishes identically, so `H` is not
positive definite (`yᵀ H y = 0` for `y = ![1] ≠ 0`). -/
theorem counterexample_kernelH_empty_omega :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := ∅
    let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦
      ∫ _x in Ω, (1 : ℝ)
    H = 0 ∧ ¬ H.PosDef := by
  intro Ω H
  have hH : H = 0 := by
    ext i j
    simp [H, Ω]
  refine ⟨hH, fun hpd ↦ ?_⟩
  have hpos := hpd.dotProduct_mulVec_pos (x := (![1] : Fin 1 → ℝ)) (by
    intro h0; have := congrFun h0 0; norm_num at this)
  rw [hH] at hpos
  simp at hpos

end CounterexampleThmKernelH

/-! ## 6. Section 5.1 Lemma 5.1 (`lem:quadratic-estimate`): Failure when `M_{∂Ω} = 0` -/

section CounterexampleQuadraticEstimate

/-- **Counterexample 6 (`GP_VAR_0923.tex:1644–1651`)**:
With `Ω = (0, 1)`, `M_Ω = 1` (`x₀ = ![1/2]`), and `M_{∂Ω} = 0` (`Fin 0` boundary functionals):
for the constant kernel `K(x, y) = 1` (`Matrix.PosSemidef K` with `1 × 1` Gram matrix `!![1]`
strictly positive definite), the optimal recovery ansatz `u_1^z(x) = z₀` satisfies
`∫_Ω |∇ u_1^{z_n}|^2 dx = 0` even as `‖z_n‖ = n → ∞`. -/
theorem counterexample_quadratic_estimate_no_boundary :
    let K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
    let xΩ : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm ![1 / 2]
    let GMat : Matrix (Fin 1 ⊕ Fin 0) (Fin 1 ⊕ Fin 0) ℝ :=
      Matrix.of fun p q ↦ K (Sum.elim xΩ Fin.elim0 p) (Sum.elim xΩ Fin.elim0 q)
    let uAnsatz (z : Fin 1 → ℝ) : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
      K x (xΩ 0) * (GMat⁻¹ *ᵥ Sum.elim z Fin.elim0) (Sum.inl 0)
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
    Matrix.PosSemidef K ∧ GMat.PosDef ∧
      (∀ z : Fin 1 → ℝ, uAnsatz z (xΩ 0) = z 0) ∧
      ∀ n : ℕ,
        (∫ x in Ω, ∑ j : Fin 1,
          (fderiv ℝ (uAnsatz (fun _ ↦ (n : ℝ))) x (EuclideanSpace.single j 1)) ^ 2) = 0 := by
  intro K xΩ GMat uAnsatz Ω
  have hK : Matrix.PosSemidef K := by
    refine ⟨by ext x y; rfl, fun f ↦ ?_⟩
    have hsum : (f.sum fun p wp ↦ f.sum fun q wq ↦ star wp * K p q * wq) =
        (f.sum fun _ w ↦ w) ^ 2 := by
      simp only [K, star_trivial, mul_one, sq, Finsupp.sum_mul, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun p _ ↦ Finsupp.sum_congr fun q _ ↦ ?_
      ring
    rw [hsum]
    exact sq_nonneg _
  have hG_eq : GMat = 1 := by
    ext (i | i) (j | j)
    · fin_cases i; fin_cases j; simp [GMat, K]
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i
  have hG : GMat.PosDef := by
    rw [hG_eq]
    exact Matrix.PosDef.one
  have hinterp (z : Fin 1 → ℝ) : uAnsatz z (xΩ 0) = z 0 := by
    simp only [uAnsatz, hG_eq, inv_one, Matrix.one_mulVec, Sum.elim_inl, K, one_mul]
  refine ⟨hK, hG, hinterp, fun n ↦ ?_⟩
  have hu : uAnsatz (fun _ ↦ (n : ℝ)) = fun _ ↦ (n : ℝ) := by
    ext x
    simp [uAnsatz, hG_eq, K]
  have hfd : ∀ x : EuclideanSpace ℝ (Fin 1),
      ∑ j : Fin 1,
        (fderiv ℝ (uAnsatz (fun _ ↦ (n : ℝ))) x (EuclideanSpace.single j 1)) ^ 2 = 0 := by
    intro x
    rw [hu]
    simp
  simp_rw [hfd]
  simp

end CounterexampleQuadraticEstimate

/-! ## 7. Section 5.1 Theorem 5.1 Proof: Reversed Jensen Inequality for `1 < p < 2` -/

section CounterexampleJensenReverse

/-- **Counterexample 7 (`GP_VAR_0923.tex:1796–1799`)**:
In the proof of Theorem 5.1 (`Section 5.1`), when `Ω = (0, 1)` (`|Ω| = 1`) and `1 < p < 2`
(specifically `p = 3 / 2`), the claimed bound
`∫_Ω |g(x)|^p dx ≥ α_3 (∫_Ω |g(x)|^2 dx)^{p/2}` (`α_3 > 0`) fails:
1. For `g(x) = 1_{(0, 1/2)}(x)`,
   `∫_{(0,1)} |g|^{3/2} = 1/2 < (1/2)^{3/4} = (∫_{(0,1)} |g|^2)^{3/4}`.
2. More generally, for `g_k(x) = x^k`, `∫_0^1 (x^k)^{3/2} dx = 1 / ((3/2)k + 1)` while
   `(∫_0^1 (x^k)^2 dx)^{3/4} = (1 / (2k + 1))^{3/4}`, so for every `α_3 > 0`, choosing `k` large
   enough yields `∫_0^1 (x^k)^{3/2} dx < α_3 (∫_0^1 (x^k)^2 dx)^{3/4}`. -/
theorem counterexample_thm51_jensen_reverse :
    (∀ k : ℕ,
      (∫ t in (0 : ℝ)..1, (t ^ k) ^ (3 / 2 : ℝ)) = 1 / ((3 / 2 : ℝ) * k + 1) ∧
      (∫ t in (0 : ℝ)..1, (t ^ k) ^ (2 : ℝ)) ^ (3 / 4 : ℝ) =
        (1 / ((2 : ℝ) * k + 1)) ^ (3 / 4 : ℝ)) ∧
      (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ (3 / 4 : ℝ) ∧
      ∀ α₃ : ℝ, 0 < α₃ →
        ∃ k : ℕ,
          (∫ t in (0 : ℝ)..1, (t ^ k) ^ (3 / 2 : ℝ)) <
            α₃ * (∫ t in (0 : ℝ)..1, (t ^ k) ^ (2 : ℝ)) ^ (3 / 4 : ℝ) := by
  have hint_32 (k : ℕ) :
      (∫ t in (0 : ℝ)..1, (t ^ k) ^ (3 / 2 : ℝ)) = 1 / ((3 / 2 : ℝ) * k + 1) := by
    have hcongr : EqOn (fun t : ℝ ↦ (t ^ k) ^ (3 / 2 : ℝ))
        (fun t : ℝ ↦ t ^ ((3 / 2 : ℝ) * k)) (Icc 0 1) := by
      intro t ht
      dsimp only
      rw [← Real.rpow_natCast t k, ← Real.rpow_mul ht.1]
      ring_nf
    rw [intervalIntegral.integral_congr (by simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using hcongr)]
    have hnn : (0 : ℝ) ≤ (3 / 2 : ℝ) * k := by positivity
    have hpow := integral_rpow (a := (0 : ℝ)) (b := 1) (r := (3 / 2 : ℝ) * k)
      (Or.inl (by linarith))
    have hne : (3 / 2 : ℝ) * k + 1 ≠ 0 := by linarith
    rw [hpow, Real.one_rpow, Real.zero_rpow hne, sub_zero, one_div]
  have hint_2 (k : ℕ) :
      (∫ t in (0 : ℝ)..1, (t ^ k) ^ (2 : ℝ)) ^ (3 / 4 : ℝ) =
        (1 / ((2 : ℝ) * k + 1)) ^ (3 / 4 : ℝ) := by
    have hcongr : EqOn (fun t : ℝ ↦ (t ^ k) ^ (2 : ℝ))
        (fun t : ℝ ↦ t ^ (2 * k)) (Icc 0 1) := by
      intro t _
      dsimp only
      rw [Real.rpow_two, ← pow_mul, mul_comm k 2]
    rw [intervalIntegral.integral_congr (by simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using hcongr)]
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero (2 * k)), sub_zero]
    push_cast
    ring_nf
  have hhalf : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ (3 / 4 : ℝ) := by
    have hlt : (1 / 2 : ℝ) ^ (1 : ℝ) < (1 / 2 : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)
    simpa using hlt
  refine ⟨fun k ↦ ⟨hint_32 k, hint_2 k⟩, hhalf, fun α₃ hα₃ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (64 / α₃ ^ 4 + 1)
  refine ⟨k, ?_⟩
  rw [hint_32 k, hint_2 k]
  have hk_pos : (0 : ℝ) < k := by
    have h0 : 0 < 64 / α₃ ^ 4 + 1 := by positivity
    linarith
  have h1 : 1 / ((3 / 2 : ℝ) * k + 1) < (1 : ℝ) / k := by
    apply one_div_lt_one_div_of_lt hk_pos
    linarith
  have h2_base : (1 : ℝ) / (4 * k) ≤ 1 / (2 * (k : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith [show (1 : ℝ) ≤ k by
      have h1' : 1 < 64 / α₃ ^ 4 + 1 := by linarith [show (0 : ℝ) < 64 / α₃ ^ 4 by positivity]
      linarith]
  have h2 : α₃ * (1 / (4 * (k : ℝ))) ^ (3 / 4 : ℝ) ≤
      α₃ * (1 / (2 * (k : ℝ) + 1)) ^ (3 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) h2_base (by norm_num)) hα₃.le
  have hcomp : (1 : ℝ) / k < α₃ * (1 / (4 * (k : ℝ))) ^ (3 / 4 : ℝ) := by
    have hpos4 : (0 : ℝ) < 1 / (4 * (k : ℝ)) := by positivity
    have hpow4 : ((1 : ℝ) / k) ^ (4 : ℝ) < (α₃ * (1 / (4 * (k : ℝ))) ^ (3 / 4 : ℝ)) ^ (4 : ℝ) := by
      have hr : (α₃ * (1 / (4 * (k : ℝ))) ^ (3 / 4 : ℝ)) ^ (4 : ℝ) =
          α₃ ^ 4 * (1 / (4 * (k : ℝ))) ^ 3 := by
        rw [Real.mul_rpow hα₃.le (Real.rpow_nonneg hpos4.le _),
          ← Real.rpow_mul hpos4.le]
        norm_num
      rw [hr]
      have h4_cast : ((1 : ℝ) / k) ^ (4 : ℝ) = ((1 : ℝ) / k) ^ 4 := Real.rpow_natCast _ 4
      rw [h4_cast]
      have hcmp : (64 : ℝ) < α₃ ^ 4 * k := by
        have hgt : 64 / α₃ ^ 4 < k := by linarith
        simpa [mul_comm] using (div_lt_iff₀ (pow_pos hα₃ 4)).mp hgt
      have hstep : (1 : ℝ) / (k : ℝ) ^ 4 < α₃ ^ 4 * ((1 : ℝ) / (4 * (k : ℝ))) ^ 3 := by
        have hrhs : α₃ ^ 4 * ((1 : ℝ) / (4 * (k : ℝ))) ^ 3 =
            (α₃ ^ 4 * k) / (64 * (k : ℝ) ^ 4) := by
          field_simp [hk_pos.ne']; ring
        have hlhs : (1 : ℝ) / (k : ℝ) ^ 4 = (64 : ℝ) / (64 * (k : ℝ) ^ 4) := by
          field_simp [hk_pos.ne']
        rw [hlhs, hrhs]
        exact div_lt_div_of_pos_right hcmp (by positivity)
      simpa [one_div, inv_pow] using hstep
    by_contra hnot
    push Not at hnot
    have hle := Real.rpow_le_rpow (by positivity) hnot (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  linarith

end CounterexampleJensenReverse

/-! ## 8. Section 5.2 Theorem 5.2 Proof: Smooth RKHS Need Not Contain `C_c^∞(Ω)` -/

section CounterexampleBumpNotInRKHS

/-- Rank-2 smooth positive-semidefinite kernel `K(x, y) = 1 + x₀ * y₀` on
`EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def linearPolyKernel (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 + x 0 * y 0

/-- Evaluation of `linearPolyKernel`. -/
@[simp]
theorem linearPolyKernel_apply (x y : EuclideanSpace ℝ (Fin 1)) :
    linearPolyKernel x y = 1 + x 0 * y 0 := rfl

/-- `linearPolyKernel` is positive semidefinite and smooth (`C^∞`). -/
theorem posSemidef_linearPolyKernel :
    Matrix.PosSemidef linearPolyKernel ∧
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry linearPolyKernel) := by
  refine ⟨⟨funext₂ fun x y ↦ ?_, fun f ↦ ?_⟩, ?_⟩
  · change star (linearPolyKernel y x) = linearPolyKernel x y
    simp [linearPolyKernel_apply, mul_comm]
  · have hsum : (f.sum fun x wx ↦ f.sum fun y wy ↦ star wx * linearPolyKernel x y * wy) =
        (f.sum fun _ w ↦ w) ^ 2 + (f.sum fun x w ↦ w * x 0) ^ 2 := by
      simp only [linearPolyKernel_apply, star_trivial, mul_add, add_mul, Finsupp.sum_add]
      have h1 : (f.sum fun x wx ↦ f.sum fun y wy ↦ wx * 1 * wy) = (f.sum fun _ w ↦ w) ^ 2 := by
        simp only [mul_one, sq, Finsupp.sum_mul, Finsupp.mul_sum]
        exact Finsupp.sum_congr fun x _ ↦ Finsupp.sum_congr fun y _ ↦ mul_comm _ _
      have h2 : (f.sum fun x wx ↦ f.sum fun y wy ↦ wx * (x 0 * y 0) * wy) =
          (f.sum fun x w ↦ w * x 0) ^ 2 := by
        simp only [sq, Finsupp.sum_mul, Finsupp.mul_sum]
        refine Finsupp.sum_congr fun x _ ↦ Finsupp.sum_congr fun y _ ↦ ?_
        ring
      rw [h1, h2]
    rw [hsum]
    positivity
  · have heq : Function.uncurry linearPolyKernel = fun p : EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) ↦ 1 + p.1 0 * p.2 0 := rfl
    rw [heq]
    let p1 : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap).comp
        (ContinuousLinearMap.fst ℝ _ _)
    let p2 : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap).comp
        (ContinuousLinearMap.snd ℝ _ _)
    exact contDiff_const.add (p1.contDiff.mul p2.contDiff)

/-- **Counterexample 8 (`GP_VAR_0923.tex:2069`)**:
In the proof of Theorem 5.2 (`Section 5.2`), the inclusion `C_c^∞(Ω) ⊂ U` does not follow from
`K ∈ C^{2s}` and `U ↪ W^{1,p}(Ω)`:
For `Ω = (0, 1)` and `K(x, y) = 1 + x₀ * y₀` (`C^∞`, positive semidefinite, whose RKHS
`hK.KolmogorovSpace` embeds continuously in `W^{1,p}(Ω)`), every `f ∈ hK.KolmogorovSpace`
satisfies the affine relation `f(1/8) - 2 f(1/2) + f(7/8) = 0`. In contrast, the smooth bump
`φ : ContDiffBump ((EuclideanSpace.equiv (Fin 1) ℝ).symm ![1 / 2])` with `rIn = 1/8, rOut = 1/4`
is `C^∞` with compact support contained in `Ω = {x | x 0 ∈ Ioo 0 1}`, yet evaluates to
`φ(1/8) = 0, φ(1/2) = 1, φ(7/8) = 0`, so `φ(1/8) - 2 φ(1/2) + φ(7/8) = -2 ≠ 0` and therefore
`φ ∉ hK.KolmogorovSpace`. -/
theorem counterexample_thm52_bump_not_in_rkhs :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
    let pt (t : ℝ) : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm ![t]
    let φ : ContDiffBump (pt (1 / 2)) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
    let hK := posSemidef_linearPolyKernel.1
    let : RKHS ℝ hK.KolmogorovSpace (EuclideanSpace ℝ (Fin 1)) ℝ := hK.rkhs
    (ContDiff ℝ (⊤ : ℕ∞) (φ : EuclideanSpace ℝ (Fin 1) → ℝ) ∧
      HasCompactSupport (φ : EuclideanSpace ℝ (Fin 1) → ℝ) ∧
      Function.support (φ : EuclideanSpace ℝ (Fin 1) → ℝ) ⊆ Ω) ∧
      (∀ f : hK.KolmogorovSpace,
        f (pt (1 / 8)) - 2 * f (pt (1 / 2)) + f (pt (7 / 8)) = 0) ∧
      (¬ ∃ f : hK.KolmogorovSpace,
        (⇑f : EuclideanSpace ℝ (Fin 1) → ℝ) = (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) := by
  intro Ω pt φ hK _
  have hsupp : Function.support (φ : EuclideanSpace ℝ (Fin 1) → ℝ) ⊆ Ω := by
    intro x hx
    rw [φ.support_eq, Metric.mem_ball, EuclideanSpace.dist_eq] at hx
    simp only [Finset.univ_unique, Fin.default_eq_zero, Real.dist_eq, Finset.sum_singleton] at hx
    have hpt : (pt (1 / 2)).ofLp 0 = (1 / 2 : ℝ) := rfl
    rw [hpt, Real.sqrt_sq (abs_nonneg _)] at hx
    rcases abs_lt.mp hx with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩
  have haff (f : hK.KolmogorovSpace) :
      f (pt (1 / 8)) - 2 * f (pt (1 / 2)) + f (pt (7 / 8)) = 0 := by
    let v : hK.KolmogorovSpace :=
      hK.kolmogorovFeature (pt (1 / 8)) - (2 : ℝ) • hK.kolmogorovFeature (pt (1 / 2)) +
        hK.kolmogorovFeature (pt (7 / 8))
    have hv_norm : ‖v‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, hK.inner_kolmogorovFeature,
        linearPolyKernel_apply]
      have h18 : (pt (1 / 8)) 0 = (1 / 8 : ℝ) := rfl
      have h12 : (pt (1 / 2)) 0 = (1 / 2 : ℝ) := rfl
      have h78 : (pt (7 / 8)) 0 = (7 / 8 : ℝ) := rfl
      rw [h18, h12, h78]
      norm_num
    have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hv_norm)
    have hzero : ⟪v, f⟫_ℝ = 0 := by rw [hv0, inner_zero_left]
    simp only [v, inner_add_left, inner_sub_left, real_inner_smul_left,
      ← hK.rkhs_apply] at hzero
    exact hzero
  refine ⟨⟨φ.contDiff, φ.hasCompactSupport, hsupp⟩, haff, ?_⟩
  rintro ⟨f, hf⟩
  have h1 : φ (pt (1 / 8)) = 0 := φ.zero_of_le_dist (by
    rw [EuclideanSpace.dist_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Real.dist_eq, Finset.sum_singleton]
    have h18 : (pt (1 / 8)).ofLp 0 = (1 / 8 : ℝ) := rfl
    have h12 : (pt (1 / 2)).ofLp 0 = (1 / 2 : ℝ) := rfl
    rw [h18, h12, Real.sqrt_sq (abs_nonneg _)]
    norm_num)
  have h2 : φ (pt (1 / 2)) = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
  have h3 : φ (pt (7 / 8)) = 0 := φ.zero_of_le_dist (by
    rw [EuclideanSpace.dist_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Real.dist_eq, Finset.sum_singleton]
    have h78 : (pt (7 / 8)).ofLp 0 = (7 / 8 : ℝ) := rfl
    have h12 : (pt (1 / 2)).ofLp 0 = (1 / 2 : ℝ) := rfl
    rw [h78, h12, Real.sqrt_sq (abs_nonneg _)]
    norm_num)
  have heq := haff f
  have h1' : f (pt (1 / 8)) = φ (pt (1 / 8)) := congrFun hf _
  have h2' : f (pt (1 / 2)) = φ (pt (1 / 2)) := congrFun hf _
  have h3' : f (pt (7 / 8)) = φ (pt (7 / 8)) := congrFun hf _
  linarith

end CounterexampleBumpNotInRKHS

/-! ## 9. Section 6.4 Linear Elasticity Forcing (`2π` vs `π` Discrepancy) -/

section CounterexampleElasticityForcing

/-- Manufactured displacement `u(x^1, x^2) = δ (sin(2π x^1) + sin(2π x^2),
cos(2π x^1) + cos(2π x^2))` from Eq. `(6.3)` (`eqn:manufactured-solution-EOS`, line 2403). -/
def elasticityManufacturedU (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![δ * (Real.sin (2 * Real.pi * x 0) + Real.sin (2 * Real.pi * x 1)),
    δ * (Real.cos (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1))]

/-- Exact linear-elasticity Euler–Lagrange forcing `-div σ(u)` at `κ_0 = 1`
(`κ = λ + 2μ/3`, `σ = λ (div u) I + 2μ ∇^s u`). -/
def elasticityTrueForcing (lam μ δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![4 * δ * Real.pi ^ 2 *
      ((lam + 2 * μ) * Real.sin (2 * Real.pi * x 0) + μ * Real.sin (2 * Real.pi * x 1)),
    4 * δ * Real.pi ^ 2 *
      ((lam + 2 * μ) * Real.cos (2 * Real.pi * x 1) + μ * Real.cos (2 * Real.pi * x 0))]

/-- Printed body-force formula in `GP_VAR_0923.tex:2407–2412` (with `π x^i` instead of
`2π x^i`). -/
def elasticityPaperForcing (lam μ δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![4 * δ * Real.pi ^ 2 *
      ((lam + 2 * μ) * Real.sin (Real.pi * x 0) + μ * Real.sin (Real.pi * x 1)),
    4 * δ * Real.pi ^ 2 *
      ((lam + 2 * μ) * Real.cos (Real.pi * x 1) + μ * Real.cos (Real.pi * x 0))]

private lemma hasDerivAt_sin_two_pi_coord0 (c x1 x2 : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * (Real.sin (2 * Real.pi * t) + Real.sin (2 * Real.pi * x2)))
      (c * (2 * Real.pi * Real.cos (2 * Real.pi * x1))) x1 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) x1 := by
    simpa using (hasDerivAt_id x1).const_mul (2 * Real.pi)
  have hsin := (Real.hasDerivAt_sin (2 * Real.pi * x1)).comp x1 h1
  exact ((hsin.add_const _).const_mul c).congr_deriv (by ring)

private lemma hasDerivAt_sin_two_pi_coord1 (c x1 x2 : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * (Real.sin (2 * Real.pi * x1) + Real.sin (2 * Real.pi * t)))
      (c * (2 * Real.pi * Real.cos (2 * Real.pi * x2))) x2 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) x2 := by
    simpa using (hasDerivAt_id x2).const_mul (2 * Real.pi)
  have hsin := (Real.hasDerivAt_sin (2 * Real.pi * x2)).comp x2 h1
  exact ((hsin.const_add _).const_mul c).congr_deriv (by ring)

private lemma hasDerivAt_cos_two_pi_coord0 (c x1 x2 : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * (Real.cos (2 * Real.pi * t) + Real.cos (2 * Real.pi * x2)))
      (-c * (2 * Real.pi * Real.sin (2 * Real.pi * x1))) x1 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) x1 := by
    simpa using (hasDerivAt_id x1).const_mul (2 * Real.pi)
  have hcos := (Real.hasDerivAt_cos (2 * Real.pi * x1)).comp x1 h1
  exact ((hcos.add_const _).const_mul c).congr_deriv (by ring)

private lemma hasDerivAt_cos_two_pi_coord1 (c x1 x2 : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * (Real.cos (2 * Real.pi * x1) + Real.cos (2 * Real.pi * t)))
      (-c * (2 * Real.pi * Real.sin (2 * Real.pi * x2))) x2 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) x2 := by
    simpa using (hasDerivAt_id x2).const_mul (2 * Real.pi)
  have hcos := (Real.hasDerivAt_cos (2 * Real.pi * x2)).comp x2 h1
  exact ((hcos.const_add _).const_mul c).congr_deriv (by ring)

/-- **Counterexample 9 (`GP_VAR_0923.tex:2407–2412`)**:
For the manufactured displacement `u(x^1, x^2) = δ(sin(2π x^1) + sin(2π x^2),
cos(2π x^1) + cos(2π x^2))` at `κ_0 = 1` (`λ = 0.5, μ = 0.1, δ = 0.001`), the exact
Euler–Lagrange body force `-div σ(u)` is `elasticityTrueForcing` (with frequencies `2π`), whereas
`elasticityPaperForcing` (with frequencies `π`) differs at `(1/2, 0)`:
`f_true(1/2, 0) = (0, 4 δ π² λ)` while `f_paper(1/2, 0) = (4 δ π² (λ + 2μ), 4 δ π² (λ + 3μ))`. -/
theorem counterexample_elasticity_forcing_pi_vs_two_pi :
    let x0 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 0]
    let lam : ℝ := 1 / 2
    let μ : ℝ := 1 / 10
    let δ : ℝ := 1 / 1000
    (∀ x1 x2 : ℝ,
      let du11 := fun t ↦ δ * 2 * Real.pi * Real.cos (2 * Real.pi * t)
      let du12 := fun t ↦ δ * 2 * Real.pi * Real.cos (2 * Real.pi * t)
      let du21 := fun t ↦ -δ * 2 * Real.pi * Real.sin (2 * Real.pi * t)
      let du22 := fun t ↦ -δ * 2 * Real.pi * Real.sin (2 * Real.pi * t)
      HasDerivAt (fun t ↦ elasticityManufacturedU δ
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![t, x2]) 0) (du11 x1) x1 ∧
      HasDerivAt (fun t ↦ elasticityManufacturedU δ
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x1, t]) 0) (du12 x2) x2 ∧
      HasDerivAt (fun t ↦ elasticityManufacturedU δ
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![t, x2]) 1) (du21 x1) x1 ∧
      HasDerivAt (fun t ↦ elasticityManufacturedU δ
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x1, t]) 1) (du22 x2) x2) ∧
      (∀ x1 x2 : ℝ,
        let σ11 (t s : ℝ) :=
          (lam + 2 * μ) * (δ * 2 * Real.pi * Real.cos (2 * Real.pi * t)) +
            lam * (-δ * 2 * Real.pi * Real.sin (2 * Real.pi * s))
        let σ12 (t s : ℝ) :=
          μ * (δ * 2 * Real.pi * Real.cos (2 * Real.pi * s) -
            δ * 2 * Real.pi * Real.sin (2 * Real.pi * t))
        let σ22 (t s : ℝ) :=
          lam * (δ * 2 * Real.pi * Real.cos (2 * Real.pi * t)) +
            (lam + 2 * μ) * (-δ * 2 * Real.pi * Real.sin (2 * Real.pi * s))
        HasDerivAt (fun t ↦ -(σ11 t x2)) (4 * δ * Real.pi ^ 2 *
          ((lam + 2 * μ) * Real.sin (2 * Real.pi * x1))) x1 ∧
        HasDerivAt (fun s ↦ -(σ12 x1 s)) (4 * δ * Real.pi ^ 2 *
          (μ * Real.sin (2 * Real.pi * x2))) x2 ∧
        HasDerivAt (fun t ↦ -(σ12 t x2)) (4 * δ * Real.pi ^ 2 *
          (μ * Real.cos (2 * Real.pi * x1))) x1 ∧
        HasDerivAt (fun s ↦ -(σ22 x1 s)) (4 * δ * Real.pi ^ 2 *
          ((lam + 2 * μ) * Real.cos (2 * Real.pi * x2))) x2) ∧
      elasticityTrueForcing lam μ δ x0 0 = 0 ∧
      elasticityPaperForcing lam μ δ x0 0 = 4 * δ * Real.pi ^ 2 * (lam + 2 * μ) ∧
      elasticityTrueForcing lam μ δ x0 0 ≠ elasticityPaperForcing lam μ δ x0 0 := by
  intro x0 lam μ δ
  refine ⟨fun x1 x2 ↦ ?_, fun x1 x2 ↦ ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [elasticityManufacturedU, mul_assoc] using hasDerivAt_sin_two_pi_coord0 δ x1 x2
    · simpa [elasticityManufacturedU, mul_assoc] using hasDerivAt_sin_two_pi_coord1 δ x1 x2
    · simpa [elasticityManufacturedU, mul_assoc] using hasDerivAt_cos_two_pi_coord0 δ x1 x2
    · simpa [elasticityManufacturedU, mul_assoc] using hasDerivAt_cos_two_pi_coord1 δ x1 x2
  · have h2pi (y : ℝ) : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * Real.pi)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hc := (Real.hasDerivAt_cos (2 * Real.pi * x1)).comp x1 (h2pi x1)
      have hsub := ((hc.const_mul (δ * 2 * Real.pi)).const_mul (lam + 2 * μ)).add_const
        (lam * (-δ * 2 * Real.pi * Real.sin (2 * Real.pi * x2)))
      exact hsub.neg.congr_deriv (by ring)
    · have hc := (Real.hasDerivAt_cos (2 * Real.pi * x2)).comp x2 (h2pi x2)
      have hsub := ((hc.const_mul (δ * 2 * Real.pi)).sub_const
        (δ * 2 * Real.pi * Real.sin (2 * Real.pi * x1))).const_mul μ
      exact hsub.neg.congr_deriv (by ring)
    · have hs := (Real.hasDerivAt_sin (2 * Real.pi * x1)).comp x1 (h2pi x1)
      have hneg := ((hs.const_mul (δ * 2 * Real.pi)).neg).const_add
        (δ * 2 * Real.pi * Real.cos (2 * Real.pi * x2))
      exact ((hneg.const_mul μ).neg).congr_deriv (by ring)
    · have hs := (Real.hasDerivAt_sin (2 * Real.pi * x2)).comp x2 (h2pi x2)
      have hsub := ((hs.const_mul (-δ * 2 * Real.pi)).const_mul (lam + 2 * μ)).const_add
        (lam * (δ * 2 * Real.pi * Real.cos (2 * Real.pi * x1)))
      exact hsub.neg.congr_deriv (by ring)
  · simp only [elasticityTrueForcing, x0, Matrix.cons_val_zero]
    have hx0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) 0 =
        1 / 2 := rfl
    have hx1 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) 1 =
        0 := rfl
    rw [hx0, hx1, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi,
      show 2 * Real.pi * (0 : ℝ) = 0 by ring, Real.sin_zero]
    ring
  · simp only [elasticityPaperForcing, x0, Matrix.cons_val_zero]
    have hx0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) 0 =
        1 / 2 := rfl
    have hx1 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) 1 =
        0 := rfl
    rw [hx0, hx1, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
      show Real.pi * (0 : ℝ) = 0 by ring, Real.sin_zero]
    ring
  · simp only [elasticityTrueForcing, elasticityPaperForcing, x0, Matrix.cons_val_zero]
    have hx0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) 0 =
        1 / 2 := rfl
    have hx1 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) 1 =
        0 := rfl
    rw [hx0, hx1, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi,
      show 2 * Real.pi * (0 : ℝ) = 0 by ring, Real.sin_zero,
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num [lam, μ, δ, Real.pi_ne_zero]

end CounterexampleElasticityForcing

end

end Papers.arxiv_2609_30049

