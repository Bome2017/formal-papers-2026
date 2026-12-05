module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Hayat, Nathan Lichtlé, "Exponential
   stability of the linearized viscous Saint-Venant equations using a quadratic Lyapunov
   function", arXiv:2603.06411 (v1), https://arxiv.org/abs/2603.06411v1, DOI:
   https://doi.org/10.1109/TAC.2025.3644127. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06411.System
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lyapunov Energy Identity and Necessity of a Diagonal Weight Matrix

This module formalizes the integration-by-parts energy identity for the linearized viscous
Saint-Venant equations and proves that any `C²` symmetric matrix weight defining a quadratic
Lyapunov functional on `L²((0, L); ℝ²)` must be diagonal in physical coordinates `(h, v)ᵀ`.

## Main declarations

* `generalLyapFunctional`: quadratic functional `∫₀ᴸ y(x)ᵀ Q(x) y(x) dx` for a general matrix
  weight `Q`.
* `lyapIntegralTerm`, `lyapBoundaryTerm`: interior dissipation integral `ℐ` and boundary form `ℬ`
  in the Lyapunov energy balance.
* `sym_matrix_integral_identity`: symmetric matrix integration-by-parts identity on `[0, L]`.
* `lyapunov_energy_identity`: exact decomposition of `2 ∫₀ᴸ yᵀ Q (-A y_{xx} - B y_x - C y) dx +
  γ W(y)` into `ℐ + ℬ`.
* `isClassicalDomainState_of_tsupport_subset_Ioo`: compactly supported `C²` test pairs in `(0, L)`
  belong to the classical operator domain for all boundary feedback parameters.
* `lyapunov_weight_must_be_diagonal`: any `C²` symmetric Lyapunov weight `Q` satisfying the
  dissipation inequality on compactly supported test pairs in `(0, L)` is diagonal on `[0, L]`.

## Source correspondence

* Equations (25)–(27): `lyapIntegralTerm`, `lyapBoundaryTerm`, `lyapunov_energy_identity`.
* Proposition 3.1 and Appendix A:
  `lyapunov_weight_must_be_diagonal`.
* Appendix B, Equations (55)–(58):
  `sym_matrix_integral_identity`, `lyapunov_energy_identity`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Interval Topology

namespace Papers.arxiv_2603_06411

/-! ## General Quadratic Lyapunov Functional and Energy Terms -/

/-- General quadratic functional `W_Q(y) = ∫₀ᴸ y(x)ᵀ Q(x) y(x) dx` associated with a matrix-valued
weight `Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ`. -/
def generalLyapFunctional (L : ℝ) (Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ x in (0 : ℝ)..L, dotProduct (y x) ((Q x).mulVec (y x))

/-- Unfolding lemma for `generalLyapFunctional`. -/
theorem generalLyapFunctional_def (L : ℝ) (Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin 2)) :
    generalLyapFunctional L Q y = ∫ x in (0 : ℝ)..L, dotProduct (y x) ((Q x).mulVec (y x)) :=
  rfl

/-- Agreement of the specific diagonal `lyapFunctional` with `generalLyapFunctional`. -/
theorem lyapFunctional_eq_generalLyapFunctional (L g μ : ℝ) (Hstar Vstar : ℝ → ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin 2)) :
    lyapFunctional L g μ Hstar Vstar y =
      generalLyapFunctional L (lyapWeightQ g μ Hstar Vstar) y :=
  rfl

/-- Interior integral term `ℐ` in the Lyapunov energy identity (Equation (26)). -/
def lyapIntegralTerm (L g κ μ γ : ℝ) (Hstar Vstar : ℝ → ℝ)
    (Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (h v : ℝ → ℝ) : ℝ :=
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![h x, v x]
  let yx : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![deriv h x, deriv v x]
  let A := linMatrixA μ
  let B := linMatrixB g μ Hstar Vstar
  let C := linMatrixC κ μ Hstar Vstar
  (∫ x in (0 : ℝ)..L,
    dotProduct (y x)
      ((γ • Q x - (Q x * C x + (Q x * C x)ᵀ) - deriv (deriv Q) x * A +
        deriv (fun t ↦ Q t * B t) x).mulVec (y x))) +
    2 * ∫ x in (0 : ℝ)..L, dotProduct (yx x) ((Q x * A).mulVec (yx x))

/-- Unfolding lemma for `lyapIntegralTerm`. -/
theorem lyapIntegralTerm_def (L g κ μ γ : ℝ) (Hstar Vstar : ℝ → ℝ)
    (Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (h v : ℝ → ℝ) :
    lyapIntegralTerm L g κ μ γ Hstar Vstar Q h v =
      (∫ x in (0 : ℝ)..L,
        dotProduct (WithLp.toLp 2 ![h x, v x])
          ((γ • Q x -
              (Q x * linMatrixC κ μ Hstar Vstar x + (Q x * linMatrixC κ μ Hstar Vstar x)ᵀ) -
              deriv (deriv Q) x * linMatrixA μ +
              deriv (fun t ↦ Q t * linMatrixB g μ Hstar Vstar t) x).mulVec
            (WithLp.toLp 2 ![h x, v x]))) +
        2 * ∫ x in (0 : ℝ)..L,
          dotProduct (WithLp.toLp 2 ![deriv h x, deriv v x])
            ((Q x * linMatrixA μ).mulVec (WithLp.toLp 2 ![deriv h x, deriv v x])) :=
  rfl

/-- Boundary term `ℬ = [yᵀ (Q_x A - Q B) y - 2 yᵀ Q A y_x]₀ᴸ` in the Lyapunov energy identity
(Equation (27)). -/
def lyapBoundaryTerm (L g μ : ℝ) (Hstar Vstar : ℝ → ℝ)
    (Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (h v : ℝ → ℝ) : ℝ :=
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![h x, v x]
  let yx : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![deriv h x, deriv v x]
  let A := linMatrixA μ
  let B := linMatrixB g μ Hstar Vstar
  (dotProduct (y L) ((deriv Q L * A - Q L * B L).mulVec (y L)) -
      2 * dotProduct (y L) ((Q L * A).mulVec (yx L))) -
    (dotProduct (y 0) ((deriv Q 0 * A - Q 0 * B 0).mulVec (y 0)) -
      2 * dotProduct (y 0) ((Q 0 * A).mulVec (yx 0)))

/-- Unfolding lemma for `lyapBoundaryTerm`. -/
theorem lyapBoundaryTerm_def (L g μ : ℝ) (Hstar Vstar : ℝ → ℝ)
    (Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (h v : ℝ → ℝ) :
    lyapBoundaryTerm L g μ Hstar Vstar Q h v =
      (dotProduct (WithLp.toLp 2 ![h L, v L])
          ((deriv Q L * linMatrixA μ - Q L * linMatrixB g μ Hstar Vstar L).mulVec
            (WithLp.toLp 2 ![h L, v L])) -
        2 * dotProduct (WithLp.toLp 2 ![h L, v L])
          ((Q L * linMatrixA μ).mulVec (WithLp.toLp 2 ![deriv h L, deriv v L]))) -
      (dotProduct (WithLp.toLp 2 ![h 0, v 0])
          ((deriv Q 0 * linMatrixA μ - Q 0 * linMatrixB g μ Hstar Vstar 0).mulVec
            (WithLp.toLp 2 ![h 0, v 0])) -
        2 * dotProduct (WithLp.toLp 2 ![h 0, v 0])
          ((Q 0 * linMatrixA μ).mulVec (WithLp.toLp 2 ![deriv h 0, deriv v 0]))) :=
  rfl

/-! ## Coordinate and Calculus Helpers -/

private lemma dotProduct_mulVec_two (u w : Fin 2 → ℝ) (N : Matrix (Fin 2) (Fin 2) ℝ) :
    dotProduct u (N.mulVec w) =
      u 0 * (N 0 0 * w 0 + N 0 1 * w 1) + u 1 * (N 1 0 * w 0 + N 1 1 * w 1) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]

private lemma euclideanSpace_hasDerivAt_coord {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : ContDiff ℝ 1 y) (i : Fin 2) (x : ℝ) :
    HasDerivAt (fun t ↦ y t i) ((deriv y x) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt x
    (hy.differentiable one_ne_zero x).hasDerivAt

private lemma matrix_hasDerivAt_entry {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {M' : Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ} (hM : HasDerivAt M M' x) (i j : Fin 2) :
    HasDerivAt (fun t ↦ M t i j) (M' i j) x :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) i)).hasFDerivAt.comp_hasDerivAt x hM)

private lemma matrix_deriv_entry {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ContDiff ℝ 1 M) (i j : Fin 2) (x : ℝ) :
    deriv (fun t ↦ M t i j) x = (deriv M x) i j :=
  (matrix_hasDerivAt_entry (hM.differentiable one_ne_zero x).hasDerivAt i j).deriv

private lemma continuousAt_matrix_entry {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ}
    (hM : ContinuousAt M x) (i j : Fin 2) :
    ContinuousAt (fun t ↦ M t i j) x :=
  (continuousAt_pi.mp ((continuousAt_pi.mp hM) i)) j

private lemma continuous_matrix_entry {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : Continuous M) (i j : Fin 2) :
    Continuous (fun t ↦ M t i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp hM)

private lemma contDiff_two_hasDerivAt_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  (((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable one_ne_zero x).hasDerivAt

private lemma contDiff_one_continuous_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 0)).mp hf).2.2.continuous

private lemma contDiff_two_continuous_deriv2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) :=
  contDiff_one_continuous_deriv ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2

private lemma contDiff_one_continuous_deriv_mat {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ContDiff ℝ 1 M) : Continuous (deriv M) :=
  ((contDiff_succ_iff_deriv (n := 0)).mp hM).2.2.continuous

private lemma contDiff_two_continuous_deriv2_mat {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ContDiff ℝ 2 M) : Continuous (deriv (deriv M)) :=
  contDiff_one_continuous_deriv_mat ((contDiff_succ_iff_deriv (n := 1)).mp hM).2.2

/-! ## Appendix B: Integration-by-Parts Energy Identities -/

/-- Symmetric matrix integration-by-parts identity (Appendix B, Equation (55)):
`∫₀ᴸ y_xᵀ M y dx = ½ [yᵀ M y]₀ᴸ - ½ ∫₀ᴸ yᵀ M_x y dx` for any `C¹` symmetric matrix function
`M : ℝ → Matrix (Fin 2) (Fin 2) ℝ` and `C¹` curve `y : ℝ → EuclideanSpace ℝ (Fin 2)`. -/
theorem sym_matrix_integral_identity {L : ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hM : ContDiff ℝ 1 M) (hMsym : ∀ x, (M x)ᵀ = M x) (hy : ContDiff ℝ 1 y) :
    ∫ x in (0 : ℝ)..L, dotProduct (deriv y x).ofLp ((M x).mulVec (y x).ofLp) =
      (1 / 2 : ℝ) * (dotProduct (y L).ofLp ((M L).mulVec (y L).ofLp) -
        dotProduct (y 0).ofLp ((M 0).mulVec (y 0).ofLp)) -
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, dotProduct (y x).ofLp ((deriv M x).mulVec (y x).ofLp) := by
  let F : ℝ → ℝ := fun x ↦ dotProduct (y x).ofLp ((M x).mulVec (y x).ofLp)
  let g₁ : ℝ → ℝ := fun x ↦ dotProduct (deriv y x).ofLp ((M x).mulVec (y x).ofLp)
  let g₂ : ℝ → ℝ := fun x ↦ dotProduct (y x).ofLp ((deriv M x).mulVec (y x).ofLp)
  have hderivF : ∀ x ∈ [[(0 : ℝ), L]], HasDerivAt F (2 * g₁ x + g₂ x) x := by
    intro x _
    have dy0 := euclideanSpace_hasDerivAt_coord hy 0 x
    have dy1 := euclideanSpace_hasDerivAt_coord hy 1 x
    have dM := (hM.differentiable one_ne_zero x).hasDerivAt
    have h1 := dy0.mul (((matrix_hasDerivAt_entry dM 0 0).mul dy0).add
      ((matrix_hasDerivAt_entry dM 0 1).mul dy1))
    have h2 := dy1.mul (((matrix_hasDerivAt_entry dM 1 0).mul dy0).add
      ((matrix_hasDerivAt_entry dM 1 1).mul dy1))
    have hsym : M x 1 0 = M x 0 1 := by
      simpa using congr_fun (congr_fun (hMsym x) 0) 1
    have hF_eq : F = fun t ↦
        y t 0 * (M t 0 0 * y t 0 + M t 0 1 * y t 1) +
        y t 1 * (M t 1 0 * y t 0 + M t 1 1 * y t 1) := by
      ext t; simp [F, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hF_eq]
    convert h1.add h2 using 1
    simp only [g₁, g₂, dotProduct_mulVec_two, Pi.add_apply, Pi.mul_apply]
    rw [hsym]
    ring_nf
    rfl
  have hg₁_cont : Continuous g₁ := by
    have hdy_cont : Continuous (deriv y) :=
      ((contDiff_succ_iff_deriv (n := 0)).mp hy).2.2.continuous
    have hdy0 : Continuous (fun x ↦ (deriv y x) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hdy_cont
    have hdy1 : Continuous (fun x ↦ (deriv y x) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hdy_cont
    have h00 := continuous_matrix_entry hM.continuous 0 0
    have h01 := continuous_matrix_entry hM.continuous 0 1
    have h10 := continuous_matrix_entry hM.continuous 1 0
    have h11 := continuous_matrix_entry hM.continuous 1 1
    have hy0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hy.continuous
    have hy1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hy.continuous
    have hF_eq : g₁ = fun x ↦
        (deriv y x) 0 * (M x 0 0 * y x 0 + M x 0 1 * y x 1) +
        (deriv y x) 1 * (M x 1 0 * y x 0 + M x 1 1 * y x 1) := by
      ext x; simp [g₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hF_eq]
    fun_prop
  have hg₂_cont : Continuous g₂ := by
    have hdM_cont := contDiff_one_continuous_deriv_mat hM
    have hd00 := continuous_matrix_entry hdM_cont 0 0
    have hd01 := continuous_matrix_entry hdM_cont 0 1
    have hd10 := continuous_matrix_entry hdM_cont 1 0
    have hd11 := continuous_matrix_entry hdM_cont 1 1
    have hy0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hy.continuous
    have hy1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hy.continuous
    have hF_eq : g₂ = fun x ↦
        y x 0 * ((deriv M x) 0 0 * y x 0 + (deriv M x) 0 1 * y x 1) +
        y x 1 * ((deriv M x) 1 0 * y x 0 + (deriv M x) 1 1 * y x 1) := by
      ext x; simp [g₂, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hF_eq]
    fun_prop
  have hint1 : IntervalIntegrable g₁ volume 0 L := hg₁_cont.intervalIntegrable 0 L
  have hint2 : IntervalIntegrable g₂ volume 0 L := hg₂_cont.intervalIntegrable 0 L
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivF
    ((hint1.const_mul 2).add hint2)
  rw [intervalIntegral.integral_add (hint1.const_mul 2) hint2,
    intervalIntegral.integral_const_mul] at hftc
  linarith

private lemma linMatrixB_contDiffAt_of_ne {g μ : ℝ} {Hstar Vstar : ℝ → ℝ}
    (hH : ContDiff ℝ 2 Hstar) (hV : ContDiff ℝ 2 Vstar) {x : ℝ} (hHx : Hstar x ≠ 0) :
    ContDiffAt ℝ 1 (linMatrixB g μ Hstar Vstar) x := by
  have hdH : ContDiff ℝ 1 (deriv Hstar) := ((contDiff_succ_iff_deriv (n := 1)).mp hH).2.2
  have hdV : ContDiff ℝ 1 (deriv Vstar) := ((contDiff_succ_iff_deriv (n := 1)).mp hV).2.2
  have hmat_eq : linMatrixB g μ Hstar Vstar = fun t ↦
      Vstar t • (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
      Hstar t • !![0, 1; 0, 0] +
      (g - 4 * μ * deriv Vstar t / Hstar t) • !![0, 0; 1, 0] +
      (Vstar t - 4 * μ * deriv Hstar t / Hstar t) • !![0, 0; 0, 1] := by
    ext t i j; fin_cases i <;> fin_cases j <;> simp [linMatrixB_def]
  rw [hmat_eq]
  have hH1 : ContDiffAt ℝ 1 Hstar x := hH.contDiffAt.of_le one_le_two
  have hV1 : ContDiffAt ℝ 1 Vstar x := hV.contDiffAt.of_le one_le_two
  exact (((hV1.smul contDiffAt_const).add (hH1.smul contDiffAt_const)).add
    ((contDiffAt_const.sub ((contDiffAt_const.mul hdV.contDiffAt).div
      hH1 hHx)).smul contDiffAt_const)).add
    ((hV1.sub ((contDiffAt_const.mul hdH.contDiffAt).div
      hH1 hHx)).smul contDiffAt_const)

private lemma linMatrixC_continuousAt_of_ne {κ μ : ℝ} {Hstar Vstar : ℝ → ℝ}
    (hH : ContDiff ℝ 2 Hstar) (hV : ContDiff ℝ 2 Vstar) (hμ : μ ≠ 0)
    {x : ℝ} (hHx : Hstar x ≠ 0) (hVx : Vstar x ≠ 0)
    (hden : 1 + κ * Hstar x / (3 * μ) ≠ 0) :
    ContinuousAt (linMatrixC κ μ Hstar Vstar) x := by
  have hcH : ContinuousAt Hstar x := hH.continuous.continuousAt
  have hcV : ContinuousAt Vstar x := hV.continuous.continuousAt
  have hcdH : ContinuousAt (deriv Hstar) x :=
    (contDiff_one_continuous_deriv (hH.of_le one_le_two)).continuousAt
  have hcdV : ContinuousAt (deriv Vstar) x :=
    (contDiff_one_continuous_deriv (hV.of_le one_le_two)).continuousAt
  have hcf : ContinuousAt (fun t ↦ frictionTerm κ μ (Hstar t) (Vstar t)) x := by
    simp only [frictionTerm_def]; fun_prop (disch := assumption)
  refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [linMatrixC_def, Matrix.of_apply]
  · exact hcdV
  · exact hcdH
  · have h1 : Hstar x ^ 2 ≠ 0 := pow_ne_zero 2 hHx
    have h2 : 3 * μ * Hstar x * Vstar x ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hμ) hHx) hVx
    have ht1 : ContinuousAt
        (fun t ↦ (4 * μ * deriv Hstar t * deriv Vstar t - frictionTerm κ μ (Hstar t) (Vstar t)) /
          Hstar t ^ 2) x :=
      ((((continuousAt_const.mul hcdH).mul hcdV).sub hcf).div (hcH.pow 2) h1)
    have ht2 : ContinuousAt
        (fun t ↦ frictionTerm κ μ (Hstar t) (Vstar t) ^ 2 / (3 * μ * Hstar t * Vstar t)) x :=
      ((hcf.pow 2).div (((continuousAt_const.mul hcH).mul hcV)) h2)
    exact ht1.sub ht2
  · have h3 : Hstar x * Vstar x ≠ 0 := mul_ne_zero hHx hVx
    exact hcdV.add (hcf.div (hcH.mul hcV) h3)

private lemma linMatrixC_continuousAt_of_pos {κ μ : ℝ} {Hstar Vstar : ℝ → ℝ}
    (hH : ContDiff ℝ 2 Hstar) (hV : ContDiff ℝ 2 Vstar) (hμ : 0 < μ) (hκ : 0 ≤ κ)
    {x : ℝ} (hHx : 0 < Hstar x) (hVx : 0 < Vstar x) :
    ContinuousAt (linMatrixC κ μ Hstar Vstar) x :=
  linMatrixC_continuousAt_of_ne hH hV hμ.ne' hHx.ne' hVx.ne' (by positivity)

private lemma continuousAt_matrix_entries {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ}
    (hM : ContinuousAt M x) :
    ContinuousAt (fun t ↦ M t 0 0) x ∧ ContinuousAt (fun t ↦ M t 0 1) x ∧
      ContinuousAt (fun t ↦ M t 1 0) x ∧ ContinuousAt (fun t ↦ M t 1 1) x :=
  ⟨continuousAt_matrix_entry hM 0 0, continuousAt_matrix_entry hM 0 1,
    continuousAt_matrix_entry hM 1 0, continuousAt_matrix_entry hM 1 1⟩

private lemma continuousAt_linDifferentialExpr_pairing {g κ μ : ℝ}
    {Hstar Vstar h v : ℝ → ℝ} {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ}
    (hQ : ContDiff ℝ 2 Q) (hh : ContDiff ℝ 2 h) (hv : ContDiff ℝ 2 v)
    (hB_cx : ContinuousAt (linMatrixB g μ Hstar Vstar) x)
    (hC_cx : ContinuousAt (linMatrixC κ μ Hstar Vstar) x) :
    ContinuousAt (fun t ↦ dotProduct (WithLp.toLp 2 ![h t, v t])
      ((Q t).mulVec (linDifferentialExpr g κ μ Hstar Vstar h v t))) x := by
  let B := linMatrixB g μ Hstar Vstar
  let C := linMatrixC κ μ Hstar Vstar
  obtain ⟨hB00, hB01, hB10, hB11⟩ := continuousAt_matrix_entries hB_cx
  obtain ⟨hC00, hC01, hC10, hC11⟩ := continuousAt_matrix_entries hC_cx
  obtain ⟨hQ00, hQ01, hQ10, hQ11⟩ :=
    continuousAt_matrix_entries (hQ.continuous.continuousAt (x := x))
  have hch := hh.continuous.continuousAt (x := x)
  have hcv := hv.continuous.continuousAt (x := x)
  have hcdh := (contDiff_one_continuous_deriv (hh.of_le one_le_two)).continuousAt (x := x)
  have hcdv := (contDiff_one_continuous_deriv (hv.of_le one_le_two)).continuousAt (x := x)
  have hcddh := (contDiff_two_continuous_deriv2 hh).continuousAt (x := x)
  have hcddv := (contDiff_two_continuous_deriv2 hv).continuousAt (x := x)
  simp only [linDifferentialExpr_def, Matrix.mulVec, dotProduct,
    Pi.neg_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  fun_prop

/-- Lyapunov energy identity (Appendix B, Equations (56)–(58) and (25)–(27)):
for any `C²` diagonal weight `Q` such that `Q(x) B(x)` is symmetric and any `C²` state `(h, v)`,
`2 ∫₀ᴸ yᵀ Q (-A y_{xx} - B y_x - C y) dx + γ W_Q(y) = ℐ + ℬ`. -/
theorem lyapunov_energy_identity {L g κ μ γ : ℝ}
    {Hstar Vstar : ℝ → ℝ} {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {h v : ℝ → ℝ}
    (hμ : 0 < μ) (hκ : 0 ≤ κ)
    (hH : ContDiff ℝ 2 Hstar) (hV : ContDiff ℝ 2 Vstar)
    (hHV : ∀ x ∈ [[(0 : ℝ), L]], 0 < Hstar x ∧ 0 < Vstar x)
    (hQ : ContDiff ℝ 2 Q) (hh : ContDiff ℝ 2 h) (hv : ContDiff ℝ 2 v)
    (hQ_diag : ∀ x, Q x 0 1 = 0 ∧ Q x 1 0 = 0)
    (hQB_symm : ∀ x, (Q x * linMatrixB g μ Hstar Vstar x)ᵀ =
      Q x * linMatrixB g μ Hstar Vstar x) :
    let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![h x, v x]
    (2 * ∫ x in (0 : ℝ)..L,
        dotProduct (y x) ((Q x).mulVec (linDifferentialExpr g κ μ Hstar Vstar h v x))) +
      γ * generalLyapFunctional L Q y =
    lyapIntegralTerm L g κ μ γ Hstar Vstar Q h v +
      lyapBoundaryTerm L g μ Hstar Vstar Q h v := by
  intro y
  let yx : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![deriv h x, deriv v x]
  let A := linMatrixA μ
  let B := linMatrixB g μ Hstar Vstar
  let C := linMatrixC κ μ Hstar Vstar
  let Φ : ℝ → ℝ := fun x ↦
    dotProduct (y x) ((deriv Q x * A - Q x * B x).mulVec (y x)) -
      2 * dotProduct (y x) ((Q x * A).mulVec (yx x))
  let lhsInt : ℝ → ℝ := fun x ↦
    2 * dotProduct (y x) ((Q x).mulVec (linDifferentialExpr g κ μ Hstar Vstar h v x)) +
      γ * dotProduct (y x) ((Q x).mulVec (y x))
  let rhsInt : ℝ → ℝ := fun x ↦
    dotProduct (y x)
      ((γ • Q x - (Q x * C x + (Q x * C x)ᵀ) - deriv (deriv Q) x * A +
        deriv (fun t ↦ Q t * B t) x).mulVec (y x)) +
      2 * dotProduct (yx x) ((Q x * A).mulVec (yx x))
  have hdQ : ContDiff ℝ 1 (deriv Q) := ((contDiff_succ_iff_deriv (n := 1)).mp hQ).2.2
  have hdQ_diag : ∀ x, (deriv Q x) 0 1 = 0 ∧ (deriv Q x) 1 0 = 0 := by
    intro x
    refine ⟨?_, ?_⟩
    · rw [← matrix_deriv_entry (hQ.of_le one_le_two) 0 1 x]
      have h0 : (fun t ↦ Q t 0 1) = 0 := funext fun t ↦ (hQ_diag t).1
      simp [h0]
    · rw [← matrix_deriv_entry (hQ.of_le one_le_two) 1 0 x]
      have h0 : (fun t ↦ Q t 1 0) = 0 := funext fun t ↦ (hQ_diag t).2
      simp [h0]
  have hB_cd : ∀ x ∈ [[(0 : ℝ), L]], ContDiffAt ℝ 1 B x := fun x hx ↦
    linMatrixB_contDiffAt_of_ne hH hV (hHV x hx).1.ne'
  have hC_cont : ∀ x ∈ [[(0 : ℝ), L]], ContinuousAt C x := fun x hx ↦
    linMatrixC_continuousAt_of_pos hH hV hμ hκ (hHV x hx).1 (hHV x hx).2
  have hderivΦ : ∀ x ∈ [[(0 : ℝ), L]], HasDerivAt Φ (lhsInt x - rhsInt x) x := by
    intro x hx
    have dh : HasDerivAt h (deriv h x) x := (hh.differentiable two_ne_zero x).hasDerivAt
    have dv : HasDerivAt v (deriv v x) x := (hv.differentiable two_ne_zero x).hasDerivAt
    have ddh : HasDerivAt (deriv h) (deriv (deriv h) x) x := contDiff_two_hasDerivAt_deriv hh x
    have ddv : HasDerivAt (deriv v) (deriv (deriv v) x) x := contDiff_two_hasDerivAt_deriv hv x
    have dQ : HasDerivAt Q (deriv Q x) x := (hQ.differentiable two_ne_zero x).hasDerivAt
    have ddQ : HasDerivAt (deriv Q) (deriv (deriv Q) x) x :=
      (hdQ.differentiable one_ne_zero x).hasDerivAt
    have dQB : HasDerivAt (fun t ↦ Q t * B t) (deriv (fun t ↦ Q t * B t) x) x :=
      (((hQ.contDiffAt.of_le one_le_two).mul (hB_cd x hx)).differentiableAt
        one_ne_zero).hasDerivAt
    have hΦ_eq : Φ = fun t ↦
        -(Q t * B t) 0 0 * (h t * h t) - (Q t * B t) 0 1 * (h t * v t) -
          (Q t * B t) 1 0 * (v t * h t) -
          ((Q t * B t) 1 1 + 4 * μ * (deriv Q t) 1 1) * (v t * v t) +
          8 * μ * Q t 1 1 * (v t * deriv v t) := by
      ext t
      obtain ⟨hq01, hq10⟩ := hQ_diag t
      obtain ⟨hdq01, hdq10⟩ := hdQ_diag t
      simp only [Φ, y, yx, A, linMatrixA_def, dotProduct_mulVec_two, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, hq01, hq10, hdq01, hdq10]
      ring
    have htot := (((((matrix_hasDerivAt_entry dQB 0 0).neg.mul (dh.mul dh)).add
      ((matrix_hasDerivAt_entry dQB 0 1).neg.mul (dh.mul dv))).add
      ((matrix_hasDerivAt_entry dQB 1 0).neg.mul (dv.mul dh))).add
      (((matrix_hasDerivAt_entry dQB 1 1).add
        ((matrix_hasDerivAt_entry ddQ 1 1).const_mul (4 * μ))).neg.mul (dv.mul dv))).add
      (((matrix_hasDerivAt_entry dQ 1 1).const_mul (8 * μ)).mul (dv.mul ddv))
    have hq01 := (hQ_diag x).1
    have hq10 := (hQ_diag x).2
    have hddq01 : deriv (deriv Q) x 0 1 = 0 := by
      have h0 : (fun t ↦ (deriv Q t) 0 1) = 0 := funext fun t ↦ (hdQ_diag t).1
      simpa [h0] using (matrix_deriv_entry hdQ 0 1 x).symm
    have hqb_sym : (Q x * B x) 0 1 = (Q x * B x) 1 0 := by
      simpa using congr_fun (congr_fun (hQB_symm x) 1) 0
    rw [hΦ_eq]
    convert htot using 1
    · ext t; simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, B]; ring
    · simp only [lhsInt, rhsInt, linDifferentialExpr_def, y, yx, A, B, C, linMatrixA_def,
        linMatrixB_def, linMatrixC_def, Matrix.mulVec, dotProduct,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul, hq01, hq10, hddq01] at hqb_sym ⊢
      linear_combination (v x * deriv h x - h x * deriv v x) * hqb_sym
  have hq_cont : Continuous (fun x ↦ dotProduct (y x) ((Q x).mulVec (y x))) := by
    have : (fun x ↦ dotProduct (y x) ((Q x).mulVec (y x))) = fun x ↦
        h x * (Q x 0 0 * h x + Q x 0 1 * v x) + v x * (Q x 1 0 * h x + Q x 1 1 * v x) := by
      ext x; simp [y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [this]
    have hQ00 := continuous_matrix_entry hQ.continuous 0 0
    have hQ01 := continuous_matrix_entry hQ.continuous 0 1
    have hQ10 := continuous_matrix_entry hQ.continuous 1 0
    have hQ11 := continuous_matrix_entry hQ.continuous 1 1
    have hch := hh.continuous
    have hcv := hv.continuous
    fun_prop
  have hp_cont : ContinuousOn (fun x ↦
      dotProduct (y x) ((Q x).mulVec
        (linDifferentialExpr g κ μ Hstar Vstar h v x))) [[(0 : ℝ), L]] :=
    fun x hx ↦ (continuousAt_linDifferentialExpr_pairing hQ hh hv
      (hB_cd x hx).continuousAt (hC_cont x hx)).continuousWithinAt
  have hlhs_cont : ContinuousOn lhsInt [[(0 : ℝ), L]] :=
    (hp_cont.const_mul 2).add (hq_cont.continuousOn.const_mul γ)
  have hrhs_cont : ContinuousOn rhsInt [[(0 : ℝ), L]] := by
    intro x hx
    have hC_cx := hC_cont x hx
    have hcQ := hQ.continuous.continuousAt (x := x)
    have hcddQ := (contDiff_two_continuous_deriv2_mat hQ).continuousAt (x := x)
    have hdQB_cd : ContDiffAt ℝ 1 (fun t ↦ Q t * B t) x :=
      (hQ.contDiffAt.of_le one_le_two).mul (hB_cd x hx)
    obtain ⟨U_qb, hU_qb_nhds, hU_qb_cd⟩ := hdQB_cd.contDiffOn (m := 1) le_rfl (by norm_num)
    obtain ⟨V_qb, hV_qb_sub, hV_qb_open, hxV_qb⟩ := mem_nhds_iff.mp hU_qb_nhds
    have hcdQB : ContinuousAt (deriv (fun t ↦ Q t * B t)) x :=
      (((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hV_qb_open).mp
        (hU_qb_cd.mono hV_qb_sub)).2.2).continuousOn.continuousAt (hV_qb_open.mem_nhds hxV_qb)
    have hch := hh.continuous.continuousAt (x := x)
    have hcv := hv.continuous.continuousAt (x := x)
    have hcdh := (contDiff_one_continuous_deriv (hh.of_le one_le_two)).continuousAt (x := x)
    have hcdv := (contDiff_one_continuous_deriv (hv.of_le one_le_two)).continuousAt (x := x)
    have hC00 := continuousAt_matrix_entry hC_cx 0 0
    have hC01 := continuousAt_matrix_entry hC_cx 0 1
    have hC10 := continuousAt_matrix_entry hC_cx 1 0
    have hC11 := continuousAt_matrix_entry hC_cx 1 1
    have hQ00 := continuousAt_matrix_entry hcQ 0 0
    have hQ01 := continuousAt_matrix_entry hcQ 0 1
    have hQ10 := continuousAt_matrix_entry hcQ 1 0
    have hQ11 := continuousAt_matrix_entry hcQ 1 1
    have hddQ00 := continuousAt_matrix_entry hcddQ 0 0
    have hddQ01 := continuousAt_matrix_entry hcddQ 0 1
    have hddQ10 := continuousAt_matrix_entry hcddQ 1 0
    have hddQ11 := continuousAt_matrix_entry hcddQ 1 1
    have hdQB00 := continuousAt_matrix_entry hcdQB 0 0
    have hdQB01 := continuousAt_matrix_entry hcdQB 0 1
    have hdQB10 := continuousAt_matrix_entry hcdQB 1 0
    have hdQB11 := continuousAt_matrix_entry hcdQB 1 1
    simp only [rhsInt, y, yx, Matrix.mulVec, dotProduct,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul]
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hint_lhs : IntervalIntegrable lhsInt volume 0 L := hlhs_cont.intervalIntegrable
  have hint_rhs : IntervalIntegrable rhsInt volume 0 L := hrhs_cont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivΦ (hint_lhs.sub hint_rhs)
  rw [intervalIntegral.integral_sub hint_lhs hint_rhs] at hftc
  have hlhs_split :
      ∫ x in (0 : ℝ)..L, lhsInt x =
        (2 * ∫ x in (0 : ℝ)..L,
          dotProduct (y x) ((Q x).mulVec (linDifferentialExpr g κ μ Hstar Vstar h v x))) +
        γ * generalLyapFunctional L Q y := by
    have hlhs_eq : lhsInt = fun x ↦
        2 * dotProduct (y x) ((Q x).mulVec (linDifferentialExpr g κ μ Hstar Vstar h v x)) +
          γ * dotProduct (y x) ((Q x).mulVec (y x)) := rfl
    rw [hlhs_eq, intervalIntegral.integral_add (hp_cont.intervalIntegrable.const_mul 2)
      ((hq_cont.intervalIntegrable 0 L).const_mul γ),
      intervalIntegral.integral_const_mul (μ := volume) 2,
      intervalIntegral.integral_const_mul (μ := volume) γ]
    rfl
  have hrhs_split :
      ∫ x in (0 : ℝ)..L, rhsInt x = lyapIntegralTerm L g κ μ γ Hstar Vstar Q h v := by
    have h2_cont : Continuous (fun x ↦ dotProduct (yx x) ((Q x * A).mulVec (yx x))) := by
      have hQ00 := continuous_matrix_entry hQ.continuous 0 0
      have hQ01 := continuous_matrix_entry hQ.continuous 0 1
      have hQ10 := continuous_matrix_entry hQ.continuous 1 0
      have hQ11 := continuous_matrix_entry hQ.continuous 1 1
      have hcdh := contDiff_one_continuous_deriv (hh.of_le one_le_two)
      have hcdv := contDiff_one_continuous_deriv (hv.of_le one_le_two)
      simp only [yx, dotProduct_mulVec_two, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      fun_prop
    have h1 : IntervalIntegrable
        (fun x ↦ dotProduct (y x)
          ((γ • Q x - (Q x * C x + (Q x * C x)ᵀ) - deriv (deriv Q) x * A +
            deriv (fun t ↦ Q t * B t) x).mulVec (y x)))
        volume 0 L := by
      have : (fun x ↦ dotProduct (y x)
          ((γ • Q x - (Q x * C x + (Q x * C x)ᵀ) - deriv (deriv Q) x * A +
            deriv (fun t ↦ Q t * B t) x).mulVec (y x))) =
          fun x ↦ rhsInt x - 2 * dotProduct (yx x) ((Q x * A).mulVec (yx x)) := by
        ext x; simp [rhsInt]
      rw [this]
      exact hint_rhs.sub ((h2_cont.intervalIntegrable 0 L).const_mul 2)
    simp only [rhsInt, lyapIntegralTerm, y, yx, A, B, C]
    rw [intervalIntegral.integral_add h1 ((h2_cont.intervalIntegrable 0 L).const_mul 2),
      intervalIntegral.integral_const_mul]
  change (∫ x in (0 : ℝ)..L, lhsInt x) - (∫ x in (0 : ℝ)..L, rhsInt x) = Φ L - Φ 0 at hftc
  have hbdry : Φ L - Φ 0 = lyapBoundaryTerm L g μ Hstar Vstar Q h v := rfl
  linarith

/-! ## Compactly Supported Test Functions and Proposition 3.1 (Diagonality of `Q`) -/

private lemma eq_zero_of_notMem_tsupport {f : ℝ → ℝ} {x : ℝ} (hx : x ∉ tsupport f) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport hx

private lemma deriv_eq_zero_of_notMem_tsupport {f : ℝ → ℝ} {x : ℝ} (hx : x ∉ tsupport f) :
    deriv f x = 0 := by
  have hev : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  simp [hev.deriv_eq]

/-- Any `C²` test pair `(h, v)` compactly supported inside `(0, L)` automatically satisfies the
linearized boundary conditions at `x = 0` and `x = L` for all parameters `b₀, b₁, c₁`. -/
theorem isClassicalDomainState_of_tsupport_subset_Ioo {L b₀ b₁ c₁ μ : ℝ} {h v : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hv : ContDiff ℝ 2 v)
    (hsupp_h : tsupport h ⊆ Ioo 0 L) (hsupp_v : tsupport v ⊆ Ioo 0 L) :
    IsClassicalDomainState L b₀ b₁ c₁ μ h v := by
  have h0_not_Ioo : (0 : ℝ) ∉ Ioo 0 L := by simp
  have hL_not_Ioo : L ∉ Ioo 0 L := by simp
  refine ⟨hh, hv, ?_, deriv_eq_zero_of_notMem_tsupport fun hx ↦ h0_not_Ioo (hsupp_v hx), ?_⟩
  · simp [eq_zero_of_notMem_tsupport fun hx ↦ h0_not_Ioo (hsupp_h hx),
      eq_zero_of_notMem_tsupport fun hx ↦ h0_not_Ioo (hsupp_v hx)]
  · simp [eq_zero_of_notMem_tsupport fun hx ↦ hL_not_Ioo (hsupp_h hx),
      eq_zero_of_notMem_tsupport fun hx ↦ hL_not_Ioo (hsupp_v hx),
      deriv_eq_zero_of_notMem_tsupport fun hx ↦ hL_not_Ioo (hsupp_v hx)]

private noncomputable def unitBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma unitBump_contDiff : ContDiff ℝ 2 (unitBump : ℝ → ℝ) :=
  unitBump.contDiff

private lemma unitBump_zero_of_abs_ge {s : ℝ} (hs : 1 / 2 ≤ |s|) : (unitBump : ℝ → ℝ) s = 0 :=
  unitBump.zero_of_le_dist (by simpa [Real.dist_eq, unitBump] using hs)

private lemma unitBump_at_zero : (unitBump : ℝ → ℝ) 0 = 1 :=
  unitBump.one_of_mem_closedBall (by simp [unitBump])

private lemma unitBump_at_half : (unitBump : ℝ → ℝ) (1 / 2) = 0 :=
  unitBump_zero_of_abs_ge (by norm_num)

private lemma unitBump_deriv_zero_of_abs_ge {s : ℝ} (hs : 1 / 2 ≤ |s|) :
    deriv (unitBump : ℝ → ℝ) s = 0 := by
  let f : ℝ → ℝ := (unitBump : ℝ → ℝ)
  have hdf : HasDerivAt f (deriv f s) s :=
    (unitBump_contDiff.differentiable two_ne_zero s).hasDerivAt
  rcases le_abs.mp hs with hpos | hneg
  · have hev : f =ᶠ[𝓝[≥] s] 0 := by
      refine Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t (ht : s ≤ t) ↦ ?_
      apply unitBump_zero_of_abs_ge
      have htabs : t ≤ |t| := le_abs_self t
      linarith
    have h0 : HasDerivWithinAt f 0 (Ici s) s :=
      (hasDerivWithinAt_const s (Ici s) (0 : ℝ)).congr_of_eventuallyEq hev
        (unitBump_zero_of_abs_ge hs)
    exact (HasDerivWithinAt.derivWithin (hdf.hasDerivWithinAt (s := Ici s))
      (uniqueDiffWithinAt_Ici s)).symm.trans (h0.derivWithin (uniqueDiffWithinAt_Ici s))
  · have hev : f =ᶠ[𝓝[≤] s] 0 := by
      refine Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t (ht : t ≤ s) ↦ ?_
      apply unitBump_zero_of_abs_ge
      have htabs : -t ≤ |t| := neg_le_abs t
      linarith
    have h0 : HasDerivWithinAt f 0 (Iic s) s :=
      (hasDerivWithinAt_const s (Iic s) (0 : ℝ)).congr_of_eventuallyEq hev
        (unitBump_zero_of_abs_ge hs)
    exact (HasDerivWithinAt.derivWithin (hdf.hasDerivWithinAt (s := Iic s))
      (uniqueDiffWithinAt_Iic s)).symm.trans (h0.derivWithin (uniqueDiffWithinAt_Iic s))

private lemma unitBump_integral_deriv_sq_pos :
    0 < ∫ s in (-1 / 2 : ℝ)..(1 / 2), deriv (unitBump : ℝ → ℝ) s ^ 2 := by
  let f : ℝ → ℝ := (unitBump : ℝ → ℝ)
  let g : ℝ → ℝ := fun s ↦ deriv f s ^ 2
  have hg_cont : Continuous g :=
    (contDiff_one_continuous_deriv (unitBump_contDiff.of_le one_le_two)).pow 2
  have hfi : IntervalIntegrable g volume (-1 / 2) (1 / 2) := hg_cont.intervalIntegrable _ _
  have hf0 : 0 ≤ᵐ[volume.restrict (Ι (-1 / 2 : ℝ) (1 / 2))] g := ae_of_all _ fun _ ↦ sq_nonneg _
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hf0 hfi]
  refine ⟨by norm_num, ?_⟩
  have hopen : IsOpen (Function.support g ∩ Ioo (-1 / 2 : ℝ) (1 / 2)) :=
    hg_cont.isOpen_support.inter isOpen_Ioo
  have hne : (Function.support g ∩ Ioo (-1 / 2 : ℝ) (1 / 2)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hd_zero : ∀ s ∈ Ioo (-1 / 2 : ℝ) (1 / 2), deriv f s = 0 := fun s hs ↦ by
      by_contra hns
      exact Set.notMem_empty s (hempty ▸ (⟨Function.mem_support.mpr (pow_ne_zero 2 hns), hs⟩ :
        s ∈ Function.support g ∩ Ioo (-1 / 2 : ℝ) (1 / 2)))
    have hint_df : IntervalIntegrable (deriv f) volume 0 (1 / 2) :=
      (contDiff_one_continuous_deriv (unitBump_contDiff.of_le one_le_two)).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (unitBump_contDiff.differentiable two_ne_zero s).hasDerivAt) hint_df
    have hzero_int : ∫ s in (0 : ℝ)..(1 / 2), deriv f s = 0 := by
      have hcongr : ∫ s in (0 : ℝ)..(1 / 2), deriv f s = ∫ _ in (0 : ℝ)..(1 / 2), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact unitBump_deriv_zero_of_abs_ge (by norm_num)
        · exact hd_zero s ⟨by linarith [hs.1], hlt⟩
      simpa using hcongr
    rw [hzero_int] at hftc
    have hval : f (1 / 2) = f 0 := sub_eq_zero.mp hftc.symm
    change (unitBump : ℝ → ℝ) (1 / 2) = (unitBump : ℝ → ℝ) 0 at hval
    rw [unitBump_at_half, unitBump_at_zero] at hval
    norm_num at hval
  exact (hopen.measure_pos volume hne).trans_le
    (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self))

private noncomputable def scaledBump (x₀ δ x : ℝ) : ℝ :=
  (unitBump : ℝ → ℝ) ((x - x₀) / (2 * δ))

private lemma scaledBump_contDiff {x₀ δ : ℝ} : ContDiff ℝ 2 (scaledBump x₀ δ) :=
  unitBump_contDiff.comp ((contDiff_id.sub contDiff_const).div_const (2 * δ))

private lemma scaledBump_deriv (x₀ δ x : ℝ) :
    deriv (scaledBump x₀ δ) x = (1 / (2 * δ)) * deriv (unitBump : ℝ → ℝ) ((x - x₀) / (2 * δ)) := by
  have hd1 : HasDerivAt (unitBump : ℝ → ℝ)
      (deriv (unitBump : ℝ → ℝ) ((x - x₀) / (2 * δ))) ((x - x₀) / (2 * δ)) :=
    (unitBump_contDiff.differentiable two_ne_zero _).hasDerivAt
  have hd2 : HasDerivAt (fun t : ℝ ↦ (t - x₀) / (2 * δ)) (1 / (2 * δ)) x := by
    simpa using ((hasDerivAt_id x).sub_const x₀).div_const (2 * δ)
  change deriv ((unitBump : ℝ → ℝ) ∘ fun t : ℝ ↦ (t - x₀) / (2 * δ)) x = _
  rw [(hd1.comp x hd2).deriv, mul_comm]

private lemma scaledBump_eq_zero_of_notMem_Ioo {x₀ δ x : ℝ} (hδ : 0 < δ)
    (hx : x ∉ Ioo (x₀ - δ) (x₀ + δ)) : scaledBump x₀ δ x = 0 := by
  apply unitBump_zero_of_abs_ge
  have habs : δ ≤ |x - x₀| := by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with hle | hge
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hpos2 : 0 < 2 * δ := by positivity
  rw [abs_div, abs_of_pos hpos2, le_div_iff₀ hpos2]
  linarith

private lemma scaledBump_deriv_eq_zero_of_notMem_Ioo {x₀ δ x : ℝ} (hδ : 0 < δ)
    (hx : x ∉ Ioo (x₀ - δ) (x₀ + δ)) : deriv (scaledBump x₀ δ) x = 0 := by
  rw [scaledBump_deriv]
  have habs : δ ≤ |x - x₀| := by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with hle | hge
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hpos2 : 0 < 2 * δ := by positivity
  have hs : 1 / 2 ≤ |(x - x₀) / (2 * δ)| := by
    rw [abs_div, abs_of_pos hpos2, le_div_iff₀ hpos2]
    linarith
  rw [unitBump_deriv_zero_of_abs_ge hs, mul_zero]

private lemma scaledBump_tsupport_subset_Icc {x₀ δ : ℝ} (hδ : 0 < δ) :
    tsupport (scaledBump x₀ δ) ⊆ Icc (x₀ - δ) (x₀ + δ) := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  by_contra hnot
  exact Function.mem_support.mp hx
    (scaledBump_eq_zero_of_notMem_Ioo hδ fun h ↦ hnot (Ioo_subset_Icc_self h))

private lemma integral_scaledBump_change_vars {x₀ δ : ℝ} (hδ : 0 < δ) (g : ℝ → ℝ) :
    ∫ x in (x₀ - δ)..(x₀ + δ), g ((x - x₀) / (2 * δ)) =
      (2 * δ) * ∫ s in (-1 / 2 : ℝ)..(1 / 2), g s := by
  have hsub : (fun x ↦ g ((x - x₀) / (2 * δ))) = fun x ↦ g (x / (2 * δ) - x₀ / (2 * δ)) := by
    ext x; rw [sub_div]
  rw [hsub, intervalIntegral.integral_comp_div_sub g (mul_ne_zero two_ne_zero hδ.ne')
    (x₀ / (2 * δ))]
  have ha : (x₀ - δ) / (2 * δ) - x₀ / (2 * δ) = -1 / 2 := by field_simp; ring
  have hb : (x₀ + δ) / (2 * δ) - x₀ / (2 * δ) = 1 / 2 := by field_simp; ring
  rw [ha, hb, smul_eq_mul]

private lemma intervalIntegral_eq_subinterval {L a b : ℝ} {F : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L)
    (hF_cont : ContinuousOn F (Icc 0 L))
    (hF_supp : ∀ x ∉ Ioo a b, F x = 0) :
    ∫ x in (0 : ℝ)..L, F x = ∫ x in a..b, F x := by
  have h0a : IntervalIntegrable F volume 0 a :=
    (hF_cont.mono (Icc_subset_Icc_right (hab.trans hb))).intervalIntegrable_of_Icc ha
  have hab_int : IntervalIntegrable F volume a b :=
    (hF_cont.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hbL : IntervalIntegrable F volume b L :=
    (hF_cont.mono (Icc_subset_Icc_left (ha.trans hab))).intervalIntegrable_of_Icc hb
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals h0a hab_int
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (h0a.trans hab_int) hbL
  have hzero1 : ∫ x in (0 : ℝ)..a, F x = 0 := by
    have hc : ∫ x in (0 : ℝ)..a, F x = ∫ _ in (0 : ℝ)..a, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le ha] at hx
      exact hF_supp x (fun h ↦ by linarith [hx.2, h.1])
    simpa using hc
  have hzero2 : ∫ x in b..L, F x = 0 := by
    have hc : ∫ x in b..L, F x = ∫ _ in b..L, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hb] at hx
      exact hF_supp x (fun h ↦ by linarith [hx.1, h.2])
    simpa using hc
  linarith

private noncomputable def generalLowerOrderIntegrand (g κ μ : ℝ) (Hstar Vstar : ℝ → ℝ)
    (Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (h v : ℝ → ℝ) (x : ℝ) : ℝ :=
  let B := linMatrixB g μ Hstar Vstar
  let C := linMatrixC κ μ Hstar Vstar
  (8 * μ * (deriv (deriv Q) x) 0 1 + (deriv (fun t ↦ Q t * B t) x) 0 1 -
      2 * (Q x * C x) 0 1 - 2 * (Q x * C x) 1 0) * (h x * v x) +
    ((deriv (fun t ↦ Q t * B t) x) 0 0 - 2 * (Q x * C x) 0 0) * (h x ^ 2) +
    (4 * μ * (deriv (deriv Q) x) 1 1 + (deriv (fun t ↦ Q t * B t) x) 1 1 -
      2 * (Q x * C x) 1 1) * (v x ^ 2) +
    (8 * μ * (deriv Q x) 0 1 - 2 * (Q x * B x) 1 0 + (Q x * B x) 0 1) * (v x * deriv h x) +
    (-(Q x * B x) 0 1) * (h x * deriv v x)

private lemma linMatrixA_mulVec (μ a b : ℝ) :
    (linMatrixA μ).mulVec ![a, b] = ![0, -4 * μ * b] := by
  ext i
  fin_cases i <;> simp [linMatrixA_def, Matrix.mulVec]

private lemma general_ibp_compact_subinterval {L g κ μ a b : ℝ}
    {Hstar Vstar : ℝ → ℝ} {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {h v : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) (hμ : 0 < μ) (hκ : 0 ≤ κ)
    (hH : ContDiff ℝ 2 Hstar) (hV : ContDiff ℝ 2 Vstar)
    (hHV : ∀ x ∈ Icc (0 : ℝ) L, 0 < Hstar x ∧ 0 < Vstar x)
    (hQ : ContDiff ℝ 2 Q) (hh : ContDiff ℝ 2 h) (hv : ContDiff ℝ 2 v)
    (hha : h a = 0) (hhb : h b = 0) (hva : v a = 0) (hvb : v b = 0)
    (hdva : deriv v a = 0) (hdvb : deriv v b = 0) :
    2 * ∫ x in a..b,
        dotProduct (WithLp.toLp 2 ![h x, v x])
          ((Q x).mulVec (linDifferentialExpr g κ μ Hstar Vstar h v x)) =
      ∫ x in a..b,
        (-8 * μ * Q x 0 1 * deriv h x * deriv v x - 8 * μ * Q x 1 1 * deriv v x ^ 2 +
          generalLowerOrderIntegrand g κ μ Hstar Vstar Q h v x) := by
  let B := linMatrixB g μ Hstar Vstar
  let Ψ : ℝ → ℝ := fun x ↦
    8 * μ * Q x 0 1 * h x * deriv v x -
      8 * μ * (deriv Q x) 0 1 * h x * v x +
      8 * μ * Q x 1 1 * v x * deriv v x -
      4 * μ * (deriv Q x) 1 1 * v x ^ 2 -
      (Q x * B x) 0 0 * h x ^ 2 -
      (Q x * B x) 0 1 * h x * v x -
      (Q x * B x) 1 1 * v x ^ 2
  let lhs : ℝ → ℝ := fun x ↦
    2 * dotProduct (WithLp.toLp 2 ![h x, v x])
      ((Q x).mulVec (linDifferentialExpr g κ μ Hstar Vstar h v x))
  let rhs : ℝ → ℝ := fun x ↦
    -8 * μ * Q x 0 1 * deriv h x * deriv v x - 8 * μ * Q x 1 1 * deriv v x ^ 2 +
      generalLowerOrderIntegrand g κ μ Hstar Vstar Q h v x
  have hdQ : ContDiff ℝ 1 (deriv Q) := ((contDiff_succ_iff_deriv (n := 1)).mp hQ).2.2
  have hB_cd : ∀ x ∈ Icc (0 : ℝ) L, ContDiffAt ℝ 1 B x := fun x hx ↦
    linMatrixB_contDiffAt_of_ne hH hV (hHV x hx).1.ne'
  have hC_cont : ∀ x ∈ Icc (0 : ℝ) L, ContinuousAt (linMatrixC κ μ Hstar Vstar) x := fun x hx ↦
    linMatrixC_continuousAt_of_pos hH hV hμ hκ (hHV x hx).1 (hHV x hx).2
  let U_pos : Set ℝ := {x : ℝ | 0 < Hstar x}
  have hU_open : IsOpen U_pos := isOpen_lt continuous_const hH.continuous
  have hdQB_contOn_U : ContinuousOn (deriv (fun t ↦ Q t * B t)) U_pos := by
    have hQB_cdU : ContDiffOn ℝ 1 (fun t ↦ Q t * B t) U_pos :=
      (hQ.contDiffOn.of_le one_le_two).mul fun x hx ↦
        (linMatrixB_contDiffAt_of_ne hH hV (ne_of_gt hx)).contDiffWithinAt
    exact (((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hU_open).mp hQB_cdU).2.2).continuousOn
  have hderivΨ : ∀ x ∈ [[a, b]], HasDerivAt Ψ (lhs x - rhs x) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hxL : x ∈ Icc (0 : ℝ) L := Icc_subset_Icc ha hb hx
    have dh : HasDerivAt h (deriv h x) x := (hh.differentiable two_ne_zero x).hasDerivAt
    have dv : HasDerivAt v (deriv v x) x := (hv.differentiable two_ne_zero x).hasDerivAt
    have ddh : HasDerivAt (deriv h) (deriv (deriv h) x) x := contDiff_two_hasDerivAt_deriv hh x
    have ddv : HasDerivAt (deriv v) (deriv (deriv v) x) x := contDiff_two_hasDerivAt_deriv hv x
    have dQ : HasDerivAt Q (deriv Q x) x := (hQ.differentiable two_ne_zero x).hasDerivAt
    have ddQ : HasDerivAt (deriv Q) (deriv (deriv Q) x) x :=
      (hdQ.differentiable one_ne_zero x).hasDerivAt
    have dQB : HasDerivAt (fun t ↦ Q t * B t) (deriv (fun t ↦ Q t * B t) x) x :=
      (((hQ.contDiffAt.of_le one_le_two).mul (hB_cd x hxL)).differentiableAt
        one_ne_zero).hasDerivAt
    have htot := (((((((matrix_hasDerivAt_entry dQ 0 1).const_mul (8 * μ)).mul dh).mul ddv).sub
      ((((matrix_hasDerivAt_entry ddQ 0 1).const_mul (8 * μ)).mul dh).mul dv)).add
      ((((matrix_hasDerivAt_entry dQ 1 1).const_mul (8 * μ)).mul dv).mul ddv)).sub
      (((matrix_hasDerivAt_entry ddQ 1 1).const_mul (4 * μ)).mul (dv.pow 2))).sub
      ((matrix_hasDerivAt_entry dQB 0 0).mul (dh.pow 2)) |>.sub
      (((matrix_hasDerivAt_entry dQB 0 1).mul dh).mul dv) |>.sub
      ((matrix_hasDerivAt_entry dQB 1 1).mul (dv.pow 2))
    simp only [Pi.mul_apply, Pi.pow_apply, Nat.add_one_sub_one, Nat.cast_ofNat] at htot
    have htot' : HasDerivAt Ψ _ x := htot
    convert htot' using 1
    simp only [lhs, rhs, generalLowerOrderIntegrand, linDifferentialExpr_def, B,
      linMatrixA_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, Pi.add_apply]
    ring
  have hlhs_cont : ContinuousOn lhs [[a, b]] := by
    rw [uIcc_of_le hab]
    intro x hx
    have hxL := Icc_subset_Icc ha hb hx
    exact (continuousAt_linDifferentialExpr_pairing hQ hh hv
      (hB_cd x hxL).continuousAt (hC_cont x hxL)).const_mul 2 |>.continuousWithinAt
  have hrhs_cont : ContinuousOn rhs [[a, b]] := by
    rw [uIcc_of_le hab]
    intro x hx
    have hxL := Icc_subset_Icc ha hb hx
    have hB_cx := (hB_cd x hxL).continuousAt
    have hC_cx := hC_cont x hxL
    have hcQ := hQ.continuous.continuousAt (x := x)
    have hcdQ := (contDiff_one_continuous_deriv_mat (hQ.of_le one_le_two)).continuousAt (x := x)
    have hcddQ := (contDiff_two_continuous_deriv2_mat hQ).continuousAt (x := x)
    have hcdQB := (hdQB_contOn_U x (hHV x hxL).1).continuousAt (hU_open.mem_nhds (hHV x hxL).1)
    have hch := hh.continuous.continuousAt (x := x)
    have hcv := hv.continuous.continuousAt (x := x)
    have hcdh := (contDiff_one_continuous_deriv (hh.of_le one_le_two)).continuousAt (x := x)
    have hcdv := (contDiff_one_continuous_deriv (hv.of_le one_le_two)).continuousAt (x := x)
    obtain ⟨hB00, hB01, hB10, hB11⟩ := continuousAt_matrix_entries hB_cx
    dsimp only [B] at hB00 hB01 hB10 hB11
    obtain ⟨hC00, hC01, hC10, hC11⟩ := continuousAt_matrix_entries hC_cx
    obtain ⟨hQ00, hQ01, hQ10, hQ11⟩ := continuousAt_matrix_entries hcQ
    have hdQ01 := continuousAt_matrix_entry hcdQ 0 1
    have hddQ01 := continuousAt_matrix_entry hcddQ 0 1
    have hddQ11 := continuousAt_matrix_entry hcddQ 1 1
    have hdQB00 := continuousAt_matrix_entry hcdQB 0 0
    have hdQB01 := continuousAt_matrix_entry hcdQB 0 1
    have hdQB11 := continuousAt_matrix_entry hcdQB 1 1
    simp only [rhs, generalLowerOrderIntegrand, Matrix.mul_apply, Fin.sum_univ_two]
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hint_lhs : IntervalIntegrable lhs volume a b := hlhs_cont.intervalIntegrable
  have hint_rhs : IntervalIntegrable rhs volume a b := hrhs_cont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivΨ (hint_lhs.sub hint_rhs)
  rw [intervalIntegral.integral_sub hint_lhs hint_rhs] at hftc
  have hΨa : Ψ a = 0 := by simp [Ψ, hha, hva, hdva]
  have hΨb : Ψ b = 0 := by simp [Ψ, hhb, hvb, hdvb]
  rw [hΨa, hΨb, sub_self, sub_eq_zero] at hftc
  have hftc' :
      2 * ∫ x in a..b,
          dotProduct (WithLp.toLp 2 ![h x, v x])
            ((Q x).mulVec (linDifferentialExpr g κ μ Hstar Vstar h v x)) =
        ∫ x in a..b,
          (-8 * μ * Q x 0 1 * deriv h x * deriv v x - 8 * μ * Q x 1 1 * deriv v x ^ 2 +
            generalLowerOrderIntegrand g κ μ Hstar Vstar Q h v x) := by
    simpa [lhs, rhs, intervalIntegral.integral_const_mul] using hftc
  exact hftc'

private lemma exists_lowerOrder_bound {L g κ μ : ℝ}
    {Hstar Vstar : ℝ → ℝ} {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hμ : 0 < μ) (hκ : 0 ≤ κ)
    (hH : ContDiff ℝ 2 Hstar) (hV : ContDiff ℝ 2 Vstar)
    (hHV : ∀ x ∈ Icc (0 : ℝ) L, 0 < Hstar x ∧ 0 < Vstar x)
    (hQ : ContDiff ℝ 2 Q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h v : ℝ → ℝ, ∀ x ∈ Icc (0 : ℝ) L,
      |-8 * μ * Q x 1 1 * deriv v x ^ 2 +
          generalLowerOrderIntegrand g κ μ Hstar Vstar Q h v x| ≤
        M * (deriv v x ^ 2 + |h x * v x| + h x ^ 2 + v x ^ 2 +
          |v x * deriv h x| + |h x * deriv v x|) := by
  let B := linMatrixB g μ Hstar Vstar
  let C := linMatrixC κ μ Hstar Vstar
  have hdQ : ContDiff ℝ 1 (deriv Q) := ((contDiff_succ_iff_deriv (n := 1)).mp hQ).2.2
  have hB_cd : ∀ x ∈ Icc (0 : ℝ) L, ContDiffAt ℝ 1 B x := fun x hx ↦
    linMatrixB_contDiffAt_of_ne hH hV (hHV x hx).1.ne'
  have hC_cont : ∀ x ∈ Icc (0 : ℝ) L, ContinuousAt C x := fun x hx ↦
    linMatrixC_continuousAt_of_pos hH hV hμ hκ (hHV x hx).1 (hHV x hx).2
  let U_pos : Set ℝ := {x : ℝ | 0 < Hstar x}
  have hU_open : IsOpen U_pos := isOpen_lt continuous_const hH.continuous
  have hdQB_contOn_U : ContinuousOn (deriv (fun t ↦ Q t * B t)) U_pos := by
    have hQB_cdU : ContDiffOn ℝ 1 (fun t ↦ Q t * B t) U_pos :=
      (hQ.contDiffOn.of_le one_le_two).mul fun x hx ↦
        (linMatrixB_contDiffAt_of_ne hH hV (ne_of_gt hx)).contDiffWithinAt
    exact (((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hU_open).mp hQB_cdU).2.2).continuousOn
  have hcont_c : ∀ k : Fin 6, ContinuousOn
      (fun x ↦ match k with
        | 0 => -8 * μ * Q x 1 1
        | 1 => 8 * μ * (deriv (deriv Q) x) 0 1 + (deriv (fun t ↦ Q t * B t) x) 0 1 -
            2 * (Q x * C x) 0 1 - 2 * (Q x * C x) 1 0
        | 2 => (deriv (fun t ↦ Q t * B t) x) 0 0 - 2 * (Q x * C x) 0 0
        | 3 => 4 * μ * (deriv (deriv Q) x) 1 1 + (deriv (fun t ↦ Q t * B t) x) 1 1 -
            2 * (Q x * C x) 1 1
        | 4 => 8 * μ * (deriv Q x) 0 1 - 2 * (Q x * B x) 1 0 + (Q x * B x) 0 1
        | 5 => -(Q x * B x) 0 1) (Icc 0 L) := by
    intro k x hx
    have hB_cx := (hB_cd x hx).continuousAt
    have hC_cx := hC_cont x hx
    have hcQ := hQ.continuous.continuousAt (x := x)
    have hcdQ := (contDiff_one_continuous_deriv_mat (hQ.of_le one_le_two)).continuousAt (x := x)
    have hcddQ := (contDiff_two_continuous_deriv2_mat hQ).continuousAt (x := x)
    have hcdQB_x := (hdQB_contOn_U x (hHV x hx).1).continuousAt (hU_open.mem_nhds (hHV x hx).1)
    have hB00 := continuousAt_matrix_entry hB_cx 0 0
    have hB01 := continuousAt_matrix_entry hB_cx 0 1
    have hB10 := continuousAt_matrix_entry hB_cx 1 0
    have hB11 := continuousAt_matrix_entry hB_cx 1 1
    have hC00 := continuousAt_matrix_entry hC_cx 0 0
    have hC01 := continuousAt_matrix_entry hC_cx 0 1
    have hC10 := continuousAt_matrix_entry hC_cx 1 0
    have hC11 := continuousAt_matrix_entry hC_cx 1 1
    have hQ00 := continuousAt_matrix_entry hcQ 0 0
    have hQ01 := continuousAt_matrix_entry hcQ 0 1
    have hQ10 := continuousAt_matrix_entry hcQ 1 0
    have hQ11 := continuousAt_matrix_entry hcQ 1 1
    have hdQ01 := continuousAt_matrix_entry hcdQ 0 1
    have hddQ01 := continuousAt_matrix_entry hcddQ 0 1
    have hddQ11 := continuousAt_matrix_entry hcddQ 1 1
    have hdQB00 := continuousAt_matrix_entry hcdQB_x 0 0
    have hdQB01 := continuousAt_matrix_entry hcdQB_x 0 1
    have hdQB11 := continuousAt_matrix_entry hcdQB_x 1 1
    fin_cases k <;> simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
      exact ContinuousAt.continuousWithinAt (by fun_prop)
  choose M_k hM_k using fun k : Fin 6 ↦
    isCompact_Icc.exists_bound_of_continuousOn (hcont_c k)
  let M := ∑ k : Fin 6, |M_k k|
  refine ⟨M, Finset.sum_nonneg fun k _ ↦ abs_nonneg _, fun h v x hx ↦ ?_⟩
  have hb : ∀ k : Fin 6, ‖match k with
      | 0 => -8 * μ * Q x 1 1
      | 1 => 8 * μ * (deriv (deriv Q) x) 0 1 + (deriv (fun t ↦ Q t * B t) x) 0 1 -
          2 * (Q x * C x) 0 1 - 2 * (Q x * C x) 1 0
      | 2 => (deriv (fun t ↦ Q t * B t) x) 0 0 - 2 * (Q x * C x) 0 0
      | 3 => 4 * μ * (deriv (deriv Q) x) 1 1 + (deriv (fun t ↦ Q t * B t) x) 1 1 -
          2 * (Q x * C x) 1 1
      | 4 => 8 * μ * (deriv Q x) 0 1 - 2 * (Q x * B x) 1 0 + (Q x * B x) 0 1
      | 5 => -(Q x * B x) 0 1‖ ≤ M := fun k ↦
    (hM_k k x hx).trans ((le_abs_self _).trans (Finset.single_le_sum
      (fun j _ ↦ abs_nonneg (M_k j)) (Finset.mem_univ k)))
  have h_term : ∀ a b c : ℝ, |a| ≤ c → |a * b| ≤ c * |b| := fun a b c ha ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg b)
  have h_sq : ∀ a b c : ℝ, |a| ≤ c → |a * b ^ 2| ≤ c * b ^ 2 := fun a b c ha ↦ by
    rw [abs_mul, abs_of_nonneg (sq_nonneg b)]
    exact mul_le_mul_of_nonneg_right ha (sq_nonneg b)
  simp only [generalLowerOrderIntegrand]
  have t0 := h_sq _ (deriv v x) _ (Real.norm_eq_abs _ ▸ hb 0)
  have t1 := h_term _ (h x * v x) _ (Real.norm_eq_abs _ ▸ hb 1)
  have t2 := h_sq _ (h x) _ (Real.norm_eq_abs _ ▸ hb 2)
  have t3 := h_sq _ (v x) _ (Real.norm_eq_abs _ ▸ hb 3)
  have t4 := h_term _ (v x * deriv h x) _ (Real.norm_eq_abs _ ▸ hb 4)
  have t5 := h_term _ (h x * deriv v x) _ (Real.norm_eq_abs _ ▸ hb 5)
  calc
    |-8 * μ * Q x 1 1 * deriv v x ^ 2 +
        ((8 * μ * (deriv (deriv Q) x) 0 1 + (deriv (fun t ↦ Q t * B t) x) 0 1 -
            2 * (Q x * C x) 0 1 - 2 * (Q x * C x) 1 0) * (h x * v x) +
          ((deriv (fun t ↦ Q t * B t) x) 0 0 - 2 * (Q x * C x) 0 0) * h x ^ 2 +
          (4 * μ * (deriv (deriv Q) x) 1 1 + (deriv (fun t ↦ Q t * B t) x) 1 1 -
            2 * (Q x * C x) 1 1) * v x ^ 2 +
          (8 * μ * (deriv Q x) 0 1 - 2 * (Q x * B x) 1 0 + (Q x * B x) 0 1) * (v x * deriv h x) +
          -(Q x * B x) 0 1 * (h x * deriv v x))|
      ≤ |-8 * μ * Q x 1 1 * deriv v x ^ 2| +
        (|(8 * μ * (deriv (deriv Q) x) 0 1 + (deriv (fun t ↦ Q t * B t) x) 0 1 -
            2 * (Q x * C x) 0 1 - 2 * (Q x * C x) 1 0) * (h x * v x)| +
          |((deriv (fun t ↦ Q t * B t) x) 0 0 - 2 * (Q x * C x) 0 0) * h x ^ 2| +
          |(4 * μ * (deriv (deriv Q) x) 1 1 + (deriv (fun t ↦ Q t * B t) x) 1 1 -
            2 * (Q x * C x) 1 1) * v x ^ 2| +
          |(8 * μ * (deriv Q x) 0 1 - 2 * (Q x * B x) 1 0 + (Q x * B x) 0 1) * (v x * deriv h x)| +
          |-(Q x * B x) 0 1 * (h x * deriv v x)|) := by
          linarith [abs_add_le (-8 * μ * Q x 1 1 * deriv v x ^ 2)
            ((8 * μ * (deriv (deriv Q) x) 0 1 + (deriv (fun t ↦ Q t * B t) x) 0 1 -
                2 * (Q x * C x) 0 1 - 2 * (Q x * C x) 1 0) * (h x * v x) +
              ((deriv (fun t ↦ Q t * B t) x) 0 0 - 2 * (Q x * C x) 0 0) * h x ^ 2 +
              (4 * μ * (deriv (deriv Q) x) 1 1 + (deriv (fun t ↦ Q t * B t) x) 1 1 -
                2 * (Q x * C x) 1 1) * v x ^ 2 +
              (8 * μ * (deriv Q x) 0 1 - 2 * (Q x * B x) 1 0 + (Q x * B x) 0 1) *
                (v x * deriv h x) +
              -(Q x * B x) 0 1 * (h x * deriv v x)),
            abs_add_le ((8 * μ * (deriv (deriv Q) x) 0 1 + (deriv (fun t ↦ Q t * B t) x) 0 1 -
                2 * (Q x * C x) 0 1 - 2 * (Q x * C x) 1 0) * (h x * v x) +
              ((deriv (fun t ↦ Q t * B t) x) 0 0 - 2 * (Q x * C x) 0 0) * h x ^ 2 +
              (4 * μ * (deriv (deriv Q) x) 1 1 + (deriv (fun t ↦ Q t * B t) x) 1 1 -
                2 * (Q x * C x) 1 1) * v x ^ 2 +
              (8 * μ * (deriv Q x) 0 1 - 2 * (Q x * B x) 1 0 + (Q x * B x) 0 1) * (v x * deriv h x))
              (-(Q x * B x) 0 1 * (h x * deriv v x)),
            abs_add_le ((8 * μ * (deriv (deriv Q) x) 0 1 + (deriv (fun t ↦ Q t * B t) x) 0 1 -
                2 * (Q x * C x) 0 1 - 2 * (Q x * C x) 1 0) * (h x * v x) +
              ((deriv (fun t ↦ Q t * B t) x) 0 0 - 2 * (Q x * C x) 0 0) * h x ^ 2 +
              (4 * μ * (deriv (deriv Q) x) 1 1 + (deriv (fun t ↦ Q t * B t) x) 1 1 -
                2 * (Q x * C x) 1 1) * v x ^ 2)
              ((8 * μ * (deriv Q x) 0 1 - 2 * (Q x * B x) 1 0 + (Q x * B x) 0 1) *
                (v x * deriv h x)),
            abs_add_le ((8 * μ * (deriv (deriv Q) x) 0 1 + (deriv (fun t ↦ Q t * B t) x) 0 1 -
                2 * (Q x * C x) 0 1 - 2 * (Q x * C x) 1 0) * (h x * v x) +
              ((deriv (fun t ↦ Q t * B t) x) 0 0 - 2 * (Q x * C x) 0 0) * h x ^ 2)
              ((4 * μ * (deriv (deriv Q) x) 1 1 + (deriv (fun t ↦ Q t * B t) x) 1 1 -
                2 * (Q x * C x) 1 1) * v x ^ 2),
            abs_add_le ((8 * μ * (deriv (deriv Q) x) 0 1 + (deriv (fun t ↦ Q t * B t) x) 0 1 -
                2 * (Q x * C x) 0 1 - 2 * (Q x * C x) 1 0) * (h x * v x))
              (((deriv (fun t ↦ Q t * B t) x) 0 0 - 2 * (Q x * C x) 0 0) * h x ^ 2)]
    _ ≤ M * deriv v x ^ 2 + (M * |h x * v x| + M * h x ^ 2 + M * v x ^ 2 +
          M * |v x * deriv h x| + M * |h x * deriv v x|) := by
          linarith
    _ = M * (deriv v x ^ 2 + |h x * v x| + h x ^ 2 + v x ^ 2 +
          |v x * deriv h x| + |h x * deriv v x|) := by ring

private lemma diagonality_mode_bound
    {L g κ μ x₀ r c₀ σ M : ℝ}
    {Hstar Vstar : ℝ → ℝ} {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hμ : 0 < μ) (hκ : 0 ≤ κ) (hc₀ : 0 < c₀) (hr : 0 < r) (hM_nonneg : 0 ≤ M)
    (hH : ContDiff ℝ 2 Hstar) (hV : ContDiff ℝ 2 Vstar)
    (hHV : ∀ x ∈ Icc (0 : ℝ) L, 0 < Hstar x ∧ 0 < Vstar x)
    (hQ : ContDiff ℝ 2 Q)
    (hdiss : ∀ h v : ℝ → ℝ, ContDiff ℝ 2 h → ContDiff ℝ 2 v →
      tsupport h ⊆ Ioo 0 L → tsupport v ⊆ Ioo 0 L →
      2 * ∫ x in (0 : ℝ)..L,
        dotProduct (WithLp.toLp 2 ![h x, v x])
          ((Q x).mulVec (linDifferentialExpr g κ μ Hstar Vstar h v x)) ≤ 0)
    (hσ_sq : σ ^ 2 = 1) (hσ_abs : |σ| = 1)
    (hσ_q01 : ∀ x ∈ Icc (x₀ - r) (x₀ + r), c₀ ≤ -σ * Q x 0 1)
    (hIcc_r_sub_Ioo : Icc (x₀ - r) (x₀ + r) ⊆ Ioo 0 L)
    (hM_bound : ∀ h v : ℝ → ℝ, ∀ x ∈ Icc (0 : ℝ) L,
      |-8 * μ * Q x 1 1 * deriv v x ^ 2 +
          generalLowerOrderIntegrand g κ μ Hstar Vstar Q h v x| ≤
        M * (deriv v x ^ 2 + |h x * v x| + h x ^ 2 + v x ^ 2 +
          |v x * deriv h x| + |h x * deriv v x|))
    (n : ℕ) :
    let φ : ℝ → ℝ := (unitBump : ℝ → ℝ)
    let I₁ : ℝ := ∫ s in (-1 / 2 : ℝ)..(1 / 2), deriv φ s ^ 2
    let I₀ : ℝ := ∫ s in (-1 / 2 : ℝ)..(1 / 2), φ s ^ 2
    let I₀₁ : ℝ := ∫ s in (-1 / 2 : ℝ)..(1 / 2), |φ s * deriv φ s|
    (4 * μ * c₀ * I₁ / r) * ((n : ℝ) + 1) ≤
      M * (I₁ / (2 * r) + 6 * r * I₀ + 3 * I₀₁) := by
  intro φ I₁ I₀ I₀₁
  have hI₀_nonneg : 0 ≤ I₀ :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ sq_nonneg _
  have hI₀₁_nonneg : 0 ≤ I₀₁ :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ abs_nonneg _
  let K_main : ℝ := 4 * μ * c₀ * I₁ / r
  let C_rem : ℝ := M * (I₁ / (2 * r) + 6 * r * I₀ + 3 * I₀₁)
  let m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by positivity
  let δ : ℝ := r / m
  have hδ : 0 < δ := by positivity
  have hδ_le_r : δ ≤ r := div_le_self hr.le (by linarith [show (0 : ℝ) ≤ n by positivity])
  let ψ : ℝ → ℝ := scaledBump x₀ δ
  let hn : ℝ → ℝ := fun x ↦ σ * Real.sqrt m * ψ x
  let vn : ℝ → ℝ := fun x ↦ (1 / Real.sqrt m) * ψ x
  have hsub_Icc : Icc (x₀ - δ) (x₀ + δ) ⊆ Icc (x₀ - r) (x₀ + r) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hsub_Ioo : Icc (x₀ - δ) (x₀ + δ) ⊆ Ioo 0 L := hsub_Icc.trans hIcc_r_sub_Ioo
  have hsub_0L : Icc (x₀ - δ) (x₀ + δ) ⊆ Icc 0 L := hsub_Ioo.trans Ioo_subset_Icc_self
  have hψ_supp : tsupport ψ ⊆ Ioo 0 L := (scaledBump_tsupport_subset_Icc hδ).trans hsub_Ioo
  have hhn_cd : ContDiff ℝ 2 hn :=
    contDiff_const.mul (scaledBump_contDiff (x₀ := x₀) (δ := δ))
  have hvn_cd : ContDiff ℝ 2 vn :=
    contDiff_const.mul (scaledBump_contDiff (x₀ := x₀) (δ := δ))
  have hhn_supp : tsupport hn ⊆ Ioo 0 L :=
    (closure_mono fun x hx ↦ by
      simp only [hn, Function.mem_support, ne_eq, mul_eq_zero, not_or] at hx
      exact hx.2).trans hψ_supp
  have hvn_supp : tsupport vn ⊆ Ioo 0 L :=
    (closure_mono fun x hx ↦ by
      simp only [vn, Function.mem_support, ne_eq, mul_eq_zero, not_or] at hx
      exact hx.2).trans hψ_supp
  have hdiss_n := hdiss hn vn hhn_cd hvn_cd hhn_supp hvn_supp
  have ha0 : 0 ≤ x₀ - δ := (hsub_0L ⟨le_rfl, by linarith⟩).1
  have hab : x₀ - δ ≤ x₀ + δ := by linarith
  have hbL : x₀ + δ ≤ L := (hsub_0L ⟨by linarith, le_rfl⟩).2
  have hB_cd : ∀ x ∈ Icc (0 : ℝ) L, ContDiffAt ℝ 1 (linMatrixB g μ Hstar Vstar) x :=
    fun x hx ↦ linMatrixB_contDiffAt_of_ne hH hV (hHV x hx).1.ne'
  have hC_cont : ∀ x ∈ Icc (0 : ℝ) L, ContinuousAt (linMatrixC κ μ Hstar Vstar) x := fun x hx ↦
    linMatrixC_continuousAt_of_pos hH hV hμ hκ (hHV x hx).1 (hHV x hx).2
  have hpair_cont : ContinuousOn (fun x ↦
      dotProduct (WithLp.toLp 2 ![hn x, vn x])
        ((Q x).mulVec (linDifferentialExpr g κ μ Hstar Vstar hn vn x))) (Icc 0 L) :=
    fun x hx ↦ (continuousAt_linDifferentialExpr_pairing hQ hhn_cd hvn_cd
      (hB_cd x hx).continuousAt (hC_cont x hx)).continuousWithinAt
  have hpair_supp : ∀ x ∉ Ioo (x₀ - δ) (x₀ + δ),
      dotProduct (WithLp.toLp 2 ![hn x, vn x])
        ((Q x).mulVec (linDifferentialExpr g κ μ Hstar Vstar hn vn x)) = 0 := by
    intro x hx
    have hψ0 := scaledBump_eq_zero_of_notMem_Ioo hδ hx
    simp [hn, vn, ψ, hψ0]
  rw [intervalIntegral_eq_subinterval ha0 hab hbL hpair_cont hpair_supp] at hdiss_n
  have hnot_a : x₀ - δ ∉ Ioo (x₀ - δ) (x₀ + δ) := by simp
  have hnot_b : x₀ + δ ∉ Ioo (x₀ - δ) (x₀ + δ) := by simp
  have hhn_a : hn (x₀ - δ) = 0 := by simp [hn, ψ, scaledBump_eq_zero_of_notMem_Ioo hδ hnot_a]
  have hhn_b : hn (x₀ + δ) = 0 := by simp [hn, ψ, scaledBump_eq_zero_of_notMem_Ioo hδ hnot_b]
  have hvn_a : vn (x₀ - δ) = 0 := by simp [vn, ψ, scaledBump_eq_zero_of_notMem_Ioo hδ hnot_a]
  have hvn_b : vn (x₀ + δ) = 0 := by simp [vn, ψ, scaledBump_eq_zero_of_notMem_Ioo hδ hnot_b]
  have hdvn : ∀ x, deriv vn x = (1 / Real.sqrt m) * deriv ψ x := fun x ↦
    deriv_const_mul _ ((scaledBump_contDiff (x₀ := x₀) (δ := δ)).differentiable two_ne_zero x)
  have hdvn_a : deriv vn (x₀ - δ) = 0 := by
    simp [hdvn, ψ, scaledBump_deriv_eq_zero_of_notMem_Ioo hδ hnot_a]
  have hdvn_b : deriv vn (x₀ + δ) = 0 := by
    simp [hdvn, ψ, scaledBump_deriv_eq_zero_of_notMem_Ioo hδ hnot_b]
  rw [general_ibp_compact_subinterval ha0 hab hbL hμ hκ hH hV hHV hQ hhn_cd hvn_cd
    hhn_a hhn_b hvn_a hvn_b hdvn_a hdvn_b] at hdiss_n
  have hdhn : ∀ x, deriv hn x = σ * Real.sqrt m * deriv ψ x := fun x ↦
    deriv_const_mul _ ((scaledBump_contDiff (x₀ := x₀) (δ := δ)).differentiable two_ne_zero x)
  have hdvn : ∀ x, deriv vn x = (1 / Real.sqrt m) * deriv ψ x := fun x ↦
    deriv_const_mul _ ((scaledBump_contDiff (x₀ := x₀) (δ := δ)).differentiable two_ne_zero x)
  have hsqrt_prod : Real.sqrt m * (1 / Real.sqrt m) = 1 :=
    mul_one_div_cancel (Real.sqrt_ne_zero'.mpr hm)
  have hsq_sqrt : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
  have hsq_inv_sqrt : (1 / Real.sqrt m) ^ 2 = 1 / m := by
    rw [div_pow, one_pow, hsq_sqrt]
  have hψ_sq_int : ∫ x in (x₀ - δ)..(x₀ + δ), ψ x ^ 2 = 2 * δ * I₀ :=
    integral_scaledBump_change_vars hδ (fun s ↦ φ s ^ 2)
  have hdψ_sq_int : ∫ x in (x₀ - δ)..(x₀ + δ), deriv ψ x ^ 2 = I₁ / (2 * δ) := by
    have h_eq : (fun x ↦ deriv ψ x ^ 2) =
        fun x ↦ (1 / (2 * δ)) ^ 2 * deriv φ ((x - x₀) / (2 * δ)) ^ 2 := by
      ext x; simp only [ψ, scaledBump_deriv, φ]; ring
    rw [h_eq, intervalIntegral.integral_const_mul,
      integral_scaledBump_change_vars hδ (fun s ↦ deriv φ s ^ 2)]
    change (1 / (2 * δ)) ^ 2 * (2 * δ * I₁) = I₁ / (2 * δ)
    field_simp
  have hψdψ_int : ∫ x in (x₀ - δ)..(x₀ + δ), |ψ x * deriv ψ x| = I₀₁ := by
    have h_eq : (fun x ↦ |ψ x * deriv ψ x|) =
        fun x ↦ (1 / (2 * δ)) * |φ ((x - x₀) / (2 * δ)) * deriv φ ((x - x₀) / (2 * δ))| := by
      ext x
      simp only [ψ, scaledBump_deriv, scaledBump, φ]
      calc
        |φ ((x - x₀) / (2 * δ)) * ((1 / (2 * δ)) * deriv φ ((x - x₀) / (2 * δ)))|
          = |(1 / (2 * δ)) * (φ ((x - x₀) / (2 * δ)) * deriv φ ((x - x₀) / (2 * δ)))| := by ring_nf
        _ = (1 / (2 * δ)) * |φ ((x - x₀) / (2 * δ)) * deriv φ ((x - x₀) / (2 * δ))| := by
          rw [abs_mul, abs_of_pos (by positivity)]
    rw [h_eq, intervalIntegral.integral_const_mul,
      integral_scaledBump_change_vars hδ (fun s ↦ |φ s * deriv φ s|)]
    change (1 / (2 * δ)) * (2 * δ * I₀₁) = I₀₁
    field_simp
  have hmain_int :
      K_main * m ≤ ∫ x in (x₀ - δ)..(x₀ + δ), -8 * μ * Q x 0 1 * deriv hn x * deriv vn x := by
    have h_eq : (fun x ↦ -8 * μ * Q x 0 1 * deriv hn x * deriv vn x) =
        fun x ↦ 8 * μ * (-σ * Q x 0 1) * deriv ψ x ^ 2 := by
      ext x
      rw [hdhn, hdvn]
      calc
        -8 * μ * Q x 0 1 * (σ * Real.sqrt m * deriv ψ x) * (1 / Real.sqrt m * deriv ψ x)
          = 8 * μ * (-σ * Q x 0 1) * (Real.sqrt m * (1 / Real.sqrt m)) * deriv ψ x ^ 2 := by ring
        _ = 8 * μ * (-σ * Q x 0 1) * deriv ψ x ^ 2 := by rw [hsqrt_prod, mul_one]
    rw [h_eq]
    have hcd_ψ : Continuous (deriv ψ) :=
      contDiff_one_continuous_deriv ((scaledBump_contDiff (x₀ := x₀) (δ := δ)).of_le one_le_two)
    have hq01_c : Continuous (fun x ↦ Q x 0 1) := continuous_matrix_entry hQ.continuous 0 1
    have hmono := intervalIntegral.integral_mono_on
      (f := fun x ↦ (8 * μ * c₀) * deriv ψ x ^ 2)
      (g := fun x ↦ 8 * μ * (-σ * Q x 0 1) * deriv ψ x ^ 2) hab
      (((by fun_prop : Continuous fun x ↦ (8 * μ * c₀) * deriv ψ x ^ 2).intervalIntegrable _ _ :
        IntervalIntegrable _ volume (x₀ - δ) (x₀ + δ)))
      (((by fun_prop :
          Continuous fun x ↦ 8 * μ * (-σ * Q x 0 1) * deriv ψ x ^ 2).intervalIntegrable _ _ :
        IntervalIntegrable _ volume (x₀ - δ) (x₀ + δ)))
      fun x hx ↦ by
        have hc := hσ_q01 x (hsub_Icc hx)
        have hsq : 0 ≤ deriv ψ x ^ 2 := sq_nonneg _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) hsq
    rw [intervalIntegral.integral_const_mul, hdψ_sq_int] at hmono
    have hK_eq : 8 * μ * c₀ * (I₁ / (2 * δ)) = K_main * m := by
      dsimp [K_main, δ]
      field_simp
      ring
    linarith
  have hint_rem : IntervalIntegrable (fun x ↦ -8 * μ * Q x 1 1 * deriv vn x ^ 2 +
      generalLowerOrderIntegrand g κ μ Hstar Vstar Q hn vn x) volume (x₀ - δ) (x₀ + δ) := by
    let U_pos : Set ℝ := {x : ℝ | 0 < Hstar x}
    have hU_open : IsOpen U_pos := isOpen_lt continuous_const hH.continuous
    have hdQB_contOn_U : ContinuousOn (deriv (fun t ↦ Q t * linMatrixB g μ Hstar Vstar t))
        U_pos := by
      have hQB_cdU : ContDiffOn ℝ 1 (fun t ↦ Q t * linMatrixB g μ Hstar Vstar t) U_pos :=
        (hQ.contDiffOn.of_le one_le_two).mul fun x hx ↦
          (linMatrixB_contDiffAt_of_ne hH hV (ne_of_gt hx)).contDiffWithinAt
      exact (((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hU_open).mp hQB_cdU).2.2).continuousOn
    refine ContinuousOn.intervalIntegrable_of_Icc hab fun x hx ↦ ?_
    have hB_cx := (hB_cd x (hsub_0L hx)).continuousAt
    have hC_cx := hC_cont x (hsub_0L hx)
    have hcQ := hQ.continuous.continuousAt (x := x)
    have hcdQ := (contDiff_one_continuous_deriv_mat (hQ.of_le one_le_two)).continuousAt (x := x)
    have hcddQ := (contDiff_two_continuous_deriv2_mat hQ).continuousAt (x := x)
    have hcdQB_x := (hdQB_contOn_U x (hHV x (hsub_0L hx)).1).continuousAt
      (hU_open.mem_nhds (hHV x (hsub_0L hx)).1)
    have hchn := hhn_cd.continuous.continuousAt (x := x)
    have hcvn := hvn_cd.continuous.continuousAt (x := x)
    have hcdhn := (contDiff_one_continuous_deriv (hhn_cd.of_le one_le_two)).continuousAt (x := x)
    have hcdvn := (contDiff_one_continuous_deriv (hvn_cd.of_le one_le_two)).continuousAt (x := x)
    obtain ⟨hB00, hB01, hB10, hB11⟩ := continuousAt_matrix_entries hB_cx
    obtain ⟨hC00, hC01, hC10, hC11⟩ := continuousAt_matrix_entries hC_cx
    obtain ⟨hQ00, hQ01, hQ10, hQ11⟩ := continuousAt_matrix_entries hcQ
    have hdQ01 := continuousAt_matrix_entry hcdQ 0 1
    have hddQ01 := continuousAt_matrix_entry hcddQ 0 1
    have hddQ11 := continuousAt_matrix_entry hcddQ 1 1
    have hdQB00 := continuousAt_matrix_entry hcdQB_x 0 0
    have hdQB01 := continuousAt_matrix_entry hcdQB_x 0 1
    have hdQB11 := continuousAt_matrix_entry hcdQB_x 1 1
    simp only [generalLowerOrderIntegrand, Matrix.mul_apply, Fin.sum_univ_two]
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hrem_int :
      -C_rem ≤ ∫ x in (x₀ - δ)..(x₀ + δ),
        (-8 * μ * Q x 1 1 * deriv vn x ^ 2 +
          generalLowerOrderIntegrand g κ μ Hstar Vstar Q hn vn x) := by
    let boundFn : ℝ → ℝ := fun x ↦
      M * (deriv vn x ^ 2 + |hn x * vn x| + hn x ^ 2 + vn x ^ 2 +
        |vn x * deriv hn x| + |hn x * deriv vn x|)
    have hint_bd : IntervalIntegrable boundFn volume (x₀ - δ) (x₀ + δ) := by
      have hcdhn := contDiff_one_continuous_deriv (hhn_cd.of_le one_le_two)
      have hcdvn := contDiff_one_continuous_deriv (hvn_cd.of_le one_le_two)
      have hcont_b : Continuous boundFn := by dsimp [boundFn]; fun_prop
      exact hcont_b.intervalIntegrable _ _
    have hmono_b := intervalIntegral.integral_mono_on hab hint_bd.neg hint_rem fun x hx ↦
      (abs_le.mp (hM_bound hn vn x (hsub_0L hx))).1
    have hneg_eq : ∫ u in (x₀ - δ)..(x₀ + δ), -boundFn u =
        -∫ u in (x₀ - δ)..(x₀ + δ), boundFn u := intervalIntegral.integral_neg
    change ∫ u in (x₀ - δ)..(x₀ + δ), -boundFn u ≤ _ at hmono_b
    rw [hneg_eq] at hmono_b
    have h_eval_b : ∫ x in (x₀ - δ)..(x₀ + δ), boundFn x ≤ C_rem := by
      have ht1 : ∫ x in (x₀ - δ)..(x₀ + δ), deriv vn x ^ 2 = (1 / m) * (I₁ / (2 * δ)) := by
        have : (fun x ↦ deriv vn x ^ 2) = fun x ↦ (1 / m) * deriv ψ x ^ 2 := by
          ext x; rw [hdvn, mul_pow, hsq_inv_sqrt]
        rw [this, intervalIntegral.integral_const_mul, hdψ_sq_int]
      have ht2 : ∫ x in (x₀ - δ)..(x₀ + δ), |hn x * vn x| = 2 * δ * I₀ := by
        have : (fun x ↦ |hn x * vn x|) = fun x ↦ ψ x ^ 2 := by
          ext x; dsimp [hn, vn]
          calc
            |σ * Real.sqrt m * ψ x * (1 / Real.sqrt m * ψ x)|
              = |σ * (Real.sqrt m * (1 / Real.sqrt m)) * ψ x ^ 2| := by ring_nf
            _ = |σ| * ψ x ^ 2 := by
              rw [hsqrt_prod, mul_one, abs_mul, abs_of_nonneg (sq_nonneg (ψ x))]
            _ = ψ x ^ 2 := by rw [hσ_abs, one_mul]
        rw [this, hψ_sq_int]
      have ht3 : ∫ x in (x₀ - δ)..(x₀ + δ), hn x ^ 2 = m * (2 * δ * I₀) := by
        have : (fun x ↦ hn x ^ 2) = fun x ↦ m * ψ x ^ 2 := by
          ext x; dsimp [hn]
          calc
            (σ * Real.sqrt m * ψ x) ^ 2 = σ ^ 2 * Real.sqrt m ^ 2 * ψ x ^ 2 := by ring
            _ = m * ψ x ^ 2 := by rw [hσ_sq, hsq_sqrt, one_mul]
        rw [this, intervalIntegral.integral_const_mul, hψ_sq_int]
      have ht4 : ∫ x in (x₀ - δ)..(x₀ + δ), vn x ^ 2 = (1 / m) * (2 * δ * I₀) := by
        have : (fun x ↦ vn x ^ 2) = fun x ↦ (1 / m) * ψ x ^ 2 := by
          ext x; dsimp [vn]; rw [mul_pow, hsq_inv_sqrt]
        rw [this, intervalIntegral.integral_const_mul, hψ_sq_int]
      have ht5 : ∫ x in (x₀ - δ)..(x₀ + δ), |vn x * deriv hn x| = I₀₁ := by
        have : (fun x ↦ |vn x * deriv hn x|) = fun x ↦ |ψ x * deriv ψ x| := by
          ext x; dsimp [vn]; rw [hdhn]
          calc
            |1 / Real.sqrt m * ψ x * (σ * Real.sqrt m * deriv ψ x)|
              = |σ * (Real.sqrt m * (1 / Real.sqrt m)) * (ψ x * deriv ψ x)| := by ring_nf
            _ = |σ| * |ψ x * deriv ψ x| := by rw [hsqrt_prod, mul_one, abs_mul]
            _ = |ψ x * deriv ψ x| := by rw [hσ_abs, one_mul]
        rw [this, hψdψ_int]
      have ht6 : ∫ x in (x₀ - δ)..(x₀ + δ), |hn x * deriv vn x| = I₀₁ := by
        have : (fun x ↦ |hn x * deriv vn x|) = fun x ↦ |ψ x * deriv ψ x| := by
          ext x; dsimp [hn]; rw [hdvn]
          calc
            |σ * Real.sqrt m * ψ x * (1 / Real.sqrt m * deriv ψ x)|
              = |σ * (Real.sqrt m * (1 / Real.sqrt m)) * (ψ x * deriv ψ x)| := by ring_nf
            _ = |σ| * |ψ x * deriv ψ x| := by rw [hsqrt_prod, mul_one, abs_mul]
            _ = |ψ x * deriv ψ x| := by rw [hσ_abs, one_mul]
        rw [this, hψdψ_int]
      have hsum_int :
          ∫ x in (x₀ - δ)..(x₀ + δ), boundFn x =
            M * ((1 / m) * (I₁ / (2 * δ)) + 2 * δ * I₀ + m * (2 * δ * I₀) +
              (1 / m) * (2 * δ * I₀) + I₀₁ + I₀₁) := by
        have hcdhn := contDiff_one_continuous_deriv (hhn_cd.of_le one_le_two)
        have hcdvn := contDiff_one_continuous_deriv (hvn_cd.of_le one_le_two)
        have i1 : IntervalIntegrable (fun x ↦ deriv vn x ^ 2) volume (x₀ - δ) (x₀ + δ) :=
          (hcdvn.pow 2).intervalIntegrable _ _
        have i2 : IntervalIntegrable (fun x ↦ |hn x * vn x|) volume (x₀ - δ) (x₀ + δ) :=
          (hhn_cd.continuous.mul hvn_cd.continuous).abs.intervalIntegrable _ _
        have i3 : IntervalIntegrable (fun x ↦ hn x ^ 2) volume (x₀ - δ) (x₀ + δ) :=
          (hhn_cd.continuous.pow 2).intervalIntegrable _ _
        have i4 : IntervalIntegrable (fun x ↦ vn x ^ 2) volume (x₀ - δ) (x₀ + δ) :=
          (hvn_cd.continuous.pow 2).intervalIntegrable _ _
        have i5 : IntervalIntegrable (fun x ↦ |vn x * deriv hn x|) volume (x₀ - δ) (x₀ + δ) :=
          (hvn_cd.continuous.mul hcdhn).abs.intervalIntegrable _ _
        have i6 : IntervalIntegrable (fun x ↦ |hn x * deriv vn x|) volume (x₀ - δ) (x₀ + δ) :=
          (hhn_cd.continuous.mul hcdvn).abs.intervalIntegrable _ _
        dsimp [boundFn]
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add ((((i1.add i2).add i3).add i4).add i5) i6,
          intervalIntegral.integral_add (((i1.add i2).add i3).add i4) i5,
          intervalIntegral.integral_add ((i1.add i2).add i3) i4,
          intervalIntegral.integral_add (i1.add i2) i3,
          intervalIntegral.integral_add i1 i2,
          ht1, ht2, ht3, ht4, ht5, ht6]
      rw [hsum_int]
      have hm_ge : (1 : ℝ) ≤ m := by dsimp [m]; linarith [show (0 : ℝ) ≤ n by positivity]
      have hinv_m : 1 / m ≤ 1 := div_le_one_of_le₀ hm_ge (by positivity)
      have hδ_eq : m * δ = r := by dsimp [δ]; field_simp
      have h1 : (1 / m) * (I₁ / (2 * δ)) = I₁ / (2 * r) := by
        dsimp [δ]; field_simp
      have h2 : 2 * δ * I₀ + m * (2 * δ * I₀) + (1 / m) * (2 * δ * I₀) ≤ 6 * r * I₀ := by
        have ha1 : 2 * δ * I₀ ≤ 2 * r * I₀ :=
          mul_le_mul_of_nonneg_right (by linarith) hI₀_nonneg
        have ha2 : m * (2 * δ * I₀) = 2 * r * I₀ := by
          calc
            m * (2 * δ * I₀) = 2 * (m * δ) * I₀ := by ring
            _ = 2 * r * I₀ := by rw [hδ_eq]
        have ha3 : (1 / m) * (2 * δ * I₀) ≤ 1 * (2 * r * I₀) :=
          mul_le_mul hinv_m (by linarith) (mul_nonneg (by positivity) hI₀_nonneg) zero_le_one
        calc
          2 * δ * I₀ + m * (2 * δ * I₀) + (1 / m) * (2 * δ * I₀)
            ≤ 2 * r * I₀ + 2 * r * I₀ + 1 * (2 * r * I₀) :=
              add_le_add (add_le_add ha1 (le_of_eq ha2)) ha3
          _ = 6 * r * I₀ := by ring
      have htot_sum :
          (1 / m) * (I₁ / (2 * δ)) + 2 * δ * I₀ + m * (2 * δ * I₀) +
            (1 / m) * (2 * δ * I₀) + I₀₁ + I₀₁ ≤
          I₁ / (2 * r) + 6 * r * I₀ + 3 * I₀₁ := by
        calc
          (1 / m) * (I₁ / (2 * δ)) + 2 * δ * I₀ + m * (2 * δ * I₀) +
              (1 / m) * (2 * δ * I₀) + I₀₁ + I₀₁
            = (1 / m) * (I₁ / (2 * δ)) +
              (2 * δ * I₀ + m * (2 * δ * I₀) + (1 / m) * (2 * δ * I₀)) +
              (I₀₁ + I₀₁) := by ring
          _ ≤ I₁ / (2 * r) + 6 * r * I₀ + 3 * I₀₁ :=
              add_le_add (add_le_add (le_of_eq h1) h2) (by linarith)
      exact mul_le_mul_of_nonneg_left htot_sum hM_nonneg
    exact le_trans (neg_le_neg h_eval_b) hmono_b
  have hint_main : IntervalIntegrable
      (fun x ↦ -8 * μ * Q x 0 1 * deriv hn x * deriv vn x) volume (x₀ - δ) (x₀ + δ) := by
    have hcdhn := contDiff_one_continuous_deriv (hhn_cd.of_le one_le_two)
    have hcdvn := contDiff_one_continuous_deriv (hvn_cd.of_le one_le_two)
    have hcont_m : Continuous (fun x ↦ -8 * μ * Q x 0 1 * deriv hn x * deriv vn x) := by
      have hQ01 := continuous_matrix_entry hQ.continuous 0 1
      fun_prop
    exact hcont_m.intervalIntegrable _ _
  have hsplit_all := intervalIntegral.integral_add hint_main hint_rem
  have h_rew : (fun x ↦ -8 * μ * Q x 0 1 * deriv hn x * deriv vn x -
      8 * μ * Q x 1 1 * deriv vn x ^ 2 +
      generalLowerOrderIntegrand g κ μ Hstar Vstar Q hn vn x) =
      fun x ↦ (-8 * μ * Q x 0 1 * deriv hn x * deriv vn x) +
        (-8 * μ * Q x 1 1 * deriv vn x ^ 2 +
          generalLowerOrderIntegrand g κ μ Hstar Vstar Q hn vn x) := by
    ext x; ring
  rw [h_rew, hsplit_all] at hdiss_n
  change K_main * m ≤ C_rem
  linarith

/-- Necessity of a diagonal Lyapunov weight matrix in physical coordinates (Proposition 3.1, and
Appendix A): if `0 < L`, `0 < μ`, and a `C²`
symmetric matrix function `Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ` satisfies the dissipation inequality
`2 ∫₀ᴸ yᵀ Q (-A y_{xx} - B y_x - C y) dx ≤ 0` for all `C²` test pairs `(h, v)` compactly supported
in `(0, L)`, then `Q(x)` is diagonal (`Q(x)₀₁ = 0` and `Q(x)₁₀ = 0`) for every `x ∈ [0, L]`. -/
theorem lyapunov_weight_must_be_diagonal {L g κ μ : ℝ}
    {Hstar Vstar : ℝ → ℝ} {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hκ : 0 ≤ κ)
    (hH : ContDiff ℝ 2 Hstar) (hV : ContDiff ℝ 2 Vstar)
    (hHV : ∀ x ∈ Icc (0 : ℝ) L, 0 < Hstar x ∧ 0 < Vstar x)
    (hQ : ContDiff ℝ 2 Q) (hQsym : ∀ x ∈ Icc (0 : ℝ) L, (Q x)ᵀ = Q x)
    (hdiss : ∀ h v : ℝ → ℝ, ContDiff ℝ 2 h → ContDiff ℝ 2 v →
      tsupport h ⊆ Ioo 0 L → tsupport v ⊆ Ioo 0 L →
      2 * ∫ x in (0 : ℝ)..L,
        dotProduct (WithLp.toLp 2 ![h x, v x])
          ((Q x).mulVec (linDifferentialExpr g κ μ Hstar Vstar h v x)) ≤ 0) :
    ∀ x ∈ Icc (0 : ℝ) L, Q x 0 1 = 0 ∧ Q x 1 0 = 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x₁, hx₁, hq_ne⟩ := hnot
  have hsym₁ : Q x₁ 1 0 = Q x₁ 0 1 := by
    simpa using congr_fun (congr_fun (hQsym x₁ hx₁) 0) 1
  have hq01_ne : Q x₁ 0 1 ≠ 0 := fun h0 ↦ hq_ne h0 (by rw [hsym₁, h0])
  let q₁ := Q x₁ 0 1
  let c₀ := |q₁| / 2
  have hc₀ : 0 < c₀ := half_pos (abs_pos.mpr hq01_ne)
  have hcont_q01 : Continuous (fun x ↦ Q x 0 1) :=
    continuous_matrix_entry hQ.continuous 0 1
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp (hcont_q01.continuousAt (x := x₁)) c₀ hc₀
  let ε₀ := min (L / 2) (δ₀ / 2)
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_L : ε₀ ≤ L / 2 := min_le_left _ _
  have hε₀_d : ε₀ ≤ δ₀ / 2 := min_le_right _ _
  have hex_x₀ : ∃ x₀ ∈ Ioo (0 : ℝ) L, |x₀ - x₁| < δ₀ := by
    rcases eq_or_lt_of_le hx₁.1 with h_eq0 | hx₁_pos
    · rw [← h_eq0]
      exact ⟨ε₀, ⟨hε₀_pos, by linarith [half_lt_self hL]⟩,
        by rw [sub_zero, abs_of_pos hε₀_pos]; linarith [half_lt_self hδ₀]⟩
    · rcases eq_or_lt_of_le hx₁.2 with h_eq | hx₁_lt
      · rw [h_eq]
        exact ⟨L - ε₀, ⟨by linarith [half_lt_self hL], by linarith⟩,
          by rw [abs_of_neg (by linarith : L - ε₀ - L < 0)]; linarith [half_lt_self hδ₀]⟩
      · exact ⟨x₁, ⟨hx₁_pos, hx₁_lt⟩, by simpa using hδ₀⟩
  obtain ⟨x₀, hx₀, hx₀_dist⟩ := hex_x₀
  let r : ℝ := min (min x₀ (L - x₀)) (δ₀ - |x₀ - x₁|) / 2
  have hr : 0 < r := by
    have : 0 < min (min x₀ (L - x₀)) (δ₀ - |x₀ - x₁|) :=
      lt_min (lt_min hx₀.1 (sub_pos.mpr hx₀.2)) (sub_pos.mpr hx₀_dist)
    positivity
  let σ : ℝ := if 0 < q₁ then -1 else 1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_q01 : ∀ x ∈ Icc (x₀ - r) (x₀ + r), c₀ ≤ -σ * Q x 0 1 := by
    intro x hx
    have hdist : dist x x₁ < δ₀ := by
      rw [Real.dist_eq]
      have hx_x₀ : |x - x₀| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hr_le : r ≤ (δ₀ - |x₀ - x₁|) / 2 :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      linarith [abs_sub_le x x₀ x₁, show 0 < δ₀ - |x₀ - x₁| by linarith]
    have hq_close : |Q x 0 1 - q₁| < c₀ := by
      simpa [Real.dist_eq, q₁] using hball hdist
    rw [abs_lt] at hq_close
    dsimp [σ, c₀, q₁] at *
    split_ifs with hpos
    · rw [abs_of_pos hpos] at hq_close ⊢; linarith
    · have hneg : q₁ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hq01_ne
      rw [abs_of_neg hneg] at hq_close ⊢; linarith
  have hIcc_r_sub_Ioo : Icc (x₀ - r) (x₀ + r) ⊆ Ioo 0 L := by
    intro x hx
    have hr1 : r ≤ x₀ / 2 :=
      div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    have hr2 : r ≤ (L - x₀) / 2 :=
      div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    exact ⟨by linarith [hx.1, hx₀.1], by linarith [hx.2, hx₀.2]⟩
  obtain ⟨M, hM_nonneg, hM_bound⟩ := exists_lowerOrder_bound hμ hκ hH hV hHV hQ
  let φ : ℝ → ℝ := (unitBump : ℝ → ℝ)
  let I₁ : ℝ := ∫ s in (-1 / 2 : ℝ)..(1 / 2), deriv φ s ^ 2
  let I₀ : ℝ := ∫ s in (-1 / 2 : ℝ)..(1 / 2), φ s ^ 2
  let I₀₁ : ℝ := ∫ s in (-1 / 2 : ℝ)..(1 / 2), |φ s * deriv φ s|
  have hI₁ : 0 < I₁ := unitBump_integral_deriv_sq_pos
  let K_main : ℝ := 4 * μ * c₀ * I₁ / r
  have hK_main : 0 < K_main := by positivity
  let C_rem : ℝ := M * (I₁ / (2 * r) + 6 * r * I₀ + 3 * I₀₁)
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (C_rem / K_main)
  have hbound_n : K_main * ((n : ℝ) + 1) ≤ C_rem :=
    diagonality_mode_bound hμ hκ hc₀ hr hM_nonneg hH hV hHV hQ hdiss
      hσ_sq hσ_abs hσ_q01 hIcc_r_sub_Ioo hM_bound n
  have hcontra : C_rem < K_main * ((n : ℝ) + 1) := by rw [div_lt_iff₀ hK_main] at hn_gt; nlinarith
  exact not_le_of_gt hcontra hbound_n
end Papers.arxiv_2603_06411
end
