module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Zeyu Bian, Kaiyue Wen, Beining Wu,
   Siyu Chen, Tianhao Wang, Zhiyuan Li, "Towards Understanding Momentum Acceleration in
   River-Valley Loss Landscape", arXiv:2609.30957 (v1), https://arxiv.org/abs/2609.30957.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoint.MonotoneMap.QuadraticJury
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2609_30957.Defs
public import TauCeti.Analysis.Convex.Majorization
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.PointSpectrum
import TauCeti.Analysis.InnerProductSpace.RangeProjection
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.SinTheta.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.SinTheta.Corollaries
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Matrix Stability, Lyapunov Sensitivity, Weyl Perturbation, and Davis–Kahan Bounds

This module formalizes the finite-dimensional matrix stability and spectral perturbation tools in
Appendix A (`tex/appendix/technical.tex`) and Appendix B (`tex/appendix/momentum_lemmas.tex`) of
arXiv:2609.30957v1:

1. **Schur stability for quadratics**: `lem_schur_quadratic_rootPair` and `lem_schur_quadratic`
   (`lem: Schur unit-disk stability test for a quadratic`, `tex/appendix/technical.tex:65-74`).
2. **Momentum companion matrix and Lyapunov solution**: `charpoly_stepTMatrix`,
   `prop_stepTMatrix_isSchurStable`, `prop_lyapunov_criterion` (`prop: eigen values`,
   `tex/appendix/technical.tex:76-112`), explicit Lyapunov matrix `lyapPMatrix` solving Stein's
   equation, positive definiteness, `l2_opNorm_le_trace_of_posSemidef`, `trace_lyapPMatrix`, and
   `qBarTerm` / `l2_opNorm_lyapPMatrix_le` (`tex/appendix/momentum_lemmas.tex:890-1027`).
3. **Sensitivity of `P`**: `lyapPMatrix_sub_eq` and `prop_sensitivity_of_P`
   (`prop: sensitivity of P`, `tex/appendix/technical.tex:321-351`).
4. **Weyl eigenvalue perturbation**: `lem_eigen_perturbation`, `lem_eigen_perturbation_symm`, and
   `lem_eigen_perturbation_op` (`lem: eigen perturbation`, `tex/appendix/technical.tex:509-514`).
5. **Davis–Kahan `sin Θ` theorem**: `sinThetaMatrix`, `sinThetaPaddedMatrix`, `davisKahanGap`,
   `sinThetaMap_principalSines`, `davisKahan_sinTheta`, and `thm_davis_kahan_sin_theta`
   (`thm:davis-kahan-sin-theta`, `tex/appendix/technical.tex:518-551`).
-/

public section

namespace Papers.arxiv_2609_30957

open PaperLib
open scoped Matrix RealInnerProductSpace

/-! ### 1. Schur Stability for Real Quadratics -/

/-- Schur unit-disk stability criterion expressed on a Vieta root pair
(`lem: Schur unit-disk stability test for a quadratic`, `tex/appendix/technical.tex:65-74`). -/
theorem lem_schur_quadratic_rootPair {a₁ a₀ : ℝ} {z₁ z₂ : ℂ}
    (hroots : Dynamics.IsQuadraticRootPair a₁ a₀ z₁ z₂) :
    ‖z₁‖ < 1 ∧ ‖z₂‖ < 1 ↔ |a₀| < 1 ∧ 0 < 1 + a₁ + a₀ ∧ 0 < 1 - a₁ + a₀ := by
  rw [Dynamics.jury_norm_lt_one_unconditional_iff hroots,
    Dynamics.monicQuadraticEval_one, Dynamics.monicQuadraticEval_neg_one]
  refine ⟨fun ⟨h1, hm1, ha0⟩ ↦ ⟨abs_lt.mpr ⟨by linarith, ha0⟩, h1, hm1⟩,
    fun ⟨ha0, h1, hm1⟩ ↦ ⟨h1, hm1, (abs_lt.mp ha0).2⟩⟩

/-- Schur unit-disk stability test for a real-coefficient monic quadratic polynomial
$z^2 + a_1 z + a_0$ (`lem: Schur unit-disk stability test for a quadratic`,
`tex/appendix/technical.tex:65-74`). -/
theorem lem_schur_quadratic (a₁ a₀ : ℝ) :
    (∀ z : ℂ, z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → ‖z‖ < 1) ↔
      |a₀| < 1 ∧ 0 < 1 + a₁ + a₀ ∧ 0 < 1 - a₁ + a₀ := by
  obtain ⟨z₁, z₂, hroots⟩ := Dynamics.exists_isQuadraticRootPair a₁ a₀
  simp_rw [hroots.quad_eq_zero_iff]
  refine Iff.trans ⟨fun h ↦ ⟨h z₁ (Or.inl rfl), h z₂ (Or.inr rfl)⟩, ?_⟩
    (lem_schur_quadratic_rootPair hroots)
  rintro ⟨h1, h2⟩ z (rfl | rfl)
  exacts [h1, h2]

/-! ### 2. Companion Matrix `T`, Discrete Lyapunov Solution, and `qBarTerm` Bounds -/

/-- Characteristic polynomial of the $2 \times 2$ momentum transition matrix
$\boldsymbol{T}(\beta, \eta, \lambda)$ (`eq: characteristic polynomial of T`,
`tex/appendix/technical.tex:18`). -/
theorem charpoly_stepTMatrix (β η lam : ℝ) :
    (stepTMatrix β η lam).charpoly =
      Dynamics.monicQuadraticPoly (-((1 + β) - (1 - β) * (η * lam))) β := by
  rw [Matrix.charpoly_fin_two, Dynamics.monicQuadraticPoly_def,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [stepTMatrix_00, stepTMatrix_01, stepTMatrix_10, stepTMatrix_11]
  have htr : β + (1 - (1 - β) * η * lam) = (1 + β) - (1 - β) * (η * lam) := by ring
  have hdet : β * (1 - (1 - β) * η * lam) - (1 - β) * (-β * η * lam) = β := by ring
  rw [htr, hdet]
  simp only [Polynomial.C_sub, Polynomial.C_neg]
  ring

/-- Schur stability and spectral-radius bound $\rho(\boldsymbol{T}) < 1$ for
$\boldsymbol{T}(\beta, \eta, \lambda)$ (`prop: eigen values`,
`tex/appendix/technical.tex:76-112`). -/
theorem prop_stepTMatrix_isSchurStable {β η lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx0 : 0 < η * lam) (hx1 : η * lam < 2 * (1 + β) / (1 - β)) :
    (stepTMatrix β η lam).IsSchurStable ∧
      spectralRadius ℂ ((stepTMatrix β η lam).map Complex.ofRealHom) < 1 := by
  set a₁ : ℝ := -((1 + β) - (1 - β) * (η * lam))
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hjury : |β| < 1 ∧ 0 < 1 + a₁ + β ∧ 0 < 1 - a₁ + β := by
    refine ⟨abs_lt.mpr ⟨by linarith, hβ1⟩, ?_, ?_⟩
    · dsimp [a₁]
      nlinarith
    · have hmul : (1 - β) * (η * lam) < 2 * (1 + β) := by
        simpa only [mul_div_cancel₀ _ h1mb.ne'] using
          mul_lt_mul_of_pos_left hx1 h1mb
      dsimp [a₁]
      linarith
  have hspec :
      ∀ μ ∈ spectrum ℂ ((stepTMatrix β η lam).map Complex.ofRealHom), ‖μ‖ < 1 := by
    intro μ hμ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      Matrix.charpoly_map, charpoly_stepTMatrix, Dynamics.monicQuadraticPoly_def] at hμ
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Complex.ofRealHom_eq_coe] at hμ
    have hroot : μ ^ 2 + (a₁ : ℂ) * μ + (β : ℂ) = 0 := by simpa [a₁] using hμ
    exact (lem_schur_quadratic a₁ β).mpr hjury μ hroot
  have hschur : (stepTMatrix β η lam).IsSchurStable :=
    Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mpr hspec
  exact ⟨hschur, Matrix.isSchurStable_iff_spectralRadius_lt_one.mp hschur⟩

/-- Generic discrete-time Lyapunov criterion for real square matrices
(`prop: eigen values`, `tex/appendix/technical.tex:81-84`). -/
theorem prop_lyapunov_criterion {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    spectralRadius ℂ (A.map Complex.ofRealHom) < 1 ↔
      ∃ P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P * A - P = -1 := by
  by_cases hne : Nonempty n
  · rw [← Matrix.isSchurStable_iff_spectralRadius_lt_one,
      Matrix.isSchurStable_iff_exists_posDef_steinLinearMap]
    constructor
    · intro hschur
      have hA : A.IsSchurStable :=
        Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr hschur
      refine ⟨Matrix.steinSeries A 1, hA.posDef_steinSeries Matrix.PosDef.one, ?_⟩
      have hstein := hA.steinLinearMap_steinSeries 1
      rw [Matrix.steinLinearMap_apply] at hstein
      calc
        Aᵀ * Matrix.steinSeries A 1 * A - Matrix.steinSeries A 1
            = -(Matrix.steinSeries A 1 - Aᵀ * Matrix.steinSeries A 1 * A) := by abel
        _ = -1 := by rw [hstein]
    · rintro ⟨P, hP, hlyap⟩
      refine ⟨P, 1, hP, Matrix.PosDef.one, ?_⟩
      rw [Matrix.steinLinearMap_apply]
      calc
        P - Aᵀ * P * A = -(Aᵀ * P * A - P) := by abel
        _ = 1 := by rw [hlyap, neg_neg]
  · have : IsEmpty n := not_nonempty_iff.mp hne
    have hspec : spectralRadius ℂ (A.map Complex.ofRealHom) = 0 := by simp [spectralRadius]
    constructor
    · intro _
      exact ⟨1, Matrix.PosDef.one, Subsingleton.elim _ _⟩
    · intro _
      rw [hspec]
      norm_num

/-- Positivity of the Lyapunov denominator $D(\eta \lambda) = 2(1+\beta) - (1-\beta)\eta\lambda$
in the stable regime. -/
theorem lyapD_pos {β η lam : ℝ} (hβ1 : β < 1)
    (hx1 : η * lam < 2 * (1 + β) / (1 - β)) :
    0 < lyapD β (η * lam) := by
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hmul : (1 - β) * (η * lam) < 2 * (1 + β) := by
    simpa only [mul_div_cancel₀ _ h1mb.ne'] using mul_lt_mul_of_pos_left hx1 h1mb
  rw [lyapD_def]
  linarith

/-- The explicit matrix `lyapPMatrix β η lam` solves Stein's discrete Lyapunov equation
$\boldsymbol{P} - \boldsymbol{T}^\top \boldsymbol{P} \boldsymbol{T} = \boldsymbol{I}_2$. -/
theorem steinLinearMap_stepTMatrix_lyapPMatrix {β η lam : ℝ} (hβ : β ≠ 1)
    (hx : η * lam ≠ 0) (hD : lyapD β (η * lam) ≠ 0) :
    Matrix.steinLinearMap (stepTMatrix β η lam) (lyapPMatrix β η lam) = 1 := by
  have h1mb : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  have hη : η ≠ 0 := left_ne_zero_of_mul hx
  have hlam : lam ≠ 0 := right_ne_zero_of_mul hx
  rw [Matrix.steinLinearMap_apply]
  ext i j
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
  · simp [Matrix.mul_apply, Fin.sum_univ_two, stepTMatrix_def, lyapPMatrix_def]
    field_simp [h1mb, hη, hlam, hD]
    rw [lyapD_def]
    ring

/-- Equivalent Lyapunov equation $\boldsymbol{T}^\top \boldsymbol{P} \boldsymbol{T} -
\boldsymbol{P} = -\boldsymbol{I}_2$ for `lyapPMatrix` (`tex/appendix/momentum_lemmas.tex:891`). -/
theorem stepTMatrix_lyapunov_eq {β η lam : ℝ} (hβ : β ≠ 1)
    (hx : η * lam ≠ 0) (hD : lyapD β (η * lam) ≠ 0) :
    (stepTMatrix β η lam)ᵀ * lyapPMatrix β η lam * stepTMatrix β η lam -
      lyapPMatrix β η lam = -1 := by
  have h := steinLinearMap_stepTMatrix_lyapPMatrix hβ hx hD
  rw [Matrix.steinLinearMap_apply] at h
  calc
    (stepTMatrix β η lam)ᵀ * lyapPMatrix β η lam * stepTMatrix β η lam -
        lyapPMatrix β η lam
        = -(lyapPMatrix β η lam -
            (stepTMatrix β η lam)ᵀ * lyapPMatrix β η lam * stepTMatrix β η lam) := by abel
    _ = -1 := by rw [h]

/-- Identification of `lyapPMatrix` with the convergent Stein series
$\sum_{j=0}^\infty (\boldsymbol{T}^\top)^j \boldsymbol{T}^j$
(`tex/appendix/momentum_lemmas.tex:896-899`). -/
theorem lyapPMatrix_eq_steinSeries {β η lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx0 : 0 < η * lam) (hx1 : η * lam < 2 * (1 + β) / (1 - β)) :
    lyapPMatrix β η lam = Matrix.steinSeries (stepTMatrix β η lam) 1 := by
  have hT := (prop_stepTMatrix_isSchurStable hβ0 hβ1 hx0 hx1).1
  have hstein := steinLinearMap_stepTMatrix_lyapPMatrix hβ1.ne hx0.ne'
    (lyapD_pos hβ1 hx1).ne'
  exact hT.eq_steinSeries_of_steinLinearMap_eq hstein

/-- Symmetry of the explicit Lyapunov matrix `lyapPMatrix`. -/
theorem lyapPMatrix_isSymm (β η lam : ℝ) : (lyapPMatrix β η lam).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lyapPMatrix_01, lyapPMatrix_10]

/-- Positive definiteness of `lyapPMatrix` in the stable regime. -/
theorem lyapPMatrix_posDef {β η lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx0 : 0 < η * lam) (hx1 : η * lam < 2 * (1 + β) / (1 - β)) :
    (lyapPMatrix β η lam).PosDef := by
  rw [lyapPMatrix_eq_steinSeries hβ0 hβ1 hx0 hx1]
  exact (prop_stepTMatrix_isSchurStable hβ0 hβ1 hx0 hx1).1.posDef_steinSeries
    Matrix.PosDef.one

/-- Loewner dominance $\boldsymbol{P} \succeq \boldsymbol{I}_2$ in the stable regime
(`tex/appendix/momentum_lemmas.tex:899`). -/
theorem lyapPMatrix_sub_one_posSemidef {β η lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx0 : 0 < η * lam) (hx1 : η * lam < 2 * (1 + β) / (1 - β)) :
    (lyapPMatrix β η lam - 1).PosSemidef := by
  rw [lyapPMatrix_eq_steinSeries hβ0 hβ1 hx0 hx1]
  exact (prop_stepTMatrix_isSchurStable hβ0 hβ1 hx0 hx1).1.posSemidef_steinSeries_sub_self
    Matrix.PosDef.one.posSemidef

section L2OpNormBounds

open scoped Matrix.Norms.L2Operator

/-- For any positive semidefinite real square matrix `A`, the Euclidean operator norm is bounded
above by the trace (`tex/appendix/momentum_lemmas.tex:979`). -/
theorem l2_opNorm_le_trace_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) : ‖A‖ ≤ A.trace := by
  have htr : A.trace = ∑ i : n, hA.isHermitian.eigenvalues i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.isHermitian.trace_eq_sum_eigenvalues
  have htr_nonneg : 0 ≤ A.trace := by
    rw [htr]
    exact Finset.sum_nonneg fun i _ ↦ hA.eigenvalues_nonneg i
  have hspec := hA.isHermitian.spectral_theorem
  have hnorm_eq : ‖A‖ = ‖hA.isHermitian.eigenvalues‖ := by
    conv_lhs => rw [hspec, Unitary.conjStarAlgAut_apply]
    have hstar : (star hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) =
        (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᴴ := rfl
    rw [hstar, Matrix.l2_opNorm_unitary_conj, Matrix.l2_opNorm_diagonal]
    rfl
  rw [hnorm_eq, pi_norm_le_iff_of_nonneg htr_nonneg]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hA.eigenvalues_nonneg i), htr]
  exact Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- Explicit trace identity $\mathrm{Tr}(\boldsymbol{P}) = \overline{q}(\beta, \eta, \lambda)$
(`tex/appendix/momentum_lemmas.tex:1000-1003`). -/
theorem trace_lyapPMatrix {β η lam : ℝ} (hβ : β ≠ 1) (hx : η * lam ≠ 0)
    (hD : lyapD β (η * lam) ≠ 0) :
    (lyapPMatrix β η lam).trace = qBarTerm β η lam := by
  have h1mb : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  have hη : η ≠ 0 := left_ne_zero_of_mul hx
  have hlam : lam ≠ 0 := right_ne_zero_of_mul hx
  rw [Matrix.trace_fin_two, lyapPMatrix_00, lyapPMatrix_11, qBarTerm_def]
  rw [← lyapD_def]
  field_simp [h1mb, hη, hlam, hD]
  ring

/-- Lower bound $2 \le \mathrm{Tr}(\boldsymbol{P}) = \overline{q}(\beta, \eta, \lambda)$ in the
stable regime. -/
theorem two_le_qBarTerm {β η lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx0 : 0 < η * lam) (hx1 : η * lam < 2 * (1 + β) / (1 - β)) :
    2 ≤ qBarTerm β η lam := by
  have hsub := lyapPMatrix_sub_one_posSemidef hβ0 hβ1 hx0 hx1
  have h00 := hsub.diag_nonneg (i := 0)
  have h11 := hsub.diag_nonneg (i := 1)
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, sub_nonneg] at h00 h11
  have htr := trace_lyapPMatrix hβ1.ne hx0.ne' (lyapD_pos hβ1 hx1).ne'
  rw [Matrix.trace_fin_two] at htr
  linarith

/-- Lower bound $1 \le \overline{q}(\beta, \eta, \lambda)$ in the stable regime. -/
theorem qBarTerm_ge_one {β η lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx0 : 0 < η * lam) (hx1 : η * lam < 2 * (1 + β) / (1 - β)) :
    1 ≤ qBarTerm β η lam :=
  le_trans one_le_two (two_le_qBarTerm hβ0 hβ1 hx0 hx1)

/-- Strict positivity $0 < \overline{q}(\beta, \eta, \lambda)$ in the stable regime. -/
theorem qBarTerm_pos {β η lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx0 : 0 < η * lam) (hx1 : η * lam < 2 * (1 + β) / (1 - β)) :
    0 < qBarTerm β η lam :=
  lt_of_lt_of_le zero_lt_two (two_le_qBarTerm hβ0 hβ1 hx0 hx1)

/-- Operator-norm bound $\Vert \boldsymbol{P} \Vert_{\mathrm{Op}} \le \overline{q}(\beta, \eta,
\lambda)$ in the stable regime (`tex/appendix/momentum_lemmas.tex:979`). -/
theorem l2_opNorm_lyapPMatrix_le_qBarTerm {β η lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx0 : 0 < η * lam) (hx1 : η * lam < 2 * (1 + β) / (1 - β)) :
    ‖lyapPMatrix β η lam‖ ≤ qBarTerm β η lam := by
  have htr := trace_lyapPMatrix hβ1.ne hx0.ne' (lyapD_pos hβ1 hx1).ne'
  exact (l2_opNorm_le_trace_of_posSemidef (lyapPMatrix_posDef hβ0 hβ1 hx0 hx1).posSemidef).trans
    htr.le

/-- Quantitative upper bound on $\overline{q}(\beta, \eta, \lambda)$ under step-size regime
$\mathcal{I}_1(\beta)$ (`tex/appendix/momentum_lemmas.tex:1024-1026`). -/
theorem qBarTerm_le_of_bounds {β η lam κ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hlow : κ ^ (1 / 16 : ℝ) ≤ η * lam)
    (hhigh : η * lam ≤ (2 * (1 + β) - κ ^ (1 / 16 : ℝ)) / (1 - β)) :
    qBarTerm β η lam ≤ (16 / (1 - β) ^ 3 + 6) * κ ^ (-(1 / 8 : ℝ)) := by
  set x : ℝ := η * lam
  set D : ℝ := lyapD β x
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have h1mb_le : 1 - β ≤ 1 := by linarith
  have hk16_pos : 0 < κ ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hκ0 _
  have hx_pos : 0 < x := lt_of_lt_of_le hk16_pos hlow
  have hη : η ≠ 0 := left_ne_zero_of_mul hx_pos.ne'
  have hlam : lam ≠ 0 := right_ne_zero_of_mul hx_pos.ne'
  have hx_le_D : κ ^ (1 / 16 : ℝ) ≤ D := by
    have hmul : x * (1 - β) ≤ 2 * (1 + β) - κ ^ (1 / 16 : ℝ) := (le_div_iff₀ h1mb).mp hhigh
    dsimp [D]
    rw [lyapD_def]
    linarith
  have hD_pos : 0 < D := lt_of_lt_of_le hk16_pos hx_le_D
  have hx_lt : x < 2 * (1 + β) / (1 - β) := by
    refine lt_of_le_of_lt hhigh ?_
    exact div_lt_div_of_pos_right (by linarith) h1mb
  have hx_le_four : x ≤ 4 / (1 - β) := by
    have h4 : 2 * (1 + β) ≤ 4 := by linarith
    exact hx_lt.le.trans (div_le_div_of_nonneg_right h4 h1mb.le)
  have htr : qBarTerm β η lam =
      (2 * (1 - β) + (2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1) * x) / ((1 - β) ^ 2 * D) +
        2 * (1 + β) / (x * D) + 2 * β / ((1 - β) * D) := by
    rw [qBarTerm_def]
    dsimp [D, x]
    rw [lyapD_def]
    field_simp [h1mb.ne', hη, hlam, hD_pos.ne']
    ring
  have hcoeff : 2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1 ≤ 2 := by
    have hid : 2 - (2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1) = (1 - β) * (2 * β ^ 2 + 3) := by ring
    have hnonneg : 0 ≤ (1 - β) * (2 * β ^ 2 + 3) := by positivity
    linarith
  have hP00_le :
      (2 * (1 - β) + (2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1) * x) / ((1 - β) ^ 2 * D) ≤
        2 / ((1 - β) * D) + 8 / ((1 - β) ^ 3 * D) := by
    have h1 : 2 * (1 - β) + (2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1) * x ≤
        2 * (1 - β) + 2 * x := by
      gcongr
    have h2 : (2 * (1 - β) + 2 * x) / ((1 - β) ^ 2 * D) ≤
        (2 * (1 - β) + 2 * (4 / (1 - β))) / ((1 - β) ^ 2 * D) := by
      gcongr
    have hid : (2 * (1 - β) + 2 * (4 / (1 - β))) / ((1 - β) ^ 2 * D) =
        2 / ((1 - β) * D) + 8 / ((1 - β) ^ 3 * D) := by
      field_simp [h1mb.ne', hD_pos.ne']
      ring
    calc
      (2 * (1 - β) + (2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1) * x) / ((1 - β) ^ 2 * D)
          ≤ (2 * (1 - β) + 2 * x) / ((1 - β) ^ 2 * D) :=
            div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ (2 * (1 - β) + 2 * (4 / (1 - β))) / ((1 - β) ^ 2 * D) := h2
      _ = 2 / ((1 - β) * D) + 8 / ((1 - β) ^ 3 * D) := hid
  have hinv_D : D⁻¹ ≤ κ ^ (-(1 / 16 : ℝ)) := by
    rw [Real.rpow_neg hκ0.le]
    exact inv_anti₀ hk16_pos hx_le_D
  have hk_mono : κ ^ (-(1 / 16 : ℝ)) ≤ κ ^ (-(1 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hκ0 hκ1 (by norm_num)
  have hinv_D8 : D⁻¹ ≤ κ ^ (-(1 / 8 : ℝ)) := hinv_D.trans hk_mono
  have hinv_xD : (x * D)⁻¹ ≤ κ ^ (-(1 / 8 : ℝ)) := by
    have hmul : κ ^ (1 / 8 : ℝ) ≤ x * D := by
      have hadd : (1 / 16 : ℝ) + (1 / 16 : ℝ) = 1 / 8 := by norm_num
      rw [← hadd, Real.rpow_add hκ0]
      exact mul_le_mul hlow hx_le_D hk16_pos.le hx_pos.le
    rw [Real.rpow_neg hκ0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hκ0 _) hmul
  have hterm1 : 2 / ((1 - β) * D) ≤ (2 / (1 - β)) * κ ^ (-(1 / 8 : ℝ)) := by
    have hsplit : 2 / ((1 - β) * D) = (2 / (1 - β)) * D⁻¹ := by
      field_simp [h1mb.ne', hD_pos.ne']
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hinv_D8 (by positivity)
  have hterm2 : 8 / ((1 - β) ^ 3 * D) ≤ (8 / (1 - β) ^ 3) * κ ^ (-(1 / 8 : ℝ)) := by
    have hsplit : 8 / ((1 - β) ^ 3 * D) = (8 / (1 - β) ^ 3) * D⁻¹ := by
      field_simp [h1mb.ne', hD_pos.ne']
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hinv_D8 (by positivity)
  have hterm3 : 2 * (1 + β) / (x * D) ≤ 4 * κ ^ (-(1 / 8 : ℝ)) := by
    have hnum : 2 * (1 + β) ≤ 4 := by linarith
    calc
      2 * (1 + β) / (x * D) = (2 * (1 + β)) * (x * D)⁻¹ := by ring
      _ ≤ 4 * (x * D)⁻¹ := mul_le_mul_of_nonneg_right hnum (by positivity)
      _ ≤ 4 * κ ^ (-(1 / 8 : ℝ)) := mul_le_mul_of_nonneg_left hinv_xD (by norm_num)
  have hterm4 : 2 * β / ((1 - β) * D) ≤ (2 / (1 - β)) * κ ^ (-(1 / 8 : ℝ)) := by
    have hsplit : 2 * 1 / ((1 - β) * D) = (2 / (1 - β)) * D⁻¹ := by
      field_simp [h1mb.ne', hD_pos.ne']
    calc
      2 * β / ((1 - β) * D) ≤ 2 * 1 / ((1 - β) * D) := by gcongr
      _ = (2 / (1 - β)) * D⁻¹ := hsplit
      _ ≤ (2 / (1 - β)) * κ ^ (-(1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv_D8 (by positivity)
  have hcoeff_sum : 2 / (1 - β) + 8 / (1 - β) ^ 3 + 4 + 2 / (1 - β) ≤ 16 / (1 - β) ^ 3 + 6 := by
    have hpow2 : (1 - β) ^ 2 ≤ 1 := by nlinarith
    have hinv_le : 1 / (1 - β) ≤ 1 / (1 - β) ^ 3 := by
      have hid : 1 / (1 - β) ^ 3 - 1 / (1 - β) = (1 - (1 - β) ^ 2) / (1 - β) ^ 3 := by
        field_simp [h1mb.ne']
      have hdiff : 0 ≤ (1 - (1 - β) ^ 2) / (1 - β) ^ 3 :=
        div_nonneg (sub_nonneg.mpr hpow2) (by positivity)
      linarith
    have hpos3 : 0 ≤ 1 / (1 - β) ^ 3 := by positivity
    calc
      2 / (1 - β) + 8 / (1 - β) ^ 3 + 4 + 2 / (1 - β)
          = 4 * (1 / (1 - β)) + 8 * (1 / (1 - β) ^ 3) + 4 := by ring
      _ ≤ 4 * (1 / (1 - β) ^ 3) + 8 * (1 / (1 - β) ^ 3) + 4 := by gcongr
      _ ≤ 16 * (1 / (1 - β) ^ 3) + 6 := by linarith
      _ = 16 / (1 - β) ^ 3 + 6 := by ring
  have hk8_nonneg : 0 ≤ κ ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg hκ0.le _
  calc
    qBarTerm β η lam
        ≤ (2 / ((1 - β) * D) + 8 / ((1 - β) ^ 3 * D)) +
            2 * (1 + β) / (x * D) + 2 * β / ((1 - β) * D) := by
          rw [htr]; linarith [hP00_le]
    _ ≤ (2 / (1 - β) + 8 / (1 - β) ^ 3 + 4 + 2 / (1 - β)) * κ ^ (-(1 / 8 : ℝ)) := by
          linarith [hterm1, hterm2, hterm3, hterm4]
    _ ≤ (16 / (1 - β) ^ 3 + 6) * κ ^ (-(1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff_sum hk8_nonneg

/-- Operator-norm bound $\Vert \boldsymbol{P} \Vert_{\mathrm{Op}} \le (16/(1-\beta)^3 + 6)
\kappa^{-1/8}$ under $\mathcal{I}_1(\beta)$ (`tex/appendix/momentum_lemmas.tex:1024-1026`). -/
theorem l2_opNorm_lyapPMatrix_le {β η lam κ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hlow : κ ^ (1 / 16 : ℝ) ≤ η * lam)
    (hhigh : η * lam ≤ (2 * (1 + β) - κ ^ (1 / 16 : ℝ)) / (1 - β)) :
    ‖lyapPMatrix β η lam‖ ≤ (16 / (1 - β) ^ 3 + 6) * κ ^ (-(1 / 8 : ℝ)) := by
  have hx0 : 0 < η * lam := lt_of_lt_of_le (Real.rpow_pos_of_pos hκ0 _) hlow
  have hx1 : η * lam < 2 * (1 + β) / (1 - β) :=
    hhigh.trans_lt (div_lt_div_of_pos_right (by
      linarith [Real.rpow_pos_of_pos hκ0 (1 / 16 : ℝ)]) (sub_pos.mpr hβ1))
  exact (l2_opNorm_lyapPMatrix_le_qBarTerm hβ0 hβ1 hx0 hx1).trans
    (qBarTerm_le_of_bounds hβ0 hβ1 hκ0 hκ1 hlow hhigh)

end L2OpNormBounds

/-! ### 3. Sensitivity of `lyapPMatrix` -/

/-- Exact matrix difference factorization for `lyapPMatrix β η l1 - lyapPMatrix β η l2`
(`prop: sensitivity of P`, `tex/appendix/technical.tex:337-343`). Note that both off-diagonal
entries of $\boldsymbol{M}(\lambda_1, \lambda_2)$ have positive sign
$2\beta(\beta^2 + 1)/(1 - \beta)$ by symmetry of $\boldsymbol{P}_1 - \boldsymbol{P}_2$. -/
theorem lyapPMatrix_sub_eq {β η l1 l2 : ℝ} (hβ : β ≠ 1) (hη : η ≠ 0)
    (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0) (hD1 : lyapD β (η * l1) ≠ 0)
    (hD2 : lyapD β (η * l2) ≠ 0) :
    lyapPMatrix β η l1 - lyapPMatrix β η l2 =
      ((l1 - l2) * η / (lyapD β (η * l1) * lyapD β (η * l2))) •
        Matrix.of fun i j : Fin 2 ↦
          match i, j with
          | 0, 0 => 4 * β ^ 2 * (β ^ 2 + 1) / (β - 1) ^ 2
          | 0, 1 => 2 * β * (β ^ 2 + 1) / (1 - β)
          | 1, 0 => 2 * β * (β ^ 2 + 1) / (1 - β)
          | 1, 1 => lyapC β η l1 l2 := by
  have h1mb : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  have hbm1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ
  ext i j
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      lyapPMatrix_def, lyapC_def]
    field_simp [h1mb, hbm1, hη, hl1, hl2, hD1, hD2]
    rw [lyapD_def, lyapD_def]
    ring

section SensitivityNorm

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sensitivityM (β η l1 l2 : ℝ) (hβ : β ≠ 1) :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 4 * β ^ 2 * (β ^ 2 + 1) / (β - 1) ^ 2
        | 0, 1 => 2 * β * (β ^ 2 + 1) / (1 - β)
        | 1, 0 => 2 * β * (β ^ 2 + 1) / (1 - β)
        | 1, 1 => lyapC β η l1 l2
    ‖M‖ = Real.sqrt (8 * β ^ 2 * (β ^ 2 + 1) ^ 2 / (1 - β) ^ 2 *
      (2 * β ^ 2 / (1 - β) ^ 2 + 1) + lyapC β η l1 l2 ^ 2) := by
  intro M
  have h1mb : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  have hbm1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ
  have hsq : ‖M‖ ^ 2 =
      8 * β ^ 2 * (β ^ 2 + 1) ^ 2 / (1 - β) ^ 2 *
        (2 * β ^ 2 / (1 - β) ^ 2 + 1) + lyapC β η l1 l2 ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, M]
    field_simp [h1mb, hbm1]
    ring
  rw [← Real.sqrt_sq (norm_nonneg M), hsq]

open scoped Matrix.Norms.L2Operator

/-- Sensitivity bound on `lyapPMatrix` with respect to the curvature parameter `λ`
(`prop: sensitivity of P`, `tex/appendix/technical.tex:321-351`). -/
theorem prop_sensitivity_of_P {β η l1 l2 : ℝ} (hβ : β ≠ 1) (hη : η ≠ 0)
    (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0) (hD1 : lyapD β (η * l1) ≠ 0)
    (hD2 : lyapD β (η * l2) ≠ 0) :
    ‖lyapPMatrix β η l1 - lyapPMatrix β η l2‖ ≤
      (|l1 - l2| * |η| / |lyapD β (η * l1) * lyapD β (η * l2)|) *
        Real.sqrt (8 * β ^ 2 * (β ^ 2 + 1) ^ 2 / (1 - β) ^ 2 *
          (2 * β ^ 2 / (1 - β) ^ 2 + 1) + lyapC β η l1 l2 ^ 2) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 4 * β ^ 2 * (β ^ 2 + 1) / (β - 1) ^ 2
      | 0, 1 => 2 * β * (β ^ 2 + 1) / (1 - β)
      | 1, 0 => 2 * β * (β ^ 2 + 1) / (1 - β)
      | 1, 1 => lyapC β η l1 l2
  rw [lyapPMatrix_sub_eq hβ hη hl1 hl2 hD1 hD2, norm_smul, Real.norm_eq_abs, abs_div, abs_mul]
  have hM : ‖M‖ ≤ Real.sqrt (8 * β ^ 2 * (β ^ 2 + 1) ^ 2 / (1 - β) ^ 2 *
      (2 * β ^ 2 / (1 - β) ^ 2 + 1) + lyapC β η l1 l2 ^ 2) :=
    (Matrix.l2_opNorm_le_frobeniusNorm M).trans_eq (frobenius_norm_sensitivityM β η l1 l2 hβ)
  exact mul_le_mul_of_nonneg_left hM (by positivity)

/-- Positivity-specialized sensitivity bound for `lyapPMatrix` matching
`tex/appendix/technical.tex:331` with `0 < η`. -/
theorem prop_sensitivity_of_P_of_pos {β η l1 l2 : ℝ} (hβ : β ≠ 1) (hη : 0 < η)
    (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0) (hD1 : lyapD β (η * l1) ≠ 0)
    (hD2 : lyapD β (η * l2) ≠ 0) :
    ‖lyapPMatrix β η l1 - lyapPMatrix β η l2‖ ≤
      (|l1 - l2| * η / |lyapD β (η * l1) * lyapD β (η * l2)|) *
        Real.sqrt (8 * β ^ 2 * (β ^ 2 + 1) ^ 2 / (1 - β) ^ 2 *
          (2 * β ^ 2 / (1 - β) ^ 2 + 1) + lyapC β η l1 l2 ^ 2) := by
  simpa only [abs_of_pos hη] using prop_sensitivity_of_P hβ hη.ne' hl1 hl2 hD1 hD2

end SensitivityNorm

/-! ### 4. Weyl Eigenvalue Perturbation (`lem: eigen perturbation`) -/

section WeylPerturbation

open scoped Matrix.Norms.L2Operator

/-- Weyl eigenvalue perturbation bound for sorted eigenvalues of real symmetric matrices
(`lem: eigen perturbation`, `tex/appendix/technical.tex:509-514`). -/
theorem lem_eigen_perturbation {d : ℕ} {Sig Shat : Matrix (Fin d) (Fin d) ℝ}
    (hSig : Sig.IsSymm) (hShat : Shat.IsSymm) (i : Fin d) :
    |(Matrix.isHermitian_iff_isSymm.mpr hSig).eigenvalues₀
        (i.cast (Fintype.card_fin d).symm) -
      (Matrix.isHermitian_iff_isSymm.mpr hShat).eigenvalues₀
        (i.cast (Fintype.card_fin d).symm)| ≤ ‖Sig - Shat‖ :=
  (Matrix.isHermitian_iff_isSymm.mpr hSig).abs_eigenvalues₀_sub_le_norm
    (Matrix.isHermitian_iff_isSymm.mpr hShat) (i.cast (Fintype.card_fin d).symm)

/-- Weyl eigenvalue perturbation bound expressed directly on the `Fin d`-indexed sorted
eigenvalues of `toEuclideanLin`. -/
theorem lem_eigen_perturbation_symm {d : ℕ} {Sig Shat : Matrix (Fin d) (Fin d) ℝ}
    (hSig : Sig.IsSymm) (hShat : Shat.IsSymm) (i : Fin d) :
    |(Matrix.isSymmetric_toEuclideanLin_iff.mpr
          (Matrix.isHermitian_iff_isSymm.mpr hSig)).eigenvalues
        finrank_euclideanSpace_fin i -
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
          (Matrix.isHermitian_iff_isSymm.mpr hShat)).eigenvalues
        finrank_euclideanSpace_fin i| ≤ ‖Sig - Shat‖ := by
  have h1 := LinearMap.IsSymmetric.eigenvalues_cast
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hSig))
    finrank_euclideanSpace finrank_euclideanSpace_fin (Fintype.card_fin d)
    (i.cast (Fintype.card_fin d).symm)
  have h2 := LinearMap.IsSymmetric.eigenvalues_cast
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hShat))
    finrank_euclideanSpace finrank_euclideanSpace_fin (Fintype.card_fin d)
    (i.cast (Fintype.card_fin d).symm)
  have heq : Fin.cast (Fintype.card_fin d) (i.cast (Fintype.card_fin d).symm) = i :=
    Fin.ext rfl
  rw [heq] at h1 h2
  rw [← h1, ← h2]
  exact lem_eigen_perturbation hSig hShat i

end WeylPerturbation

/-- Weyl eigenvalue perturbation bound for symmetric continuous linear operators on
`EuclideanSpace ℝ (Fin d)`. -/
theorem lem_eigen_perturbation_op {d : ℕ}
    {A B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric)
    (hB : (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric)
    (i : Fin d) :
    |hA.eigenvalues finrank_euclideanSpace_fin i -
      hB.eigenvalues finrank_euclideanSpace_fin i| ≤ ‖A - B‖ :=
  LinearMap.IsSymmetric.abs_eigenvalue_sub_eigenvalue_le_norm hA hB
    finrank_euclideanSpace_fin i

/-! ### 5. Davis–Kahan `sin Θ` Theorem (`thm:davis-kahan-sin-theta`) -/

/-- Diagonal $\sin\Theta(\boldsymbol{V}, \widehat{\boldsymbol{V}}) \in \mathbb{R}^{d \times d}$
with diagonal entries $\sin(\arccos(\sigma_j(\widehat{\boldsymbol{V}}^\top \boldsymbol{V})))$
(`tex/appendix/technical.tex:543-550`). -/
noncomputable def sinThetaMatrix {p d : ℕ} (V Vhat : Matrix (Fin p) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun j : Fin d ↦
    Real.sin (Real.arccos ((Vhatᵀ * V).toEuclideanLin.singularValues j))

theorem sinThetaMatrix_def {p d : ℕ} (V Vhat : Matrix (Fin p) (Fin d) ℝ) :
    sinThetaMatrix V Vhat =
      Matrix.diagonal fun j : Fin d ↦
        Real.sin (Real.arccos ((Vhatᵀ * V).toEuclideanLin.singularValues j)) := by
  rfl

@[simp]
theorem sinThetaMatrix_apply_eq {p d : ℕ} (V Vhat : Matrix (Fin p) (Fin d) ℝ) (j : Fin d) :
    sinThetaMatrix V Vhat j j =
      Real.sin (Real.arccos ((Vhatᵀ * V).toEuclideanLin.singularValues j)) := by
  rw [sinThetaMatrix_def, Matrix.diagonal_apply_eq]

@[simp]
theorem sinThetaMatrix_apply_ne {p d : ℕ} (V Vhat : Matrix (Fin p) (Fin d) ℝ)
    {i j : Fin d} (hij : i ≠ j) :
    sinThetaMatrix V Vhat i j = 0 := by
  rw [sinThetaMatrix_def, Matrix.diagonal_apply_ne _ hij]

/-- Zero-padded ambient $p \times p$ diagonal matrix of principal sines
$\sin(\arccos(\sigma_j(\widehat{\boldsymbol{V}}^\top \boldsymbol{V})))$ for $j < d$. -/
noncomputable def sinThetaPaddedMatrix {p d : ℕ} (V Vhat : Matrix (Fin p) (Fin d) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal fun i : Fin p ↦
    if (i : ℕ) < d then
      Real.sin (Real.arccos ((Vhatᵀ * V).toEuclideanLin.singularValues i))
    else 0

theorem sinThetaPaddedMatrix_def {p d : ℕ} (V Vhat : Matrix (Fin p) (Fin d) ℝ) :
    sinThetaPaddedMatrix V Vhat =
      Matrix.diagonal fun i : Fin p ↦
        if (i : ℕ) < d then
          Real.sin (Real.arccos ((Vhatᵀ * V).toEuclideanLin.singularValues i))
        else 0 := by
  rfl

/-- Spectral gap $\Delta = \min\{\max\{0, \lambda_s - \widehat{\lambda}_{s+1}\},
\max\{0, \widehat{\lambda}_{r-1} - \lambda_r\}\}$ with conventions
$\widehat{\lambda}_0 = +\infty$ and $\widehat{\lambda}_{p+1} = -\infty$
(`tex/appendix/technical.tex:535-538`). -/
noncomputable def davisKahanGap {p : ℕ} (lam lamHat : Fin p → ℝ) (r s : ℕ)
    (hr : r ≤ s) (hs : s < p) : ℝ :=
  if h0 : 0 < r then
    if h1 : s + 1 < p then
      min (max 0 (lam ⟨s, hs⟩ - lamHat ⟨s + 1, h1⟩))
        (max 0 (lamHat ⟨r - 1, by omega⟩ - lam ⟨r, by omega⟩))
    else
      max 0 (lamHat ⟨r - 1, by omega⟩ - lam ⟨r, by omega⟩)
  else
    if h1 : s + 1 < p then
      max 0 (lam ⟨s, hs⟩ - lamHat ⟨s + 1, h1⟩)
    else
      0

theorem davisKahanGap_def {p : ℕ} (lam lamHat : Fin p → ℝ) (r s : ℕ)
    (hr : r ≤ s) (hs : s < p) :
    davisKahanGap lam lamHat r s hr hs =
      if h0 : 0 < r then
        if h1 : s + 1 < p then
          min (max 0 (lam ⟨s, hs⟩ - lamHat ⟨s + 1, h1⟩))
            (max 0 (lamHat ⟨r - 1, by omega⟩ - lam ⟨r, by omega⟩))
        else
          max 0 (lamHat ⟨r - 1, by omega⟩ - lam ⟨r, by omega⟩)
      else
        if h1 : s + 1 < p then
          max 0 (lam ⟨s, hs⟩ - lamHat ⟨s + 1, h1⟩)
        else
          0 := by
  rfl

theorem davisKahanGap_nonneg {p : ℕ} (lam lamHat : Fin p → ℝ) (r s : ℕ)
    (hr : r ≤ s) (hs : s < p) :
    0 ≤ davisKahanGap lam lamHat r s hr hs := by
  rw [davisKahanGap_def]
  split_ifs <;> simp

private lemma adjoint_toEuclideanLin {p d : ℕ} (V : Matrix (Fin p) (Fin d) ℝ) :
    LinearMap.adjoint (V.toEuclideanLin :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) =
      Vᵀ.toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1

private lemma toEuclideanLin_mul_eq {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin :=
  Matrix.toLpLin_mul 2 2 2 A B

private lemma isometry_toEuclideanCLM_of_transpose_mul {p d : ℕ}
    {V : Matrix (Fin p) (Fin d) ℝ} (hV : Vᵀ * V = 1) :
    Isometry (V.toEuclideanLin.toContinuousLinearMap) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun x ↦ ?_
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsq : ∀ z : EuclideanSpace ℝ (Fin p), ‖z‖ ^ 2 = ⟪z, z⟫ := fun z ↦
    (real_inner_self_eq_norm_sq z).symm
  have hsq' : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 = ⟪z, z⟫ := fun z ↦
    (real_inner_self_eq_norm_sq z).symm
  have hinner : ⟪V.toEuclideanLin.toContinuousLinearMap x,
      V.toEuclideanLin.toContinuousLinearMap x⟫ =
      ⟪(LinearMap.adjoint V.toEuclideanLin ∘ₗ V.toEuclideanLin) x, x⟫ := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    rfl
  rw [hsq, hsq', hinner, adjoint_toEuclideanLin, ← toEuclideanLin_mul_eq, hV, Matrix.toLpLin_one,
    LinearMap.id_apply]

private lemma fin_le_of_transpose_mul_eq_one {p d : ℕ} {V : Matrix (Fin p) (Fin d) ℝ}
    (hV : Vᵀ * V = 1) : d ≤ p := by
  have hIso := isometry_toEuclideanCLM_of_transpose_mul hV
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := V.toEuclideanLin) hIso.injective
  simpa [finrank_euclideanSpace_fin] using hle

private lemma isSymmetric_polarization_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : E →ₗ[ℝ] E} (hD : D.IsSymmetric)
    (hquad : ∀ u, ⟪D u, u⟫ = 0) : D = 0 := by
  ext u
  refine ext_inner_right ℝ fun v ↦ ?_
  simp only [LinearMap.zero_apply, inner_zero_left]
  have hp := hquad (u + v)
  have hm := hquad (u - v)
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right] at hp hm
  have hsym : ⟪D v, u⟫ = ⟪D u, v⟫ :=
    (hD v u).trans (real_inner_comm (D u) v)
  linarith [hquad u, hquad v]

private lemma singularValues_cross_le_one {p d : ℕ} {V Vhat : Matrix (Fin p) (Fin d) ℝ}
    (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1) (k : ℕ) :
    (Vhatᵀ * V).toEuclideanLin.singularValues k ≤ 1 := by
  let X := V.toEuclideanLin.toContinuousLinearMap
  let Y := Vhat.toEuclideanLin.toContinuousLinearMap
  have hX : Isometry X := isometry_toEuclideanCLM_of_transpose_mul hV
  have hY : Isometry Y := isometry_toEuclideanCLM_of_transpose_mul hVhat
  refine LinearMap.singularValues_le_of_norm_apply_le zero_le_one (fun u ↦ ?_) k
  rw [one_mul]
  have hC : (Vhatᵀ * V).toEuclideanLin u = (Y.adjoint ∘L X) u := by
    rw [toEuclideanLin_mul_eq, LinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change Vhatᵀ.toEuclideanLin (X u) =
      (Y.adjoint : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (X u)
    rw [← ContinuousLinearMap.adjoint_toLinearMap]
    change Vhatᵀ.toEuclideanLin (X u) = LinearMap.adjoint Y.toLinearMap (X u)
    rw [← adjoint_toEuclideanLin]
    rfl
  rw [hC, ContinuousLinearMap.comp_apply, ← (AddMonoidHomClass.isometry_iff_norm _).mp hY _]
  change ‖(Y ∘L Y.adjoint) (X u)‖ ≤ ‖u‖
  rw [ContinuousLinearMap.comp_adjoint_eq_starProjection_range hY,
    ← (AddMonoidHomClass.isometry_iff_norm _).mp hX u]
  exact Y.range.norm_starProjection_apply_le (X u)

private lemma singularValues_sinThetaMatrix_apply {p d : ℕ} {V Vhat : Matrix (Fin p) (Fin d) ℝ}
    (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1) (k : Fin d) :
    (sinThetaMatrix V Vhat).toEuclideanLin.singularValues k =
      Real.sin (Real.arccos ((Vhatᵀ * V).toEuclideanLin.singularValues k.rev)) := by
  have hC := singularValues_cross_le_one hV hVhat
  let diagVals : Fin d → ℝ := fun j ↦
    Real.sin (Real.arccos ((Vhatᵀ * V).toEuclideanLin.singularValues j))
  have hsin_nonneg : ∀ t, 0 ≤ Real.sin (Real.arccos t) := fun t ↦ by
    rw [Real.sin_arccos]; exact Real.sqrt_nonneg _
  have hdiag_anti : Antitone (fun j : Fin d ↦ ‖diagVals (Fin.revPerm j)‖) := by
    intro i j hij
    have h0i := (Vhatᵀ * V).toEuclideanLin.singularValues_nonneg i.rev
    have h0j := (Vhatᵀ * V).toEuclideanLin.singularValues_nonneg j.rev
    have hle := (Vhatᵀ * V).toEuclideanLin.singularValues_antitone (Fin.rev_le_rev.mpr hij)
    dsimp [diagVals]
    rw [Fin.revPerm_apply, Fin.revPerm_apply, abs_of_nonneg (hsin_nonneg _),
      abs_of_nonneg (hsin_nonneg _), Real.sin_arccos, Real.sin_arccos]
    exact Real.sqrt_le_sqrt (by nlinarith [hC i.rev, hC j.rev])
  have h := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin d) ℝ)
    diagVals Fin.revPerm hdiag_anti k
  rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal] at h
  simpa only [sinThetaMatrix_def, diagVals, Fin.revPerm_apply, Real.norm_eq_abs,
    abs_of_nonneg (hsin_nonneg _)] using h

private lemma singularValues_sinTheta_eq_rev {p d : ℕ} {V Vhat : Matrix (Fin p) (Fin d) ℝ}
    (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1) :
    let U := LinearMap.range V.toEuclideanLin
    let W := LinearMap.range Vhat.toEuclideanLin
    ((U.sinThetaMap W :
        EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).singularValues) =
      (sinThetaMatrix V Vhat).toEuclideanLin.singularValues := by
  intro U W
  let X := V.toEuclideanLin.toContinuousLinearMap
  let Y := Vhat.toEuclideanLin.toContinuousLinearMap
  have hX : Isometry X := isometry_toEuclideanCLM_of_transpose_mul hV
  have hY : Isometry Y := isometry_toEuclideanCLM_of_transpose_mul hVhat
  let S_clm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    Wᗮ.starProjection ∘L X
  let S : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
    (S_clm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
  let C : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Vhatᵀ * V).toEuclideanLin
  have hSV_eq :
      ((U.sinThetaMap W : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
        EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).singularValues =
        S.singularValues := by
    rw [Submodule.sinThetaMap_def]
    convert ContinuousLinearMap.singularValues_comp_starProjection_range hX Wᗮ.starProjection
    exact LinearMap.ext fun _ ↦ rfl
  have hgram : LinearMap.adjoint S ∘ₗ S = LinearMap.id - LinearMap.adjoint C ∘ₗ C := by
    have hsymS := S.isSymmetric_adjoint_comp_self
    let R : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.id - LinearMap.adjoint C ∘ₗ C
    have hsymR : R.IsSymmetric :=
      LinearMap.IsSymmetric.id.sub C.isSymmetric_adjoint_comp_self
    suffices hquad : ∀ u, ⟪(LinearMap.adjoint S ∘ₗ S - R) u, u⟫ = 0 from
      sub_eq_zero.mp (isSymmetric_polarization_eq_zero (hsymS.sub hsymR) hquad)
    intro u
    rw [LinearMap.sub_apply, inner_sub_left, LinearMap.sub_apply, inner_sub_left,
      LinearMap.id_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hpy := W.norm_sq_eq_add_norm_sq_starProjection (X u)
    have hXu : ‖X u‖ = ‖u‖ := (AddMonoidHomClass.isometry_iff_norm _).mp hX u
    have hCu : ‖C u‖ = ‖W.starProjection (X u)‖ := by
      have hC_eq : C u = Y.adjoint (X u) := by
        change (Vhatᵀ * V).toEuclideanLin u = LinearMap.adjoint Y.toLinearMap (X u)
        rw [toEuclideanLin_mul_eq, LinearMap.comp_apply, ← adjoint_toEuclideanLin]
        rfl
      rw [hC_eq, ← (AddMonoidHomClass.isometry_iff_norm _).mp hY (Y.adjoint (X u))]
      change ‖(Y ∘L Y.adjoint) (X u)‖ = ‖W.starProjection (X u)‖
      rw [ContinuousLinearMap.comp_adjoint_eq_starProjection_range hY]
      rfl
    have hSu : ‖S u‖ = ‖Wᗮ.starProjection (X u)‖ := rfl
    rw [hXu] at hpy
    rw [hCu, hSu]
    linarith
  let eFin : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) ≃ Fin d :=
    finCongr finrank_euclideanSpace_fin
  let b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    C.rightSingularBasis.reindex eFin
  let μ : Fin d → ℝ := fun k ↦ 1 - C.singularValues (k.rev : ℕ) ^ 2
  have hμ_anti : Antitone μ := by
    intro i j hij
    have hle := C.singularValues_antitone (Fin.rev_le_rev.mpr hij)
    have hsq := pow_le_pow_left₀ (C.singularValues_nonneg _) hle 2
    exact sub_le_sub_left hsq 1
  let bRev : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := b.reindex Fin.revPerm
  have heig : ∀ k : Fin d, (LinearMap.adjoint S ∘ₗ S) (bRev k) = μ k • bRev k := by
    intro k
    have hk_eq : bRev k = C.rightSingularBasis (eFin.symm k.rev) := by simp [bRev, b]
    have hval : (eFin.symm k.rev : ℕ) = k.rev := by simp [eFin]
    have hC_eig := C.adjoint_comp_self_rightSingularBasis (eFin.symm k.rev)
    rw [hval] at hC_eig
    rw [hk_eq, hgram, LinearMap.sub_apply, LinearMap.id_apply, hC_eig]
    dsimp [μ]
    rw [sub_smul, one_smul]
  have hS_sq : ∀ k : Fin d,
      S.singularValues k ^ 2 = 1 - C.singularValues (k.rev : ℕ) ^ 2 := fun k ↦
    S.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis bRev hμ_anti heig k
  rw [hSV_eq]
  ext k
  by_cases hk : k < d
  · let kf : Fin d := ⟨k, hk⟩
    have hS0 : 0 ≤ S.singularValues kf := S.singularValues_nonneg _
    have hsin0 : 0 ≤ Real.sin (Real.arccos (C.singularValues kf.rev)) := by
      rw [Real.sin_arccos]; exact Real.sqrt_nonneg _
    have hC1 : C.singularValues kf.rev ^ 2 ≤ 1 := by
      have h0 := C.singularValues_nonneg kf.rev
      have h1 := singularValues_cross_le_one hV hVhat kf.rev
      nlinarith
    have hsq_eq : S.singularValues kf ^ 2 =
        Real.sin (Real.arccos (C.singularValues kf.rev)) ^ 2 := by
      rw [hS_sq kf, Real.sin_arccos, Real.sq_sqrt (sub_nonneg.mpr hC1)]
    have hSk : S.singularValues kf = Real.sin (Real.arccos (C.singularValues kf.rev)) :=
      (sq_eq_sq₀ hS0 hsin0).mp hsq_eq
    exact hSk.trans (singularValues_sinThetaMatrix_apply hV hVhat kf).symm
  · have hge : d ≤ k := Nat.le_of_not_lt hk
    rw [S.singularValues_of_finrank_le (by simpa [finrank_euclideanSpace_fin] using hge),
      (sinThetaMatrix V Vhat).toEuclideanLin.singularValues_of_finrank_le
        (by simpa [finrank_euclideanSpace_fin] using hge)]

/-- Principal sines between the column spaces of orthonormal `V` and `Vhat` coincide with the
singular values of `sinThetaMatrix V Vhat` (`tex/appendix/technical.tex:543-550`). -/
theorem sinThetaMap_principalSines {p d : ℕ} {V Vhat : Matrix (Fin p) (Fin d) ℝ}
    (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1) :
    ((LinearMap.range V.toEuclideanLin).sinThetaMap
      (LinearMap.range Vhat.toEuclideanLin) :
      EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).singularValues =
      (sinThetaMatrix V Vhat).toEuclideanLin.singularValues :=
  singularValues_sinTheta_eq_rev hV hVhat

/-- Pointwise singular-value identity for `sinThetaMap` in reversed order
$k \mapsto \sin(\arccos(\sigma_{d - 1 - k}(\widehat{\boldsymbol{V}}^\top \boldsymbol{V})))$. -/
theorem singularValues_sinThetaMap_apply {p d : ℕ} {V Vhat : Matrix (Fin p) (Fin d) ℝ}
    (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1) (k : Fin d) :
    ((LinearMap.range V.toEuclideanLin).sinThetaMap
      (LinearMap.range Vhat.toEuclideanLin) :
      EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).singularValues k =
      Real.sin (Real.arccos ((Vhatᵀ * V).toEuclideanLin.singularValues k.rev)) := by
  rw [sinThetaMap_principalSines hV hVhat]
  exact singularValues_sinThetaMatrix_apply hV hVhat k

private def sinThetaRevPad (p d : ℕ) (hd : d ≤ p) : Equiv.Perm (Fin p) where
  toFun := fun i ↦ if hi : (i : ℕ) < d then ⟨d - 1 - (i : ℕ), by omega⟩ else i
  invFun := fun i ↦ if hi : (i : ℕ) < d then ⟨d - 1 - (i : ℕ), by omega⟩ else i
  left_inv := fun i ↦ by
    by_cases hi : (i : ℕ) < d
    · have hsub : d - 1 - (i : ℕ) < d := by omega
      ext; simp [hi, hsub]; omega
    · simp [hi]
  right_inv := fun i ↦ by
    by_cases hi : (i : ℕ) < d
    · have hsub : d - 1 - (i : ℕ) < d := by omega
      ext; simp [hi, hsub]; omega
    · simp [hi]

private lemma singularValues_sinThetaPaddedMatrix_eq {p d : ℕ} {V Vhat : Matrix (Fin p) (Fin d) ℝ}
    (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1) :
    let hd : d ≤ p := fin_le_of_transpose_mul_eq_one hV
    ∀ k : Fin p,
      (sinThetaPaddedMatrix V Vhat).toEuclideanLin.singularValues k =
        (fun i : Fin p ↦
          if (i : ℕ) < d then
            Real.sin (Real.arccos ((Vhatᵀ * V).toEuclideanLin.singularValues i))
          else 0) (sinThetaRevPad p d hd k) := by
  intro hd
  let diagVals : Fin p → ℝ := fun i ↦
    if (i : ℕ) < d then
      Real.sin (Real.arccos ((Vhatᵀ * V).toEuclideanLin.singularValues i))
    else 0
  have hsin0 : ∀ t, 0 ≤ Real.sin (Real.arccos t) := fun t ↦ by
    rw [Real.sin_arccos]; exact Real.sqrt_nonneg _
  have hnorm_diag : ∀ i : Fin p, ‖diagVals i‖ = diagVals i := fun i ↦ by
    dsimp [diagVals]; split_ifs
    · exact abs_of_nonneg (hsin0 _)
    · simp
  have hanti : Antitone (fun k : Fin p ↦ ‖diagVals (sinThetaRevPad p d hd k)‖) := by
    intro i j hij
    dsimp only
    rw [hnorm_diag, hnorm_diag]
    dsimp [diagVals, sinThetaRevPad]
    by_cases hi : (i : ℕ) < d <;> by_cases hj : (j : ℕ) < d
    · have hj_le : d - 1 - (j : ℕ) ≤ d - 1 - (i : ℕ) := by omega
      have h1 := (Vhatᵀ * V).toEuclideanLin.singularValues_nonneg (d - 1 - (i : ℕ))
      have h2 := singularValues_cross_le_one hV hVhat (d - 1 - (i : ℕ))
      have h3 := (Vhatᵀ * V).toEuclideanLin.singularValues_nonneg (d - 1 - (j : ℕ))
      have h4 := singularValues_cross_le_one hV hVhat (d - 1 - (j : ℕ))
      have hle := (Vhatᵀ * V).toEuclideanLin.singularValues_antitone hj_le
      have hi' : (⟨d - 1 - (i : ℕ), by omega⟩ : Fin p).val < d := by simp; omega
      have hj' : (⟨d - 1 - (j : ℕ), by omega⟩ : Fin p).val < d := by simp; omega
      simp only [hi, hj, ↓reduceDIte, hi', hj', Fin.val_mk]
      rw [Real.sin_arccos, Real.sin_arccos]
      exact Real.sqrt_le_sqrt (by nlinarith)
    · have hi' : (⟨d - 1 - (i : ℕ), by omega⟩ : Fin p).val < d := by simp; omega
      simp only [hi, hj, ↓reduceDIte, hi', Fin.val_mk]
      exact hsin0 _
    · exfalso; exact hi (lt_of_le_of_lt hij hj)
    · simp [hi, hj]
  intro k
  have h := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin p) ℝ)
    diagVals (sinThetaRevPad p d hd) hanti k
  rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal] at h
  simpa only [sinThetaPaddedMatrix_def, diagVals, hnorm_diag] using h

/-- Singular values of `sinThetaPaddedMatrix V Vhat` agree with those of `sinThetaMatrix V Vhat`. -/
theorem singularValues_sinThetaPaddedMatrix {p d : ℕ} {V Vhat : Matrix (Fin p) (Fin d) ℝ}
    (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1) :
    (sinThetaPaddedMatrix V Vhat).toEuclideanLin.singularValues =
      (sinThetaMatrix V Vhat).toEuclideanLin.singularValues := by
  have hd : d ≤ p := fin_le_of_transpose_mul_eq_one hV
  have hPad := singularValues_sinThetaPaddedMatrix_eq hV hVhat
  rw [← sinThetaMap_principalSines hV hVhat]
  ext k
  by_cases hk : k < d
  · let kf : Fin p := ⟨k, lt_of_lt_of_le hk hd⟩
    let kd : Fin d := ⟨k, hk⟩
    have h0d : 0 < d := Nat.zero_lt_of_lt hk
    have hrev : (sinThetaRevPad p d hd kf : ℕ) = (kd.rev : ℕ) := by
      dsimp only [sinThetaRevPad, Equiv.coe_fn_mk, kf]
      rw [dite_eq_left hk]
      simp only [Fin.val_rev, kd]
      omega
    have hval : (sinThetaRevPad p d hd kf : ℕ) < d := by rw [hrev]; exact kd.rev.isLt
    have h2' : (sinThetaPaddedMatrix V Vhat).toEuclideanLin.singularValues k =
        Real.sin (Real.arccos ((Vhatᵀ * V).toEuclideanLin.singularValues kd.rev)) := by
      have hkf := hPad kf
      dsimp only at hkf
      rw [ite_eq_left hval, hrev] at hkf
      exact hkf
    rw [h2', ← singularValues_sinThetaMap_apply hV hVhat kd]
  · have hge : d ≤ k := Nat.le_of_not_lt hk
    have h1 : ((LinearMap.range V.toEuclideanLin).sinThetaMap
        (LinearMap.range Vhat.toEuclideanLin) :
        EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).singularValues k = 0 := by
      rw [sinThetaMap_principalSines hV hVhat]
      exact (sinThetaMatrix V Vhat).toEuclideanLin.singularValues_of_finrank_le
        (by simpa [finrank_euclideanSpace_fin] using hge)
    have h2 : (sinThetaPaddedMatrix V Vhat).toEuclideanLin.singularValues k = 0 := by
      by_cases hkp : k < p
      · let kf : Fin p := ⟨k, hkp⟩
        have hval : ¬ (sinThetaRevPad p d hd kf : ℕ) < d := by
          simp [sinThetaRevPad, kf, hk]
        simpa [kf, hval] using hPad kf
      · exact (sinThetaPaddedMatrix V Vhat).toEuclideanLin.singularValues_of_finrank_le
          (by simpa [finrank_euclideanSpace_fin] using Nat.le_of_not_lt hkp)
    rw [h1, h2]

private noncomputable def colVec {p d : ℕ} (V : Matrix (Fin p) (Fin d) ℝ) (j : Fin d) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i ↦ V i j)

private lemma toEuclideanLin_basisFun {p d : ℕ} (V : Matrix (Fin p) (Fin d) ℝ) (j : Fin d) :
    V.toEuclideanLin (EuclideanSpace.basisFun (Fin d) ℝ j) = colVec V j := by
  ext i
  simp [Matrix.toLpLin_apply, colVec]

private lemma orthonormal_colVec {p d : ℕ} {V : Matrix (Fin p) (Fin d) ℝ}
    (hV : Vᵀ * V = 1) : Orthonormal ℝ (colVec V) := by
  rw [orthonormal_iff_ite]
  intro j k
  have hij : (Vᵀ * V) j k = (1 : Matrix (Fin d) (Fin d) ℝ) j k := congrFun (congrFun hV j) k
  simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, colVec, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.one_apply, mul_comm, eq_comm] using hij

private lemma range_toEuclideanLin_eq_span {p d : ℕ} (V : Matrix (Fin p) (Fin d) ℝ) :
    LinearMap.range V.toEuclideanLin = Submodule.span ℝ (Set.range (colVec V)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul, toEuclideanLin_basisFun]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨EuclideanSpace.basisFun (Fin d) ℝ j, toEuclideanLin_basisFun V j⟩

private lemma toEuclideanLin_colVec_eq_of_mulVec {p d : ℕ} (Sig : Matrix (Fin p) (Fin p) ℝ)
    (V : Matrix (Fin p) (Fin d) ℝ) {lam : Fin p → ℝ} {r : ℕ}
    (h : ∀ j : Fin d, r + (j : ℕ) < p)
    (hV_eig : ∀ j : Fin d, Sig *ᵥ (fun i ↦ V i j) =
      lam ⟨r + (j : ℕ), h j⟩ • (fun i ↦ V i j))
    (j : Fin d) :
    Sig.toEuclideanLin (colVec V j) = lam ⟨r + (j : ℕ), h j⟩ • colVec V j := by
  ext i
  simpa [Matrix.toLpLin_apply, colVec] using congrFun (hV_eig j) i

private lemma invariant_range_of_eig {p d : ℕ} (Sig : Matrix (Fin p) (Fin p) ℝ)
    (V : Matrix (Fin p) (Fin d) ℝ) {lam : Fin p → ℝ} {r : ℕ}
    (h : ∀ j : Fin d, r + (j : ℕ) < p)
    (hV_eig : ∀ j : Fin d, Sig *ᵥ (fun i ↦ V i j) =
      lam ⟨r + (j : ℕ), h j⟩ • (fun i ↦ V i j)) :
    ∀ x ∈ LinearMap.range V.toEuclideanLin,
      Sig.toEuclideanLin x ∈ LinearMap.range V.toEuclideanLin := by
  intro x hx
  rw [range_toEuclideanLin_eq_span] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    rw [toEuclideanLin_colVec_eq_of_mulVec Sig V h hV_eig j]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

private lemma pointSpectrumIn_Icc_of_eig {p d r s : ℕ} (hr : r ≤ s) (hs : s < p)
    (hd : d = s - r + 1) {Sig : Matrix (Fin p) (Fin p) ℝ} (hSig : Sig.IsSymm)
    {V : Matrix (Fin p) (Fin d) ℝ} (hV : Vᵀ * V = 1) {lam : Fin p → ℝ} (hlam : Antitone lam)
    (hV_eig : ∀ j : Fin d, Sig *ᵥ (fun i ↦ V i j) =
      lam ⟨r + (j : ℕ), by have := j.isLt; omega⟩ • (fun i ↦ V i j)) :
    Module.End.PointSpectrumIn Sig.toEuclideanLin (LinearMap.range V.toEuclideanLin)
      (Set.Icc (lam ⟨s, hs⟩) (lam ⟨r, by omega⟩)) := by
  have hT : Sig.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hSig)
  have horth : Orthonormal ℝ (colVec V) := orthonormal_colVec hV
  refine Module.End.pointSpectrumIn_iff.mpr fun x hxU hx0 μ hxEig ↦ ?_
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hxU
  have hc0 : c ≠ 0 := fun hc ↦ hx0 (by simp [hc])
  obtain ⟨j, hj⟩ : ∃ j : Fin d, c j ≠ 0 := by
    by_contra! hz; exact hc0 (by ext j; exact hz j)
  have hc_repr : V.toEuclideanLin c = ∑ k : Fin d, c k • colVec V k := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr c]
    simp only [map_sum, map_smul, toEuclideanLin_basisFun, EuclideanSpace.basisFun_repr]
  have hinner : ⟪colVec V j, V.toEuclideanLin c⟫ = c j := by
    rw [hc_repr, inner_sum]
    simp only [inner_smul_right]
    rw [Finset.sum_eq_single j]
    · rw [real_inner_self_eq_norm_sq, horth.1 j, one_pow, mul_one]
    · intro k _ hkj
      rw [horth.2 (Ne.symm hkj), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ j)).elim
  have hxEig' : Sig.toEuclideanLin (V.toEuclideanLin c) = μ • V.toEuclideanLin c := by
    simpa using hxEig
  have heig_inner : μ * ⟪colVec V j, V.toEuclideanLin c⟫ =
      lam ⟨r + (j : ℕ), by have := j.isLt; omega⟩ * ⟪colVec V j, V.toEuclideanLin c⟫ := by
    calc
      μ * ⟪colVec V j, V.toEuclideanLin c⟫
          = ⟪colVec V j, μ • V.toEuclideanLin c⟫ := (inner_smul_right _ _ _).symm
      _ = ⟪colVec V j, Sig.toEuclideanLin (V.toEuclideanLin c)⟫ := by rw [hxEig']
      _ = ⟪Sig.toEuclideanLin (colVec V j), V.toEuclideanLin c⟫ := (hT _ _).symm
      _ = ⟪lam ⟨r + (j : ℕ), by have := j.isLt; omega⟩ • colVec V j, V.toEuclideanLin c⟫ := by
            rw [toEuclideanLin_colVec_eq_of_mulVec Sig V _ hV_eig j]
      _ = lam ⟨r + (j : ℕ), by have := j.isLt; omega⟩ * ⟪colVec V j, V.toEuclideanLin c⟫ := by
            rw [inner_smul_left, RCLike.conj_to_real]
  rw [mul_right_cancel₀ (hinner ▸ hj) heig_inner]
  have hjlt := j.isLt
  exact ⟨hlam (Fin.mk_le_mk.mpr (by omega)), hlam (Fin.mk_le_mk.mpr (by omega))⟩

private lemma davisKahanGap_pos_bounds {p r s : ℕ} (hr : r ≤ s) (hs : s < p)
    {lam lamHat : Fin p → ℝ} (hΔ : 0 < davisKahanGap lam lamHat r s hr hs) :
    (∀ h1 : s + 1 < p,
        lamHat ⟨s + 1, h1⟩ ≤ lam ⟨s, hs⟩ - davisKahanGap lam lamHat r s hr hs) ∧
      (∀ h0 : 0 < r,
        lam ⟨r, by omega⟩ + davisKahanGap lam lamHat r s hr hs ≤ lamHat ⟨r - 1, by omega⟩) := by
  set Δ := davisKahanGap lam lamHat r s hr hs
  have hΔ_def := davisKahanGap_def lam lamHat r s hr hs
  change 0 < Δ at hΔ
  change Δ = _ at hΔ_def
  by_cases h0 : 0 < r <;> by_cases h1 : s + 1 < p
  · simp only [h0, h1, ↓reduceDIte] at hΔ_def
    have h1' := (lt_max_iff.mp (hΔ.trans_le (hΔ_def ▸ min_le_left _ _))).resolve_left (lt_irrefl 0)
    have h2' := (lt_max_iff.mp (hΔ.trans_le (hΔ_def ▸ min_le_right _ _))).resolve_left
      (lt_irrefl 0)
    have h1le : Δ ≤ lam ⟨s, hs⟩ - lamHat ⟨s + 1, h1⟩ :=
      (hΔ_def ▸ min_le_left _ _).trans_eq (max_eq_right h1'.le)
    have h2le : Δ ≤ lamHat ⟨r - 1, by omega⟩ - lam ⟨r, by omega⟩ :=
      (hΔ_def ▸ min_le_right _ _).trans_eq (max_eq_right h2'.le)
    exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  · simp only [h0, h1, ↓reduceDIte] at hΔ_def
    have h2' := (lt_max_iff.mp (hΔ.trans_le hΔ_def.le)).resolve_left (lt_irrefl 0)
    have h2le : Δ ≤ lamHat ⟨r - 1, by omega⟩ - lam ⟨r, by omega⟩ :=
      hΔ_def.le.trans_eq (max_eq_right h2'.le)
    exact ⟨fun h1' ↦ (h1 h1').elim, fun _ ↦ by linarith⟩
  · simp only [h0, h1, ↓reduceDIte] at hΔ_def
    have h1' := (lt_max_iff.mp (hΔ.trans_le hΔ_def.le)).resolve_left (lt_irrefl 0)
    have h1le : Δ ≤ lam ⟨s, hs⟩ - lamHat ⟨s + 1, h1⟩ :=
      hΔ_def.le.trans_eq (max_eq_right h1'.le)
    exact ⟨fun _ ↦ by linarith, fun h0' ↦ (h0 h0').elim⟩
  · simp only [h0, h1, ↓reduceDIte] at hΔ_def; linarith

private lemma pointIntervalExteriorGap_of_davisKahanGap
    {p d r s : ℕ} (hr : r ≤ s) (hs : s < p) (hd : d = s - r + 1)
    {Sig Shat : Matrix (Fin p) (Fin p) ℝ} (hSig : Sig.IsSymm) (hShat : Shat.IsSymm)
    {lam lamHat : Fin p → ℝ}
    (hlam : lam = (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hSig)).eigenvalues finrank_euclideanSpace_fin)
    (hlamHat : lamHat = (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hShat)).eigenvalues finrank_euclideanSpace_fin)
    {V Vhat : Matrix (Fin p) (Fin d) ℝ} (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1)
    (hV_eig : ∀ j : Fin d, Sig *ᵥ (fun i ↦ V i j) =
      lam ⟨r + (j : ℕ), by have := j.isLt; omega⟩ • (fun i ↦ V i j))
    (hVhat_eig : ∀ j : Fin d, Shat *ᵥ (fun i ↦ Vhat i j) =
      lamHat ⟨r + (j : ℕ), by have := j.isLt; omega⟩ • (fun i ↦ Vhat i j))
    (hΔ : 0 < davisKahanGap lam lamHat r s hr hs) :
    Module.End.PointIntervalExteriorGap Sig.toEuclideanLin (LinearMap.range V.toEuclideanLin)
      Shat.toEuclideanLin (LinearMap.range Vhat.toEuclideanLin)ᗮ
      (lam ⟨s, hs⟩) (lam ⟨r, by omega⟩) (davisKahanGap lam lamHat r s hr hs) := by
  classical
  have hT : Sig.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hSig)
  have hT_hat : Shat.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hShat)
  have hlam_anti : Antitone lam := hlam ▸ hT.eigenvalues_antitone finrank_euclideanSpace_fin
  have hlamHat_anti : Antitone lamHat :=
    hlamHat ▸ hT_hat.eigenvalues_antitone finrank_euclideanSpace_fin
  refine ⟨pointSpectrumIn_Icc_of_eig hr hs hd hSig hV hlam_anti hV_eig, ?_⟩
  set Δ := davisKahanGap lam lamHat r s hr hs
  obtain ⟨hb1, hb2⟩ := davisKahanGap_pos_bounds hr hs hΔ
  let S : Set ℝ :=
    {ν : ℝ | (∀ h1 : s + 1 < p, lamHat ⟨s + 1, h1⟩ < ν) ∧
      (∀ h0 : 0 < r, ν < lamHat ⟨r - 1, by omega⟩)}
  have hS_compl : Sᶜ ⊆ (Set.Ioo (lam ⟨s, hs⟩ - Δ) (lam ⟨r, by omega⟩ + Δ))ᶜ := by
    intro ν hν
    rw [Set.mem_compl_iff] at hν ⊢
    dsimp [S] at hν
    rw [not_and_or] at hν
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt]
    rcases hν with hν1 | hν2
    · push Not at hν1; obtain ⟨h1, hle⟩ := hν1; exact Or.inl (hle.trans (hb1 h1))
    · push Not at hν2; obtain ⟨h0, hle⟩ := hν2; exact Or.inr ((hb2 h0).trans hle)
  let W := LinearMap.range Vhat.toEuclideanLin
  let φ : Fin d → Fin p := fun j ↦ ⟨r + (j : ℕ), by have := j.isLt; omega⟩
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    Fin.ext (by have := congrArg Fin.val hab; dsimp [φ] at this; omega)
  let J : Set (Fin d) := {j : Fin d | lamHat (φ j) ∈ S}
  let Iall : Set (Fin p) := {i : Fin p | lamHat i ∈ S}
  have hIm : φ '' J = Iall := by
    ext i
    simp only [Set.mem_image, J, Iall, Set.mem_ofPred_eq]
    refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hi ↦ ?_⟩
    have hri : r ≤ (i : ℕ) := by
      by_contra! hir
      have h0 : 0 < r := by omega
      exact (not_le_of_gt (hi.2 h0))
        (hlamHat_anti (Fin.mk_le_mk.mpr (by omega : (i : ℕ) ≤ r - 1)))
    have his : (i : ℕ) ≤ s := by
      by_contra! hsi
      have h1 : s + 1 < p := by have := i.isLt; omega
      exact (not_le_of_gt (hi.1 h1))
        (hlamHat_anti (Fin.mk_le_mk.mpr (by omega : s + 1 ≤ (i : ℕ))))
    refine ⟨⟨(i : ℕ) - r, by omega⟩, ?_, Fin.ext (by dsimp [φ]; omega)⟩
    simpa [φ, show r + ((i : ℕ) - r) = (i : ℕ) by omega] using hi
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin p)) := Submodule.span ℝ (colVec Vhat '' J)
  have hKW : K ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨j, _, rfl⟩
    change colVec Vhat j ∈ LinearMap.range Vhat.toEuclideanLin
    rw [range_toEuclideanLin_eq_span]; exact Submodule.subset_span ⟨j, rfl⟩
  have hKS : K ≤ Module.End.pointSpectralSubspace Shat.toEuclideanLin S := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    refine Module.End.eigenspace_le_pointSpectralSubspace
      (A := (Shat.toEuclideanLin : Module.End ℝ _)) (show lamHat (φ j) ∈ S from hj) ?_
    rw [Module.End.mem_eigenspace_iff]
    exact toEuclideanLin_colVec_eq_of_mulVec Shat Vhat _ hVhat_eig j
  have hlin_J : LinearIndependent ℝ (fun j : J ↦ colVec Vhat j.1) :=
    (orthonormal_colVec hVhat).linearIndependent.comp Subtype.val Subtype.val_injective
  have hfin_K : Module.finrank ℝ K = J.ncard := by
    have hrange : Set.range (fun j : J ↦ colVec Vhat j.1) = colVec Vhat '' J := by ext; simp
    rw [show K = Submodule.span ℝ (Set.range (fun j : J ↦ colVec Vhat j.1)) by rw [hrange],
      finrank_span_eq_card hlin_J, Set.ncard_eq_toFinset_card']
    simp [Set.toFinset_card]
  have hfin_eq : Module.finrank ℝ (Module.End.pointSpectralSubspace Shat.toEuclideanLin S) =
      Module.finrank ℝ K := by
    rw [hT_hat.finrank_pointSpectralSubspace finrank_euclideanSpace_fin S, ← hlamHat, hfin_K]
    change Iall.ncard = J.ncard
    rw [← hIm, Set.ncard_image_of_injective J hφ_inj]
  have hSW : Module.End.pointSpectralSubspace Shat.toEuclideanLin S ≤ W :=
    (Submodule.eq_of_le_of_finrank_le hKS hfin_eq.le).symm ▸ hKW
  have hWperp : Wᗮ ≤ Module.End.pointSpectralSubspace Shat.toEuclideanLin Sᶜ := by
    rw [← hT_hat.orthogonal_pointSpectralSubspace S]
    exact Submodule.orthogonal_le hSW
  exact (Module.End.pointSpectrumIn_pointSpectralSubspace Shat.toEuclideanLin Sᶜ).mono
    hWperp hS_compl

/-- General unitarily-invariant seminorm Davis–Kahan $\sin\Theta$ theorem for
`Submodule.sinThetaMap` (`thm:davis-kahan-sin-theta`, `tex/appendix/technical.tex:518-551`). -/
theorem davisKahan_sinTheta
    {p d r s : ℕ} (hr : r ≤ s) (hs : s < p) (hd : d = s - r + 1)
    {Sig Shat : Matrix (Fin p) (Fin p) ℝ} (hSig : Sig.IsSymm) (hShat : Shat.IsSymm)
    {lam lamHat : Fin p → ℝ}
    (hlam : lam = (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hSig)).eigenvalues finrank_euclideanSpace_fin)
    (hlamHat : lamHat = (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hShat)).eigenvalues finrank_euclideanSpace_fin)
    {V Vhat : Matrix (Fin p) (Fin d) ℝ} (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1)
    (hV_eig : ∀ j : Fin d, Sig *ᵥ (fun i ↦ V i j) =
      lam ⟨r + (j : ℕ), by have := j.isLt; omega⟩ • (fun i ↦ V i j))
    (hVhat_eig : ∀ j : Fin d, Shat *ᵥ (fun i ↦ Vhat i j) =
      lamHat ⟨r + (j : ℕ), by have := j.isLt; omega⟩ • (fun i ↦ Vhat i j))
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin p))) :
    davisKahanGap lam lamHat r s hr hs *
      N ((LinearMap.range V.toEuclideanLin).sinThetaMap
        (LinearMap.range Vhat.toEuclideanLin) :
        EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) ≤
      N (Matrix.toEuclideanCLM (𝕜 := ℝ) (Shat - Sig)) := by
  rcases (davisKahanGap_nonneg lam lamHat r s hr hs).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; exact apply_nonneg N _
  · have hA : ((Matrix.toEuclideanCLM (𝕜 := ℝ) Sig :
        EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
        EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).IsSymmetric := by
      rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hSig)
    have hB : ((Matrix.toEuclideanCLM (𝕜 := ℝ) Shat :
        EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
        EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).IsSymmetric := by
      rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hShat)
    have hU : ∀ x ∈ LinearMap.range V.toEuclideanLin,
        Matrix.toEuclideanCLM (𝕜 := ℝ) Sig x ∈ LinearMap.range V.toEuclideanLin :=
      invariant_range_of_eig Sig V _ hV_eig
    have hW : ∀ x ∈ LinearMap.range Vhat.toEuclideanLin,
        Matrix.toEuclideanCLM (𝕜 := ℝ) Shat x ∈ LinearMap.range Vhat.toEuclideanLin :=
      invariant_range_of_eig Shat Vhat _ hVhat_eig
    have hgap := pointIntervalExteriorGap_of_davisKahanGap hr hs hd hSig hShat hlam hlamHat
      hV hVhat hV_eig hVhat_eig hpos
    have hdk := N.mul_map_starProjection_comp_starProjection_le_map_sub hA hB hU hW hgap
    have hdiff : ((Matrix.toEuclideanCLM (𝕜 := ℝ) Shat :
          EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
          EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) -
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) Sig :
          EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
          EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Shat - Sig) :
          EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) := by
      rw [← ContinuousLinearMap.toLinearMap_sub, map_sub]
    rw [Submodule.sinThetaMap_def]
    rw [hdiff] at hdk
    exact hdk

/-- Davis–Kahan $\sin\Theta$ bound for `sinThetaPaddedMatrix` in an arbitrary unitarily
invariant seminorm (`thm:davis-kahan-sin-theta`, `tex/appendix/technical.tex:518-551`). -/
theorem thm_davis_kahan_sin_theta_seminorm
    {p d r s : ℕ} (hr : r ≤ s) (hs : s < p) (hd : d = s - r + 1)
    {Sig Shat : Matrix (Fin p) (Fin p) ℝ} (hSig : Sig.IsSymm) (hShat : Shat.IsSymm)
    {lam lamHat : Fin p → ℝ}
    (hlam : lam = (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hSig)).eigenvalues finrank_euclideanSpace_fin)
    (hlamHat : lamHat = (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hShat)).eigenvalues finrank_euclideanSpace_fin)
    {V Vhat : Matrix (Fin p) (Fin d) ℝ} (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1)
    (hV_eig : ∀ j : Fin d, Sig *ᵥ (fun i ↦ V i j) =
      lam ⟨r + (j : ℕ), by have := j.isLt; omega⟩ • (fun i ↦ V i j))
    (hVhat_eig : ∀ j : Fin d, Shat *ᵥ (fun i ↦ Vhat i j) =
      lamHat ⟨r + (j : ℕ), by have := j.isLt; omega⟩ • (fun i ↦ Vhat i j))
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin p))) :
    davisKahanGap lam lamHat r s hr hs *
      N (Matrix.toEuclideanCLM (𝕜 := ℝ) (sinThetaPaddedMatrix V Vhat)) ≤
      N (Matrix.toEuclideanCLM (𝕜 := ℝ) (Shat - Sig)) := by
  have hSV : ((Matrix.toEuclideanCLM (𝕜 := ℝ) (sinThetaPaddedMatrix V Vhat) :
        EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
        EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).singularValues =
      ((LinearMap.range V.toEuclideanLin).sinThetaMap
        (LinearMap.range Vhat.toEuclideanLin) :
        EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).singularValues := by
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      singularValues_sinThetaPaddedMatrix hV hVhat, sinThetaMap_principalSines hV hVhat]
  rw [N.map_eq_of_singularValues_eq hSV]
  exact davisKahan_sinTheta hr hs hd hSig hShat hlam hlamHat hV hVhat hV_eig hVhat_eig N

/-- Davis–Kahan $\sin\Theta$ theorem for any symmetric gauge `g : Seminorm ℝ (Fin p → ℝ)`
(`thm:davis-kahan-sin-theta`, `tex/appendix/technical.tex:518-551`). -/
theorem thm_davis_kahan_sin_theta
    {p d r s : ℕ} (hr : r ≤ s) (hs : s < p) (hd : d = s - r + 1)
    {Sig Shat : Matrix (Fin p) (Fin p) ℝ} (hSig : Sig.IsSymm) (hShat : Shat.IsSymm)
    {lam lamHat : Fin p → ℝ}
    (hlam : lam = (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hSig)).eigenvalues finrank_euclideanSpace_fin)
    (hlamHat : lamHat = (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hShat)).eigenvalues finrank_euclideanSpace_fin)
    {V Vhat : Matrix (Fin p) (Fin d) ℝ} (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1)
    (hV_eig : ∀ j : Fin d, Sig *ᵥ (fun i ↦ V i j) =
      lam ⟨r + (j : ℕ), by have := j.isLt; omega⟩ • (fun i ↦ V i j))
    (hVhat_eig : ∀ j : Fin d, Shat *ᵥ (fun i ↦ Vhat i j) =
      lamHat ⟨r + (j : ℕ), by have := j.isLt; omega⟩ • (fun i ↦ Vhat i j))
    (g : Seminorm ℝ (Fin p → ℝ)) (hg : g.IsSymmetricGauge) :
    davisKahanGap lam lamHat r s hr hs *
      g (fun i : Fin p ↦
        if (i : ℕ) < d then
          Real.sin (Real.arccos ((Vhatᵀ * V).toEuclideanLin.singularValues i))
        else 0) ≤
      g (fun i : Fin p ↦ (Shat - Sig).toEuclideanLin.singularValues i) := by
  let N := TauCeti.UnitarilyInvariantSeminorm.ofIsSymmetricGauge
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin p)) (F := EuclideanSpace ℝ (Fin p)) g hg
  have hdk := thm_davis_kahan_sin_theta_seminorm hr hs hd hSig hShat hlam hlamHat
    hV hVhat hV_eig hVhat_eig N
  simp only [N, TauCeti.UnitarilyInvariantSeminorm.ofIsSymmetricGauge_apply,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] at hdk
  let diagVals : Fin p → ℝ := fun i ↦
    if (i : ℕ) < d then
      Real.sin (Real.arccos ((Vhatᵀ * V).toEuclideanLin.singularValues i))
    else 0
  have hdp : d ≤ p := fin_le_of_transpose_mul_eq_one hV
  have hPad : (fun k : Fin p ↦ (sinThetaPaddedMatrix V Vhat).toEuclideanLin.singularValues k) =
      diagVals ∘ sinThetaRevPad p d hdp :=
    funext (singularValues_sinThetaPaddedMatrix_eq hV hVhat)
  rw [hPad, hg.map_comp_perm (sinThetaRevPad p d hdp) diagVals] at hdk
  exact hdk

section DavisKahanOpNorm

open scoped Matrix.Norms.L2Operator

/-- Operator-norm Davis–Kahan $\sin\Theta$ bound on `sinThetaMatrix V Vhat`
(`thm:davis-kahan-sin-theta`, `tex/appendix/technical.tex:518-551`). -/
theorem thm_davis_kahan_sin_theta_opNorm
    {p d r s : ℕ} (hr : r ≤ s) (hs : s < p) (hd : d = s - r + 1)
    {Sig Shat : Matrix (Fin p) (Fin p) ℝ} (hSig : Sig.IsSymm) (hShat : Shat.IsSymm)
    {lam lamHat : Fin p → ℝ}
    (hlam : lam = (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hSig)).eigenvalues finrank_euclideanSpace_fin)
    (hlamHat : lamHat = (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hShat)).eigenvalues finrank_euclideanSpace_fin)
    {V Vhat : Matrix (Fin p) (Fin d) ℝ} (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1)
    (hV_eig : ∀ j : Fin d, Sig *ᵥ (fun i ↦ V i j) =
      lam ⟨r + (j : ℕ), by have := j.isLt; omega⟩ • (fun i ↦ V i j))
    (hVhat_eig : ∀ j : Fin d, Shat *ᵥ (fun i ↦ Vhat i j) =
      lamHat ⟨r + (j : ℕ), by have := j.isLt; omega⟩ • (fun i ↦ Vhat i j)) :
    davisKahanGap lam lamHat r s hr hs * ‖sinThetaMatrix V Vhat‖ ≤ ‖Shat - Sig‖ := by
  let N := TauCeti.UnitarilyInvariantSeminorm.opNorm ℝ
    (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin p))
  have hdk := thm_davis_kahan_sin_theta_seminorm hr hs hd hSig hShat hlam hlamHat
    hV hVhat hV_eig hVhat_eig N
  have hdp : d ≤ p := by omega
  have hnorm_mat : ‖sinThetaMatrix V Vhat‖ = ‖sinThetaPaddedMatrix V Vhat‖ := by
    rw [sinThetaMatrix_def, sinThetaPaddedMatrix_def, Matrix.l2_opNorm_diagonal,
      Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      have hle := norm_le_pi_norm (fun i : Fin p ↦ if (i : ℕ) < d then
          Real.sin (Real.arccos ((Vhatᵀ * V).toEuclideanLin.singularValues i))
        else 0) ⟨(j : ℕ), lt_of_lt_of_le j.isLt hdp⟩
      simpa [j.isLt] using hle
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      by_cases hi : (i : ℕ) < d
      · have hle := norm_le_pi_norm (fun j : Fin d ↦
          Real.sin (Real.arccos ((Vhatᵀ * V).toEuclideanLin.singularValues j))) ⟨(i : ℕ), hi⟩
        simpa [hi] using hle
      · simp [hi]
  have hpad_eq :
      N (Matrix.toEuclideanCLM (𝕜 := ℝ) (sinThetaPaddedMatrix V Vhat)) =
        ‖sinThetaPaddedMatrix V Vhat‖ := by
    rw [TauCeti.UnitarilyInvariantSeminorm.opNorm_apply,
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact (Matrix.l2_opNorm_def (sinThetaPaddedMatrix V Vhat)).symm
  have hdiff_eq :
      N (Matrix.toEuclideanCLM (𝕜 := ℝ) (Shat - Sig)) = ‖Shat - Sig‖ := by
    rw [TauCeti.UnitarilyInvariantSeminorm.opNorm_apply,
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact (Matrix.l2_opNorm_def (Shat - Sig)).symm
  rw [hnorm_mat, ← hpad_eq, ← hdiff_eq]
  exact hdk

end DavisKahanOpNorm

section DavisKahanFrobenius

open scoped Matrix.Norms.Frobenius

/-- Frobenius-norm Davis–Kahan $\sin\Theta$ bound on `sinThetaMatrix V Vhat`
(`thm:davis-kahan-sin-theta`, `tex/appendix/technical.tex:518-551`). -/
theorem thm_davis_kahan_sin_theta_frobenius
    {p d r s : ℕ} (hr : r ≤ s) (hs : s < p) (hd : d = s - r + 1)
    {Sig Shat : Matrix (Fin p) (Fin p) ℝ} (hSig : Sig.IsSymm) (hShat : Shat.IsSymm)
    {lam lamHat : Fin p → ℝ}
    (hlam : lam = (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hSig)).eigenvalues finrank_euclideanSpace_fin)
    (hlamHat : lamHat = (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hShat)).eigenvalues finrank_euclideanSpace_fin)
    {V Vhat : Matrix (Fin p) (Fin d) ℝ} (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1)
    (hV_eig : ∀ j : Fin d, Sig *ᵥ (fun i ↦ V i j) =
      lam ⟨r + (j : ℕ), by have := j.isLt; omega⟩ • (fun i ↦ V i j))
    (hVhat_eig : ∀ j : Fin d, Shat *ᵥ (fun i ↦ Vhat i j) =
      lamHat ⟨r + (j : ℕ), by have := j.isLt; omega⟩ • (fun i ↦ Vhat i j)) :
    davisKahanGap lam lamHat r s hr hs * ‖sinThetaMatrix V Vhat‖ ≤ ‖Shat - Sig‖ := by
  let N := TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
    (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin p))
  have hdk := thm_davis_kahan_sin_theta_seminorm hr hs hd hSig hShat hlam hlamHat
    hV hVhat hV_eig hVhat_eig N
  have hdp : d ≤ p := by omega
  have hfrob_eq : ∀ A : Matrix (Fin p) (Fin p) ℝ,
      N (Matrix.toEuclideanCLM (𝕜 := ℝ) A) = ‖A‖ := by
    intro A
    let b := EuclideanSpace.basisFun (Fin p) ℝ
    have htoMat : A.toEuclideanLin.toMatrix b.toBasis b.toBasis = A := by
      ext i j
      simp [LinearMap.toMatrix_apply, Matrix.toLpLin_apply, b]
    have h := LinearMap.frobenius_norm_toMatrix A.toEuclideanLin b b
    rw [htoMat] at h
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact h.symm
  have hnorm_mat : ‖sinThetaMatrix V Vhat‖ = ‖sinThetaPaddedMatrix V Vhat‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
      Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
      sinThetaMatrix_def, sinThetaPaddedMatrix_def, Matrix.diagonal_transpose,
      Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Matrix.trace_diagonal]
    refine Fintype.sum_of_injective (Fin.castLE hdp) (Fin.castLE_injective hdp) _ _
      (fun i hi ↦ ?_) (fun j ↦ ?_)
    · have hnot : ¬ (i : ℕ) < d := fun h ↦ hi ⟨⟨i, h⟩, Fin.ext rfl⟩
      simp [hnot]
    · simp only [Fin.val_castLE, j.isLt, ↓reduceIte, ← pow_two]
  rw [hnorm_mat, ← hfrob_eq (sinThetaPaddedMatrix V Vhat), ← hfrob_eq (Shat - Sig)]
  exact hdk

end DavisKahanFrobenius

end Papers.arxiv_2609_30957
