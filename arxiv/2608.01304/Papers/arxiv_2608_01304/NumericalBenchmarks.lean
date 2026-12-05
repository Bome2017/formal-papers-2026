module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Liu and Jianliang Qian, "High-order
   WENO-based semi-implicit Newton-type fast sweeping methods for static Hamilton-Jacobi equations",
   arXiv:2608.01304 (v1), https://arxiv.org/abs/2608.01304. Dedicated to the public domain
   (2026) under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md. -/
public import PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.Weights
public import PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.Weno5
public import PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.Weno7
public import PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.Weno9
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2608_01304.LineNewtonJacobian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-Dimensional Line-Wise Newton Sweeping and Analytical Benchmark Verification
Formalization of Section 4 (`\label{numer}`, lines 555–1625) of Yuan Liu and Jianliang Qian,
*High-order WENO-based semi-implicit Newton-type fast sweeping methods for static Hamilton-Jacobi
equations* (`arXiv:2608.01304v1`), covering the three-dimensional generalized Eikonal Hamiltonian,
the three-dimensional $i$-line Newton-type fast sweeping solver and its four-direction $(k, j)$
sweep complexity, and analytical verification of all eight Section 4 benchmark configurations on
`EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`.
## Main declarations
* **3D Eikonal & Newton sweep**: `generalizedEikonal3D`, `generalizedEikonalHam_fin_three_eq`,
  `abs_generalizedEikonal3D_sub_le_{u,v,w}`, `generalizedEikonal3DDerivU`,
  `hasDerivAt_generalizedEikonal3D_u`, `abs_generalizedEikonal3DDerivU_le`,
  `abs_generalizedEikonal3DDerivU_lt_lfViscosityParam`, `regEikonal3DDerivU`,
  `abs_regEikonal3DDerivU_le`, `lfNumHam3D`, `lfNumHam3D_consistent`, `lineJacobian3DDiag`,
  `lineNewtonJacobian3D`, `lineNewtonStep3D`, `alphaYZ_div_le_rowDomMargin_lineNewtonJacobian3D`,
  `isStrictlyRowDiagDominant_lineNewtonJacobian3D`, `thomasPivots_pos_lineNewtonJacobian3D`,
  `norm_lineNewtonStep3D_sub_le`, `sweep3D_thomasFlopCount_le`.
* **Isotropic 2D benchmarks**: `ex1ExactSol`, `ex1WaveSpeed`, `contDiff_ex1ExactSol`,
  `gradient_ex1ExactSol`, `isClassicalStaticHJSolutionOn_ex1_punctured`,
  `isClassicalStaticHJSolutionOn_ex1_Ioo_diff_zero`,
  `ex1ExactSol_hjWeno{5,7,9}LinearDerivLeft_isBigO`, `ex2ExactSol`, `differentiableAt_ex2ExactSol`,
  `gradient_ex2ExactSol`, `norm_gradient_ex2ExactSol`,
  `isClassicalStaticHJSolutionOn_ex2_isotropic`, `isClassicalStaticHJSolutionOn_ex2_generalized`,
  `ex3ExactSol`, `ex3WaveSpeed`, `isClassicalStaticHJSolutionOn_ex3`,
  `ex3ExactSol_hjWeno{5,7,9}PartialLeft_exact`.
* **Anisotropic & 3D benchmarks**: `ex{4,5,6}Vel`, `ex{4,5,6}ExactSol`, `ex{4,5,6}WaveSpeed`,
  `isClassicalStaticHJSolutionOn_ex{4,5,6}`, `ex7Vel`, `ex7WaveSpeed`, `reflectHalfX`,
  `ex7WaveSpeed_mem_Icc`, `norm_ex7Vel_lt_ex7WaveSpeed`, `ex7WaveSpeed_reflectHalfX`,
  `gradient_of_symmetric_reflectHalfX`, `ex7_generalizedEikonal2D_reflectHalfX_invariant`,
  `ex7_lfViscosity_bounds`, `ex8Vel`, `ex8GaussianWaveSpeed`, `contDiff_ex8GaussianWaveSpeed`,
  `ex8GaussianWaveSpeed_mem_Icc`, `norm_ex8Vel_lt_ex8GaussianWaveSpeed`,
  `isStrictlyRowDiagDominant_ex8_lineNewtonJacobian3D`.
## Source correspondence
`report_staticHJ_arxiv.tex` (Section 4, `\label{numer}`):
* Lines 1202–1207 (3D $i$-line Newton solver and 4-direction $(k, j)$ sweep):
  `Papers.arxiv_2608_01304.generalizedEikonal3D`,
  `Papers.arxiv_2608_01304.generalizedEikonalHam_fin_three_eq`,
  `Papers.arxiv_2608_01304.generalizedEikonal3DDerivU`,
  `Papers.arxiv_2608_01304.regEikonal3DDerivU`, `Papers.arxiv_2608_01304.lfNumHam3D`,
  `Papers.arxiv_2608_01304.lineNewtonJacobian3D`, `Papers.arxiv_2608_01304.lineNewtonStep3D`,
  `Papers.arxiv_2608_01304.isStrictlyRowDiagDominant_lineNewtonJacobian3D`,
  `Papers.arxiv_2608_01304.sweep3D_thomasFlopCount_le`.
* `\label{2d_static_eikonal_1}`, `\label{eq10}` (lines 564–572):
  `Papers.arxiv_2608_01304.ex1ExactSol`, `Papers.arxiv_2608_01304.ex1WaveSpeed`,
  `Papers.arxiv_2608_01304.isClassicalStaticHJSolutionOn_ex1_punctured`,
  `Papers.arxiv_2608_01304.ex1ExactSol_hjWeno5LinearDerivLeft_isBigO`,
  `Papers.arxiv_2608_01304.ex1ExactSol_hjWeno7LinearDerivLeft_isBigO`,
  `Papers.arxiv_2608_01304.ex1ExactSol_hjWeno9LinearDerivLeft_isBigO`.
* `\label{2d_static_eikonal_2}`, `\label{ex2_1}` (lines 739–746):
  `Papers.arxiv_2608_01304.ex2ExactSol`,
  `Papers.arxiv_2608_01304.isClassicalStaticHJSolutionOn_ex2_isotropic`,
  `Papers.arxiv_2608_01304.isClassicalStaticHJSolutionOn_ex2_generalized`.
* `\label{2d_static_eikonal_4}` (lines 846–855): `Papers.arxiv_2608_01304.ex3ExactSol`,
  `ex3WaveSpeed`, `isClassicalStaticHJSolutionOn_ex3`,
  `Papers.arxiv_2608_01304.ex3ExactSol_hjWeno5PartialLeft_exact`,
  `Papers.arxiv_2608_01304.ex3ExactSol_hjWeno7PartialLeft_exact`,
  `Papers.arxiv_2608_01304.ex3ExactSol_hjWeno9PartialLeft_exact`.
* `\label{2d_static_eikonal_3}` (lines 945–952): `Papers.arxiv_2608_01304.ex4Vel`,
  `Papers.arxiv_2608_01304.ex4ExactSol`, `Papers.arxiv_2608_01304.ex4WaveSpeed`,
  `Papers.arxiv_2608_01304.isClassicalStaticHJSolutionOn_ex4`.
* `\label{2d_static_eikonal_3_case3}`, `\label{FFF}` (lines 1038–1055):
  `Papers.arxiv_2608_01304.ex5Vel`, `Papers.arxiv_2608_01304.ex5ExactSol`,
  `ex5WaveSpeed`, `isClassicalStaticHJSolutionOn_ex5`.
* `\label{3d_static_eikonal_7}` (lines 1191–1200): `Papers.arxiv_2608_01304.ex6Vel`,
  `Papers.arxiv_2608_01304.ex6ExactSol`, `Papers.arxiv_2608_01304.ex6WaveSpeed`,
  `Papers.arxiv_2608_01304.isClassicalStaticHJSolutionOn_ex6`.
* `\label{2d_static_eikonal_6}`, `\label{ex6_F}` (lines 1378–1391):
  `Papers.arxiv_2608_01304.ex7Vel`, `Papers.arxiv_2608_01304.ex7WaveSpeed`,
  `Papers.arxiv_2608_01304.reflectHalfX`,
  `Papers.arxiv_2608_01304.ex7_generalizedEikonal2D_reflectHalfX_invariant`,
  `Papers.arxiv_2608_01304.ex7_lfViscosity_bounds`.
* `\label{3d_application_example}`, `\label{3d_application}` (lines 1441–1449):
  `Papers.arxiv_2608_01304.ex8Vel`, `Papers.arxiv_2608_01304.ex8GaussianWaveSpeed`,
  `Papers.arxiv_2608_01304.norm_ex8Vel_lt_ex8GaussianWaveSpeed`,
  `Papers.arxiv_2608_01304.isStrictlyRowDiagDominant_ex8_lineNewtonJacobian3D`.
-/

@[expose] public section

open Filter Set
open scoped Asymptotics Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2608_01304

/-! ### Private Coordinate Calculus and Trigonometric Helpers -/
section PrivateHelpers
private lemma hasFDerivAt_coord {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).hasFDerivAt
private lemma contDiff_coord {d : ℕ} {n : WithTop ℕ∞} (i : Fin d) :
    ContDiff ℝ n (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).contDiff
private lemma euclidean_eq_sum_single {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, z i • EuclideanSpace.single i (1 : ℝ) = z := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]
private lemma hasGradientAt_of_hasFDerivAt_euclidean {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {g : Fin d → ℝ}
    (hf : HasFDerivAt f L x) (hg : ∀ i : Fin d, L (EuclideanSpace.single i 1) = g i) :
    HasGradientAt f (WithLp.toLp 2 g) x := by
  rw [hasGradientAt_iff_hasFDerivAt]; refine hf.congr_fderiv ?_; ext z
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  nth_rw 1 [← euclidean_eq_sum_single z]; rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hg i, smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm]
private lemma deriv_slice_eq_gradient_apply {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (k : Fin d) :
    deriv (fun t : ℝ ↦ f (x + EuclideanSpace.single k t)) 0 = ∇ f x k := by
  let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • EuclideanSpace.single k (1 : ℝ)
  have hφ_eq : ∀ t : ℝ, x + EuclideanSpace.single k t = φ t := fun t ↦ by
    ext i; simp [φ, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  have hφ_deriv : HasDerivAt φ (EuclideanSpace.single k (1 : ℝ)) 0 := by
    simpa [φ, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add x
  have h0 : φ 0 = x := by simp [φ]
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (φ t)) (⟪∇ f x, EuclideanSpace.single k (1 : ℝ)⟫_ℝ) 0 := by
    have hfd : HasFDerivAt f (fderiv ℝ f x) (φ 0) := by rw [h0]; exact hf.hasFDerivAt
    simpa [Function.comp_def, ← inner_gradient_left] using hfd.comp_hasDerivAt 0 hφ_deriv
  simp_rw [hφ_eq]; rw [hcomp.deriv, EuclideanSpace.inner_single_right]; simp
private lemma sin_pos_of_mem_Ioc_zero_one {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : 0 < Real.sin t :=
  Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_lt (by linarith [Real.pi_gt_three]))
private lemma cos_pos_of_mem_Icc_zero_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < Real.cos t :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_gt_three]⟩
private lemma sin_lt_one_of_mem_Icc_zero_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.sin t < 1 := by
  have hpi : t < Real.pi / 2 := by linarith [ht.2, Real.pi_gt_three]
  exact (Real.sin_pi_div_two ▸ Real.strictMonoOn_sin
    ⟨by linarith [ht.1, Real.pi_pos], hpi.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hpi)
private lemma abs_sqrt_sq_add_sub_le_3d (a₁ a₂ b c : ℝ) :
    |√(a₁ ^ 2 + b ^ 2 + c ^ 2) - √(a₂ ^ 2 + b ^ 2 + c ^ 2)| ≤ |a₁ - a₂| := by
  let r : ℝ := √(b ^ 2 + c ^ 2)
  have hr : r ^ 2 = b ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hsq : ∀ x y : ℝ, √(x ^ 2 + r ^ 2) ≤ √(y ^ 2 + r ^ 2) + |x - y| := by
    intro x y
    have hy : |y| ≤ √(y ^ 2 + r ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
    have hx : x ^ 2 ≤ (|y| + |x - y|) ^ 2 := by
      have htri : |x| ≤ |y| + |x - y| := by simpa [sub_add_cancel] using abs_add_le y (x - y)
      calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        _ ≤ (|y| + |x - y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) htri 2
    have hbd : x ^ 2 + r ^ 2 ≤ (√(y ^ 2 + r ^ 2) + |x - y|) ^ 2 := by
      have hsr : √(y ^ 2 + r ^ 2) ^ 2 = y ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
      calc x ^ 2 + r ^ 2 ≤ (|y| + |x - y|) ^ 2 + r ^ 2 := by linarith
        _ = y ^ 2 + r ^ 2 + 2 * |y| * |x - y| + |x - y| ^ 2 := by rw [← sq_abs y]; ring
        _ ≤ y ^ 2 + r ^ 2 + 2 * √(y ^ 2 + r ^ 2) * |x - y| + |x - y| ^ 2 := by
            nlinarith [hy, abs_nonneg (x - y)]
        _ = √(y ^ 2 + r ^ 2) ^ 2 + 2 * √(y ^ 2 + r ^ 2) * |x - y| + |x - y| ^ 2 := by rw [hsr]
        _ = (√(y ^ 2 + r ^ 2) + |x - y|) ^ 2 := by ring
    calc √(x ^ 2 + r ^ 2) ≤ √((√(y ^ 2 + r ^ 2) + |x - y|) ^ 2) := Real.sqrt_le_sqrt hbd
      _ = √(y ^ 2 + r ^ 2) + |x - y| :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  have h1 : a₁ ^ 2 + b ^ 2 + c ^ 2 = a₁ ^ 2 + r ^ 2 := by
    have : r ^ 2 = b ^ 2 + c ^ 2 := hr; linarith
  have h2 : a₂ ^ 2 + b ^ 2 + c ^ 2 = a₂ ^ 2 + r ^ 2 := by
    have : r ^ 2 = b ^ 2 + c ^ 2 := hr; linarith
  rw [h1, h2]
  exact abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr (hsq a₁ a₂),
     sub_le_iff_le_add'.mpr (by rw [abs_sub_comm]; exact hsq a₂ a₁)⟩
end PrivateHelpers

/-! ### 1. 3D Generalized Eikonal Hamiltonian and $i$-Line Newton Sweeping Solver -/
section ThreeDLineNewton
/-- Three-dimensional generalized Eikonal Hamiltonian in gradient coordinates $(u, v, w)$:
$H(u, v, w) = \sqrt{u^2 + v^2 + w^2} - |1 - v_1 u - v_2 v - v_3 w| / F_{\mathrm{val}}$. -/
noncomputable def generalizedEikonal3D (v1 v2 v3 Fval u v w : ℝ) : ℝ :=
  √(u ^ 2 + v ^ 2 + w ^ 2) - |1 - v1 * u - v2 * v - v3 * w| / Fval
@[simp, grind =] lemma generalizedEikonal3D_apply (v1 v2 v3 Fval u v w : ℝ) :
    generalizedEikonal3D v1 v2 v3 Fval u v w =
      √(u ^ 2 + v ^ 2 + w ^ 2) - |1 - v1 * u - v2 * v - v3 * w| / Fval := rfl
/-- Coordinate symmetry of `generalizedEikonal3D` under swapping $(u, v)$ and $(v_1, v_2)$. -/
theorem generalizedEikonal3D_swap_uv (v1 v2 v3 Fval u v w : ℝ) :
    generalizedEikonal3D v1 v2 v3 Fval u v w = generalizedEikonal3D v2 v1 v3 Fval v u w := by
  simp only [generalizedEikonal3D_apply]
  rw [show u ^ 2 + v ^ 2 + w ^ 2 = v ^ 2 + u ^ 2 + w ^ 2 by ring,
    show 1 - v1 * u - v2 * v - v3 * w = 1 - v2 * v - v1 * u - v3 * w by ring]
/-- Coordinate symmetry of `generalizedEikonal3D` under swapping $(u, w)$ and $(v_1, v_3)$. -/
theorem generalizedEikonal3D_swap_uw (v1 v2 v3 Fval u v w : ℝ) :
    generalizedEikonal3D v1 v2 v3 Fval u v w = generalizedEikonal3D v3 v2 v1 Fval w v u := by
  simp only [generalizedEikonal3D_apply]
  rw [show u ^ 2 + v ^ 2 + w ^ 2 = w ^ 2 + v ^ 2 + u ^ 2 by ring,
    show 1 - v1 * u - v2 * v - v3 * w = 1 - v3 * w - v2 * v - v1 * u by ring]
/-- Exact equivalence between `generalizedEikonalHam` on `EuclideanSpace ℝ (Fin 3)` and
`generalizedEikonal3D` in gradient coordinates $(p_0, p_1, p_2)$. -/
theorem generalizedEikonalHam_fin_three_eq
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 3) → ℝ) (x p : EuclideanSpace ℝ (Fin 3)) :
    generalizedEikonalHam v F x p =
      generalizedEikonal3D (v x 0) (v x 1) (v x 2) (F x) (p 0) (p 1) (p 2) := by
  rw [generalizedEikonalHam_apply, generalizedEikonal3D_apply]
  have hnorm : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
  have hinner : ⟪v x, p⟫_ℝ = v x 0 * p 0 + v x 1 * p 1 + v x 2 * p 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hnorm, hinner]; ring_nf
/-- Unconditional global Lipschitz bound in $u$ for `generalizedEikonal3D` whenever
$0 < F_{\mathrm{val}}$. -/
theorem abs_generalizedEikonal3D_sub_le_u {v1 v2 v3 Fval u₁ u₂ v w : ℝ} (hF : 0 < Fval) :
    |generalizedEikonal3D v1 v2 v3 Fval u₁ v w - generalizedEikonal3D v1 v2 v3 Fval u₂ v w| ≤
      (1 + |v1 / Fval|) * |u₁ - u₂| := by
  simp only [generalizedEikonal3D_apply]; rw [abs_div, abs_of_pos hF]
  have h1 : |√(u₁ ^ 2 + v ^ 2 + w ^ 2) - √(u₂ ^ 2 + v ^ 2 + w ^ 2)| ≤ |u₁ - u₂| :=
    abs_sqrt_sq_add_sub_le_3d u₁ u₂ v w
  have h2 : |(|1 - v1 * u₁ - v2 * v - v3 * w| / Fval -
      |1 - v1 * u₂ - v2 * v - v3 * w| / Fval)| ≤ (|v1| / Fval) * |u₁ - u₂| := by
    rw [← sub_div, abs_div, abs_of_pos hF]
    have hnum : |(|1 - v1 * u₁ - v2 * v - v3 * w| - |1 - v1 * u₂ - v2 * v - v3 * w|)| ≤
        |v1| * |u₁ - u₂| := by
      calc |(|1 - v1 * u₁ - v2 * v - v3 * w| - |1 - v1 * u₂ - v2 * v - v3 * w|)|
          ≤ |(1 - v1 * u₁ - v2 * v - v3 * w) - (1 - v1 * u₂ - v2 * v - v3 * w)| :=
            abs_abs_sub_abs_le_abs_sub _ _
        _ = |v1 * (u₂ - u₁)| := by ring_nf
        _ = |v1| * |u₁ - u₂| := by rw [abs_mul, abs_sub_comm]
    calc |(|1 - v1 * u₁ - v2 * v - v3 * w| - |1 - v1 * u₂ - v2 * v - v3 * w|)| / Fval
        ≤ (|v1| * |u₁ - u₂|) / Fval := div_le_div_of_nonneg_right hnum hF.le
      _ = (|v1| / Fval) * |u₁ - u₂| := by ring
  calc |(√(u₁ ^ 2 + v ^ 2 + w ^ 2) - |1 - v1 * u₁ - v2 * v - v3 * w| / Fval) -
          (√(u₂ ^ 2 + v ^ 2 + w ^ 2) - |1 - v1 * u₂ - v2 * v - v3 * w| / Fval)|
      = |(√(u₁ ^ 2 + v ^ 2 + w ^ 2) - √(u₂ ^ 2 + v ^ 2 + w ^ 2)) -
          (|1 - v1 * u₁ - v2 * v - v3 * w| / Fval -
            |1 - v1 * u₂ - v2 * v - v3 * w| / Fval)| := by ring_nf
    _ ≤ |√(u₁ ^ 2 + v ^ 2 + w ^ 2) - √(u₂ ^ 2 + v ^ 2 + w ^ 2)| +
          |(|1 - v1 * u₁ - v2 * v - v3 * w| / Fval -
            |1 - v1 * u₂ - v2 * v - v3 * w| / Fval)| := abs_sub _ _
    _ ≤ |u₁ - u₂| + (|v1| / Fval) * |u₁ - u₂| := add_le_add h1 h2
    _ = (1 + |v1| / Fval) * |u₁ - u₂| := by ring
/-- Unconditional global Lipschitz bound in $v$ for `generalizedEikonal3D` whenever
$0 < F_{\mathrm{val}}$. -/
theorem abs_generalizedEikonal3D_sub_le_v {v1 v2 v3 Fval u v₁ v₂ w : ℝ} (hF : 0 < Fval) :
    |generalizedEikonal3D v1 v2 v3 Fval u v₁ w - generalizedEikonal3D v1 v2 v3 Fval u v₂ w| ≤
      (1 + |v2 / Fval|) * |v₁ - v₂| := by
  rw [generalizedEikonal3D_swap_uv v1 v2 v3 Fval u v₁ w,
    generalizedEikonal3D_swap_uv v1 v2 v3 Fval u v₂ w]
  exact abs_generalizedEikonal3D_sub_le_u hF
/-- Unconditional global Lipschitz bound in $w$ for `generalizedEikonal3D` whenever
$0 < F_{\mathrm{val}}$. -/
theorem abs_generalizedEikonal3D_sub_le_w {v1 v2 v3 Fval u v w₁ w₂ : ℝ} (hF : 0 < Fval) :
    |generalizedEikonal3D v1 v2 v3 Fval u v w₁ - generalizedEikonal3D v1 v2 v3 Fval u v w₂| ≤
      (1 + |v3 / Fval|) * |w₁ - w₂| := by
  rw [generalizedEikonal3D_swap_uw v1 v2 v3 Fval u v w₁,
    generalizedEikonal3D_swap_uw v1 v2 v3 Fval u v w₂]
  exact abs_generalizedEikonal3D_sub_le_u hF
/-- Smooth-locus $u$-partial derivative $\partial H / \partial u$ of the 3D generalized Eikonal
Hamiltonian: $u / \sqrt{u^2 + v^2 + w^2} + (v_1 / F_{\mathrm{val}})\,\mathrm{sgn}(1 - v_1 u -
v_2 v - v_3 w)$. -/
noncomputable def generalizedEikonal3DDerivU (v1 v2 v3 Fval u v w : ℝ) : ℝ :=
  u / √(u ^ 2 + v ^ 2 + w ^ 2) + (v1 / Fval) * realSign (1 - v1 * u - v2 * v - v3 * w)
@[simp, grind =] lemma generalizedEikonal3DDerivU_apply (v1 v2 v3 Fval u v w : ℝ) :
    generalizedEikonal3DDerivU v1 v2 v3 Fval u v w =
      u / √(u ^ 2 + v ^ 2 + w ^ 2) + (v1 / Fval) * realSign (1 - v1 * u - v2 * v - v3 * w) := rfl
private lemma hasDerivAt_abs_affine3_div (a b Fval u : ℝ) (hlin : a - b * u ≠ 0) (hF : Fval ≠ 0) :
    HasDerivAt (fun t ↦ |a - b * t| / Fval) (-(b / Fval) * realSign (a - b * u)) u := by
  let lin : ℝ → ℝ := fun t ↦ a - b * t
  have hlinDeriv : HasDerivAt lin (-b) u := by
    simpa [lin] using ((hasDerivAt_id' u).const_mul b).const_sub a
  have hFconst : HasDerivAt (fun _ : ℝ ↦ Fval) 0 u := hasDerivAt_const u Fval
  rcases hlin.lt_or_gt with hneg | hpos
  · have hev : (fun t ↦ |a - b * t| / Fval) =ᶠ[nhds u] fun t ↦ (-lin t) / Fval := by
      filter_upwards [hlinDeriv.continuousAt.tendsto.eventually (gt_mem_nhds hneg)] with t ht
      rw [abs_of_neg ht]
    have hq : HasDerivAt (fun t ↦ (-lin t) / Fval) ((b * Fval - (-lin u) * 0) / Fval ^ 2) u :=
      (by simpa using hlinDeriv.fun_neg : HasDerivAt (fun t ↦ -lin t) b u).div hFconst hF
    refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [realSign_of_neg hneg]; field_simp [hF]; ring
  · have hev : (fun t ↦ |a - b * t| / Fval) =ᶠ[nhds u] fun t ↦ lin t / Fval := by
      filter_upwards [hlinDeriv.continuousAt.tendsto.eventually (lt_mem_nhds hpos)] with t ht
      rw [abs_of_pos ht]
    have hq : HasDerivAt (fun t ↦ lin t / Fval) (((-b) * Fval - lin u * 0) / Fval ^ 2) u :=
      hlinDeriv.div hFconst hF
    refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [realSign_of_pos hpos]; field_simp [hF]; ring
/-- On the smooth locus where $u^2 + v^2 + w^2 > 0$, $1 - v_1 u - v_2 v - v_3 w \neq 0$, and
$F_{\mathrm{val}} \neq 0$, the partial derivative of `generalizedEikonal3D` with respect to $u$
exists and equals `generalizedEikonal3DDerivU`. -/
theorem hasDerivAt_generalizedEikonal3D_u {v1 v2 v3 Fval u v w : ℝ}
    (huvw : 0 < u ^ 2 + v ^ 2 + w ^ 2) (hlin : 1 - v1 * u - v2 * v - v3 * w ≠ 0)
    (hF : Fval ≠ 0) :
    HasDerivAt (fun t ↦ generalizedEikonal3D v1 v2 v3 Fval t v w)
      (generalizedEikonal3DDerivU v1 v2 v3 Fval u v w) u := by
  have hsq : HasDerivAt (fun t ↦ t ^ 2 + v ^ 2 + w ^ 2) (2 * u) u := by
    simpa [add_assoc] using (hasDerivAt_pow 2 u).add_const (v ^ 2 + w ^ 2)
  have hsqrt : HasDerivAt (fun t ↦ √(t ^ 2 + v ^ 2 + w ^ 2))
      (u / √(u ^ 2 + v ^ 2 + w ^ 2)) u := by
    refine (hsq.sqrt huvw.ne').congr_deriv ?_; rw [mul_div_mul_left _ _ two_ne_zero]
  have hlin' : (1 - v2 * v - v3 * w) - v1 * u ≠ 0 := fun h0 ↦ hlin (by linarith)
  have habs := hasDerivAt_abs_affine3_div (1 - v2 * v - v3 * w) v1 Fval u hlin' hF
  have heq : (fun t ↦ generalizedEikonal3D v1 v2 v3 Fval t v w) =
      fun t ↦ √(t ^ 2 + v ^ 2 + w ^ 2) - |(1 - v2 * v - v3 * w) - v1 * t| / Fval := by
    funext t; rw [generalizedEikonal3D_apply,
      show 1 - v1 * t - v2 * v - v3 * w = (1 - v2 * v - v3 * w) - v1 * t by ring]
  rw [heq]; refine (hsqrt.fun_sub habs).congr_deriv ?_
  rw [show (1 - v2 * v - v3 * w) - v1 * u = 1 - v1 * u - v2 * v - v3 * w by ring,
    generalizedEikonal3DDerivU_apply]; ring
/-- Upper bound $|\partial H / \partial u| \le 1 + |v_1 / F_{\mathrm{val}}|$ for
`generalizedEikonal3DDerivU`. -/
theorem abs_generalizedEikonal3DDerivU_le (v1 v2 v3 Fval u v w : ℝ) :
    |generalizedEikonal3DDerivU v1 v2 v3 Fval u v w| ≤ 1 + |v1 / Fval| := by
  rw [generalizedEikonal3DDerivU_apply]
  have h1 : |u / √(u ^ 2 + v ^ 2 + w ^ 2)| ≤ 1 := by
    by_cases hs : √(u ^ 2 + v ^ 2 + w ^ 2) = 0
    · simp [hs]
    · have hpos : 0 < √(u ^ 2 + v ^ 2 + w ^ 2) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
      rw [abs_div, abs_of_pos hpos, div_le_one hpos, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v, sq_nonneg w])
  have h2 : |(v1 / Fval) * realSign (1 - v1 * u - v2 * v - v3 * w)| ≤ |v1 / Fval| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_realSign_le_one _)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)
/-- Strict viscosity domination $|\partial H / \partial u| < \alpha(1 + \mathrm{bound}_x)$ for
`generalizedEikonal3DDerivU` when $1 < \alpha$, $0 \le \mathrm{bound}_x$, and
$|v_1 / F_{\mathrm{val}}| \le \mathrm{bound}_x$. -/
theorem abs_generalizedEikonal3DDerivU_lt_lfViscosityParam {α v1 v2 v3 Fval u v w boundX : ℝ}
    (hα : 1 < α) (hb0 : 0 ≤ boundX) (hbound : |v1 / Fval| ≤ boundX) :
    |generalizedEikonal3DDerivU v1 v2 v3 Fval u v w| < lfViscosityParam α boundX :=
  (abs_generalizedEikonal3DDerivU_le v1 v2 v3 Fval u v w).trans_lt
    (one_add_abs_lt_lfViscosityParam hα hb0 hbound)
/-- Non-strict viscosity domination $|\partial H / \partial u| \le \alpha(1 + \mathrm{bound}_x)$
for `generalizedEikonal3DDerivU` when $1 \le \alpha$, $0 \le \mathrm{bound}_x$, and
$|v_1 / F_{\mathrm{val}}| \le \mathrm{bound}_x$. -/
theorem abs_generalizedEikonal3DDerivU_le_lfViscosityParam {α v1 v2 v3 Fval u v w boundX : ℝ}
    (hα : 1 ≤ α) (hb0 : 0 ≤ boundX) (hbound : |v1 / Fval| ≤ boundX) :
    |generalizedEikonal3DDerivU v1 v2 v3 Fval u v w| ≤ lfViscosityParam α boundX :=
  (abs_generalizedEikonal3DDerivU_le v1 v2 v3 Fval u v w).trans
    (one_add_abs_le_lfViscosityParam hα hb0 hbound)
/-- Regularized 3D $u$-partial derivative avoiding division by zero via
$\sqrt{u^2 + v^2 + w^2} + \delta$. -/
noncomputable def regEikonal3DDerivU (δ v1 v2 v3 Fval u v w : ℝ) : ℝ :=
  u / (√(u ^ 2 + v ^ 2 + w ^ 2) + δ) + (v1 / Fval) * realSign (1 - v1 * u - v2 * v - v3 * w)
@[simp, grind =] lemma regEikonal3DDerivU_apply (δ v1 v2 v3 Fval u v w : ℝ) :
    regEikonal3DDerivU δ v1 v2 v3 Fval u v w =
      u / (√(u ^ 2 + v ^ 2 + w ^ 2) + δ) +
        (v1 / Fval) * realSign (1 - v1 * u - v2 * v - v3 * w) := rfl
/-- Strict positivity of the regularized 3D denominator $\sqrt{u^2 + v^2 + w^2} + \delta$ whenever
$0 < \delta$. -/
theorem sqrt_sq_add_sq_add_sq_add_pos {δ : ℝ} (hδ : 0 < δ) (u v w : ℝ) :
    0 < √(u ^ 2 + v ^ 2 + w ^ 2) + δ := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hδ
/-- Upper bound $|\mathrm{regEikonal3DDerivU}| \le 1 + |v_1 / F_{\mathrm{val}}|$ whenever
$0 < \delta$. -/
theorem abs_regEikonal3DDerivU_le {δ : ℝ} (v1 v2 v3 Fval u v w : ℝ) (hδ : 0 < δ) :
    |regEikonal3DDerivU δ v1 v2 v3 Fval u v w| ≤ 1 + |v1 / Fval| := by
  rw [regEikonal3DDerivU_apply]
  have hden : 0 < √(u ^ 2 + v ^ 2 + w ^ 2) + δ := sqrt_sq_add_sq_add_sq_add_pos hδ u v w
  have h1 : |u / (√(u ^ 2 + v ^ 2 + w ^ 2) + δ)| ≤ 1 := by
    have hu : |u| ≤ √(u ^ 2 + v ^ 2 + w ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v, sq_nonneg w])
    rw [abs_div, abs_of_pos hden, div_le_one hden]; linarith
  have h2 : |(v1 / Fval) * realSign (1 - v1 * u - v2 * v - v3 * w)| ≤ |v1 / Fval| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_realSign_le_one _)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)
/-- Strict viscosity domination of `regEikonal3DDerivU` when $0 < \delta$, $1 < \alpha$,
$0 \le \mathrm{bound}_x$, and $|v_1 / F_{\mathrm{val}}| \le \mathrm{bound}_x$. -/
theorem abs_regEikonal3DDerivU_lt_lfViscosityParam {δ α v1 v2 v3 Fval u v w boundX : ℝ}
    (hδ : 0 < δ) (hα : 1 < α) (hb0 : 0 ≤ boundX) (hbound : |v1 / Fval| ≤ boundX) :
    |regEikonal3DDerivU δ v1 v2 v3 Fval u v w| < lfViscosityParam α boundX :=
  (abs_regEikonal3DDerivU_le v1 v2 v3 Fval u v w hδ).trans_lt
    (one_add_abs_lt_lfViscosityParam hα hb0 hbound)
/-- Three-dimensional Lax–Friedrichs numerical Hamiltonian
$\hat{H}^{\mathrm{LF}}(u^+, u^-; v^+, v^-; w^+, w^-) =
H\bigl(\frac{u^+ + u^-}{2}, \frac{v^+ + v^-}{2}, \frac{w^+ + w^-}{2}\bigr) -
\alpha^x \frac{u^+ - u^-}{2} - \alpha^y \frac{v^+ - v^-}{2} - \alpha^z \frac{w^+ - w^-}{2}$. -/
noncomputable def lfNumHam3D (H : ℝ → ℝ → ℝ → ℝ)
    (αx αy αz uPlus uMinus vPlus vMinus wPlus wMinus : ℝ) : ℝ :=
  H ((uPlus + uMinus) / 2) ((vPlus + vMinus) / 2) ((wPlus + wMinus) / 2) -
    αx * ((uPlus - uMinus) / 2) - αy * ((vPlus - vMinus) / 2) - αz * ((wPlus - wMinus) / 2)
@[simp, grind =] lemma lfNumHam3D_apply (H : ℝ → ℝ → ℝ → ℝ)
    (αx αy αz uPlus uMinus vPlus vMinus wPlus wMinus : ℝ) :
    lfNumHam3D H αx αy αz uPlus uMinus vPlus vMinus wPlus wMinus =
      H ((uPlus + uMinus) / 2) ((vPlus + vMinus) / 2) ((wPlus + wMinus) / 2) -
        αx * ((uPlus - uMinus) / 2) - αy * ((vPlus - vMinus) / 2) -
        αz * ((wPlus - wMinus) / 2) := rfl
/-- Consistency of `lfNumHam3D` on identical left and right directional derivatives. -/
theorem lfNumHam3D_consistent (H : ℝ → ℝ → ℝ → ℝ) (αx αy αz u v w : ℝ) :
    lfNumHam3D H αx αy αz u u v v w w = H u v w := by
  rw [lfNumHam3D_apply, show (u + u) / 2 = u by ring, show (v + v) / 2 = v by ring,
    show (w + w) / 2 = w by ring]; ring
/-- Antitonicity of `lfNumHam3D` in $u^+$ when $H$ is $L_x$-Lipschitz in its first slot and
$L_x \le \alpha^x$. -/
theorem lfNumHam3D_antitone_uPlus {H : ℝ → ℝ → ℝ → ℝ}
    {Lx αx αy αz uMinus vPlus vMinus wPlus wMinus : ℝ}
    (hLip : ∀ u₁ u₂ v w, |H u₁ v w - H u₂ v w| ≤ Lx * |u₁ - u₂|) (hL : Lx ≤ αx) :
    Antitone (fun uPlus ↦ lfNumHam3D H αx αy αz uPlus uMinus vPlus vMinus wPlus wMinus) := by
  intro u₁ u₂ hu; simp only [lfNumHam3D_apply]
  have hdiff := hLip ((u₂ + uMinus) / 2) ((u₁ + uMinus) / 2) ((vPlus + vMinus) / 2)
    ((wPlus + wMinus) / 2)
  have havg : (u₂ + uMinus) / 2 - (u₁ + uMinus) / 2 = (u₂ - u₁) / 2 := by ring
  rw [havg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hu) two_pos.le)] at hdiff
  nlinarith [(abs_le.mp hdiff).2]
/-- Monotonicity of `lfNumHam3D` in $u^-$ when $H$ is $L_x$-Lipschitz in its first slot and
$L_x \le \alpha^x$. -/
theorem lfNumHam3D_monotone_uMinus {H : ℝ → ℝ → ℝ → ℝ}
    {Lx αx αy αz uPlus vPlus vMinus wPlus wMinus : ℝ}
    (hLip : ∀ u₁ u₂ v w, |H u₁ v w - H u₂ v w| ≤ Lx * |u₁ - u₂|) (hL : Lx ≤ αx) :
    Monotone (fun uMinus ↦ lfNumHam3D H αx αy αz uPlus uMinus vPlus vMinus wPlus wMinus) := by
  intro u₁ u₂ hu; simp only [lfNumHam3D_apply]
  have hdiff := hLip ((uPlus + u₂) / 2) ((uPlus + u₁) / 2) ((vPlus + vMinus) / 2)
    ((wPlus + wMinus) / 2)
  have havg : (uPlus + u₂) / 2 - (uPlus + u₁) / 2 = (u₂ - u₁) / 2 := by ring
  rw [havg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hu) two_pos.le)] at hdiff
  nlinarith [(abs_le.mp hdiff).1]
/-- Main diagonal vector $\alpha^x / \Delta x + \alpha^y / \Delta y + \alpha^z / \Delta z$ of the
three-dimensional $i$-line Newton Jacobian. -/
noncomputable def lineJacobian3DDiag (Nx : ℕ) (αx αy αz Δx Δy Δz : ℝ) : Fin (Nx - 2) → ℝ :=
  fun _ ↦ αx / Δx + αy / Δy + αz / Δz
@[simp, grind =] lemma lineJacobian3DDiag_apply (Nx : ℕ) (αx αy αz Δx Δy Δz : ℝ)
    (k : Fin (Nx - 2)) :
    lineJacobian3DDiag Nx αx αy αz Δx Δy Δz k = αx / Δx + αy / Δy + αz / Δz := rfl
/-- Tridiagonal $i$-line Newton Jacobian in 3D with diagonal
$\alpha^x / \Delta x + \alpha^y / \Delta y + \alpha^z / \Delta z$, subdiagonal
$-H_u / (2 \Delta x) - \alpha^x / (2 \Delta x)$, and superdiagonal
$H_u / (2 \Delta x) - \alpha^x / (2 \Delta x)$. -/
noncomputable def lineNewtonJacobian3D (Nx : ℕ) (αx αy αz Δx Δy Δz : ℝ)
    (Hu : Fin (Nx - 2) → ℝ) : Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ :=
  Matrix.tridiag (Nx - 2) (lineJacobian3DDiag Nx αx αy αz Δx Δy Δz)
    (colJacobianSubdiag Nx Δx αx Hu) (colJacobianSuperdiag Nx Δx αx Hu)
lemma lineNewtonJacobian3D_def (Nx : ℕ) (αx αy αz Δx Δy Δz : ℝ) (Hu : Fin (Nx - 2) → ℝ) :
    lineNewtonJacobian3D Nx αx αy αz Δx Δy Δz Hu =
      Matrix.tridiag (Nx - 2) (lineJacobian3DDiag Nx αx αy αz Δx Δy Δz)
        (colJacobianSubdiag Nx Δx αx Hu) (colJacobianSuperdiag Nx Δx αx Hu) := rfl
@[simp, grind =] lemma lineNewtonJacobian3D_apply_self (Nx : ℕ) (αx αy αz Δx Δy Δz : ℝ)
    (Hu : Fin (Nx - 2) → ℝ) (k : Fin (Nx - 2)) :
    lineNewtonJacobian3D Nx αx αy αz Δx Δy Δz Hu k k = αx / Δx + αy / Δy + αz / Δz := by
  rw [lineNewtonJacobian3D_def, Matrix.tridiag_apply_self, lineJacobian3DDiag_apply]
@[simp, grind =] lemma lineNewtonJacobian3D_subdiag (Nx : ℕ) (αx αy αz Δx Δy Δz : ℝ)
    (Hu : Fin (Nx - 2) → ℝ) (k : Fin ((Nx - 2) - 1)) :
    lineNewtonJacobian3D Nx αx αy αz Δx Δy Δz Hu ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩ =
      -Hu ⟨k.1 + 1, by omega⟩ / (2 * Δx) - αx / (2 * Δx) := by
  rw [lineNewtonJacobian3D_def, Matrix.tridiag_subdiag, colJacobianSubdiag_apply]
@[simp, grind =] lemma lineNewtonJacobian3D_superdiag (Nx : ℕ) (αx αy αz Δx Δy Δz : ℝ)
    (Hu : Fin (Nx - 2) → ℝ) (k : Fin ((Nx - 2) - 1)) :
    lineNewtonJacobian3D Nx αx αy αz Δx Δy Δz Hu ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ =
      Hu ⟨k.1, by omega⟩ / (2 * Δx) - αx / (2 * Δx) := by
  rw [lineNewtonJacobian3D_def, Matrix.tridiag_superdiag, colJacobianSuperdiag_apply]
/-- Three-dimensional $i$-line Newton update along an interior $x$-line via `Matrix.thomasSolve`. -/
noncomputable def lineNewtonStep3D (Nx : ℕ) (αx αy αz Δx Δy Δz : ℝ)
    (Hu Tline Fvec : Fin (Nx - 2) → ℝ) : Fin (Nx - 2) → ℝ :=
  Tline - Matrix.thomasSolve (lineJacobian3DDiag Nx αx αy αz Δx Δy Δz)
    (colJacobianSubdiag Nx Δx αx Hu) (colJacobianSuperdiag Nx Δx αx Hu) Fvec
lemma lineNewtonStep3D_def (Nx : ℕ) (αx αy αz Δx Δy Δz : ℝ)
    (Hu Tline Fvec : Fin (Nx - 2) → ℝ) :
    lineNewtonStep3D Nx αx αy αz Δx Δy Δz Hu Tline Fvec =
      Tline - Matrix.thomasSolve (lineJacobian3DDiag Nx αx αy αz Δx Δy Δz)
        (colJacobianSubdiag Nx Δx αx Hu) (colJacobianSuperdiag Nx Δx αx Hu) Fvec := rfl
private lemma lineJacobian3DDiag_eq_colJacobianDiag (Nx : ℕ) (αx αy αz Δx Δy Δz : ℝ) :
    lineJacobian3DDiag Nx αx αy αz Δx Δy Δz =
      colJacobianDiag Nx αx (αy / Δy + αz / Δz) Δx 1 := by
  ext k; rw [lineJacobian3DDiag_apply, colJacobianDiag_apply]; ring
/-- Structural reduction identifying `lineNewtonJacobian3D` with `colNewtonJacobian` at effective
transverse dissipation $\alpha^y / \Delta y + \alpha^z / \Delta z$. -/
theorem lineNewtonJacobian3D_eq_colNewtonJacobian (Nx : ℕ) (αx αy αz Δx Δy Δz : ℝ)
    (Hu : Fin (Nx - 2) → ℝ) :
    lineNewtonJacobian3D Nx αx αy αz Δx Δy Δz Hu =
      colNewtonJacobian Nx αx (αy / Δy + αz / Δz) Δx 1 Hu := by
  rw [lineNewtonJacobian3D_def, colNewtonJacobian_def, lineJacobian3DDiag_eq_colJacobianDiag]

section Stability3D
variable {Nx : ℕ} {αx αy αz Δx Δy Δz : ℝ} {Hu : Fin (Nx - 2) → ℝ}
variable (hNx : 3 ≤ Nx) (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hΔz : 0 < Δz)
variable (hαy : 0 < αy) (hαz : 0 < αz) (hHu : ∀ k, |Hu k| ≤ αx)
include hNx hΔx hΔy hΔz hαy hαz hHu
/-- Row diagonal-dominance margin bound
$\alpha^y / \Delta y + \alpha^z / \Delta z \le \mathrm{rowDomMargin}(J_{\mathrm{3D}}, k)$. -/
theorem alphaYZ_div_le_rowDomMargin_lineNewtonJacobian3D (k : Fin (Nx - 2)) :
    αy / Δy + αz / Δz ≤ (lineNewtonJacobian3D Nx αx αy αz Δx Δy Δz Hu).rowDomMargin k := by
  have hαyz : 0 < αy / Δy + αz / Δz := add_pos (div_pos hαy hΔy) (div_pos hαz hΔz)
  have hm := alphaY_div_le_rowDomMargin_colNewtonJacobian hNx hΔx one_pos hαyz hHu k
  rwa [div_one, ← lineNewtonJacobian3D_eq_colNewtonJacobian] at hm
/-- Strict row diagonal dominance of `lineNewtonJacobian3D`. -/
theorem isStrictlyRowDiagDominant_lineNewtonJacobian3D :
    (lineNewtonJacobian3D Nx αx αy αz Δx Δy Δz Hu).IsStrictlyRowDiagDominant := by
  rw [lineNewtonJacobian3D_eq_colNewtonJacobian]
  exact isStrictlyRowDiagDominant_colNewtonJacobian hNx hΔx one_pos
    (add_pos (div_pos hαy hΔy) (div_pos hαz hΔz)) hHu
/-- Strict positivity of all modified Thomas pivots of `lineNewtonJacobian3D`. -/
theorem thomasPivots_pos_lineNewtonJacobian3D (k : Fin (Nx - 2)) :
    0 < Matrix.thomasPivots (lineJacobian3DDiag Nx αx αy αz Δx Δy Δz)
      (colJacobianSubdiag Nx Δx αx Hu) (colJacobianSuperdiag Nx Δx αx Hu) k := by
  rw [lineJacobian3DDiag_eq_colJacobianDiag]
  exact thomasPivots_pos_colNewtonJacobian hNx hΔx one_pos
    (add_pos (div_pos hαy hΔy) (div_pos hαz hΔz)) hHu k
/-- Strict positivity of the determinant of `lineNewtonJacobian3D`. -/
theorem det_pos_lineNewtonJacobian3D : 0 < (lineNewtonJacobian3D Nx αx αy αz Δx Δy Δz Hu).det := by
  rw [lineNewtonJacobian3D_eq_colNewtonJacobian]
  exact det_pos_colNewtonJacobian hNx hΔx one_pos
    (add_pos (div_pos hαy hΔy) (div_pos hαz hΔz)) hHu
/-- Nonsingularity (`IsUnit`) of `lineNewtonJacobian3D`. -/
theorem isUnit_lineNewtonJacobian3D : IsUnit (lineNewtonJacobian3D Nx αx αy αz Δx Δy Δz Hu) :=
  (isStrictlyRowDiagDominant_lineNewtonJacobian3D hNx hΔx hΔy hΔz hαy hαz hHu).isUnit
/-- Linear system exactness `lineNewtonJacobian3D *ᵥ (Tline - lineNewtonStep3D ...) = Fvec`. -/
theorem lineNewtonJacobian3D_mulVec_sub_lineNewtonStep3D (Tline Fvec : Fin (Nx - 2) → ℝ) :
    lineNewtonJacobian3D Nx αx αy αz Δx Δy Δz Hu *ᵥ
        (Tline - lineNewtonStep3D Nx αx αy αz Δx Δy Δz Hu Tline Fvec) = Fvec := by
  rw [lineNewtonJacobian3D_eq_colNewtonJacobian, lineNewtonStep3D_def,
    lineJacobian3DDiag_eq_colJacobianDiag, ← colNewtonStep_def]
  exact colNewtonJacobian_mulVec_sub_colNewtonStep hNx hΔx one_pos
    (add_pos (div_pos hαy hΔy) (div_pos hαz hΔz)) hHu Tline Fvec
/-- Varah $\ell_\infty$ stability bound for one 3D $i$-line Newton step:
$\|\mathbf{T}^{\mathrm{new}} - \mathbf{T}^{\mathrm{old}}\|_\infty \le
(\alpha^y / \Delta y + \alpha^z / \Delta z)^{-1} \|\mathbf{F}\|_\infty$. -/
theorem norm_lineNewtonStep3D_sub_le (Tline Fvec : Fin (Nx - 2) → ℝ) :
    ‖lineNewtonStep3D Nx αx αy αz Δx Δy Δz Hu Tline Fvec - Tline‖ ≤
      (αy / Δy + αz / Δz)⁻¹ * ‖Fvec‖ := by
  rw [lineNewtonStep3D_def, lineJacobian3DDiag_eq_colJacobianDiag, ← colNewtonStep_def, ← one_div]
  exact norm_colNewtonStep_sub_le hNx hΔx one_pos
    (add_pos (div_pos hαy hΔy) (div_pos hαz hΔz)) hHu Tline Fvec
end Stability3D
/-- Total scalar Thomas flop count across all four $(k, j)$ alternating sweeping directions of an
`Nx × Ny × Nz` grid satisfies `4 * Ny * Nz * Matrix.thomasFlopCount (Nx - 2) ≤ 32 * Nx * Ny * Nz`.
-/
theorem sweep3D_thomasFlopCount_le (Nx Ny Nz : ℕ) :
    4 * Ny * Nz * Matrix.thomasFlopCount (Nx - 2) ≤ 32 * Nx * Ny * Nz := by
  have h1 : Matrix.thomasFlopCount (Nx - 2) ≤ 8 * Nx := colNewton_thomasFlopCount_le Nx
  calc 4 * Ny * Nz * Matrix.thomasFlopCount (Nx - 2)
      ≤ 4 * Ny * Nz * (8 * Nx) := Nat.mul_le_mul_left (4 * Ny * Nz) h1
    _ = 32 * Nx * Ny * Nz := by ring
end ThreeDLineNewton

/-! ### 2. Smooth Cosine Isotropic Benchmark (`\label{2d_static_eikonal_1}`, `\label{eq10}`) -/
section BenchmarkEx1
/-- Smooth cosine traveltime solution $T(x, y) = -\cos(\frac{\pi}{2} x) - \cos(\frac{\pi}{2} y)$
on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ex1ExactSol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Real.cos ((Real.pi / 2) * x 0) - Real.cos ((Real.pi / 2) * x 1)
lemma ex1ExactSol_def :
    ex1ExactSol = fun x : EuclideanSpace ℝ (Fin 2) ↦
      -Real.cos ((Real.pi / 2) * x 0) - Real.cos ((Real.pi / 2) * x 1) := rfl
@[simp, grind =] lemma ex1ExactSol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex1ExactSol x = -Real.cos ((Real.pi / 2) * x 0) - Real.cos ((Real.pi / 2) * x 1) := rfl
/-- Wave speed $F(x, y) = \bigl(\frac{\pi}{2}\sqrt{\sin^2(\frac{\pi}{2} x) +
\sin^2(\frac{\pi}{2} y)}\bigr)^{-1}$ associated with `ex1ExactSol`. -/
noncomputable def ex1WaveSpeed (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((Real.pi / 2) *
    √(Real.sin ((Real.pi / 2) * x 0) ^ 2 + Real.sin ((Real.pi / 2) * x 1) ^ 2))⁻¹
@[simp, grind =] lemma ex1WaveSpeed_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex1WaveSpeed x =
      ((Real.pi / 2) *
        √(Real.sin ((Real.pi / 2) * x 0) ^ 2 + Real.sin ((Real.pi / 2) * x 1) ^ 2))⁻¹ := rfl
/-- Boundary value of `ex1ExactSol` at the point source $(0, 0)$: `ex1ExactSol 0 = -2`. -/
theorem ex1ExactSol_zero : ex1ExactSol 0 = -2 := by simp [ex1ExactSol_apply]; norm_num
/-- Coordinate permutation symmetry $T(y, x) = T(x, y)$ of `ex1ExactSol`. -/
theorem ex1ExactSol_swap (x : EuclideanSpace ℝ (Fin 2)) :
    ex1ExactSol (WithLp.toLp 2 ![x 1, x 0]) = ex1ExactSol x := by simp [ex1ExactSol_apply]; ring
/-- First-coordinate evenness $T(-x, y) = T(x, y)$ of `ex1ExactSol`. -/
theorem ex1ExactSol_neg_fst (x : EuclideanSpace ℝ (Fin 2)) :
    ex1ExactSol (WithLp.toLp 2 ![-x 0, x 1]) = ex1ExactSol x := by
  simp [ex1ExactSol_apply, mul_neg, Real.cos_neg]
/-- Origin-reflection evenness $T(-\mathbf{x}) = T(\mathbf{x})$ of `ex1ExactSol`. -/
theorem ex1ExactSol_neg (x : EuclideanSpace ℝ (Fin 2)) :
    ex1ExactSol (-x) = ex1ExactSol x := by simp [ex1ExactSol_apply, mul_neg, Real.cos_neg]
/-- Coordinate permutation symmetry $F(y, x) = F(x, y)$ of `ex1WaveSpeed`. -/
theorem ex1WaveSpeed_swap (x : EuclideanSpace ℝ (Fin 2)) :
    ex1WaveSpeed (WithLp.toLp 2 ![x 1, x 0]) = ex1WaveSpeed x := by
  simp only [ex1WaveSpeed_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [add_comm]
/-- Global $C^\infty$ smoothness (`ContDiff ℝ ⊤`) of `ex1ExactSol`. -/
theorem contDiff_ex1ExactSol : ContDiff ℝ ⊤ ex1ExactSol := by
  rw [ex1ExactSol_def]
  exact (((contDiff_const.mul (contDiff_coord 0)).cos).neg).sub
    ((contDiff_const.mul (contDiff_coord 1)).cos)
/-- Exact gradient of `ex1ExactSol` at every $\mathbf{x} \in \mathbb{R}^2$. -/
theorem hasGradientAt_ex1ExactSol (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt ex1ExactSol
      (WithLp.toLp 2 ![(Real.pi / 2) * Real.sin ((Real.pi / 2) * x 0),
        (Real.pi / 2) * Real.sin ((Real.pi / 2) * x 1)]) x := by
  have h0 := (((hasFDerivAt_coord 0 x).const_smul (Real.pi / 2)).cos).neg
  have h1 := ((hasFDerivAt_coord 1 x).const_smul (Real.pi / 2)).cos
  refine hasGradientAt_of_hasFDerivAt_euclidean (h0.sub h1) fun i ↦ ?_
  fin_cases i <;> simp [smul_eq_mul, mul_comm]
/-- Closed-form evaluation of `∇ ex1ExactSol x`. -/
theorem gradient_ex1ExactSol (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ ex1ExactSol x =
      WithLp.toLp 2 ![(Real.pi / 2) * Real.sin ((Real.pi / 2) * x 0),
        (Real.pi / 2) * Real.sin ((Real.pi / 2) * x 1)] := (hasGradientAt_ex1ExactSol x).gradient
/-- Norm of `∇ ex1ExactSol x` in closed trigonometric form. -/
theorem norm_gradient_ex1ExactSol (x : EuclideanSpace ℝ (Fin 2)) :
    ‖∇ ex1ExactSol x‖ =
      (Real.pi / 2) *
        √(Real.sin ((Real.pi / 2) * x 0) ^ 2 + Real.sin ((Real.pi / 2) * x 1) ^ 2) := by
  rw [gradient_ex1ExactSol, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [show ((Real.pi / 2) * Real.sin ((Real.pi / 2) * x 0)) ^ 2 +
      ((Real.pi / 2) * Real.sin ((Real.pi / 2) * x 1)) ^ 2 = (Real.pi / 2) ^ 2 *
        (Real.sin ((Real.pi / 2) * x 0) ^ 2 + Real.sin ((Real.pi / 2) * x 1) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (half_pos Real.pi_pos).le]
/-- Strict positivity of `ex1WaveSpeed x` whenever
$\sin^2(\frac{\pi}{2} x_0) + \sin^2(\frac{\pi}{2} x_1) \neq 0$. -/
theorem ex1WaveSpeed_pos_of_sin_sq_add_ne_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hs : Real.sin ((Real.pi / 2) * x 0) ^ 2 + Real.sin ((Real.pi / 2) * x 1) ^ 2 ≠ 0) :
    0 < ex1WaveSpeed x := by
  rw [ex1WaveSpeed_apply]
  exact inv_pos.mpr (mul_pos (half_pos Real.pi_pos)
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hs.symm)))
/-- On $[-1, 1]^2 \setminus \{0\}$, the sum $\sin^2(\frac{\pi}{2} x_0) + \sin^2(\frac{\pi}{2} x_1)$
is strictly nonzero, so `0 < ex1WaveSpeed x`. -/
theorem ex1WaveSpeed_pos_of_mem_Icc_ne_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 ∈ Set.Icc (-1 : ℝ) 1) (hx1 : x 1 ∈ Set.Icc (-1 : ℝ) 1) (hx : x ≠ 0) :
    Real.sin ((Real.pi / 2) * x 0) ^ 2 + Real.sin ((Real.pi / 2) * x 1) ^ 2 ≠ 0 ∧
      0 < ex1WaveSpeed x := by
  have hpi : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hzero_coord : ∀ {t : ℝ}, t ∈ Set.Icc (-1 : ℝ) 1 → Real.sin ((Real.pi / 2) * t) = 0 →
      t = 0 := by
    intro t ht hsin
    have hmul0 : (Real.pi / 2) * t = 0 := Real.strictMonoOn_sin.injOn
      ⟨by nlinarith [ht.1, hpi], by nlinarith [ht.2, hpi]⟩
      ⟨by linarith, by linarith⟩ (by simpa using hsin)
    exact (mul_eq_zero.mp hmul0).resolve_left hpi.ne'
  have hs : Real.sin ((Real.pi / 2) * x 0) ^ 2 + Real.sin ((Real.pi / 2) * x 1) ^ 2 ≠ 0 := by
    intro hsum
    have hsq0 : Real.sin ((Real.pi / 2) * x 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Real.sin ((Real.pi / 2) * x 0)),
        sq_nonneg (Real.sin ((Real.pi / 2) * x 1))]
    have hsq1 : Real.sin ((Real.pi / 2) * x 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Real.sin ((Real.pi / 2) * x 0)),
        sq_nonneg (Real.sin ((Real.pi / 2) * x 1))]
    apply hx; ext i; fin_cases i
    · exact hzero_coord hx0 (sq_eq_zero_iff.mp hsq0)
    · exact hzero_coord hx1 (sq_eq_zero_iff.mp hsq1)
  exact ⟨hs, ex1WaveSpeed_pos_of_sin_sq_add_ne_zero hs⟩
/-- On the punctured domain $\{x \in [-1, 1]^2 \mid \sin^2(\frac{\pi}{2} x_0) +
\sin^2(\frac{\pi}{2} x_1) \neq 0\}$, `ex1ExactSol` is a classical static HJ solution of
`generalizedEikonalHam 0 ex1WaveSpeed` with homogeneous right-hand side `0`. -/
theorem isClassicalStaticHJSolutionOn_ex1_punctured
    {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ : Γ ⊆ {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1 ∧
      Real.sin ((Real.pi / 2) * x 0) ^ 2 + Real.sin ((Real.pi / 2) * x 1) ^ 2 ≠ 0}) :
    IsClassicalStaticHJSolutionOn 2
      {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1 ∧
        Real.sin ((Real.pi / 2) * x 0) ^ 2 + Real.sin ((Real.pi / 2) * x 1) ^ 2 ≠ 0}
      Γ (generalizedEikonalHam 0 ex1WaveSpeed) 0 ex1ExactSol ex1ExactSol := by
  rw [isClassicalStaticHJSolutionOn_iff]
  refine ⟨hΓ, fun x _ ↦ ⟨(hasGradientAt_ex1ExactSol x).differentiableAt, ?_⟩, fun _ _ ↦ rfl⟩
  rw [generalizedEikonalHam_zero_vel _ _ _ _ rfl, norm_gradient_ex1ExactSol, ex1WaveSpeed_apply,
    one_div, inv_inv, sub_self]; rfl
/-- Specialization of `isClassicalStaticHJSolutionOn_ex1_punctured` to the punctured open square
$(-1, 1)^2 \setminus \{0\}$, together with strict positivity `0 < ex1WaveSpeed x`. -/
theorem isClassicalStaticHJSolutionOn_ex1_Ioo_diff_zero
    {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ : Γ ⊆ {x | x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1} \ {0}) :
    (∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1} \
      {0}, 0 < ex1WaveSpeed x) ∧
    IsClassicalStaticHJSolutionOn 2
      ({x | x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1} \ {0})
      Γ (generalizedEikonalHam 0 ex1WaveSpeed) 0 ex1ExactSol ex1ExactSol := by
  have hsub : {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1} \ {0} ⊆
      {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1 ∧
        Real.sin ((Real.pi / 2) * x 0) ^ 2 + Real.sin ((Real.pi / 2) * x 1) ^ 2 ≠ 0} :=
    fun _ ⟨⟨hx0, hx1⟩, hne⟩ ↦ ⟨Set.Ioo_subset_Icc_self hx0, Set.Ioo_subset_Icc_self hx1,
      (ex1WaveSpeed_pos_of_mem_Icc_ne_zero (Set.Ioo_subset_Icc_self hx0)
        (Set.Ioo_subset_Icc_self hx1) hne).1⟩
  refine ⟨fun x hx ↦ ex1WaveSpeed_pos_of_sin_sq_add_ne_zero (hsub hx).2.2, ?_⟩
  rw [isClassicalStaticHJSolutionOn_iff]
  have hsol := (isClassicalStaticHJSolutionOn_iff 2 _ _ _ _ _ _).mp
    (isClassicalStaticHJSolutionOn_ex1_punctured (hΓ.trans hsub))
  exact ⟨hΓ, fun x hx ↦ hsol.2.1 x (hsub hx), fun _ _ ↦ rfl⟩
private lemma contDiff_ex1_slice {n : WithTop ℕ∞} (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    ContDiff ℝ n (fun t : ℝ ↦ ex1ExactSol (x + EuclideanSpace.single k t)) := by
  have heq : (fun t : ℝ ↦ ex1ExactSol (x + EuclideanSpace.single k t)) =
      fun t : ℝ ↦ ex1ExactSol (x + t • EuclideanSpace.single k (1 : ℝ)) := by
    ext t; congr 1; ext i; simp [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  rw [heq]; exact (contDiff_ex1ExactSol.of_le le_top).comp
    (contDiff_const.add (contDiff_id.smul contDiff_const))
/-- Fifth-order $\mathcal{O}(h^5)$ directional WENO5 consistency on `ex1ExactSol` along axis `k`. -/
theorem ex1ExactSol_hjWeno5LinearDerivLeft_isBigO (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    (fun h ↦ NumericalAnalysis.hjWeno5LinearDerivLeft h
      (fun t ↦ ex1ExactSol (x + EuclideanSpace.single k t)) 0 - ∇ ex1ExactSol x k)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 5) := by
  rw [← deriv_slice_eq_gradient_apply (hasGradientAt_ex1ExactSol x).differentiableAt k]
  exact NumericalAnalysis.hjWeno5LinearDerivLeft_sub_deriv_isBigO (contDiff_ex1_slice x k) 0
/-- Seventh-order $\mathcal{O}(h^7)$ directional WENO7 consistency on `ex1ExactSol` along axis `k`.
-/
theorem ex1ExactSol_hjWeno7LinearDerivLeft_isBigO (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    (fun h ↦ NumericalAnalysis.hjWeno7LinearDerivLeft h
      (fun t ↦ ex1ExactSol (x + EuclideanSpace.single k t)) 0 - ∇ ex1ExactSol x k)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 7) := by
  rw [← deriv_slice_eq_gradient_apply (hasGradientAt_ex1ExactSol x).differentiableAt k]
  exact NumericalAnalysis.hjWeno7LinearDerivLeft_sub_deriv_isBigO (contDiff_ex1_slice x k) 0
/-- Ninth-order $\mathcal{O}(h^9)$ directional WENO9 consistency on `ex1ExactSol` along axis `k`. -/
theorem ex1ExactSol_hjWeno9LinearDerivLeft_isBigO (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    (fun h ↦ NumericalAnalysis.hjWeno9LinearDerivLeft h
      (fun t ↦ ex1ExactSol (x + EuclideanSpace.single k t)) 0 - ∇ ex1ExactSol x k)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 9) := by
  rw [← deriv_slice_eq_gradient_apply (hasGradientAt_ex1ExactSol x).differentiableAt k]
  exact NumericalAnalysis.hjWeno9LinearDerivLeft_sub_deriv_isBigO (contDiff_ex1_slice x k) 0
end BenchmarkEx1

/-! ### 3. Point-Source Distance Benchmark (`\label{2d_static_eikonal_2}`, `\label{ex2_1}`) -/
section BenchmarkEx2
/-- Point-source Euclidean distance $T(x, y) = \sqrt{x^2 + y^2}$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ex2ExactSol (x : EuclideanSpace ℝ (Fin 2)) : ℝ := √(x 0 ^ 2 + x 1 ^ 2)
@[simp, grind =] lemma ex2ExactSol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex2ExactSol x = √(x 0 ^ 2 + x 1 ^ 2) := rfl
/-- Boundary value of `ex2ExactSol` at the point source $(0, 0)$: `ex2ExactSol 0 = 0`. -/
theorem ex2ExactSol_zero : ex2ExactSol 0 = 0 := by simp [ex2ExactSol_apply]
/-- Identification of `ex2ExactSol` with the Euclidean norm `‖x‖` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem ex2ExactSol_eq_norm (x : EuclideanSpace ℝ (Fin 2)) : ex2ExactSol x = ‖x‖ := by
  rw [ex2ExactSol_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
/-- At any nonzero point $\mathbf{x} \neq 0$, `ex2ExactSol` has gradient $\|\mathbf{x}\|^{-1}
\mathbf{x}$. -/
theorem hasGradientAt_ex2ExactSol {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasGradientAt ex2ExactSol (‖x‖⁻¹ • x) x := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hfun : ex2ExactSol = fun y : EuclideanSpace ℝ (Fin 2) ↦ √(‖y‖ ^ 2) := by
    ext y; rw [ex2ExactSol_eq_norm, Real.sqrt_sq (norm_nonneg y)]
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hsqrt := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hnorm_pos.ne')
  refine hsqrt.congr_fderiv ?_; ext z
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real,
    Real.sqrt_sq hnorm_pos.le, two_smul, add_apply]
  field_simp [hnorm_pos.ne']; ring
/-- Differentiability of `ex2ExactSol` on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem differentiableAt_ex2ExactSol {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    DifferentiableAt ℝ ex2ExactSol x := (hasGradientAt_ex2ExactSol hx).differentiableAt
/-- Closed-form unit radial gradient `∇ ex2ExactSol x = ‖x‖⁻¹ • x` for `x ≠ 0`. -/
theorem gradient_ex2ExactSol {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ∇ ex2ExactSol x = ‖x‖⁻¹ • x := (hasGradientAt_ex2ExactSol hx).gradient
/-- Unit gradient norm `‖∇ ex2ExactSol x‖ = 1` for `x ≠ 0`. -/
theorem norm_gradient_ex2ExactSol {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖∇ ex2ExactSol x‖ = 1 := by
  rw [gradient_ex2ExactSol hx, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
/-- Pointwise isotropic Eikonal identity `isotropicEikonalHam x (∇ ex2ExactSol x) = 1` (`x ≠ 0`). -/
theorem isotropicEikonalHam_ex2ExactSol {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    isotropicEikonalHam x (∇ ex2ExactSol x) = 1 := by
  rw [isotropicEikonalHam_apply, norm_gradient_ex2ExactSol hx]
/-- Pointwise generalized Eikonal identity
`generalizedEikonalHam 0 (fun _ ↦ 1) x (∇ ex2ExactSol x) = 0` (`x ≠ 0`). -/
theorem generalizedEikonalHam_ex2ExactSol {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    generalizedEikonalHam 0 (fun _ ↦ 1) x (∇ ex2ExactSol x) = 0 := by
  rw [generalizedEikonalHam_zero_vel _ _ _ _ rfl, norm_gradient_ex2ExactSol hx]; norm_num
/-- Non-equivalence with `f = 1` under the unshifted generalized Eikonal Hamiltonian (`x ≠ 0`). -/
theorem generalizedEikonalHam_ex2ExactSol_ne_one {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    generalizedEikonalHam 0 (fun _ ↦ 1) x (∇ ex2ExactSol x) ≠ 1 := by
  rw [generalizedEikonalHam_ex2ExactSol hx]; exact zero_ne_one
/-- Classical static HJ solution on $[-1, 1]^2 \setminus \{0\}$ for `isotropicEikonalHam` with
source term `f = 1`. -/
theorem isClassicalStaticHJSolutionOn_ex2_isotropic
    {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ : Γ ⊆ {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1} \ {0}) :
    IsClassicalStaticHJSolutionOn 2
      ({x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1} \ {0})
      Γ isotropicEikonalHam (fun _ ↦ 1) ex2ExactSol ex2ExactSol := by
  rw [isClassicalStaticHJSolutionOn_iff]
  exact ⟨hΓ, fun x hx ↦ ⟨differentiableAt_ex2ExactSol hx.2, isotropicEikonalHam_ex2ExactSol hx.2⟩,
    fun _ _ ↦ rfl⟩
/-- Classical static HJ solution on $[-1, 1]^2 \setminus \{0\}$ for
`generalizedEikonalHam 0 (fun _ ↦ 1)` with homogeneous right-hand side `f = 0`. -/
theorem isClassicalStaticHJSolutionOn_ex2_generalized
    {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ : Γ ⊆ {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1} \ {0}) :
    IsClassicalStaticHJSolutionOn 2
      ({x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1} \ {0})
      Γ (generalizedEikonalHam 0 (fun _ ↦ 1)) 0 ex2ExactSol ex2ExactSol := by
  rw [isClassicalStaticHJSolutionOn_iff]
  exact ⟨hΓ, fun x hx ↦ ⟨differentiableAt_ex2ExactSol hx.2, generalizedEikonalHam_ex2ExactSol hx.2⟩,
    fun _ _ ↦ rfl⟩
end BenchmarkEx2

/-! ### 4. Biquadratic Benchmark & Exact WENO (`\label{2d_static_eikonal_4}`) -/
section BenchmarkEx3
/-- Biquadratic traveltime field $T(x, y) = (1 + x^2)(1 + y^2)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def ex3ExactSol (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 + x 0 ^ 2) * (1 + x 1 ^ 2)
@[simp, grind =] lemma ex3ExactSol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex3ExactSol x = (1 + x 0 ^ 2) * (1 + x 1 ^ 2) := rfl
/-- Analytical wave speed $F(x, y) = 1 / \sqrt{4 x^2 (1 + y^2)^2 + 4 y^2 (1 + x^2)^2}$ for
`ex3ExactSol`. -/
noncomputable def ex3WaveSpeed (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / √(4 * x 0 ^ 2 * (1 + x 1 ^ 2) ^ 2 + 4 * x 1 ^ 2 * (1 + x 0 ^ 2) ^ 2)
@[simp, grind =] lemma ex3WaveSpeed_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex3WaveSpeed x =
      1 / √(4 * x 0 ^ 2 * (1 + x 1 ^ 2) ^ 2 + 4 * x 1 ^ 2 * (1 + x 0 ^ 2) ^ 2) := rfl
/-- Boundary value of `ex3ExactSol` at the point source $(0, 0)$: `ex3ExactSol 0 = 1`. -/
theorem ex3ExactSol_zero : ex3ExactSol 0 = 1 := by simp [ex3ExactSol_apply]
/-- Exact gradient `(2 x (1 + y^2), 2 y (1 + x^2))` of `ex3ExactSol`. -/
theorem hasGradientAt_ex3ExactSol (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt ex3ExactSol
      (WithLp.toLp 2 ![2 * x 0 * (1 + x 1 ^ 2), 2 * x 1 * (1 + x 0 ^ 2)]) x := by
  have h0 := (hasFDerivAt_const (1 : ℝ) x).add ((hasFDerivAt_coord 0 x).pow 2)
  have h1 := (hasFDerivAt_const (1 : ℝ) x).add ((hasFDerivAt_coord 1 x).pow 2)
  refine hasGradientAt_of_hasFDerivAt_euclidean (h0.mul h1) fun i ↦ ?_
  fin_cases i <;> simp [smul_eq_mul] <;> ring
/-- Closed-form evaluation of `∇ ex3ExactSol x`. -/
theorem gradient_ex3ExactSol (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ ex3ExactSol x = WithLp.toLp 2 ![2 * x 0 * (1 + x 1 ^ 2), 2 * x 1 * (1 + x 0 ^ 2)] :=
  (hasGradientAt_ex3ExactSol x).gradient
/-- Euclidean norm of `∇ ex3ExactSol x`. -/
theorem norm_gradient_ex3ExactSol (x : EuclideanSpace ℝ (Fin 2)) :
    ‖∇ ex3ExactSol x‖ =
      √(4 * x 0 ^ 2 * (1 + x 1 ^ 2) ^ 2 + 4 * x 1 ^ 2 * (1 + x 0 ^ 2) ^ 2) := by
  rw [gradient_ex3ExactSol, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  congr 1; ring
/-- Strict positivity `0 < ex3WaveSpeed x` at every nonzero point `x ≠ 0`. -/
theorem ex3WaveSpeed_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) : 0 < ex3WaveSpeed x := by
  rw [ex3WaveSpeed_apply]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h.1, h.2]
  have hrad : 0 < 4 * x 0 ^ 2 * (1 + x 1 ^ 2) ^ 2 + 4 * x 1 ^ 2 * (1 + x 0 ^ 2) ^ 2 := by
    rcases hne with h0 | h1
    · have hp : 0 < 4 * x 0 ^ 2 * (1 + x 1 ^ 2) ^ 2 := by positivity
      linarith [show 0 ≤ 4 * x 1 ^ 2 * (1 + x 0 ^ 2) ^ 2 by positivity]
    · have hp : 0 < 4 * x 1 ^ 2 * (1 + x 0 ^ 2) ^ 2 := by positivity
      linarith [show 0 ≤ 4 * x 0 ^ 2 * (1 + x 1 ^ 2) ^ 2 by positivity]
  exact one_div_pos.mpr (Real.sqrt_pos.mpr hrad)
/-- On `{x | x ≠ 0}`, `ex3ExactSol` solves `IsClassicalStaticHJSolutionOn 2` for
`generalizedEikonalHam 0 ex3WaveSpeed` with homogeneous right-hand side `0`. -/
theorem isClassicalStaticHJSolutionOn_ex3
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ : Γ ⊆ {x | x ≠ 0}) :
    IsClassicalStaticHJSolutionOn 2 {x | x ≠ 0} Γ (generalizedEikonalHam 0 ex3WaveSpeed)
      0 ex3ExactSol ex3ExactSol := by
  rw [isClassicalStaticHJSolutionOn_iff]
  refine ⟨hΓ, fun x _ ↦ ⟨(hasGradientAt_ex3ExactSol x).differentiableAt, ?_⟩, fun _ _ ↦ rfl⟩
  rw [generalizedEikonalHam_zero_vel _ _ _ _ rfl, norm_gradient_ex3ExactSol, ex3WaveSpeed_apply,
    one_div_one_div, sub_self]; rfl
private lemma quad_poly_deg_le_two (a₀ a₁ a₂ : ℝ) :
    (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X +
      Polynomial.C a₂ * Polynomial.X ^ 2).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
private lemma ex3_axis_polynomial (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 2 ∧
      (Polynomial.derivative P).eval 0 = ∇ ex3ExactSol x k ∧
      ∀ t : ℝ, ex3ExactSol (x + EuclideanSpace.single k t) = P.eval t := by
  fin_cases k
  · let c : ℝ := 1 + x 1 ^ 2
    let P : Polynomial ℝ :=
      Polynomial.C ((1 + x 0 ^ 2) * c) + Polynomial.C (2 * x 0 * c) * Polynomial.X +
        Polynomial.C c * Polynomial.X ^ 2
    refine ⟨P, quad_poly_deg_le_two _ _ _, ?_, ?_⟩
    · simp only [P, c, gradient_ex3ExactSol, Polynomial.derivative_add, Polynomial.derivative_C,
        Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_pow]; simp
    · intro t; simp only [P, c, ex3ExactSol_apply, PiLp.add_apply, PiLp.single_apply, Fin.isValue,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X]; norm_num; ring
  · let c : ℝ := 1 + x 0 ^ 2
    let P : Polynomial ℝ :=
      Polynomial.C (c * (1 + x 1 ^ 2)) + Polynomial.C (2 * x 1 * c) * Polynomial.X +
        Polynomial.C c * Polynomial.X ^ 2
    refine ⟨P, quad_poly_deg_le_two _ _ _, ?_, ?_⟩
    · simp only [P, c, gradient_ex3ExactSol, Polynomial.derivative_add, Polynomial.derivative_C,
        Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_pow]; simp
    · intro t; simp only [P, c, ex3ExactSol_apply, PiLp.add_apply, PiLp.single_apply, Fin.isValue,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X]; norm_num; ring
/-- Exact nonlinear `hjWeno5PartialLeft` differentiation of `ex3ExactSol` (zero truncation error)
for every `0 < ε`, `h ≠ 0`, coordinate direction `k`, and point `x`. -/
theorem ex3ExactSol_hjWeno5PartialLeft_exact {ε h : ℝ} (hε : 0 < ε) (hh : h ≠ 0)
    (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    NumericalAnalysis.hjWeno5PartialLeft ε h k ex3ExactSol x = ∇ ex3ExactSol x k := by
  obtain ⟨P, hdeg, hderiv, heval⟩ := ex3_axis_polynomial x k
  rw [NumericalAnalysis.hjWeno5PartialLeft_axis_polynomial hε hh k P (hdeg.trans (by omega)) heval,
    hderiv]
/-- Exact nonlinear `hjWeno7PartialLeft` differentiation of `ex3ExactSol` (zero truncation error)
for every `0 < ε`, `h ≠ 0`, coordinate direction `k`, and point `x`. -/
theorem ex3ExactSol_hjWeno7PartialLeft_exact {ε h : ℝ} (hε : 0 < ε) (hh : h ≠ 0)
    (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    NumericalAnalysis.hjWeno7PartialLeft ε h k ex3ExactSol x = ∇ ex3ExactSol x k := by
  obtain ⟨P, hdeg, hderiv, heval⟩ := ex3_axis_polynomial x k
  rw [NumericalAnalysis.hjWeno7PartialLeft_def, funext heval,
    NumericalAnalysis.hjWeno7DerivLeft_polynomial_exact hε hh P (hdeg.trans (by omega)) 0, hderiv]
/-- Exact nonlinear `hjWeno9PartialLeft` differentiation of `ex3ExactSol` (zero truncation error)
for every `0 < ε`, `h ≠ 0`, coordinate direction `k`, and point `x`. -/
theorem ex3ExactSol_hjWeno9PartialLeft_exact {ε h : ℝ} (hε : 0 < ε) (hh : h ≠ 0)
    (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    NumericalAnalysis.hjWeno9PartialLeft ε h k ex3ExactSol x = ∇ ex3ExactSol x k := by
  obtain ⟨P, hdeg, hderiv, heval⟩ := ex3_axis_polynomial x k
  rw [NumericalAnalysis.hjWeno9PartialLeft_def, funext heval,
    NumericalAnalysis.hjWeno9DerivLeft_polynomial_exact hε hh P (hdeg.trans (by omega)) 0, hderiv]
end BenchmarkEx3

/-! ### 5. 2D Anisotropic Benchmarks (`\label{2d_static_eikonal_3}`,
`\label{2d_static_eikonal_3_case3}`) -/
section BenchmarkEx4AndEx5
/-- Constant 2D ambient fluid velocity $\mathbf{v} \equiv (1 / 10, 1 / 5)$. -/
noncomputable def ex4Vel : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![1 / 10, 1 / 5]
@[simp, grind =] lemma ex4Vel_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex4Vel x = WithLp.toLp 2 ![1 / 10, 1 / 5] := rfl
/-- Exact 2D traveltime field $T(x, y) = \sin x \sin y$. -/
noncomputable def ex4ExactSol (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.sin (x 0) * Real.sin (x 1)
@[simp, grind =] lemma ex4ExactSol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex4ExactSol x = Real.sin (x 0) * Real.sin (x 1) := rfl
/-- Analytical wave speed $F(x, y) = |1 - \frac{1}{10}\cos x \sin y - \frac{1}{5}\sin x \cos y| /
\sqrt{\cos^2 x \sin^2 y + \sin^2 x \cos^2 y}$. -/
noncomputable def ex4WaveSpeed (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |1 - (1 / 10) * Real.cos (x 0) * Real.sin (x 1) -
    (1 / 5) * Real.sin (x 0) * Real.cos (x 1)| /
    √(Real.cos (x 0) ^ 2 * Real.sin (x 1) ^ 2 + Real.sin (x 0) ^ 2 * Real.cos (x 1) ^ 2)
@[simp, grind =] lemma ex4WaveSpeed_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex4WaveSpeed x =
      |1 - (1 / 10) * Real.cos (x 0) * Real.sin (x 1) -
        (1 / 5) * Real.sin (x 0) * Real.cos (x 1)| /
        √(Real.cos (x 0) ^ 2 * Real.sin (x 1) ^ 2 +
          Real.sin (x 0) ^ 2 * Real.cos (x 1) ^ 2) := rfl
/-- Homogeneous inflow boundary condition $T(x, y) = 0$ along $\{x = 0\} \cup \{y = 0\}$. -/
theorem ex4ExactSol_eq_zero_of_boundary {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 = 0 ∨ x 1 = 0) : ex4ExactSol x = 0 := by
  rcases hx with h | h <;> simp [ex4ExactSol_apply, h]
/-- Exact gradient $(\cos x \sin y, \sin x \cos y)$ of `ex4ExactSol`. -/
theorem hasGradientAt_ex4ExactSol (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt ex4ExactSol
      (WithLp.toLp 2 ![Real.cos (x 0) * Real.sin (x 1), Real.sin (x 0) * Real.cos (x 1)]) x := by
  have h0s := (hasFDerivAt_coord 0 x).sin; have h1s := (hasFDerivAt_coord 1 x).sin
  refine hasGradientAt_of_hasFDerivAt_euclidean (h0s.mul h1s) fun i ↦ ?_
  fin_cases i <;> simp [smul_eq_mul, mul_comm]
/-- Closed-form evaluation of `∇ ex4ExactSol x`. -/
theorem gradient_ex4ExactSol (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ ex4ExactSol x =
      WithLp.toLp 2 ![Real.cos (x 0) * Real.sin (x 1), Real.sin (x 0) * Real.cos (x 1)] :=
  (hasGradientAt_ex4ExactSol x).gradient
/-- Strict positivity $0 < 1 - \frac{1}{10}\cos x \sin y - \frac{1}{5}\sin x \cos y$ everywhere on
$\mathbb{R}^2$. -/
theorem ex4_drift_factor_pos (x : EuclideanSpace ℝ (Fin 2)) :
    0 < 1 - (1 / 10) * Real.cos (x 0) * Real.sin (x 1) -
      (1 / 5) * Real.sin (x 0) * Real.cos (x 1) := by
  have h1 : |Real.cos (x 0) * Real.sin (x 1)| ≤ 1 := by
    rw [abs_mul]
    nlinarith [Real.abs_cos_le_one (x 0), Real.abs_sin_le_one (x 1),
      abs_nonneg (Real.cos (x 0)), abs_nonneg (Real.sin (x 1))]
  have h2 : |Real.sin (x 0) * Real.cos (x 1)| ≤ 1 := by
    rw [abs_mul]
    nlinarith [Real.abs_sin_le_one (x 0), Real.abs_cos_le_one (x 1),
      abs_nonneg (Real.sin (x 0)), abs_nonneg (Real.cos (x 1))]
  linarith [le_abs_self (Real.cos (x 0) * Real.sin (x 1)),
    le_abs_self (Real.sin (x 0) * Real.cos (x 1))]
/-- Strict positivity of $\cos^2 x \sin^2 y + \sin^2 x \cos^2 y$ on $(0, 1)^2$. -/
theorem ex4_grad_sq_pos_of_mem_Ioo {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 ∈ Set.Ioo (0 : ℝ) 1) (hx1 : x 1 ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.cos (x 0) ^ 2 * Real.sin (x 1) ^ 2 + Real.sin (x 0) ^ 2 * Real.cos (x 1) ^ 2 := by
  have hc0 : 0 < Real.cos (x 0) := cos_pos_of_mem_Icc_zero_one (Set.Ioo_subset_Icc_self hx0)
  have hs1 : 0 < Real.sin (x 1) := sin_pos_of_mem_Ioc_zero_one ⟨hx1.1, hx1.2.le⟩
  have h1 : 0 < Real.cos (x 0) ^ 2 * Real.sin (x 1) ^ 2 := by positivity
  linarith [show 0 ≤ Real.sin (x 0) ^ 2 * Real.cos (x 1) ^ 2 by positivity]
/-- Strict positivity of `ex4WaveSpeed x` on $(0, 1)^2$. -/
theorem ex4WaveSpeed_pos_of_mem_Ioo {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 ∈ Set.Ioo (0 : ℝ) 1) (hx1 : x 1 ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ex4WaveSpeed x := by
  rw [ex4WaveSpeed_apply]
  exact div_pos (abs_pos.mpr (ex4_drift_factor_pos x).ne')
    (Real.sqrt_pos.mpr (ex4_grad_sq_pos_of_mem_Ioo hx0 hx1))
/-- Pointwise PDE identity `generalizedEikonalHam ex4Vel ex4WaveSpeed x (∇ ex4ExactSol x) = 0` on
$(0, 1)^2$. -/
theorem generalizedEikonalHam_ex4ExactSol_eq_zero {x : EuclideanSpace ℝ (Fin 2)}
    (_hx0 : x 0 ∈ Set.Ioo (0 : ℝ) 1) (_hx1 : x 1 ∈ Set.Ioo (0 : ℝ) 1) :
    generalizedEikonalHam ex4Vel ex4WaveSpeed x (∇ ex4ExactSol x) = 0 := by
  rw [generalizedEikonalHam_fin_two_eq, generalizedEikonal2D_apply, gradient_ex4ExactSol,
    ex4Vel_apply, ex4WaveSpeed_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hnum_ne : |1 - (1 / 10) * Real.cos (x 0) * Real.sin (x 1) -
      (1 / 5) * Real.sin (x 0) * Real.cos (x 1)| ≠ 0 :=
    (abs_pos.mpr (ex4_drift_factor_pos x).ne').ne'
  rw [show (Real.cos (x 0) * Real.sin (x 1)) ^ 2 + (Real.sin (x 0) * Real.cos (x 1)) ^ 2 =
      Real.cos (x 0) ^ 2 * Real.sin (x 1) ^ 2 + Real.sin (x 0) ^ 2 * Real.cos (x 1) ^ 2 by ring,
    show 1 - 1 / 10 * (Real.cos (x 0) * Real.sin (x 1)) -
        1 / 5 * (Real.sin (x 0) * Real.cos (x 1)) =
      1 - 1 / 10 * Real.cos (x 0) * Real.sin (x 1) -
        1 / 5 * Real.sin (x 0) * Real.cos (x 1) by ring,
    div_div_eq_mul_div, mul_div_cancel_left₀ _ hnum_ne, sub_self]
/-- Classical static Hamilton–Jacobi solution property of `ex4ExactSol` on $(0, 1)^2$. -/
theorem isClassicalStaticHJSolutionOn_ex4
    {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ : Γ ⊆ {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}) :
    IsClassicalStaticHJSolutionOn 2 {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}
      Γ (generalizedEikonalHam ex4Vel ex4WaveSpeed) 0 ex4ExactSol ex4ExactSol := by
  rw [isClassicalStaticHJSolutionOn_iff]
  exact ⟨hΓ, fun x hx ↦ ⟨(hasGradientAt_ex4ExactSol x).differentiableAt,
    generalizedEikonalHam_ex4ExactSol_eq_zero hx.1 hx.2⟩, fun _ _ ↦ rfl⟩
/-- Strongly $x$-aligned ambient fluid velocity $\mathbf{v} \equiv (1, 0)$. -/
noncomputable def ex5Vel : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![1, 0]
@[simp, grind =] lemma ex5Vel_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex5Vel x = WithLp.toLp 2 ![1, 0] := rfl
/-- Exact shifted traveltime field $T(x, y) = \sin x \sin y + 1$. -/
noncomputable def ex5ExactSol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (x 0) * Real.sin (x 1) + 1
@[simp, grind =] lemma ex5ExactSol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex5ExactSol x = Real.sin (x 0) * Real.sin (x 1) + 1 := rfl
/-- Analytical wave speed $F(x, y) = |1 - \cos x \sin y| / \sqrt{\cos^2 x \sin^2 y + \sin^2 x
\cos^2 y}$. -/
noncomputable def ex5WaveSpeed (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |1 - Real.cos (x 0) * Real.sin (x 1)| /
    √(Real.cos (x 0) ^ 2 * Real.sin (x 1) ^ 2 + Real.sin (x 0) ^ 2 * Real.cos (x 1) ^ 2)
@[simp, grind =] lemma ex5WaveSpeed_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex5WaveSpeed x =
      |1 - Real.cos (x 0) * Real.sin (x 1)| /
        √(Real.cos (x 0) ^ 2 * Real.sin (x 1) ^ 2 +
          Real.sin (x 0) ^ 2 * Real.cos (x 1) ^ 2) := rfl
/-- Inflow boundary condition $T(x, y) = 1$ along $\{x = 0\} \cup \{y = 0\}$. -/
theorem ex5ExactSol_eq_one_of_boundary {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 = 0 ∨ x 1 = 0) : ex5ExactSol x = 1 := by
  rcases hx with h | h <;> simp [ex5ExactSol_apply, h]
/-- Exact gradient $(\cos x \sin y, \sin x \cos y)$ of `ex5ExactSol`. -/
theorem hasGradientAt_ex5ExactSol (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt ex5ExactSol
      (WithLp.toLp 2 ![Real.cos (x 0) * Real.sin (x 1), Real.sin (x 0) * Real.cos (x 1)]) x := by
  have h0s := (hasFDerivAt_coord 0 x).sin; have h1s := (hasFDerivAt_coord 1 x).sin
  have hadd := (h0s.mul h1s).add (hasFDerivAt_const (1 : ℝ) x)
  rw [add_zero] at hadd; refine hasGradientAt_of_hasFDerivAt_euclidean hadd fun i ↦ ?_
  fin_cases i <;> simp [smul_eq_mul, mul_comm]
/-- Closed-form evaluation of `∇ ex5ExactSol x`. -/
theorem gradient_ex5ExactSol (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ ex5ExactSol x =
      WithLp.toLp 2 ![Real.cos (x 0) * Real.sin (x 1), Real.sin (x 0) * Real.cos (x 1)] :=
  (hasGradientAt_ex5ExactSol x).gradient
/-- On $(0, 1)^2$, the aligned drift term satisfies $0 < \cos x \sin y < 1$, hence
$0 < 1 - \cos x \sin y$. -/
theorem ex5_cos_mul_sin_mem_Ioo {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 ∈ Set.Ioo (0 : ℝ) 1) (hx1 : x 1 ∈ Set.Ioo (0 : ℝ) 1) :
    Real.cos (x 0) * Real.sin (x 1) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hc0 : 0 < Real.cos (x 0) := cos_pos_of_mem_Icc_zero_one (Set.Ioo_subset_Icc_self hx0)
  have hs1 : 0 < Real.sin (x 1) := sin_pos_of_mem_Ioc_zero_one ⟨hx1.1, hx1.2.le⟩
  refine ⟨mul_pos hc0 hs1, ?_⟩
  calc Real.cos (x 0) * Real.sin (x 1) ≤ 1 * Real.sin (x 1) :=
        mul_le_mul_of_nonneg_right (Real.cos_le_one _) hs1.le
    _ = Real.sin (x 1) := one_mul _
    _ < 1 := sin_lt_one_of_mem_Icc_zero_one (Set.Ioo_subset_Icc_self hx1)
/-- Strict positivity of `ex5WaveSpeed x` on $(0, 1)^2$. -/
theorem ex5WaveSpeed_pos_of_mem_Ioo {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 ∈ Set.Ioo (0 : ℝ) 1) (hx1 : x 1 ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ex5WaveSpeed x := by
  rw [ex5WaveSpeed_apply]
  exact div_pos (abs_pos.mpr (sub_pos.mpr (ex5_cos_mul_sin_mem_Ioo hx0 hx1).2).ne')
    (Real.sqrt_pos.mpr (ex4_grad_sq_pos_of_mem_Ioo hx0 hx1))
/-- Pointwise PDE identity `generalizedEikonalHam ex5Vel ex5WaveSpeed x (∇ ex5ExactSol x) = 0` on
$(0, 1)^2$. -/
theorem generalizedEikonalHam_ex5ExactSol_eq_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 ∈ Set.Ioo (0 : ℝ) 1) (hx1 : x 1 ∈ Set.Ioo (0 : ℝ) 1) :
    generalizedEikonalHam ex5Vel ex5WaveSpeed x (∇ ex5ExactSol x) = 0 := by
  rw [generalizedEikonalHam_fin_two_eq, generalizedEikonal2D_apply, gradient_ex5ExactSol,
    ex5Vel_apply, ex5WaveSpeed_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, sub_zero]
  have hnum_ne : |1 - Real.cos (x 0) * Real.sin (x 1)| ≠ 0 :=
    (abs_pos.mpr (sub_pos.mpr (ex5_cos_mul_sin_mem_Ioo hx0 hx1).2).ne').ne'
  rw [show (Real.cos (x 0) * Real.sin (x 1)) ^ 2 + (Real.sin (x 0) * Real.cos (x 1)) ^ 2 =
      Real.cos (x 0) ^ 2 * Real.sin (x 1) ^ 2 + Real.sin (x 0) ^ 2 * Real.cos (x 1) ^ 2 by ring,
    div_div_eq_mul_div, mul_div_cancel_left₀ _ hnum_ne, sub_self]
/-- Classical static Hamilton–Jacobi solution property of `ex5ExactSol` on $(0, 1)^2$. -/
theorem isClassicalStaticHJSolutionOn_ex5
    {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ : Γ ⊆ {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}) :
    IsClassicalStaticHJSolutionOn 2 {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}
      Γ (generalizedEikonalHam ex5Vel ex5WaveSpeed) 0 ex5ExactSol ex5ExactSol := by
  rw [isClassicalStaticHJSolutionOn_iff]
  exact ⟨hΓ, fun x hx ↦ ⟨(hasGradientAt_ex5ExactSol x).differentiableAt,
    generalizedEikonalHam_ex5ExactSol_eq_zero hx.1 hx.2⟩, fun _ _ ↦ rfl⟩
end BenchmarkEx4AndEx5

/-! ### 6. 3D Anisotropic Moving-Fluid Benchmark (`\label{3d_static_eikonal_7}`) -/
section BenchmarkEx6
/-- Constant 3D ambient fluid velocity $\mathbf{v} \equiv (1/10, 1/5, 3/10)$. -/
noncomputable def ex6Vel : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  fun _ ↦ WithLp.toLp 2 ![1 / 10, 1 / 5, 3 / 10]
@[simp, grind =] lemma ex6Vel_apply (x : EuclideanSpace ℝ (Fin 3)) :
    ex6Vel x = WithLp.toLp 2 ![1 / 10, 1 / 5, 3 / 10] := rfl
/-- Exact 3D traveltime field $T(x, y, z) = \sin x \sin y \sin z$. -/
noncomputable def ex6ExactSol (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)
@[simp, grind =] lemma ex6ExactSol_apply (x : EuclideanSpace ℝ (Fin 3)) :
    ex6ExactSol x = Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2) := rfl
/-- Analytical 3D wave speed $F(x, y, z) = |1 - \langle \mathbf{v}, \nabla T\rangle| / \|\nabla
T\|$ matching `ex6Vel` and `ex6ExactSol`. -/
noncomputable def ex6WaveSpeed (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  |1 - (1 / 10) * (Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) -
    (1 / 5) * (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)) -
    (3 / 10) * (Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2))| /
    √((Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) ^ 2 +
      (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)) ^ 2 +
      (Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)) ^ 2)
@[simp, grind =] lemma ex6WaveSpeed_apply (x : EuclideanSpace ℝ (Fin 3)) :
    ex6WaveSpeed x =
      |1 - (1 / 10) * (Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) -
        (1 / 5) * (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)) -
        (3 / 10) * (Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2))| /
        √((Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) ^ 2 +
          (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)) ^ 2 +
          (Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)) ^ 2) := rfl
/-- Boundary condition $T(x, y, z) = 0$ on the three inflow faces $\{x = 0\} \cup \{y = 0\} \cup
\{z = 0\}$. -/
theorem ex6ExactSol_eq_zero_of_boundary {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0) : ex6ExactSol x = 0 := by
  rcases hx with h | h | h <;> simp [ex6ExactSol_apply, h]
/-- Exact 3D gradient of `ex6ExactSol`. -/
theorem hasGradientAt_ex6ExactSol (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt ex6ExactSol
      (WithLp.toLp 2 ![Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2),
        Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2),
        Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)]) x := by
  have h0s := (hasFDerivAt_coord 0 x).sin; have h1s := (hasFDerivAt_coord 1 x).sin
  have h2s := (hasFDerivAt_coord 2 x).sin
  refine hasGradientAt_of_hasFDerivAt_euclidean ((h0s.mul h1s).mul h2s) fun i ↦ ?_
  fin_cases i <;> simp [smul_eq_mul] <;> ring
/-- Closed-form evaluation of `∇ ex6ExactSol x`. -/
theorem gradient_ex6ExactSol (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ ex6ExactSol x =
      WithLp.toLp 2 ![Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2),
        Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2),
        Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)] :=
  (hasGradientAt_ex6ExactSol x).gradient
private lemma ex6_inner_eq (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪ex6Vel x, ∇ ex6ExactSol x⟫_ℝ =
      (1 / 10) * (Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) +
      (1 / 5) * (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)) +
      (3 / 10) * (Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, ex6Vel_apply, gradient_ex6ExactSol]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    RCLike.inner_apply, conj_trivial]
  change (Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) * (1 / 10) +
      (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)) * (1 / 5) +
      (Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)) * (3 / 10) = _
  ring
/-- Uniform bound $|\langle \mathbf{v}, \nabla T(x)\rangle| \le 3 / 5 < 1$, implying
$0 < 1 - \langle \mathbf{v}, \nabla T(x)\rangle$ everywhere on $\mathbb{R}^3$. -/
theorem ex6_inner_le_three_fifths (x : EuclideanSpace ℝ (Fin 3)) :
    |⟪ex6Vel x, ∇ ex6ExactSol x⟫_ℝ| ≤ 3 / 5 ∧ 0 < 1 - ⟪ex6Vel x, ∇ ex6ExactSol x⟫_ℝ := by
  have hmul3 : ∀ {p q r : ℝ}, |p| ≤ 1 → |q| ≤ 1 → |r| ≤ 1 → |p * q * r| ≤ 1 := by
    intro p q r hp hq hr; rw [abs_mul, abs_mul]
    have hpq : |p| * |q| ≤ 1 := by nlinarith [abs_nonneg p, abs_nonneg q]
    nlinarith [abs_nonneg r, mul_nonneg (abs_nonneg p) (abs_nonneg q)]
  have hb1 : |Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)| ≤ 1 :=
    hmul3 (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
  have hb2 : |Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)| ≤ 1 :=
    hmul3 (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
  have hb3 : |Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)| ≤ 1 :=
    hmul3 (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
  have habs : |⟪ex6Vel x, ∇ ex6ExactSol x⟫_ℝ| ≤ 3 / 5 := by
    rw [ex6_inner_eq x]
    calc |(1 / 10) * (Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) +
            (1 / 5) * (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)) +
            (3 / 10) * (Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2))|
        ≤ |(1 / 10) * (Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) +
            (1 / 5) * (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2))| +
          |(3 / 10) * (Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2))| := abs_add_le _ _
      _ ≤ |(1 / 10) * (Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2))| +
          |(1 / 5) * (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2))| +
          |(3 / 10) * (Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2))| := by
            linarith [abs_add_le ((1 / 10) * (Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)))
              ((1 / 5) * (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)))]
      _ = (1 / 10) * |Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)| +
          (1 / 5) * |Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)| +
          (3 / 10) * |Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)| := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5),
              abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10)]
      _ ≤ 3 / 5 := by linarith
  exact ⟨habs, by linarith [le_abs_self (⟪ex6Vel x, ∇ ex6ExactSol x⟫_ℝ)]⟩
/-- Strict positivity of `‖∇ ex6ExactSol x‖` and `ex6WaveSpeed x` on $(0, 1)^3$. -/
theorem ex6WaveSpeed_pos {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ i : Fin 3, x i ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ‖∇ ex6ExactSol x‖ ∧ 0 < ex6WaveSpeed x := by
  have hc0 : 0 < Real.cos (x 0) := cos_pos_of_mem_Icc_zero_one (Set.Ioo_subset_Icc_self (hx 0))
  have hs1 : 0 < Real.sin (x 1) := sin_pos_of_mem_Ioc_zero_one ⟨(hx 1).1, (hx 1).2.le⟩
  have hs2 : 0 < Real.sin (x 2) := sin_pos_of_mem_Ioc_zero_one ⟨(hx 2).1, (hx 2).2.le⟩
  have hsq_pos :
      0 < (Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) ^ 2 +
        (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)) ^ 2 +
        (Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)) ^ 2 := by
    have h1 : 0 < (Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) ^ 2 := by positivity
    linarith [sq_nonneg (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)),
      sq_nonneg (Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2))]
  have hnorm : ‖∇ ex6ExactSol x‖ =
      √((Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) ^ 2 +
        (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)) ^ 2 +
        (Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)) ^ 2) := by
    rw [gradient_ex6ExactSol, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Real.norm_eq_abs, sq_abs]; rfl
  have hdrift : 0 < 1 - ⟪ex6Vel x, ∇ ex6ExactSol x⟫_ℝ := (ex6_inner_le_three_fifths x).2
  rw [ex6_inner_eq x] at hdrift
  have hsub_ne :
      1 - (1 / 10) * (Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) -
        (1 / 5) * (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)) -
        (3 / 10) * (Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)) ≠ 0 := by linarith
  refine ⟨by rw [hnorm]; exact Real.sqrt_pos.mpr hsq_pos, ?_⟩
  rw [ex6WaveSpeed_apply]; exact div_pos (abs_pos.mpr hsub_ne) (Real.sqrt_pos.mpr hsq_pos)
/-- Pointwise PDE identity `generalizedEikonalHam ex6Vel ex6WaveSpeed x (∇ ex6ExactSol x) = 0` on
$(0, 1)^3$. -/
theorem generalizedEikonalHam_ex6ExactSol_eq_zero {x : EuclideanSpace ℝ (Fin 3)}
    (_hx : ∀ i : Fin 3, x i ∈ Set.Ioo (0 : ℝ) 1) :
    generalizedEikonalHam ex6Vel ex6WaveSpeed x (∇ ex6ExactSol x) = 0 := by
  have hdrift : 0 < 1 - ⟪ex6Vel x, ∇ ex6ExactSol x⟫_ℝ := (ex6_inner_le_three_fifths x).2
  rw [ex6_inner_eq x] at hdrift
  rw [generalizedEikonalHam_fin_three_eq, generalizedEikonal3D_apply, gradient_ex6ExactSol,
    ex6Vel_apply, ex6WaveSpeed_apply]
  change √((Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) ^ 2 +
      (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)) ^ 2 +
      (Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)) ^ 2) -
    |1 - (1 / 10) * (Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) -
      (1 / 5) * (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)) -
      (3 / 10) * (Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2))| /
    (|1 - (1 / 10) * (Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) -
      (1 / 5) * (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)) -
      (3 / 10) * (Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2))| /
    √((Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) ^ 2 +
      (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)) ^ 2 +
      (Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)) ^ 2)) = 0
  have hnum_ne :
      |1 - (1 / 10) * (Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) -
        (1 / 5) * (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)) -
        (3 / 10) * (Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2))| ≠ 0 :=
    (abs_pos.mpr (by linarith)).ne'
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hnum_ne, sub_self]
/-- Classical static Hamilton–Jacobi solution property of `ex6ExactSol` on $(0, 1)^3$. -/
theorem isClassicalStaticHJSolutionOn_ex6
    {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    (hΓ : Γ ⊆ {x | ∀ i : Fin 3, x i ∈ Set.Ioo (0 : ℝ) 1}) :
    IsClassicalStaticHJSolutionOn 3 {x | ∀ i : Fin 3, x i ∈ Set.Ioo (0 : ℝ) 1}
      Γ (generalizedEikonalHam ex6Vel ex6WaveSpeed) 0 ex6ExactSol ex6ExactSol := by
  rw [isClassicalStaticHJSolutionOn_iff]
  exact ⟨hΓ, fun x hx ↦ ⟨(hasGradientAt_ex6ExactSol x).differentiableAt,
    generalizedEikonalHam_ex6ExactSol_eq_zero hx⟩, fun _ _ ↦ rfl⟩
end BenchmarkEx6

/-! ### 7. Two Incident Planar Wavefronts (`\label{2d_static_eikonal_6}`, `\label{ex6_F}`) -/
section BenchmarkEx7
/-- Constant $y$-aligned ambient fluid velocity $\mathbf{v} \equiv (0, 4 / 5)$. -/
noncomputable def ex7Vel : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![0, 4 / 5]
@[simp, grind =] lemma ex7Vel_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex7Vel x = WithLp.toLp 2 ![0, 4 / 5] := rfl
/-- Piecewise wave speed $F(x, y) = 2 - \frac{1}{2}\cos^2(\pi (y - \frac{1}{2}))$ for $0 \le y \le
1$ and $2$ otherwise. -/
noncomputable def ex7WaveSpeed (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 ≤ x 1 ∧ x 1 ≤ 1 then 2 - (1 / 2) * Real.cos (Real.pi * (x 1 - 1 / 2)) ^ 2 else 2
@[simp, grind =] lemma ex7WaveSpeed_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex7WaveSpeed x =
      if 0 ≤ x 1 ∧ x 1 ≤ 1 then 2 - (1 / 2) * Real.cos (Real.pi * (x 1 - 1 / 2)) ^ 2 else 2 := rfl
/-- Reflection map $(x, y) \mapsto (1 - x, y)$ across the symmetry axis $x = 1 / 2$. -/
noncomputable def reflectHalfX (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 - x 0, x 1]
@[simp, grind =] lemma reflectHalfX_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    reflectHalfX x 0 = 1 - x 0 := rfl
@[simp, grind =] lemma reflectHalfX_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    reflectHalfX x 1 = x 1 := rfl
@[simp] theorem reflectHalfX_involutive (x : EuclideanSpace ℝ (Fin 2)) :
    reflectHalfX (reflectHalfX x) = x := by
  ext i; fin_cases i <;> simp [reflectHalfX_apply_zero, reflectHalfX_apply_one]
/-- Uniform wave-speed enclosure $\frac{3}{2} \le F(x, y) \le 2$ everywhere on $\mathbb{R}^2$. -/
theorem ex7WaveSpeed_mem_Icc (x : EuclideanSpace ℝ (Fin 2)) :
    ex7WaveSpeed x ∈ Set.Icc (3 / 2 : ℝ) 2 := by
  rw [ex7WaveSpeed_apply]; split_ifs
  · have hcos_sq : Real.cos (Real.pi * (x 1 - 1 / 2)) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hcos_nn : 0 ≤ Real.cos (Real.pi * (x 1 - 1 / 2)) ^ 2 := sq_nonneg _
    exact ⟨by linarith, by linarith⟩
  · norm_num
/-- Strict subsonic ambient flow $\|\mathbf{v}\| = 4 / 5 < 3 / 2 \le F(x, y)$ everywhere on
$\mathbb{R}^2$. -/
theorem norm_ex7Vel_lt_ex7WaveSpeed (x : EuclideanSpace ℝ (Fin 2)) :
    ‖ex7Vel x‖ = 4 / 5 ∧ ‖ex7Vel x‖ < ex7WaveSpeed x := by
  have hnorm : ‖ex7Vel x‖ = 4 / 5 := by
    rw [ex7Vel_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [show (0 : ℝ) ^ 2 + (4 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hnorm, by linarith [(ex7WaveSpeed_mem_Icc x).1]⟩
/-- Exact reflection invariance $F(1 - x, y) = F(x, y)$ of `ex7WaveSpeed`. -/
theorem ex7WaveSpeed_reflectHalfX (x : EuclideanSpace ℝ (Fin 2)) :
    ex7WaveSpeed (reflectHalfX x) = ex7WaveSpeed x := by simp [ex7WaveSpeed_apply]
/-- For any differentiable function $T : \mathbb{R}^2 \to \mathbb{R}$ symmetric across $x = 1/2$
($T(1 - x, y) = T(x, y)$), its gradient satisfies
$\nabla T(1 - x, y) = (-\partial_x T(x, y), \partial_y T(x, y))$. -/
theorem gradient_of_symmetric_reflectHalfX {T : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hT : ∀ y, T (reflectHalfX y) = T y) {x : EuclideanSpace ℝ (Fin 2)}
    (hdiff : DifferentiableAt ℝ T (reflectHalfX x)) :
    ∇ T (reflectHalfX x) = WithLp.toLp 2 ![-(∇ T x 0), ∇ T x 1] := by
  let R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.comp (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        match i with
        | 0 => -(PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0)
        | 1 => PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have hR_apply : ∀ z : EuclideanSpace ℝ (Fin 2),
      R z 0 = -z 0 ∧ R z 1 = z 1 := fun z ↦ ⟨by simp [R], by simp [R]⟩
  have href_eq : reflectHalfX = fun y ↦ WithLp.toLp 2 ![1, 0] + R y := by
    ext y i; fin_cases i
    · simp [(hR_apply y).1, sub_eq_add_neg]
    · simp [(hR_apply y).2]
  have href_fderiv : HasFDerivAt reflectHalfX R x := by
    rw [href_eq]
    have hc : HasFDerivAt (fun y ↦ WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) + R y) (0 + R) x :=
      (hasFDerivAt_const (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)) x).add R.hasFDerivAt
    rwa [zero_add] at hc
  have hcomp : HasFDerivAt (fun y ↦ T (reflectHalfX y))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (∇ T (reflectHalfX x))).comp R)
      x := hdiff.hasGradientAt.hasFDerivAt.comp x href_fderiv
  have hcompT : HasFDerivAt T
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (∇ T (reflectHalfX x))).comp R) x := by simpa [funext hT] using hcomp
  have hgrad_x : HasGradientAt T
      (WithLp.toLp 2 ![-(∇ T (reflectHalfX x) 0), ∇ T (reflectHalfX x) 1]) x := by
    refine hasGradientAt_of_hasFDerivAt_euclidean hcompT fun i ↦ ?_
    rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
      Fin.sum_univ_two]
    fin_cases i <;> simp [(hR_apply _).1, (hR_apply _).2, RCLike.inner_apply]
  have hgx := hgrad_x.gradient
  have h0 : ∇ T x 0 = -(∇ T (reflectHalfX x) 0) := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hgx
  have h1 : ∇ T x 1 = ∇ T (reflectHalfX x) 1 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hgx
  ext i; fin_cases i
  · change ∇ T (reflectHalfX x) 0 = -(∇ T x 0); linarith
  · change ∇ T (reflectHalfX x) 1 = ∇ T x 1; exact h1.symm
/-- Exact reflection invariance of the 2D generalized Eikonal Hamiltonian under $(x, y) \mapsto (1
- x, y)$ for any $x = 1 / 2$ symmetric traveltime field $T$. -/
theorem ex7_generalizedEikonal2D_reflectHalfX_invariant {T : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hT : ∀ y, T (reflectHalfX y) = T y) {x : EuclideanSpace ℝ (Fin 2)}
    (hdiff : DifferentiableAt ℝ T (reflectHalfX x)) :
    generalizedEikonal2D 0 (4 / 5) (ex7WaveSpeed (reflectHalfX x))
        (∇ T (reflectHalfX x) 0) (∇ T (reflectHalfX x) 1) =
      generalizedEikonal2D 0 (4 / 5) (ex7WaveSpeed x) (∇ T x 0) (∇ T x 1) := by
  rw [ex7WaveSpeed_reflectHalfX, gradient_of_symmetric_reflectHalfX hT hdiff,
    generalizedEikonal2D_apply, generalizedEikonal2D_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq, zero_mul]
/-- Lax–Friedrichs viscosity parameter verification for `ex7Vel` and `ex7WaveSpeed` with $\alpha =
3 / 2$: $\alpha^x = 3 / 2 > 1$ and $\alpha^y = 23 / 10 > 23 / 15 \ge 1 + |v_2 / F(x)|$ everywhere
on $\mathbb{R}^2$. -/
theorem ex7_lfViscosity_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    let αx : ℝ := lfViscosityParam (3 / 2) 0
    let αy : ℝ := lfViscosityParam (3 / 2) (8 / 15)
    αx = 3 / 2 ∧ 1 < αx ∧ αy = 23 / 10 ∧
      1 + |(4 / 5 : ℝ) / ex7WaveSpeed x| ≤ 23 / 15 ∧
      (23 / 15 : ℝ) < αy ∧
      (∀ u v : ℝ, |generalizedEikonalDerivU 0 (4 / 5) (ex7WaveSpeed x) u v| < αx) ∧
      (∀ u v : ℝ, |generalizedEikonalDerivV 0 (4 / 5) (ex7WaveSpeed x) u v| < αy) := by
  intro αx αy
  have hF_lo : (3 / 2 : ℝ) ≤ ex7WaveSpeed x := (ex7WaveSpeed_mem_Icc x).1
  have hF_pos : 0 < ex7WaveSpeed x := lt_of_lt_of_le (by norm_num) hF_lo
  have hratio : |(4 / 5 : ℝ) / ex7WaveSpeed x| ≤ 8 / 15 := by
    rw [abs_of_pos (div_pos (by norm_num) hF_pos), div_le_iff₀ hF_pos]; linarith
  have hαx_eq : αx = 3 / 2 := by simp [αx, lfViscosityParam_apply]
  have hαy_eq : αy = 23 / 10 := by simp only [αy, lfViscosityParam_apply]; norm_num
  refine ⟨hαx_eq, by linarith, hαy_eq, by linarith, by linarith, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · exact abs_generalizedEikonalDerivU_lt_lfViscosityParam (by norm_num) le_rfl (by simp) hF_pos
  · exact abs_generalizedEikonalDerivV_lt_lfViscosityParam (by norm_num) (by norm_num) hratio hF_pos
end BenchmarkEx7

/-! ### 8. 3D Gaussian Wave-Speed (`\label{3d_application_example}`, `\label{3d_application}`) -/
section BenchmarkEx8
/-- Constant 3D ambient velocity $\mathbf{v} \equiv (2/5, 4/5, 6/5)$. -/
noncomputable def ex8Vel : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  fun _ ↦ WithLp.toLp 2 ![2 / 5, 4 / 5, 6 / 5]
@[simp, grind =] lemma ex8Vel_apply (x : EuclideanSpace ℝ (Fin 3)) :
    ex8Vel x = WithLp.toLp 2 ![2 / 5, 4 / 5, 6 / 5] := rfl
/-- Three-dimensional Gaussian wave-speed profile $F(x, y, z) = 2.7 - 0.5 y - 0.6 \exp(-10(x -
0.3)^2 - 15(y - 0.4)^2 - 20(z - 0.3)^2)$. -/
noncomputable def ex8GaussianWaveSpeed (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (27 / 10 : ℝ) - (1 / 2) * x 1 -
    (3 / 5) * Real.exp
      (-(10 * (x 0 - 3 / 10) ^ 2 + 15 * (x 1 - 2 / 5) ^ 2 + 20 * (x 2 - 3 / 10) ^ 2))
lemma ex8GaussianWaveSpeed_def :
    ex8GaussianWaveSpeed = fun x : EuclideanSpace ℝ (Fin 3) ↦
      (27 / 10 : ℝ) - (1 / 2) * x 1 -
        (3 / 5) * Real.exp
          (-(10 * (x 0 - 3 / 10) ^ 2 + 15 * (x 1 - 2 / 5) ^ 2 + 20 * (x 2 - 3 / 10) ^ 2)) := rfl
@[simp, grind =] lemma ex8GaussianWaveSpeed_apply (x : EuclideanSpace ℝ (Fin 3)) :
    ex8GaussianWaveSpeed x =
      (27 / 10 : ℝ) - (1 / 2) * x 1 -
        (3 / 5) * Real.exp
          (-(10 * (x 0 - 3 / 10) ^ 2 + 15 * (x 1 - 2 / 5) ^ 2 + 20 * (x 2 - 3 / 10) ^ 2)) := rfl
/-- Global $C^\infty$ smoothness (`ContDiff ℝ ⊤`) of `ex8GaussianWaveSpeed`. -/
theorem contDiff_ex8GaussianWaveSpeed : ContDiff ℝ ⊤ ex8GaussianWaveSpeed := by
  rw [ex8GaussianWaveSpeed_def]
  have hq : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦
      -(10 * (x 0 - 3 / 10) ^ 2 + 15 * (x 1 - 2 / 5) ^ 2 + 20 * (x 2 - 3 / 10) ^ 2)) := by
    refine (((contDiff_const.mul (((contDiff_coord 0).sub contDiff_const).pow 2)).add
      (contDiff_const.mul (((contDiff_coord 1).sub contDiff_const).pow 2))).add
      (contDiff_const.mul (((contDiff_coord 2).sub contDiff_const).pow 2))).neg
  exact (contDiff_const.sub (contDiff_const.mul (contDiff_coord 1))).sub
    (contDiff_const.mul hq.exp)
/-- Uniform wave-speed enclosure $\frac{8}{5} \le F(x, y, z) \le \frac{27}{10}$ throughout
$[0, 1]^3$. -/
theorem ex8GaussianWaveSpeed_mem_Icc {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 1) :
    ex8GaussianWaveSpeed x ∈ Set.Icc (8 / 5 : ℝ) (27 / 10) := by
  rw [ex8GaussianWaveSpeed_apply]
  have hexp_pos : 0 < Real.exp
      (-(10 * (x 0 - 3 / 10) ^ 2 + 15 * (x 1 - 2 / 5) ^ 2 + 20 * (x 2 - 3 / 10) ^ 2)) :=
    Real.exp_pos _
  have hexp_le : Real.exp
      (-(10 * (x 0 - 3 / 10) ^ 2 + 15 * (x 1 - 2 / 5) ^ 2 + 20 * (x 2 - 3 / 10) ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg (x 0 - 3 / 10), sq_nonneg (x 1 - 2 / 5), sq_nonneg (x 2 - 3 / 10)]
  have hy0 : 0 ≤ x 1 := (hx 1).1
  have hy1 : x 1 ≤ 1 := (hx 1).2
  exact ⟨by linarith, by linarith⟩
/-- Strictly subsonic ambient flow $\|\mathbf{v}\| = \sqrt{56 / 25} < 8 / 5 \le F(x, y, z)$
everywhere on $[0, 1]^3$, ensuring outward traveltime propagation from $(0.5, 0.5, 0.5)$. -/
theorem norm_ex8Vel_lt_ex8GaussianWaveSpeed {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 1) :
    ‖ex8Vel x‖ = √(56 / 25) ∧ ‖ex8Vel x‖ < 8 / 5 ∧ ‖ex8Vel x‖ < ex8GaussianWaveSpeed x := by
  have hnorm : ‖ex8Vel x‖ = √(56 / 25) := by
    rw [ex8Vel_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Real.norm_eq_abs,
      sq_abs]
    congr 1; norm_num
  have hlt : √(56 / 25 : ℝ) < 8 / 5 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 8 / 5)]; norm_num
  have hF_lo : (8 / 5 : ℝ) ≤ ex8GaussianWaveSpeed x := (ex8GaussianWaveSpeed_mem_Icc hx).1
  exact ⟨hnorm, by rw [hnorm]; exact hlt, by rw [hnorm]; exact lt_of_lt_of_le hlt hF_lo⟩
/-- Strict row diagonal dominance, positive Thomas pivots, and Varah stability for the 3D $i$-line
Newton Jacobian of `ex8Vel` and `ex8GaussianWaveSpeed` on any grid with $3 \le N_x$, $0 < \Delta
x, \Delta y, \Delta z$, $1 \le \alpha$, and nodal wave speeds $F_k = F(\mathbf{x}_k)$ with
$\mathbf{x}_k \in [0, 1]^3$. -/
theorem isStrictlyRowDiagDominant_ex8_lineNewtonJacobian3D {Nx : ℕ} (hNx : 3 ≤ Nx)
    {Δx Δy Δz α : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hΔz : 0 < Δz) (hα : 1 ≤ α)
    (pts : Fin (Nx - 2) → EuclideanSpace ℝ (Fin 3))
    (hpts : ∀ k i, pts k i ∈ Set.Icc (0 : ℝ) 1) (u v w : Fin (Nx - 2) → ℝ) :
    let αx : ℝ := lfViscosityParam α (1 / 4)
    let αy : ℝ := lfViscosityParam α (1 / 2)
    let αz : ℝ := lfViscosityParam α (3 / 4)
    let Hu : Fin (Nx - 2) → ℝ := fun k ↦
      generalizedEikonal3DDerivU (2 / 5) (4 / 5) (6 / 5) (ex8GaussianWaveSpeed (pts k))
        (u k) (v k) (w k)
    (lineNewtonJacobian3D Nx αx αy αz Δx Δy Δz Hu).IsStrictlyRowDiagDominant ∧
      0 < (lineNewtonJacobian3D Nx αx αy αz Δx Δy Δz Hu).det ∧
      (∀ k, 0 < Matrix.thomasPivots (lineJacobian3DDiag Nx αx αy αz Δx Δy Δz)
        (colJacobianSubdiag Nx Δx αx Hu) (colJacobianSuperdiag Nx Δx αx Hu) k) ∧
      (∀ Tline Fvec,
        ‖lineNewtonStep3D Nx αx αy αz Δx Δy Δz Hu Tline Fvec - Tline‖ ≤
          (αy / Δy + αz / Δz)⁻¹ * ‖Fvec‖) := by
  intro αx αy αz Hu
  have hαy : 0 < αy := by
    rw [show αy = α * (1 + 1 / 2) from lfViscosityParam_apply α (1 / 2)]; linarith
  have hαz : 0 < αz := by
    rw [show αz = α * (1 + 3 / 4) from lfViscosityParam_apply α (3 / 4)]; linarith
  have hHu : ∀ k, |Hu k| ≤ αx := by
    intro k
    have hF_lo : (8 / 5 : ℝ) ≤ ex8GaussianWaveSpeed (pts k) :=
      (ex8GaussianWaveSpeed_mem_Icc (hpts k)).1
    have hF_pos : 0 < ex8GaussianWaveSpeed (pts k) := lt_of_lt_of_le (by norm_num) hF_lo
    have hb : |(2 / 5 : ℝ) / ex8GaussianWaveSpeed (pts k)| ≤ 1 / 4 := by
      rw [abs_of_pos (div_pos (by norm_num) hF_pos), div_le_iff₀ hF_pos]; linarith
    exact abs_generalizedEikonal3DDerivU_le_lfViscosityParam hα (by norm_num) hb
  exact ⟨isStrictlyRowDiagDominant_lineNewtonJacobian3D hNx hΔx hΔy hΔz hαy hαz hHu,
    det_pos_lineNewtonJacobian3D hNx hΔx hΔy hΔz hαy hαz hHu,
    thomasPivots_pos_lineNewtonJacobian3D hNx hΔx hΔy hΔz hαy hαz hHu,
    norm_lineNewtonStep3D_sub_le hNx hΔx hΔy hΔz hαy hαz hHu⟩
end BenchmarkEx8
end Papers.arxiv_2608_01304
