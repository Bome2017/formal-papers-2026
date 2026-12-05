module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniele A. Di Pietro, Simon Mendez,
Aurelio E. Spadotto, "Numerical simulation of biological capsules based on interface-fitted
polygonal meshes", arXiv:2610.18172 (v1), https://arxiv.org/abs/2610.18172.
Original paper copyright (c) 2026 Daniele A. Di Pietro, Simon Mendez, Aurelio E. Spadotto,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_18172.CurvilinearMembrane

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Newtonian Stress, Weak Interface Stokes Balance, and Stationary Benchmarks (T1)-(T2)

Interface jump continuity (`[v]_γ · \hat{n}_γ = 0` and `[v]_γ · \hat{t}_γ = 0`), Newtonian Cauchy
stress `σ = 2 μ ∇_s v - p I`, two-dimensional Gauss-Green control-volume force balance, weak
interface Stokes variational formulation, Young-Laplace quiescent pressure jump, and circular
stationary convergence benchmarks (T1)-(T2) from Sections 2 and 4.1 of Di Pietro, Mendez, and
Spadotto (`arXiv:2610.18172v1`).

## Main declarations

- **Interface jumps & Newtonian stress**: `interfaceJump`,
  `interfaceJump_normal_and_tangent_eq_zero_iff`, `newtonianStress`,
  `newtonianStress_eq_smul_add_transpose`, `isSymm_newtonianStress`, `trace_newtonianStress`,
  `frobenius_inner_newtonianStress`, `interfaceTractionJump`,
  `interfaceTractionJump_newtonianStress_quiescent`.
- **Control-volume force balance & weak Stokes**: `tensorDiv2D`, `gradVec2D`,
  `splitRectBoundaryWork`, `controlVolume_split_rect_force_balance`, `weak_stokes_split_rect`,
  `quiescent_force_balance_iff_pressure_jump`,
  `pressure_jump_eq_neg_inner_of_quiescent_force_balance`,
  `existsUnique_zero_mean_piecewise_pressure`.
- **Stationary benchmarks (T1)-(T2)**: `isotropicArcLengthMap`, `benchmark_T1_strain_and_force`,
  `benchmark_T1_printed_jump_sign_counterexample`, `benchmark_T2_bending_force_and_pressure`.

## Source correspondence

- `capsHHO.tex`, Section 2 (`\label{sec:pm-model}`, lines 359-429:
  `\label{eq:stress}`) and Section 4.1 (`\label{subsec:test.convergence}`,
  lines 671-697: benchmarks (T1) and (T2)).

## Formalization Notes

- **Interface traction jump sign (lines 397, 421 vs lines 366, 684-696)**: under
  `[φ]_γ = φ|_{∂Ω_int} - φ|_{∂Ω_ext}` and outward normal `\hat{n}_γ` pointing from `Ω_int` to
  `Ω_ext`, Gauss-Green force balance yields `-[σ]_γ \hat{n}_γ + f_γ = 0`
  (`controlVolume_split_rect_force_balance`), matching benchmarks (T1)-(T2)
  (`benchmark_T1_strain_and_force`, `benchmark_T1_printed_jump_sign_counterexample`,
  `benchmark_T2_bending_force_and_pressure`).
-/

public section

namespace Papers.arxiv_2610_18172

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

private lemma continuous_euclidean_apply' {X : Type*} [TopologicalSpace X]
    {f : X → EuclideanSpace ℝ (Fin 2)} (hf : Continuous f) (i : Fin 2) :
    Continuous fun x ↦ f x i := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).continuous.comp hf

/-! ### Interface Jumps and Pointwise Newtonian Stress Tensor -/

/-- Interface jump `[ϕ]_γ = ϕ|_{∂Ω_int} - ϕ|_{∂Ω_ext}` of a field across the membrane. -/
def interfaceJump {α : Type*} [Sub α] (φInt φExt : α) : α := φInt - φExt
theorem interfaceJump_def {α : Type*} [Sub α] (φInt φExt : α) :
    interfaceJump φInt φExt = φInt - φExt := by rfl
@[simp, grind =] theorem interfaceJump_eq_sub {α : Type*} [Sub α] (φInt φExt : α) :
    interfaceJump φInt φExt = φInt - φExt := by rfl

/-- Normal mass-conservation jump `[v]_γ · \hat{n}_γ = 0` combined with tangential no-slip
`[v]_γ · \hat{t}_γ = 0` is equivalent to full vector continuity `vInt = vExt` across `γ`. -/
theorem interfaceJump_normal_and_tangent_eq_zero_iff
    {t : EuclideanSpace ℝ (Fin 2)} (ht : ‖t‖ = 1) (vInt vExt : EuclideanSpace ℝ (Fin 2)) :
    ⟪interfaceJump vInt vExt, outwardNormalRot t⟫_ℝ = 0 ∧
      ⟪interfaceJump vInt vExt, t⟫_ℝ = 0 ↔ vInt = vExt := by
  refine ⟨fun ⟨hn, ht0⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  have hexp := eq_inner_smul_add_inner_outwardNormalRot_smul ht (interfaceJump vInt vExt)
  rwa [ht0, hn, zero_smul, zero_smul, add_zero, interfaceJump_eq_sub, sub_eq_zero] at hexp

section NewtonianStress
variable (μ p : ℝ) (gradV gradW : Matrix (Fin 2) (Fin 2) ℝ)
/-- Pointwise Newtonian fluid Cauchy stress tensor `σ = (2 * μ) ∇_s v - p I`. -/
noncomputable def newtonianStress : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 * μ) • Matrix.infinitesimalStrain gradV - p • (1 : Matrix (Fin 2) (Fin 2) ℝ)
theorem newtonianStress_def : newtonianStress μ p gradV =
    (2 * μ) • Matrix.infinitesimalStrain gradV - p • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl
theorem newtonianStress_apply (i j : Fin 2) : newtonianStress μ p gradV i j =
    μ * (gradV i j + gradV j i) - p * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  rw [newtonianStress_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.infinitesimalStrain_apply, smul_eq_mul, smul_eq_mul]; ring
/-- Equivalent expanded form `σ = μ (∇v + ∇v^T) - p I`. -/
@[simp, grind =] theorem newtonianStress_eq_smul_add_transpose :
    newtonianStress μ p gradV = μ • (gradV + gradVᵀ) - p • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; simp only [newtonianStress_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
/-- The Newtonian Cauchy stress tensor is symmetric. -/
theorem isSymm_newtonianStress : (newtonianStress μ p gradV).IsSymm := by
  rw [Matrix.IsSymm, newtonianStress_def, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_smul, (Matrix.isSymm_infinitesimalStrain gradV).eq, Matrix.transpose_one]
/-- Trace of the planar Newtonian stress tensor: `\mathrm{tr}(σ) = 2 μ \mathrm{tr}(∇v) - 2 p`. -/
theorem trace_newtonianStress : (newtonianStress μ p gradV).trace = 2 * μ * gradV.trace - 2 * p :=
  by rw [newtonianStress_def, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_infinitesimalStrain, Matrix.trace_one, Fintype.card_fin]; norm_num [smul_eq_mul]
     ring
/-- Variational stress-power identity `σ : ∇w = 2 μ (∇_s v : ∇_s w) - p \mathrm{tr}(∇w)`. -/
theorem frobenius_inner_newtonianStress : ⟪newtonianStress μ p gradV, gradW⟫_ℝ =
    2 * μ * ⟪Matrix.infinitesimalStrain gradV, Matrix.infinitesimalStrain gradW⟫_ℝ -
      p * gradW.trace := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, newtonianStress_apply, Matrix.infinitesimalStrain_apply,
    Matrix.diag_apply, Matrix.one_apply, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte]; ring
end NewtonianStress

/-- Interface traction jump `[\sigma]_γ · n = (\sigmaInt - \sigmaExt) n` across `γ`. -/
noncomputable def interfaceTractionJump (σInt σExt : Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (interfaceJump σInt σExt).toEuclideanLin n
theorem interfaceTractionJump_def (σInt σExt : Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    interfaceTractionJump σInt σExt n = (interfaceJump σInt σExt).toEuclideanLin n := by rfl
@[simp, grind =] theorem interfaceTractionJump_eq_sub (σInt σExt : Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    interfaceTractionJump σInt σExt n = σInt.toEuclideanLin n - σExt.toEuclideanLin n := by
  rw [interfaceTractionJump_def, interfaceJump_eq_sub, map_sub, LinearMap.sub_apply]

/-- For a quiescent fluid (`gradV = 0`), `[\sigma]_γ n = -(pInt - pExt) • n`. -/
theorem interfaceTractionJump_newtonianStress_quiescent (μInt pInt μExt pExt : ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    interfaceTractionJump (newtonianStress μInt pInt 0) (newtonianStress μExt pExt 0) n =
      -(pInt - pExt) • n := by
  simp only [interfaceTractionJump_eq_sub, newtonianStress_eq_smul_add_transpose,
    Matrix.transpose_zero, add_zero, smul_zero, zero_sub, map_neg, map_smul, Matrix.toLpLin_one]
  ext i; simp; ring

/-! ### Control-Volume Force Balance and Weak Interface Stokes Formulation -/

/-- Planar 2-tensor divergence `(\nabla · \sigma(p))_i = ∑_j ∂\sigma_{ij}/∂x_j(p)` on `ℝ × ℝ`. -/
noncomputable def tensorDiv2D (σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  planeVec (fderiv ℝ (fun q ↦ σ q 0 0) p (1, 0) + fderiv ℝ (fun q ↦ σ q 0 1) p (0, 1))
    (fderiv ℝ (fun q ↦ σ q 1 0) p (1, 0) + fderiv ℝ (fun q ↦ σ q 1 1) p (0, 1))
theorem tensorDiv2D_def (σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) : tensorDiv2D σ p =
    planeVec (fderiv ℝ (fun q ↦ σ q 0 0) p (1, 0) + fderiv ℝ (fun q ↦ σ q 0 1) p (0, 1))
      (fderiv ℝ (fun q ↦ σ q 1 0) p (1, 0) + fderiv ℝ (fun q ↦ σ q 1 1) p (0, 1)) := by rfl

/-- Spatial velocity gradient matrix `(∇w(p))_{i,j} = ∂w_i/∂x_j(p)` on `ℝ × ℝ`. -/
noncomputable def gradVec2D (w : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
  if j = 0 then fderiv ℝ (fun q ↦ w q i) p (1, 0) else fderiv ℝ (fun q ↦ w q i) p (0, 1)
theorem gradVec2D_def (w : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) : gradVec2D w p =
    Matrix.of fun i j ↦
      if j = 0 then fderiv ℝ (fun q ↦ w q i) p (1, 0)
      else fderiv ℝ (fun q ↦ w q i) p (0, 1) := by rfl

/-- Outer boundary traction virtual work `∫_{∂X} ⟪σ \hat{n}_X, w⟫_ℝ` over `[a₁, b₁] × [a₂, b₂]`
split across `y = c` (`Ω_int` below `y = c` with `\hat{n}_γ = (0, 1)`, `Ω_ext` above `y = c`). -/
noncomputable def splitRectBoundaryWork (σInt σExt : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (w : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (a₁ b₁ a₂ c b₂ : ℝ) : ℝ :=
  ((∫ x in a₁..b₁, ⟪(σExt (x, b₂)).toEuclideanLin (planeVec 0 1), w (x, b₂)⟫_ℝ) -
    (∫ x in a₁..b₁, ⟪(σInt (x, a₂)).toEuclideanLin (planeVec 0 1), w (x, a₂)⟫_ℝ)) +
  ((∫ y in a₂..c, ⟪(σInt (b₁, y)).toEuclideanLin (planeVec 1 0), w (b₁, y)⟫_ℝ) +
    (∫ y in c..b₂, ⟪(σExt (b₁, y)).toEuclideanLin (planeVec 1 0), w (b₁, y)⟫_ℝ)) -
  ((∫ y in a₂..c, ⟪(σInt (a₁, y)).toEuclideanLin (planeVec 1 0), w (a₁, y)⟫_ℝ) +
    (∫ y in c..b₂, ⟪(σExt (a₁, y)).toEuclideanLin (planeVec 1 0), w (a₁, y)⟫_ℝ))

private lemma integral2_green_rect {σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hσ : ∀ i j, ContDiff ℝ 1 (fun q ↦ σ q i j))
    {w : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (hw : ContDiff ℝ 1 w) (a₁ b₁ y₁ y₂ : ℝ) :
    (∫ x in a₁..b₁, ∫ y in y₁..y₂,
      (⟪tensorDiv2D σ (x, y), w (x, y)⟫_ℝ + ⟪σ (x, y), gradVec2D w (x, y)⟫_ℝ)) =
    (((∫ x in a₁..b₁, ⟪(σ (x, y₂)).toEuclideanLin (planeVec 0 1), w (x, y₂)⟫_ℝ) -
        ∫ x in a₁..b₁, ⟪(σ (x, y₁)).toEuclideanLin (planeVec 0 1), w (x, y₁)⟫_ℝ) +
      ∫ y in y₁..y₂, ⟪(σ (b₁, y)).toEuclideanLin (planeVec 1 0), w (b₁, y)⟫_ℝ) -
    ∫ y in y₁..y₂, ⟪(σ (a₁, y)).toEuclideanLin (planeVec 1 0), w (a₁, y)⟫_ℝ := by
  have hw_c1 (i : Fin 2) : ContDiff ℝ 1 fun q ↦ w q i :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).contDiff.comp hw
  let col (j : Fin 2) (q : ℝ × ℝ) : ℝ := σ q 0 j * w q 0 + σ q 1 j * w q 1
  have hcol_c1 (j : Fin 2) : ContDiff ℝ 1 (col j) :=
    ((hσ 0 j).mul (hw_c1 0)).add ((hσ 1 j).mul (hw_c1 1))
  have hcol_fd (j : Fin 2) (q v : ℝ × ℝ) : fderiv ℝ (col j) q v =
      (fderiv ℝ (fun p ↦ σ p 0 j) q v * w q 0 + σ q 0 j * fderiv ℝ (fun p ↦ w p 0) q v) +
      (fderiv ℝ (fun p ↦ σ p 1 j) q v * w q 1 + σ q 1 j * fderiv ℝ (fun p ↦ w p 1) q v) := by
    have hd := DFunLike.congr_fun (((((hσ 0 j).differentiable one_ne_zero q).hasFDerivAt.mul
      ((hw_c1 0).differentiable one_ne_zero q).hasFDerivAt).add
      (((hσ 1 j).differentiable one_ne_zero q).hasFDerivAt.mul
      ((hw_c1 1).differentiable one_ne_zero q).hasFDerivAt)).fderiv) v
    change fderiv ℝ (col j) q v = _ at hd; rw [hd]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hpt (q : ℝ × ℝ) : fderiv ℝ (col 0) q (1, 0) + fderiv ℝ (col 1) q (0, 1) =
      ⟪tensorDiv2D σ q, w q⟫_ℝ + ⟪σ q, gradVec2D w q⟫_ℝ := by
    rw [hcol_fd 0 q (1, 0), hcol_fd 1 q (0, 1), tensorDiv2D_def, PiLp.inner_apply,
      Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, planeVec_apply_zero, planeVec_apply_one, RCLike.inner_apply,
      conj_trivial, gradVec2D_def, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte]; ring
  have hdiv_c : Continuous fun q ↦ fderiv ℝ (col 0) q (1, 0) + fderiv ℝ (col 1) q (0, 1) :=
    (((hcol_c1 0).continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      (((hcol_c1 1).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hmain := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt (col 0) (col 1)
    (fderiv ℝ (col 0)) (fderiv ℝ (col 1)) a₁ y₁ b₁ y₂
    (hcol_c1 0).continuous.continuousOn (hcol_c1 1).continuous.continuousOn
    (fun q _ ↦ ((hcol_c1 0).differentiable one_ne_zero q).hasFDerivAt)
    (fun q _ ↦ ((hcol_c1 1).differentiable one_ne_zero q).hasFDerivAt)
    (hdiv_c.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  have hc0 (x y : ℝ) : col 0 (x, y) = ⟪(σ (x, y)).toEuclideanLin (planeVec 1 0), w (x, y)⟫_ℝ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [col, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hc1 (x y : ℝ) : col 1 (x, y) = ⟪(σ (x, y)).toEuclideanLin (planeVec 0 1), w (x, y)⟫_ℝ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [col, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  simpa only [hpt, hc0, hc1] using hmain

private lemma slice_inner_intbl {σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ i j, ContDiff ℝ 1 (fun q ↦ σ q i j))
    {w : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (hw : Continuous w) (a₁ b₁ c : ℝ) :
    IntervalIntegrable (fun x ↦ ⟪(σ (x, c)).toEuclideanLin (planeVec 0 1), w (x, c)⟫_ℝ)
      MeasureTheory.volume a₁ b₁ := by
  have hwc : Continuous fun x ↦ w (x, c) := hw.comp (continuous_id.prodMk continuous_const)
  rw [show (fun x ↦ ⟪(σ (x, c)).toEuclideanLin (planeVec 0 1), w (x, c)⟫_ℝ) =
    fun x ↦ σ (x, c) 0 1 * w (x, c) 0 + σ (x, c) 1 1 * w (x, c) 1 from funext fun x ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]]
  exact ((((h 0 1).continuous.comp (continuous_id.prodMk continuous_const)).mul
    (continuous_euclidean_apply' hwc 0)).add (((h 1 1).continuous.comp
    (continuous_id.prodMk continuous_const)).mul
    (continuous_euclidean_apply' hwc 1))).intervalIntegrable a₁ b₁

/-- **Two-dimensional Gauss-Green control-volume force balance** along any constant test direction
`v ∈ ℝ^2` across `[a₁, b₁] × [a₂, b₂]` split at `y = c` (`\hat{n}_γ = (0, 1)`), showing the
interface force balance residual is `-[\sigma]_γ \hat{n}_γ + f_γ`. -/
theorem controlVolume_split_rect_force_balance {σInt σExt : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hσInt : ∀ i j, ContDiff ℝ 1 (fun q ↦ σInt q i j))
    (hσExt : ∀ i j, ContDiff ℝ 1 (fun q ↦ σExt q i j))
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : Continuous f)
    (v : EuclideanSpace ℝ (Fin 2)) (a₁ b₁ a₂ c b₂ : ℝ) :
    splitRectBoundaryWork σInt σExt (fun _ ↦ v) a₁ b₁ a₂ c b₂ + (∫ x in a₁..b₁, ⟪f x, v⟫_ℝ) =
      (∫ x in a₁..b₁, ∫ y in a₂..c, ⟪tensorDiv2D σInt (x, y), v⟫_ℝ) +
      (∫ x in a₁..b₁, ∫ y in c..b₂, ⟪tensorDiv2D σExt (x, y), v⟫_ℝ) +
      (∫ x in a₁..b₁,
        ⟪-interfaceTractionJump (σInt (x, c)) (σExt (x, c)) (planeVec 0 1) + f x, v⟫_ℝ) := by
  have hg0 (q : ℝ × ℝ) : gradVec2D (fun _ ↦ v) q = 0 := by ext i j; simp [gradVec2D_def]
  have h1 := integral2_green_rect hσInt (contDiff_const (c := v)) a₁ b₁ a₂ c
  have h2 := integral2_green_rect hσExt (contDiff_const (c := v)) a₁ b₁ c b₂
  simp only [hg0, inner_zero_right, add_zero] at h1 h2
  have hi_i := slice_inner_intbl hσInt (continuous_const (y := v)) a₁ b₁ c
  have hi_e := slice_inner_intbl hσExt (continuous_const (y := v)) a₁ b₁ c
  have hi_f := (Continuous.inner (𝕜 := ℝ) hf (continuous_const (y := v))).intervalIntegrable
    (μ := MeasureTheory.volume) a₁ b₁
  have hres : (∫ x in a₁..b₁,
      ⟪-interfaceTractionJump (σInt (x, c)) (σExt (x, c)) (planeVec 0 1) + f x, v⟫_ℝ) =
      (∫ x in a₁..b₁, ⟪f x, v⟫_ℝ) -
      ((∫ x in a₁..b₁, ⟪(σInt (x, c)).toEuclideanLin (planeVec 0 1), v⟫_ℝ) -
        ∫ x in a₁..b₁, ⟪(σExt (x, c)).toEuclideanLin (planeVec 0 1), v⟫_ℝ) := by
    rw [show (fun x ↦
      ⟪-interfaceTractionJump (σInt (x, c)) (σExt (x, c)) (planeVec 0 1) + f x, v⟫_ℝ) =
      fun x ↦ ⟪f x, v⟫_ℝ - (⟪(σInt (x, c)).toEuclideanLin (planeVec 0 1), v⟫_ℝ -
        ⟪(σExt (x, c)).toEuclideanLin (planeVec 0 1), v⟫_ℝ) from funext fun x ↦ by
          rw [interfaceTractionJump_eq_sub, inner_add_left, inner_neg_left, inner_sub_left]; ring,
      intervalIntegral.integral_sub hi_f (hi_i.sub hi_e), intervalIntegral.integral_sub hi_i hi_e]
  rw [h1, h2, hres, splitRectBoundaryWork]; ring

/-- **Weak variational formulation of the interface Stokes system** on
`[a₁, b₁] × [a₂, b₂]`: when bulk stress divergences vanish, interface balance
`-[σ]_γ \hat{n}_γ + f_γ = 0` holds on `y = c`, and `w` vanishes on `∂X`, bulk stress-power
equals `∫_{a₁}^{b₁} ⟪f_γ(x), w(x, c)⟫_ℝ dx`. -/
theorem weak_stokes_split_rect {σInt σExt : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hσInt : ∀ i j, ContDiff ℝ 1 (fun q ↦ σInt q i j))
    (hσExt : ∀ i j, ContDiff ℝ 1 (fun q ↦ σExt q i j))
    (hdivInt : ∀ q, tensorDiv2D σInt q = 0) (hdivExt : ∀ q, tensorDiv2D σExt q = 0)
    {a₁ b₁ a₂ c b₂ : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hbal : ∀ x, -interfaceTractionJump (σInt (x, c)) (σExt (x, c)) (planeVec 0 1) + f x = 0)
    {w : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (hw : ContDiff ℝ 1 w)
    (hw_bot : ∀ x, w (x, a₂) = 0) (hw_top : ∀ x, w (x, b₂) = 0)
    (hw_left : ∀ y, w (a₁, y) = 0) (hw_right : ∀ y, w (b₁, y) = 0) :
    (∫ x in a₁..b₁, ∫ y in a₂..c, ⟪σInt (x, y), gradVec2D w (x, y)⟫_ℝ) +
      (∫ x in a₁..b₁, ∫ y in c..b₂, ⟪σExt (x, y), gradVec2D w (x, y)⟫_ℝ) =
      ∫ x in a₁..b₁, ⟪f x, w (x, c)⟫_ℝ := by
  have h1 := integral2_green_rect hσInt hw a₁ b₁ a₂ c
  have h2 := integral2_green_rect hσExt hw a₁ b₁ c b₂
  simp only [hdivInt, hdivExt, inner_zero_left, zero_add, hw_bot, hw_top, hw_left, hw_right,
    inner_zero_right, intervalIntegral.integral_zero, sub_zero, add_zero] at h1 h2
  have hsub := (intervalIntegral.integral_sub (slice_inner_intbl hσInt hw.continuous a₁ b₁ c)
    (slice_inner_intbl hσExt hw.continuous a₁ b₁ c)).symm
  have hcongr : (∫ x in a₁..b₁,
      (⟪(σInt (x, c)).toEuclideanLin (planeVec 0 1), w (x, c)⟫_ℝ -
        ⟪(σExt (x, c)).toEuclideanLin (planeVec 0 1), w (x, c)⟫_ℝ)) =
      ∫ x in a₁..b₁, ⟪f x, w (x, c)⟫_ℝ := intervalIntegral.integral_congr fun x _ ↦ by
    have hx : f x = interfaceTractionJump (σInt (x, c)) (σExt (x, c)) (planeVec 0 1) := by
      simpa [neg_eq_iff_eq_neg] using eq_neg_of_add_eq_zero_right (hbal x)
    rw [hx, interfaceTractionJump_eq_sub, inner_sub_left]
  linarith

/-- Young-Laplace quiescent equilibrium: at `gradV = 0`, `-[\sigma]_γ n + f = 0` iff
`f = -(pInt - pExt) • n`. -/
theorem quiescent_force_balance_iff_pressure_jump
    (μInt pInt μExt pExt : ℝ) {n f : EuclideanSpace ℝ (Fin 2)} :
    -interfaceTractionJump (newtonianStress μInt pInt 0) (newtonianStress μExt pExt 0) n + f = 0 ↔
      f = -(pInt - pExt) • n := by
  rw [interfaceTractionJump_newtonianStress_quiescent, neg_smul, neg_neg]
  exact ⟨eq_neg_of_add_eq_zero_right, fun h ↦ by rw [h, add_neg_cancel]⟩

/-- Scalar Young-Laplace pressure jump `pInt - pExt = -⟪f, n⟫_ℝ` for unit normal `‖n‖ = 1`. -/
theorem pressure_jump_eq_neg_inner_of_quiescent_force_balance
    {μInt pInt μExt pExt : ℝ} {n f : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (hbal : -interfaceTractionJump (newtonianStress μInt pInt 0)
      (newtonianStress μExt pExt 0) n + f = 0) : pInt - pExt = -⟪f, n⟫_ℝ := by
  rw [(quiescent_force_balance_iff_pressure_jump μInt pInt μExt pExt).mp hbal,
    neg_smul, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]; ring

/-- Unique zero-mean piecewise-constant pressure `(pInt, pExt)` across `Ω = ΩInt ⊔ ΩExt` of positive
phase areas `areaInt > 0`, `areaExt > 0` from `pInt - pExt = Δp`. -/
theorem existsUnique_zero_mean_piecewise_pressure
    {areaInt areaExt : ℝ} (hInt : 0 < areaInt) (hExt : 0 < areaExt) (Δp : ℝ) :
    ∃! p : ℝ × ℝ, p.1 - p.2 = Δp ∧ areaInt * p.1 + areaExt * p.2 = 0 ∧
      p.1 = (areaExt / (areaInt + areaExt)) * Δp ∧
      p.2 = -(areaInt / (areaInt + areaExt)) * Δp := by
  have hsum : areaInt + areaExt ≠ 0 := by linarith
  refine ⟨((areaExt / (areaInt + areaExt)) * Δp, -(areaInt / (areaInt + areaExt)) * Δp),
    ⟨by field_simp [hsum]; ring, by field_simp [hsum]; ring, rfl, rfl⟩, ?_⟩
  rintro ⟨p₁, p₂⟩ ⟨hjump, hmean, -, -⟩; dsimp only at hjump hmean
  exact Prod.ext (by field_simp [hsum]; linear_combination areaExt * hjump + hmean)
    (by field_simp [hsum]; linear_combination -areaInt * hjump + hmean)

/-! ### Stationary Circular Convergence Benchmarks (T1) and (T2) -/

/-- Arc-length correspondence `η(η₀) = (R / R₀) η₀` induced by isotropic radial scaling. -/
noncomputable def isotropicArcLengthMap (R₀ R η₀ : ℝ) : ℝ := (R / R₀) * η₀
theorem isotropicArcLengthMap_def (R₀ R η₀ : ℝ) :
    isotropicArcLengthMap R₀ R η₀ = (R / R₀) * η₀ := by rfl
@[simp, grind =] theorem isotropicArcLengthMap_apply (R₀ R η₀ : ℝ) :
    isotropicArcLengthMap R₀ R η₀ = (R / R₀) * η₀ := by rfl

/-- Constant stretch derivative `dη / dη₀ = 1 + ε` under isotropic expansion `R = (1 + ε) R₀`. -/
theorem deriv_isotropicArcLengthMap {R₀ : ℝ} (hR₀ : R₀ ≠ 0) (ε η₀ : ℝ) :
    deriv (isotropicArcLengthMap R₀ ((1 + ε) * R₀)) η₀ = 1 + ε := by
  rw [show isotropicArcLengthMap R₀ ((1 + ε) * R₀) = fun s ↦ (1 + ε) * s from
    funext fun s ↦ by simp only [isotropicArcLengthMap_apply]; field_simp [hR₀]]
  exact ((hasDerivAt_id η₀).const_mul (1 + ε)).deriv.trans (mul_one _)

/-- **Stationary Benchmark (T1) — Pure Strain Response**: expanding `circleCurve R₀` (`0 < R₀`)
isotropically by `1 + ε` (`-1 < ε`) to `R = (1 + ε) R₀` with `(lamStr, 0)` yields strain `ε`,
tension `lamStr * ε`, force density `-(lamStr * ε / R) \hat{n}_γ`, and quiescent pressure jump
`pInt - pExt = lamStr * ε / R`. -/
theorem benchmark_T1_strain_and_force
    {R₀ ε : ℝ} (hR₀ : 0 < R₀) (hε : -1 < ε) (lamStr μInt pInt μExt pExt η : ℝ) :
    let R := (1 + ε) * R₀
    let stretch := fun s ↦ deriv (isotropicArcLengthMap R₀ R) ((R₀ / R) * s)
    let strain := membraneStrain stretch; let T := membraneTension lamStr strain
    let fγ := membraneForceDensity (circleCurve R) 0 T
    strain η = ε ∧ T η = lamStr * ε ∧
      fγ η = -(lamStr * ε / R) • curveNormal (circleCurve R) η ∧
      (-interfaceTractionJump (newtonianStress μInt pInt 0) (newtonianStress μExt pExt 0)
          (curveNormal (circleCurve R) η) + fγ η = 0 ↔ pInt - pExt = lamStr * ε / R) := by
  dsimp only; have hR : 0 < (1 + ε) * R₀ := mul_pos (by linarith) hR₀
  set R := (1 + ε) * R₀ with hR_def
  have hstrain (s : ℝ) : membraneStrain
      (fun τ ↦ deriv (isotropicArcLengthMap R₀ R) ((R₀ / R) * τ)) s = ε := by
    rw [membraneStrain_apply, hR_def, deriv_isotropicArcLengthMap hR₀.ne']; ring
  have hT : membraneTension lamStr
      (membraneStrain fun s ↦ deriv (isotropicArcLengthMap R₀ R) ((R₀ / R) * s)) =
      fun _ ↦ lamStr * ε := funext fun s ↦ by rw [membraneTension_apply, hstrain s]
  have hfγ : membraneForceDensity (circleCurve R) 0 (fun _ ↦ lamStr * ε) η =
      -(lamStr * ε / R) • curveNormal (circleCurve R) η := by
    rw [membraneForceDensity_def, bendingForceDensity_def, zero_mul, zero_smul, zero_add,
      strainForceDensity_circleCurve_const hR.ne']
  refine ⟨hstrain η, by rw [membraneTension_apply, hstrain η], by rw [hT, hfγ], ?_⟩
  rw [hT, hfγ, quiescent_force_balance_iff_pressure_jump, neg_smul, neg_smul, neg_inj]
  exact (smul_left_injective ℝ (curveNormal_ne_zero (norm_deriv_circleCurve hR.ne' η))).eq_iff.trans
    eq_comm

/-- Counterexample witnessing the sign discrepancy in `+[\sigma]_γ \hat{n}_γ + f_γ = 0`: for
benchmark (T1) with `0 < R₀`, `-1 < ε`, `ε ≠ 0`, and `lamStr ≠ 0`, `v = 0` and
`pInt - pExt = lamStr * ε / R` give `[\sigma]_γ \hat{n}_γ + f_γ ≠ 0`. -/
theorem benchmark_T1_printed_jump_sign_counterexample
    {R₀ ε lamStr : ℝ} (hR₀ : 0 < R₀) (hε : -1 < ε) (hε_ne : ε ≠ 0) (hlam : lamStr ≠ 0)
    (μInt pInt μExt pExt η : ℝ) (hp : pInt - pExt = lamStr * ε / ((1 + ε) * R₀)) :
    let R := (1 + ε) * R₀
    let fγ := membraneForceDensity (circleCurve R) 0 (fun _ ↦ lamStr * ε)
    interfaceTractionJump (newtonianStress μInt pInt 0) (newtonianStress μExt pExt 0)
        (curveNormal (circleCurve R) η) + fγ η ≠ 0 := by
  dsimp only; have hR : 0 < (1 + ε) * R₀ := mul_pos (by linarith) hR₀
  set R := (1 + ε) * R₀
  rw [interfaceTractionJump_newtonianStress_quiescent, hp, membraneForceDensity_def,
    bendingForceDensity_def, zero_mul, zero_smul, zero_add,
    strainForceDensity_circleCurve_const hR.ne', ← add_smul]
  intro hzero
  have hsc : -(lamStr * ε / R) + -(lamStr * ε / R) = 0 :=
    (smul_eq_zero.mp hzero).resolve_right (curveNormal_ne_zero (norm_deriv_circleCurve hR.ne' η))
  have hdiv : lamStr * ε / R = 0 := by linarith
  exact mul_ne_zero hlam hε_ne ((div_eq_zero_iff.mp hdiv).resolve_right hR.ne')

/-- **Stationary Benchmark (T2) — Pure Bending Response**: on `circleCurve R` (`0 < R`) with
`(0, lamBnd)` (`T = 0`), `f_γ = (lamBnd / (2 R^3)) \hat{n}_γ`, and quiescent force balance
`-[\sigma]_γ \hat{n}_γ + f_γ = 0` uniquely yields `pInt - pExt = -lamBnd / (2 R^3)`. -/
theorem benchmark_T2_bending_force_and_pressure
    {R : ℝ} (hR : 0 < R) (lamBnd μInt pInt μExt pExt η : ℝ) :
    let fγ := membraneForceDensity (circleCurve R) lamBnd (fun _ ↦ 0)
    fγ η = (lamBnd / (2 * R ^ 3)) • curveNormal (circleCurve R) η ∧
      (-interfaceTractionJump (newtonianStress μInt pInt 0) (newtonianStress μExt pExt 0)
          (curveNormal (circleCurve R) η) + fγ η = 0 ↔
        pInt - pExt = -lamBnd / (2 * R ^ 3)) := by
  dsimp only
  have hfγ : membraneForceDensity (circleCurve R) lamBnd (fun _ ↦ 0) η =
      (lamBnd / (2 * R ^ 3)) • curveNormal (circleCurve R) η := by
    rw [membraneForceDensity_def, strainForceDensity_circleCurve_const hR.ne', zero_div,
      neg_zero, zero_smul, add_zero, bendingForceDensity_circleCurve hR.ne']
  refine ⟨hfγ, ?_⟩
  rw [hfγ, quiescent_force_balance_iff_pressure_jump]
  refine (smul_left_injective ℝ
    (curveNormal_ne_zero (norm_deriv_circleCurve hR.ne' η))).eq_iff.trans ?_
  rw [neg_div]; constructor <;> intro h <;> linarith

end Papers.arxiv_2610_18172
