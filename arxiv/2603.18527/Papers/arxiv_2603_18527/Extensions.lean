module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juntao Wang, Jiwei Jia, Xinliang Liu,
   "Born-Preconditioned Learning for Iterative Neural PDE Solvers", arXiv:2603.18527,
   https://arxiv.org/abs/2603.18527. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2603_18527.BornSplitting
public import Papers.arxiv_2603_18527.RieszMetric

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Extensions to CDR Systems and Nonlinear PDEs via Newton-Born Linearization

This module formalizes Section 4.2 (`L562-692`) and Appendix A of
Wang, Jia, and Liu, *Born-Preconditioned Learning for Iterative Neural PDE Solvers*
(`arXiv:2603.18527`):

1. **Linear Convection-Diffusion-Reaction (CDR) splitting (`eq:cdr_pde`–`eq:cdr_G_symbol`)**:
   continuous Euclidean differential operators `contCdrOp`, `contCdrRefOp`, and
   `contCdrPerturbOp`, the pointwise decomposition
   `\mathcal{L}_{0,\mathrm{cdr}} u - \mathcal{L}_{\mathrm{cdr}} u = \mathcal{V}_{\mathrm{cdr}} u`
   for `κ = κ₀ + δκ`, `v = v₀ + δv`, `σ = σ₀ + δσ`, exact divergence-freeness of the 2D stream
   velocity `(∂_y ψ, -∂_x ψ)` via Clairaut's theorem (`ContDiffAt.isSymmSndFDerivAt`), discrete
   Born-CDR identity `1 - G_cdr * V_cdr = G_cdr * A_cdr`, Riesz-metric objective equivalence
   `lossBsRieszIntegral = lossBsGA = lossBsRiesz`, and the periodic CDR Fourier symbol
   `λ_cdr(ξ) = κ₀ |ξ|^2 + σ₀ + i (v₀ · ξ)` with high-frequency attenuation bound.
2. **Nonlinear PDE via Newton-Born linearization (`eq:nonlinear_residual`–`eq:newton_inner_iter`)**:
   nonlinear residual `nlResidual negLap f u = negLap u - u^2 - f`, exact Fréchet derivative
   `HasFDerivAt (nlResidual negLap f) (nlJacobianLM negLap u) u` with
   `J(u)h = negLap h - 2 u h`, exact quadratic residual collapse on one Newton step, discrete
   5-point Dirichlet Jacobian `discreteNLJacobian` built on
   `NumericalAnalysis.dirichletLaplacian2DMatrix`, spatial-mean reference Jacobian
   `discreteRefJacobian`, perturbation `discreteNewtonPerturb = diagonal (α + 2(u - ū))`,
   coercive `PosDef`/`IsUnit` invertibility, Born-Newton identity `1 - G_m V_m = G_m J_m`,
   Newton Riesz-metric loss equivalence, and inner iteration `newtonInnerStep`.
3. **Intended-domain non-vacuity witnesses**:
   exact divergence-freeness of `ψ(x, y) = x^2 * y` and a concrete `2 × 2` Dirichlet Newton-Born
   splitting satisfying `PosDef`, invertibility, and objective equivalence jointly.

## Main declarations

- `Papers.arxiv_2603_18527.partialDir`, `Papers.arxiv_2603_18527.divVec`,
  `Papers.arxiv_2603_18527.gradScalar`, `Papers.arxiv_2603_18527.negLapCont`,
  `Papers.arxiv_2603_18527.contCdrOp`, `Papers.arxiv_2603_18527.contCdrRefOp`,
  `Papers.arxiv_2603_18527.contCdrPerturbOp`,
  `Papers.arxiv_2603_18527.contCdrRefOp_sub_contCdrOp`,
  `Papers.arxiv_2603_18527.streamVelocity`,
  `Papers.arxiv_2603_18527.divVec_streamVelocity_eq_zero`,
  `Papers.arxiv_2603_18527.cdr_key_identity`, `Papers.arxiv_2603_18527.cdr_lossBsRiesz_equiv`,
  `Papers.arxiv_2603_18527.cdrSymbol`, `Papers.arxiv_2603_18527.cdrGreenSymbol`,
  `Papers.arxiv_2603_18527.cdrSymbol_ne_zero`, `Papers.arxiv_2603_18527.norm_cdrGreenSymbol_le`.
- `Papers.arxiv_2603_18527.nlResidual`, `Papers.arxiv_2603_18527.nlJacobianLM`,
  `Papers.arxiv_2603_18527.hasFDerivAt_nlResidual`, `Papers.arxiv_2603_18527.newtonUpdate`,
  `Papers.arxiv_2603_18527.nlResidual_newtonUpdate_of_solve`,
  `Papers.arxiv_2603_18527.newtonBenchmarkRHS`, `Papers.arxiv_2603_18527.spatialMean`,
  `Papers.arxiv_2603_18527.discreteNLJacobian`, `Papers.arxiv_2603_18527.discreteRefJacobian`,
  `Papers.arxiv_2603_18527.discreteLapDomRefJacobian`,
  `Papers.arxiv_2603_18527.discreteNewtonPerturb`,
  `Papers.arxiv_2603_18527.discreteNewtonPerturb_eq_diagonal`,
  `Papers.arxiv_2603_18527.posDef_discreteRefJacobian`,
  `Papers.arxiv_2603_18527.isUnit_discreteRefJacobian`,
  `Papers.arxiv_2603_18527.newton_born_identity`, `Papers.arxiv_2603_18527.lossBsNewton_equiv`,
  `Papers.arxiv_2603_18527.newtonInnerStep`,
  `Papers.arxiv_2603_18527.newtonInnerStep_exact_oneStep`,
  `Papers.arxiv_2603_18527.extensions_cdr_newton_witness`.

## Source correspondence

- `main.tex` (`arXiv:2603.18527`):
  - Section 4.2.1 (`v_x = ∂_y ψ, v_y = -∂_x ψ`, `L571-573`): `streamVelocity`,
    `divVec_streamVelocity_eq_zero`.
  - Section 4.2.2 (`L618-635`): `newtonBenchmarkRHS`, `nlResidual`, `newtonUpdate`.
  - Appendix A.1 (`\label{app:cdr_nl_full}`, `\label{eq:cdr_pde}`–`\label{eq:cdr_G_symbol}`):
    `contCdrOp`, `contCdrRefOp`, `contCdrPerturbOp`, `contCdrRefOp_sub_contCdrOp`,
    `cdr_key_identity`, `cdr_lossBsRiesz_equiv`, `cdrSymbol`, `cdrGreenSymbol`,
    `cdrSymbol_ne_zero`, `norm_cdrGreenSymbol_le`.
  - Appendix A.2 (`\label{eq:nonlinear_residual}`–`\label{eq:newton_inner_iter}`):
    `nlResidual`, `nlJacobianLM`, `hasFDerivAt_nlResidual`, `discreteNLJacobian`,
    `discreteRefJacobian`, `discreteNewtonPerturb`, `newton_born_identity`,
    `lossBsNewton_equiv`, `newtonInnerStep`, `newtonInnerStep_exact_oneStep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_18527

open scoped Matrix InnerProductSpace ContDiff

/-! ### 1. Continuous and Discrete Convection-Diffusion-Reaction (CDR) Splitting -/

section ContinuousCDR

/-- Partial derivative `∂_i f(x)` along coordinate basis vector `EuclideanSpace.single i 1` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def partialDir {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Definitional expansion of `partialDir`. -/
theorem partialDir_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    partialDir f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by rfl

/-- Divergence `∇ · F(x) = ∑ i, ∂_i F_i(x)` of a vector field on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def divVec {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, partialDir (fun y ↦ F y i) x i

/-- Definitional expansion of `divVec`. -/
theorem divVec_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    divVec F x = ∑ i : Fin d, partialDir (fun y ↦ F y i) x i := by rfl

/-- Gradient `∇ u(x)` represented by coordinate partials `i ↦ ∂_i u(x)`. -/
noncomputable def gradScalar {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  partialDir u x i

/-- Definitional expansion of `gradScalar`. -/
theorem gradScalar_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradScalar u x i = partialDir u x i := by rfl

/-- Negative Laplacian `-Δ u(x) = - ∑ i, ∂_i (∂_i u)(x)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def negLapCont {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -∑ i : Fin d, partialDir (fun y ↦ gradScalar u y i) x i

/-- Definitional expansion of `negLapCont`. -/
theorem negLapCont_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    negLapCont u x = -∑ i : Fin d, partialDir (fun y ↦ gradScalar u y i) x i := by rfl

/-- Heterogeneous CDR differential operator (`eq:cdr_pde`):
`\mathcal{L}_{cdr} u(x) = -∇ · (κ ∇u)(x) + v(x) · ∇u(x) + σ(x) u(x)`. -/
noncomputable def contCdrOp {d : ℕ} (κ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (σ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -divVec (fun y i ↦ κ y * gradScalar u y i) x +
    (∑ i : Fin d, v x i * gradScalar u x i) + σ x * u x

/-- Definitional expansion of `contCdrOp`. -/
theorem contCdrOp_def {d : ℕ} (κ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (σ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    contCdrOp κ v σ u x =
      -divVec (fun y i ↦ κ y * gradScalar u y i) x +
        (∑ i : Fin d, v x i * gradScalar u x i) + σ x * u x := by rfl

/-- Constant-coefficient reference CDR operator (`eq:cdr_L0`):
`\mathcal{L}_{0,cdr} u(x) = -κ₀ Δu(x) + v₀ · ∇u(x) + σ₀ u(x)`. -/
noncomputable def contCdrRefOp {d : ℕ} (κ₀ : ℝ) (v₀ : Fin d → ℝ) (σ₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  κ₀ * negLapCont u x + (∑ i : Fin d, v₀ i * gradScalar u x i) + σ₀ * u x

/-- Definitional expansion of `contCdrRefOp`. -/
theorem contCdrRefOp_def {d : ℕ} (κ₀ : ℝ) (v₀ : Fin d → ℝ) (σ₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    contCdrRefOp κ₀ v₀ σ₀ u x =
      κ₀ * negLapCont u x + (∑ i : Fin d, v₀ i * gradScalar u x i) + σ₀ * u x := by rfl

/-- CDR perturbation operator (`eq:cdr_V`):
`\mathcal{V}_{cdr} u(x) = ∇ · (δκ ∇u)(x) - δv(x) · ∇u(x) - δσ(x) u(x)`. -/
noncomputable def contCdrPerturbOp {d : ℕ} (δκ : EuclideanSpace ℝ (Fin d) → ℝ)
    (δv : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (δσ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  divVec (fun y i ↦ δκ y * gradScalar u y i) x -
    (∑ i : Fin d, δv x i * gradScalar u x i) - δσ x * u x

/-- Definitional expansion of `contCdrPerturbOp`. -/
theorem contCdrPerturbOp_def {d : ℕ} (δκ : EuclideanSpace ℝ (Fin d) → ℝ)
    (δv : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (δσ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    contCdrPerturbOp δκ δv δσ u x =
      divVec (fun y i ↦ δκ y * gradScalar u y i) x -
        (∑ i : Fin d, δv x i * gradScalar u x i) - δσ x * u x := by rfl

/-- **Continuous CDR splitting identity (`eq:cdr_L0`, `eq:cdr_V`)**:
for `κ = κ₀ + δκ`, `v = v₀ + δv`, `σ = σ₀ + δσ`, under pointwise differentiability of the
coordinate fluxes at `x`, `contCdrRefOp κ₀ v₀ σ₀ u x - contCdrOp κ v σ u x =
contCdrPerturbOp δκ δv δσ u x`. -/
theorem contCdrRefOp_sub_contCdrOp {d : ℕ} (κ₀ : ℝ) (δκ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v₀ : Fin d → ℝ) (δv : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (σ₀ : ℝ) (δσ u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hgrad : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ gradScalar u y i) x)
    (hflux : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ δκ y * gradScalar u y i) x) :
    contCdrRefOp κ₀ v₀ σ₀ u x -
        contCdrOp (fun y ↦ κ₀ + δκ y) (fun y i ↦ v₀ i + δv y i) (fun y ↦ σ₀ + δσ y) u x =
      contCdrPerturbOp δκ δv δσ u x := by
  have hdiv : divVec (fun y i ↦ (κ₀ + δκ y) * gradScalar u y i) x =
      -κ₀ * negLapCont u x + divVec (fun y i ↦ δκ y * gradScalar u y i) x := by
    rw [divVec_def, divVec_def, negLapCont_def]
    have hpt : ∀ i : Fin d,
        partialDir (fun y ↦ (κ₀ + δκ y) * gradScalar u y i) x i =
          κ₀ * partialDir (fun y ↦ gradScalar u y i) x i +
            partialDir (fun y ↦ δκ y * gradScalar u y i) x i := fun i ↦ by
      have hfun : (fun y ↦ (κ₀ + δκ y) * gradScalar u y i) =
          (fun y ↦ κ₀ * gradScalar u y i) + (fun y ↦ δκ y * gradScalar u y i) := by
        ext y; simp [add_mul]
      rw [partialDir_def, hfun, fderiv_add ((hgrad i).const_mul κ₀) (hflux i),
        fderiv_const_mul (hgrad i) κ₀]
      simp only [add_apply, smul_apply, smul_eq_mul, partialDir_def]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hadv : (∑ i : Fin d, (v₀ i + δv x i) * gradScalar u x i) =
      (∑ i : Fin d, v₀ i * gradScalar u x i) + (∑ i : Fin d, δv x i * gradScalar u x i) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [contCdrRefOp_def, contCdrOp_def, contCdrPerturbOp_def, hdiv, hadv]
  ring

/-- 2D incompressible stream-function velocity (`L572`):
`v_x = ∂_1 ψ`, `v_y = -∂_0 ψ`. -/
noncomputable def streamVelocity (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![partialDir ψ x 1, -partialDir ψ x 0]

/-- Definitional expansion of `streamVelocity`. -/
theorem streamVelocity_def (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    streamVelocity ψ x = ![partialDir ψ x 1, -partialDir ψ x 0] := by rfl

/-- **Incompressibility of stream-function velocity (`L570-573`)**:
if `ψ` is `C^2` at `x : EuclideanSpace ℝ (Fin 2)`, then `∇ · streamVelocity ψ = 0` at `x`
by symmetry of second Fréchet derivatives (`ContDiffAt.isSymmSndFDerivAt`). -/
theorem divVec_streamVelocity_eq_zero {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hψ : ContDiffAt ℝ 2 ψ x) :
    divVec (streamVelocity ψ) x = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hdiff : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hpartial0 : partialDir (fun y ↦ streamVelocity ψ y 0) x 0 =
      fderiv ℝ (fderiv ℝ ψ) x e₀ e₁ := by
    change fderiv ℝ (fun y ↦ fderiv ℝ ψ y e₁) x e₀ = _
    have hlin : (fun y ↦ fderiv ℝ ψ y e₁) =
        (ContinuousLinearMap.apply ℝ ℝ e₁) ∘ (fderiv ℝ ψ) := rfl
    rw [hlin, fderiv_comp x (ContinuousLinearMap.apply ℝ ℝ e₁).differentiableAt hdiff,
      ContinuousLinearMap.fderiv]
    rfl
  have hpartial1 : partialDir (fun y ↦ streamVelocity ψ y 1) x 1 =
      -fderiv ℝ (fderiv ℝ ψ) x e₁ e₀ := by
    change fderiv ℝ (fun y ↦ -(fderiv ℝ ψ y e₀)) x e₁ = _
    have hlin : (fun y ↦ fderiv ℝ ψ y e₀) =
        (ContinuousLinearMap.apply ℝ ℝ e₀) ∘ (fderiv ℝ ψ) := rfl
    have hfun : (fun y ↦ -(fderiv ℝ ψ y e₀)) = -(fun y ↦ fderiv ℝ ψ y e₀) := rfl
    rw [hfun, fderiv_neg, neg_apply, hlin,
      fderiv_comp x (ContinuousLinearMap.apply ℝ ℝ e₀).differentiableAt hdiff,
      ContinuousLinearMap.fderiv]
    rfl
  have hsym : fderiv ℝ (fderiv ℝ ψ) x e₀ e₁ = fderiv ℝ (fderiv ℝ ψ) x e₁ e₀ :=
    (hψ.isSymmSndFDerivAt (by simp)).eq e₀ e₁
  rw [divVec_def, Fin.sum_univ_two, hpartial0, hpartial1, hsym]
  ring

end ContinuousCDR

section DiscreteAndSymbolCDR

open MeasureTheory

/-- **Discrete CDR Born identity (`eq:cdr_identity`)**: under `A_cdr = L₀ - V_cdr` and
`IsUnit L₀` with `G_cdr := L₀⁻¹`, `1 - G_cdr * V_cdr = G_cdr * A_cdr`. -/
theorem cdr_key_identity {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A_cdr L₀ V_cdr : Matrix ι ι R} (hL : IsUnit L₀) (hsplit : A_cdr = L₀ - V_cdr) :
    let G_cdr : Matrix ι ι R := L₀⁻¹
    1 - G_cdr * V_cdr = G_cdr * A_cdr :=
  (key_identity hL hsplit).1

/-- **CDR Riesz-metric objective equivalence (`eq:cdr_bs_loss`, `eq:cdr_bs_loss_eq`)**:
re-instantiating `(G_η, A, V_η) ↦ (G_cdr, A_cdr, V_cdr)` preserves
`lossBsRieszIntegral = lossBsGA = lossBsRiesz`, and at `M = (G_cdr * A_cdr)⁻¹` all vanish when
`IsUnit A_cdr`. -/
theorem cdr_lossBsRiesz_equiv {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A_cdr L₀ V_cdr : Matrix ι ι 𝕜} (hL : IsUnit L₀) (hsplit : A_cdr = L₀ - V_cdr)
    (M : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 ι) (D : Measure (EuclideanSpace 𝕜 ι)) :
    let G_cdr : Matrix ι ι 𝕜 := L₀⁻¹
    lossBsRieszIntegral G_cdr V_cdr M D = lossBsGA G_cdr A_cdr M D ∧
      lossBsGA G_cdr A_cdr M D = lossBsRiesz G_cdr A_cdr M D := by
  obtain ⟨h1, h2, _⟩ := prop_riesz_map hL hsplit M D
  exact ⟨h1, h2⟩

/-- CDR constant-coefficient operator Fourier symbol (`eq:cdr_G_symbol` denominator):
`λ_cdr(ξ) = κ₀ |ξ|^2 + σ₀ + i (v₀ · ξ)`. -/
noncomputable def cdrSymbol {d : ℕ} (κ₀ : ℝ) (v₀ : Fin d → ℝ) (σ₀ : ℝ) (ξ : Fin d → ℝ) : ℂ :=
  ((κ₀ * ∑ α : Fin d, ξ α ^ 2 + σ₀ : ℝ) : ℂ) +
    Complex.I * ((∑ α : Fin d, v₀ α * ξ α : ℝ) : ℂ)

/-- Definitional expansion of `cdrSymbol`. -/
theorem cdrSymbol_def {d : ℕ} (κ₀ : ℝ) (v₀ : Fin d → ℝ) (σ₀ : ℝ) (ξ : Fin d → ℝ) :
    cdrSymbol κ₀ v₀ σ₀ ξ =
      ((κ₀ * ∑ α : Fin d, ξ α ^ 2 + σ₀ : ℝ) : ℂ) +
        Complex.I * ((∑ α : Fin d, v₀ α * ξ α : ℝ) : ℂ) := by rfl

/-- Real part of `cdrSymbol` is `κ₀ |ξ|^2 + σ₀`. -/
@[simp]
theorem cdrSymbol_re {d : ℕ} (κ₀ : ℝ) (v₀ : Fin d → ℝ) (σ₀ : ℝ) (ξ : Fin d → ℝ) :
    (cdrSymbol κ₀ v₀ σ₀ ξ).re = κ₀ * ∑ α : Fin d, ξ α ^ 2 + σ₀ := by
  rw [cdrSymbol_def, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im,
    neg_zero, add_zero]

/-- Imaginary part of `cdrSymbol` is `v₀ · ξ`. -/
@[simp]
theorem cdrSymbol_im {d : ℕ} (κ₀ : ℝ) (v₀ : Fin d → ℝ) (σ₀ : ℝ) (ξ : Fin d → ℝ) :
    (cdrSymbol κ₀ v₀ σ₀ ξ).im = ∑ α : Fin d, v₀ α * ξ α := by
  rw [cdrSymbol_def, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re,
    zero_add]

/-- Periodic CDR reference Green Fourier symbol (`eq:cdr_G_symbol`):
`Ĝ_cdr(ξ) = (κ₀ |ξ|^2 + i (v₀ · ξ) + σ₀)⁻¹`. -/
noncomputable def cdrGreenSymbol {d : ℕ} (κ₀ : ℝ) (v₀ : Fin d → ℝ) (σ₀ : ℝ) (ξ : Fin d → ℝ) : ℂ :=
  (cdrSymbol κ₀ v₀ σ₀ ξ)⁻¹

/-- Definitional expansion of `cdrGreenSymbol`. -/
theorem cdrGreenSymbol_def {d : ℕ} (κ₀ : ℝ) (v₀ : Fin d → ℝ) (σ₀ : ℝ) (ξ : Fin d → ℝ) :
    cdrGreenSymbol κ₀ v₀ σ₀ ξ = (cdrSymbol κ₀ v₀ σ₀ ξ)⁻¹ := by rfl

/-- Whenever `κ₀ ≥ 0` and `σ₀ > 0`, `cdrSymbol κ₀ v₀ σ₀ ξ ≠ 0` at every frequency `ξ`. -/
theorem cdrSymbol_ne_zero {d : ℕ} {κ₀ : ℝ} (hκ : 0 ≤ κ₀) (v₀ : Fin d → ℝ)
    {σ₀ : ℝ} (hσ : 0 < σ₀) (ξ : Fin d → ℝ) : cdrSymbol κ₀ v₀ σ₀ ξ ≠ 0 := by
  intro h0
  have hre : (cdrSymbol κ₀ v₀ σ₀ ξ).re = 0 := by rw [h0, Complex.zero_re]
  rw [cdrSymbol_re] at hre
  have hpos : 0 < κ₀ * ∑ α : Fin d, ξ α ^ 2 + σ₀ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hκ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hσ
  linarith

/-- **High-frequency diffusion attenuation (`L816`)**: for `κ₀ ≥ 0` and `σ₀ > 0`,
`‖Ĝ_cdr(ξ)‖ ≤ (κ₀ |ξ|^2 + σ₀)⁻¹`. -/
theorem norm_cdrGreenSymbol_le {d : ℕ} {κ₀ : ℝ} (hκ : 0 ≤ κ₀) (v₀ : Fin d → ℝ)
    {σ₀ : ℝ} (hσ : 0 < σ₀) (ξ : Fin d → ℝ) :
    ‖cdrGreenSymbol κ₀ v₀ σ₀ ξ‖ ≤ (κ₀ * ∑ α : Fin d, ξ α ^ 2 + σ₀)⁻¹ := by
  have hre_pos : 0 < κ₀ * ∑ α : Fin d, ξ α ^ 2 + σ₀ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hκ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hσ
  have hle : κ₀ * ∑ α : Fin d, ξ α ^ 2 + σ₀ ≤ ‖cdrSymbol κ₀ v₀ σ₀ ξ‖ := by
    calc κ₀ * ∑ α : Fin d, ξ α ^ 2 + σ₀
        = |(cdrSymbol κ₀ v₀ σ₀ ξ).re| := by rw [cdrSymbol_re, abs_of_pos hre_pos]
      _ ≤ ‖cdrSymbol κ₀ v₀ σ₀ ξ‖ := Complex.abs_re_le_norm _
  rw [cdrGreenSymbol_def, norm_inv]
  exact inv_anti₀ hre_pos hle

end DiscreteAndSymbolCDR

/-! ### 2. Nonlinear PDE via Newton-Born Linearization (`app:cdr_nl_full`) -/

section ContinuousNewton

variable {ι : Type*}

/-- Nonlinear residual operator (`eq:nonlinear_residual`):
`\mathcal{F}_{nl}(u) = negLap(u) - u^2 - f`. -/
def nlResidual (negLap : (ι → ℝ) →L[ℝ] (ι → ℝ)) (f u : ι → ℝ) : ι → ℝ :=
  fun x ↦ negLap u x - u x ^ 2 - f x

/-- Definitional expansion of `nlResidual`. -/
theorem nlResidual_def (negLap : (ι → ℝ) →L[ℝ] (ι → ℝ)) (f u : ι → ℝ) :
    nlResidual negLap f u = fun x ↦ negLap u x - u x ^ 2 - f x := by rfl

/-- Exact Jacobian continuous linear operator `J(u) h = negLap(h) - 2 u h`
(`eq:newton_linear_system`). -/
noncomputable def nlJacobianLM [Finite ι] (negLap : (ι → ℝ) →L[ℝ] (ι → ℝ)) (u : ι → ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  let _ := Fintype.ofFinite ι
  negLap - ContinuousLinearMap.pi fun x ↦
    (2 * u x) • (ContinuousLinearMap.proj (R := ℝ) x : (ι → ℝ) →L[ℝ] ℝ)

/-- Pointwise action of `nlJacobianLM`: `(J(u) h)(x) = negLap(h)(x) - 2 u(x) h(x)`. -/
@[simp]
theorem nlJacobianLM_apply [Finite ι] (negLap : (ι → ℝ) →L[ℝ] (ι → ℝ)) (u h : ι → ℝ) (x : ι) :
    nlJacobianLM negLap u h x = negLap h x - 2 * u x * h x := by
  simp [nlJacobianLM, mul_assoc]

/-- **Exact Fréchet derivative of `nlResidual`**:
`HasFDerivAt (nlResidual negLap f) (nlJacobianLM negLap u) u`. -/
theorem hasFDerivAt_nlResidual [Finite ι] (negLap : (ι → ℝ) →L[ℝ] (ι → ℝ)) (f u : ι → ℝ) :
    HasFDerivAt (nlResidual negLap f) (nlJacobianLM negLap u) u := by
  cases nonempty_fintype ι
  have hsq : HasFDerivAt (fun v : ι → ℝ ↦ fun x ↦ v x ^ 2)
      (ContinuousLinearMap.pi fun x ↦
        (2 * u x) • (ContinuousLinearMap.proj (R := ℝ) x : (ι → ℝ) →L[ℝ] ℝ)) u := by
    rw [hasFDerivAt_pi]
    intro x
    have hproj : HasFDerivAt (fun v : ι → ℝ ↦ v x)
        (ContinuousLinearMap.proj (R := ℝ) x : (ι → ℝ) →L[ℝ] ℝ) u :=
      (ContinuousLinearMap.proj (R := ℝ) x : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt
    simpa [pow_one, mul_comm, smul_eq_mul] using hproj.pow 2
  have hres : nlResidual negLap f =
      fun v : ι → ℝ ↦ negLap v - (fun x ↦ v x ^ 2) - f := by
    ext v x; rfl
  rw [hres]
  exact (negLap.hasFDerivAt.sub hsq).sub_const f

/-- Outer Newton update `u^{(m+1)} = u^{(m)} + δu^{(m)}` (`L833`). -/
def newtonUpdate (u δu : ι → ℝ) : ι → ℝ :=
  u + δu

/-- Definitional expansion of `newtonUpdate`. -/
theorem newtonUpdate_def (u δu : ι → ℝ) : newtonUpdate u δu = u + δu := by rfl

/-- **Exact quadratic Newton residual identity**: if `J(u) δu = -\mathcal{F}_{nl}(u)`, then
`\mathcal{F}_{nl}(u + δu) = -(δu)^2`. -/
theorem nlResidual_newtonUpdate_of_solve [Finite ι] {negLap : (ι → ℝ) →L[ℝ] (ι → ℝ)}
    {f u δu : ι → ℝ} (hsol : nlJacobianLM negLap u δu = -nlResidual negLap f u) :
    nlResidual negLap f (newtonUpdate u δu) = fun x ↦ -(δu x ^ 2) := by
  ext x
  have hx := congr_fun hsol x
  rw [nlJacobianLM_apply, Pi.neg_apply, nlResidual_def] at hx
  dsimp only at hx
  rw [newtonUpdate_def, nlResidual_def]
  dsimp only
  rw [map_add, Pi.add_apply, Pi.add_apply]
  linear_combination hx

end ContinuousNewton

section DiscreteNewtonDirichlet

open MeasureTheory NumericalAnalysis

/-- Nonlinear PDE benchmark source (`L620`): `f(x, y) = -s sin(π x) sin(π y)` on `[0, 1]^2`. -/
noncomputable def newtonBenchmarkRHS (s x y : ℝ) : ℝ :=
  -s * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)

/-- Homogeneous boundary vanishing of `newtonBenchmarkRHS` on `∂([0, 1]^2)`. -/
theorem newtonBenchmarkRHS_boundary (s x y : ℝ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    newtonBenchmarkRHS s x y = 0 := by
  rw [newtonBenchmarkRHS]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

/-- Spatial average `\bar{u}^{(m)} := |ι|⁻¹ ∑ p, u_p` (`eq:newton_ref`). -/
noncomputable def spatialMean {α : Type*} [Fintype α] (u : α → ℝ) : ℝ :=
  (∑ p : α, u p) / (Fintype.card α : ℝ)

/-- Definitional expansion of `spatialMean`. -/
theorem spatialMean_def {α : Type*} [Fintype α] (u : α → ℝ) :
    spatialMean u = (∑ p : α, u p) / (Fintype.card α : ℝ) := by rfl

/-- Spatial average of a constant grid field equals that constant whenever `Nonempty α`. -/
theorem spatialMean_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    spatialMean (fun _ : α ↦ c) = c := by
  rw [spatialMean_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Discrete 5-point Dirichlet nonlinear Newton Jacobian (`L849`):
`J_m^{disc} = L_D - 2 diag(u^{(m)})` on interior grid `Fin N × Fin N` with `h = 1 / (N + 1)`. -/
noncomputable def discreteNLJacobian (N : ℕ) (h : ℝ) (u : Fin N × Fin N → ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  dirichletLaplacian2DMatrix N N h h - Matrix.diagonal (fun p ↦ 2 * u p)

/-- Definitional expansion of `discreteNLJacobian`. -/
theorem discreteNLJacobian_def (N : ℕ) (h : ℝ) (u : Fin N × Fin N → ℝ) :
    discreteNLJacobian N h u =
      dirichletLaplacian2DMatrix N N h h - Matrix.diagonal (fun p ↦ 2 * u p) := by rfl

/-- Stencil action of `discreteNLJacobian`:
`(J_m^{disc} *ᵥ δu)(p) = dirichletLaplacian2DApply N N h h δu p - 2 u(p) δu(p)`. -/
theorem discreteNLJacobian_mulVec_apply (N : ℕ) (h : ℝ) (u δu : Fin N × Fin N → ℝ)
    (p : Fin N × Fin N) :
    (discreteNLJacobian N h u *ᵥ δu) p =
      dirichletLaplacian2DApply N N h h δu p - 2 * u p * δu p := by
  rw [discreteNLJacobian_def, Matrix.sub_mulVec, Pi.sub_apply,
    mulVec_dirichletLaplacian2DMatrix_eq_dirichletLaplacian2DApply, Matrix.mulVec_diagonal]

/-- Discrete reference Newton Jacobian (`eq:newton_ref`, `L862`):
`J_{0,m}^{disc} = L_D + (α_m - 2 ū^{(m)}) I`. -/
noncomputable def discreteRefJacobian (N : ℕ) (h u_mean α_m : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  dirichletLaplacian2DMatrix N N h h + (α_m - 2 * u_mean) • 1

/-- Definitional expansion of `discreteRefJacobian`. -/
theorem discreteRefJacobian_def (N : ℕ) (h u_mean α_m : ℝ) :
    discreteRefJacobian N h u_mean α_m =
      dirichletLaplacian2DMatrix N N h h + (α_m - 2 * u_mean) • 1 := by rfl

/-- Laplacian-dominant discrete reference Jacobian (`L862`): `L_D + α_m I`. -/
noncomputable def discreteLapDomRefJacobian (N : ℕ) (h α_m : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  dirichletLaplacian2DMatrix N N h h + α_m • 1

/-- `discreteLapDomRefJacobian N h α_m = discreteRefJacobian N h 0 α_m`. -/
theorem discreteLapDomRefJacobian_eq_ref (N : ℕ) (h α_m : ℝ) :
    discreteLapDomRefJacobian N h α_m = discreteRefJacobian N h 0 α_m := by
  simp [discreteLapDomRefJacobian, discreteRefJacobian]

/-- Discrete Newton-Born perturbation `V_m := J_{0,m}^{disc} - J_m^{disc}` (`eq:newton_vm`). -/
noncomputable def discreteNewtonPerturb (N : ℕ) (h : ℝ) (u : Fin N × Fin N → ℝ)
    (u_mean α_m : ℝ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  discreteRefJacobian N h u_mean α_m - discreteNLJacobian N h u

/-- Definitional expansion of `discreteNewtonPerturb`. -/
theorem discreteNewtonPerturb_def (N : ℕ) (h : ℝ) (u : Fin N × Fin N → ℝ) (u_mean α_m : ℝ) :
    discreteNewtonPerturb N h u u_mean α_m =
      discreteRefJacobian N h u_mean α_m - discreteNLJacobian N h u := by rfl

/-- **Exact splitting `J_m^{disc} = J_{0,m}^{disc} - V_m`**. -/
theorem discreteNLJacobian_eq_sub_perturb (N : ℕ) (h : ℝ) (u : Fin N × Fin N → ℝ)
    (u_mean α_m : ℝ) :
    discreteNLJacobian N h u =
      discreteRefJacobian N h u_mean α_m - discreteNewtonPerturb N h u u_mean α_m := by
  rw [discreteNewtonPerturb_def, sub_sub_cancel]

/-- **Diagonal formula for `discreteNewtonPerturb`**:
`V_m = diagonal (fun p ↦ α_m + 2 * (u p - u_mean))`. -/
theorem discreteNewtonPerturb_eq_diagonal (N : ℕ) (h : ℝ) (u : Fin N × Fin N → ℝ)
    (u_mean α_m : ℝ) :
    discreteNewtonPerturb N h u u_mean α_m =
      Matrix.diagonal (fun p ↦ α_m + 2 * (u p - u_mean)) := by
  rw [discreteNewtonPerturb_def, discreteRefJacobian_def, discreteNLJacobian_def]
  have hdiag : (α_m - 2 * u_mean) • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) +
      Matrix.diagonal (fun p ↦ 2 * u p) =
      Matrix.diagonal (fun p ↦ α_m + 2 * (u p - u_mean)) := by
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs <;> ring
  calc (dirichletLaplacian2DMatrix N N h h + (α_m - 2 * u_mean) • 1) -
        (dirichletLaplacian2DMatrix N N h h - Matrix.diagonal (fun p ↦ 2 * u p))
      = (α_m - 2 * u_mean) • 1 + Matrix.diagonal (fun p ↦ 2 * u p) := by abel
    _ = Matrix.diagonal (fun p ↦ α_m + 2 * (u p - u_mean)) := hdiag

/-- **Coercive positive definiteness of `discreteRefJacobian`**:
whenever `(2 * u_mean - α_m) < (8 / h^2) * sin²(π / (2(N + 1)))` (which holds whenever `h ≠ 0` and
`2 * u_mean ≤ α_m`), `discreteRefJacobian N h u_mean α_m` is symmetric positive definite. -/
theorem posDef_discreteRefJacobian (N : ℕ) {h u_mean α_m : ℝ}
    (hcoerc : 2 * u_mean - α_m <
      (4 / h ^ 2) * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2 +
        (4 / h ^ 2) * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2) :
    (discreteRefJacobian N h u_mean α_m).PosDef := by
  have hsym : (discreteRefJacobian N h u_mean α_m).IsHermitian := by
    rw [discreteRefJacobian_def, Matrix.isHermitian_iff_isSymm]
    exact (isSymm_dirichletLaplacian2DMatrix N N h h).add (Matrix.isSymm_one.smul _)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun v hv ↦ ?_
  rw [star_trivial, discreteRefJacobian_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hv_pos : 0 < dotProduct v v := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := v)).mpr hv
  have hge := dotProduct_dirichletLaplacian2DMatrix_ge N N h h v
  set μ : ℝ := (4 / h ^ 2) * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2 +
    (4 / h ^ 2) * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2
  have hshift : 0 < (μ + (α_m - 2 * u_mean)) * dotProduct v v :=
    mul_pos (by linarith) hv_pos
  linarith

/-- Whenever `discreteRefJacobian N h u_mean α_m` satisfies the spectral threshold (in particular
`2 * u_mean ≤ α_m` and `h ≠ 0`), `discreteRefJacobian` is invertible (`IsUnit`). -/
theorem isUnit_discreteRefJacobian (N : ℕ) {h u_mean α_m : ℝ}
    (hcoerc : 2 * u_mean - α_m <
      (4 / h ^ 2) * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2 +
        (4 / h ^ 2) * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2) :
    IsUnit (discreteRefJacobian N h u_mean α_m) :=
  (discreteRefJacobian N h u_mean α_m).isUnit_iff_isUnit_det.mpr
    (posDef_discreteRefJacobian N hcoerc).det_pos.ne'.isUnit

/-- **Born-Newton identity (`eq:newton_born_identity`)**:
under `J_m = J_{0,m} - V_m` and `IsUnit J_{0,m}` (`G_m := J_{0,m}⁻¹`), `1 - G_m * V_m = G_m * J_m`
and `(1 - G_m * V_m) *ᵥ δu = G_m *ᵥ r ↔ J_m *ᵥ δu = r`. -/
theorem newton_born_identity {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {J_m J₀_m V_m : Matrix ι ι R} (hJ₀ : IsUnit J₀_m) (hsplit : J_m = J₀_m - V_m) :
    let G_m : Matrix ι ι R := J₀_m⁻¹
    1 - G_m * V_m = G_m * J_m ∧
      (∀ δu r : ι → R, (1 - G_m * V_m) *ᵥ δu = G_m *ᵥ r ↔ J_m *ᵥ δu = r) :=
  ⟨(key_identity hJ₀ hsplit).1, fun δu r ↦ lippmannSchwinger_eq_iff_sys hJ₀ hsplit δu r⟩

/-- **Newton Riesz-metric objective equivalence (`eq:nl_bs_loss`, `eq:nl_bs_loss_eq`)**:
for any Newton state splitting `J_m = J₀_m - V_m` with `IsUnit J₀_m` (`G_m := J₀_m⁻¹`),
`lossBsRieszIntegral G_m V_m M D = lossBsGA G_m J_m M D = lossBsRiesz G_m J_m M D`. -/
theorem lossBsNewton_equiv {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {J_m J₀_m V_m : Matrix ι ι 𝕜} (hJ₀ : IsUnit J₀_m) (hsplit : J_m = J₀_m - V_m)
    (M : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 ι) (D : Measure (EuclideanSpace 𝕜 ι)) :
    let G_m : Matrix ι ι 𝕜 := J₀_m⁻¹
    lossBsRieszIntegral G_m V_m M D = lossBsGA G_m J_m M D ∧
      lossBsGA G_m J_m M D = lossBsRiesz G_m J_m M D := by
  obtain ⟨h1, h2, _⟩ := prop_riesz_map hJ₀ hsplit M D
  exact ⟨h1, h2⟩

/-- Inner Newton NPBS iteration (`eq:newton_inner_iter`):
`δu_{k+1}^{(m)} = δu_k^{(m)} + M(G_m (r^{(m)} - J_m δu_k^{(m)}))`. -/
def newtonInnerStep {ι R : Type*} [Fintype ι] [CommRing R] (G_m J_m : Matrix ι ι R)
    (M : (ι → R) → (ι → R)) (r δu : ι → R) : ι → R :=
  npbsIterStep G_m J_m M r δu

/-- Definitional expansion of `newtonInnerStep`. -/
theorem newtonInnerStep_def {ι R : Type*} [Fintype ι] [CommRing R] (G_m J_m : Matrix ι ι R)
    (M : (ι → R) → (ι → R)) (r δu : ι → R) :
    newtonInnerStep G_m J_m M r δu = δu + M (G_m *ᵥ (r - J_m *ᵥ δu)) := by
  rw [newtonInnerStep, npbsIterStep_def]

/-- **Exact one-step Newton inner solve**: when `J_m = J₀_m - V_m`, `IsUnit J₀_m`,
`IsUnit (1 - J₀_m⁻¹ * V_m)`, `J_m *ᵥ δu_star = r`, and `M = (1 - J₀_m⁻¹ * V_m)⁻¹.mulVec`,
`newtonInnerStep` recovers `δu_star` in one step. -/
theorem newtonInnerStep_exact_oneStep {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {J_m J₀_m V_m : Matrix ι ι R} (hJ₀ : IsUnit J₀_m) (hsplit : J_m = J₀_m - V_m)
    (hLS : IsUnit (1 - J₀_m⁻¹ * V_m)) {r δu_star : ι → R} (hsol : J_m *ᵥ δu_star = r)
    (δu : ι → R) :
    newtonInnerStep J₀_m⁻¹ J_m ((1 - J₀_m⁻¹ * V_m)⁻¹.mulVec) r δu = δu_star := by
  rw [newtonInnerStep_def, ← npbsIterStep_def,
    ← npbsIntegralStep_eq_npbsIterStep hJ₀ hsplit]
  exact npbsIntegralStep_exact_oneStep hJ₀ hsplit hLS hsol δu

end DiscreteNewtonDirichlet

/-! ### 3. Joint Intended-Domain Witnesses -/

section Witness

open MeasureTheory NumericalAnalysis

/-- **Joint intended-domain witness for CDR and Newton-Born extensions**:
1. The stream function `ψ(x) = (x 0)^2 * (x 1)` generates an exactly divergence-free 2D velocity
   `divVec (streamVelocity ψ) x = 0` everywhere;
2. On the `2 × 2` Dirichlet interior grid (`N = 2`, `h = 1 / 3`) with nonconstant field `u` having
   spatial mean `u_mean = 1 / 2` and shift `α = 1`, `discreteRefJacobian` is strictly `PosDef` and
   invertible, `V_m` matches `diagonal (α + 2(u - u_mean))`, `1 - G_m V_m = G_m J_m`, and the
   integral, `G_m J_m`, and `R_m`-metric losses agree identically. -/
theorem extensions_cdr_newton_witness :
    (let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 * x 1
     ∀ x : EuclideanSpace ℝ (Fin 2), divVec (streamVelocity ψ) x = 0) ∧
    (let u : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then 1 else 0
     let u_mean : ℝ := spatialMean u
     let h : ℝ := (1 : ℝ) / 3
     let α : ℝ := 1
     let J_m := discreteNLJacobian 2 h u
     let J₀_m := discreteRefJacobian 2 h u_mean α
     let V_m := discreteNewtonPerturb 2 h u u_mean α
     let G_m := J₀_m⁻¹
     let D : Measure (EuclideanSpace ℝ (Fin 2 × Fin 2)) :=
       Measure.dirac (WithLp.toLp 2 (fun _ ↦ 1))
     u_mean = 1 / 2 ∧
       J₀_m.PosDef ∧
       IsUnit J₀_m ∧
       V_m = Matrix.diagonal (fun p ↦ α + 2 * (u p - u_mean)) ∧
       1 - G_m * V_m = G_m * J_m ∧
       lossBsRieszIntegral G_m V_m (fun v ↦ v) D = lossBsRiesz G_m J_m (fun v ↦ v) D) := by
  refine ⟨fun x ↦ divVec_streamVelocity_eq_zero ?_, ?_⟩
  · have h0 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) := contDiff_piLp_apply 2
    have h1 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) := contDiff_piLp_apply 2
    exact ((h0.pow 2).mul h1).contDiffAt
  · dsimp only
    set u : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then 1 else 0
    have hmean : spatialMean u = 1 / 2 := by
      rw [spatialMean_def, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]
      norm_num [u]
    have hcoerc : 2 * spatialMean u - 1 <
        (4 / ((1 : ℝ) / 3) ^ 2) * Real.sin (Real.pi / (2 * ((2 : ℝ) + 1))) ^ 2 +
          (4 / ((1 : ℝ) / 3) ^ 2) * Real.sin (Real.pi / (2 * ((2 : ℝ) + 1))) ^ 2 := by
      rw [hmean]
      have hsin : 0 < Real.sin (Real.pi / (2 * ((2 : ℝ) + 1))) := by
        apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
      have hpos : 0 < (4 / ((1 : ℝ) / 3) ^ 2) * Real.sin (Real.pi / (2 * ((2 : ℝ) + 1))) ^ 2 +
          (4 / ((1 : ℝ) / 3) ^ 2) * Real.sin (Real.pi / (2 * ((2 : ℝ) + 1))) ^ 2 := by positivity
      linarith
    have hposdef := posDef_discreteRefJacobian 2 hcoerc
    have hunit := isUnit_discreteRefJacobian 2 hcoerc
    have hV := discreteNewtonPerturb_eq_diagonal 2 (1 / 3) u (spatialMean u) 1
    have hsplit := discreteNLJacobian_eq_sub_perturb 2 (1 / 3) u (spatialMean u) 1
    have hborn := (newton_born_identity hunit hsplit).1
    obtain ⟨h1, h2⟩ := lossBsNewton_equiv hunit hsplit
      (fun v : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ v)
      (Measure.dirac (WithLp.toLp 2 (fun _ ↦ 1)))
    exact ⟨hmean, hposdef, hunit, hV, hborn, h1.trans h2⟩

end Witness

end Papers.arxiv_2603_18527
