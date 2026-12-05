module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Linghu, Yangshuai Wang, "Liquid
   Random Feature Methods for Time-Dependent Partial Differential Equations", arXiv:2606.15571
   (v1), https://arxiv.org/abs/2606.15571v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_15571/README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2606_15571.Defs
public import Papers.arxiv_2606_15571.DerivativesAndPoU

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Weighted Least-Squares Solver, Picard Linearization, and Block Marching (`arXiv:2606.15571v1`)

This module formalizes the collocation residual matrix assembly, row-weighted least-squares block
balancing and minimizer existence, Picard-linearized residual expansion, concrete spatial
advection-diffusion-reaction PDE instantiations on smooth L-RFM trial functions, and multi-block
space-time marching from Jiale Linghu and Yangshuai Wang, *Liquid Random Feature Methods for
Time-Dependent Partial Differential Equations* (`arXiv:2606.15571v1`), under standard Lean axioms:

- **Collocation residual assembly**: interior PDE matrix `collocIntMatrix`, initial-trace matrix
  `collocICMatrix`, and boundary-operator matrix `collocBCMatrix` for arbitrary operators `Nop` and
  `Bop`, together with exact action identities on `trialReadout` whenever the operator acts linearly
  on the finite trial span `Φ` (`collocIntMatrix_mulVec_sub_eq_picardStepResidual`,
  `collocBCMatrix_mulVec_apply`).
- **Concrete spatial PDE & L-RFM instantiations**: `advDiffReactOp` (advection-diffusion-reaction
  operator $\langle \mathbf{b}, \nabla u \rangle - \nu \Delta u + r u$, covering Heat $-\Delta u$
  and Burgers Picard linearization $u^{(\ell-1)} \partial_x u - \nu \partial_{xx} u$), whose span
  linearity is discharged directly from `ContDiffAt` regularity of `liquidFeature` and smooth PoU
  weights (`contDiff_liquidFeature_localCoord`, `contDiffOn_pouWeight`), plus concrete collocation
  existence theorems `exists_isLeastSquaresReadout_heat_localTrialFun` and
  `exists_isLeastSquaresReadout_burgersPicard_globalFeature`.
- **Weighted least-squares solver**: auxiliary block weights
  $\lambda_b = \sqrt{N_{\mathrm{int}} / N_b}$, mean-squared residual balancing
  `weightedStackedResidualSq_eq_mean_sq_sum`, Euclidean residual optimality `IsLeastSquaresReadout`,
  and unconditional existence of a least-squares readout `exists_isLeastSquaresReadout`.
- **Block marching**: multi-block time concatenation `blockMarchConcat`, single-block reduction
  `blockMarchConcat_single_block`, and interface trace continuity `continuousOn_blockMarchConcat`
  and `continuousAt_blockMarchConcat_interface`.

## Main declarations

- `Papers.arxiv_2606_15571.trialReadout`, `Papers.arxiv_2606_15571.collocIntMatrix`,
  `Papers.arxiv_2606_15571.collocICMatrix`, `Papers.arxiv_2606_15571.collocBCMatrix`
- `Papers.arxiv_2606_15571.picardStepResidual`,
  `Papers.arxiv_2606_15571.picardStepResidual_eq_affine`,
  `Papers.arxiv_2606_15571.collocIntMatrix_mulVec_sub_eq_picardStepResidual`
- `Papers.arxiv_2606_15571.advDiffReactOp`, `Papers.arxiv_2606_15571.burgersPicardNlin`,
  `Papers.arxiv_2606_15571.advDiffReactOp_trialReadout_eq`,
  `Papers.arxiv_2606_15571.exists_isLeastSquaresReadout_heat_localTrialFun`,
  `Papers.arxiv_2606_15571.exists_isLeastSquaresReadout_burgersPicard_globalFeature`
- `Papers.arxiv_2606_15571.auxBlockWeight`,
  `Papers.arxiv_2606_15571.weightedStackedResidualSq_eq_mean_sq_sum`,
  `Papers.arxiv_2606_15571.IsLeastSquaresReadout`,
  `Papers.arxiv_2606_15571.exists_isLeastSquaresReadout`
- `Papers.arxiv_2606_15571.blockMarchConcat`,
  `Papers.arxiv_2606_15571.TracesMatch`,
  `Papers.arxiv_2606_15571.continuousOn_blockMarchConcat`

## Source correspondence

- `sections/03_method.tex`, `sections/08_appendix.tex`:
  `trialReadout`, `collocIntMatrix`, `collocICMatrix`, `collocBCMatrix`, `picardStepResidual`,
  `picardStepResidual_eq_affine`, `advDiffReactOp`, `burgersPicardNlin`, `auxBlockWeight`,
  `weightedStackedResidualSq`, `weightedStackedResidualSq_eq_mean_sq_sum`, `IsLeastSquaresReadout`,
  `isLeastSquaresReadout_iff_norm_le`, `exists_isLeastSquaresReadout`, `blockMarchConcat`,
  `blockMarchConcat_single_block`, `TracesMatch`, `blockMarchConcat_eq_on_Icc`,
  `continuousOn_blockMarchConcat`, `continuousAt_blockMarchConcat_interface`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_15571

open Laplacian
open scoped BigOperators Gradient RealInnerProductSpace Topology

variable {d : ℕ}

/-! ### 1. Unified Readout, Collocation Matrix Assembly, and Picard Residual -/

section CollocationAndPicard

variable {P Nint NIC NBC : ℕ} (Φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)

/-- Unified linear trial readout $u(\mathbf{x}, t) = \sum_{q=1}^P c_q \Phi_q(\mathbf{x}, t)$. -/
def trialReadout (c : Fin P → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∑ q : Fin P, c q * Φ q x t

lemma trialReadout_def (c : Fin P → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    trialReadout Φ c x t = ∑ q : Fin P, c q * Φ q x t := rfl

/-- Interior PDE collocation matrix $\mathbf{A}^{\mathrm{int}} \in \mathbb{R}^{N_{\mathrm{int}}
\times P}$ with entries $(\partial_t + \mathcal{N})[\Phi_q](\mathbf{x}_m, t_m)$. -/
noncomputable def collocIntMatrix
    (Nop : (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ → ℝ))
    (xInt : Fin Nint → EuclideanSpace ℝ (Fin d) × ℝ) : Matrix (Fin Nint) (Fin P) ℝ :=
  Matrix.of fun m q ↦ deriv (Φ q (xInt m).1) (xInt m).2 + Nop (Φ q) (xInt m).1 (xInt m).2

/-- Initial-condition collocation matrix $\mathbf{A}^{\mathrm{IC}} \in \mathbb{R}^{N_{\mathrm{IC}}
\times P}$ with entries $\Phi_q(\mathbf{x}_m, 0)$. -/
def collocICMatrix (xIC : Fin NIC → EuclideanSpace ℝ (Fin d)) : Matrix (Fin NIC) (Fin P) ℝ :=
  Matrix.of fun m q ↦ Φ q (xIC m) 0

/-- Boundary-condition collocation matrix $\mathbf{A}^{\mathrm{BC}} \in \mathbb{R}^{N_{\mathrm{BC}}
\times P}$ with entries $\mathcal{B}[\Phi_q](\mathbf{x}_m, t_m)$. -/
def collocBCMatrix
    (Bop : (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ → ℝ))
    (xBC : Fin NBC → EuclideanSpace ℝ (Fin d) × ℝ) : Matrix (Fin NBC) (Fin P) ℝ :=
  Matrix.of fun m q ↦ Bop (Φ q) (xBC m).1 (xBC m).2

/-- Picard-linearized PDE residual $R^{(\ell)}(\mathbf{c}; \mathbf{x}, t)$ for a linearized
spatial operator family $\mathcal{N}_{\mathrm{lin}}[\cdot; u^{(\ell-1)}]$. -/
noncomputable def picardStepResidual
    (Nlin : (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ → ℝ))
    (f uPrev : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (c : Fin P → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  deriv (trialReadout Φ c x) t + Nlin uPrev (trialReadout Φ c) x t - f x t

/-- Affine expansion of `picardStepResidual` in the readout vector $\mathbf{c}$ whenever each
$\Phi_q(\mathbf{x}, \cdot)$ is differentiable at $t$ and $\mathcal{N}_{\mathrm{lin}}[\cdot;
u^{(\ell-1)}]$ acts linearly on the finite trial combination $\sum_q c_q \Phi_q$ at
$(\mathbf{x}, t)$. -/
theorem picardStepResidual_eq_affine
    (Nlin : (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ → ℝ))
    (f uPrev : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (c : Fin P → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hΦ : ∀ q : Fin P, DifferentiableAt ℝ (Φ q x) t)
    (hlin : Nlin uPrev (trialReadout Φ c) x t = ∑ q : Fin P, c q * Nlin uPrev (Φ q) x t) :
    picardStepResidual Φ Nlin f uPrev c x t =
      (∑ q : Fin P, c q * (deriv (Φ q x) t + Nlin uPrev (Φ q) x t)) - f x t := by
  have hsum : HasDerivAt (trialReadout Φ c x) (∑ q : Fin P, c q * deriv (Φ q x) t) t := by
    rw [show trialReadout Φ c x = ∑ q : Fin P, fun τ ↦ c q * Φ q x τ from
      funext fun _ ↦ by simp [trialReadout, Finset.sum_apply]]
    exact HasDerivAt.sum fun q _ ↦ (hΦ q).hasDerivAt.const_mul (c q)
  rw [picardStepResidual, hsum.deriv, hlin, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Interior collocation row identity: `collocIntMatrix` evaluates the Picard/linear PDE residual
at every interior collocation point. -/
theorem collocIntMatrix_mulVec_sub_eq_picardStepResidual
    (Nlin : (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ → ℝ))
    (f uPrev : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (xInt : Fin Nint → EuclideanSpace ℝ (Fin d) × ℝ) (c : Fin P → ℝ) (m : Fin Nint)
    (hΦ : ∀ q : Fin P, DifferentiableAt ℝ (Φ q (xInt m).1) (xInt m).2)
    (hlin : Nlin uPrev (trialReadout Φ c) (xInt m).1 (xInt m).2 =
      ∑ q : Fin P, c q * Nlin uPrev (Φ q) (xInt m).1 (xInt m).2) :
    (collocIntMatrix Φ (Nlin uPrev) xInt).mulVec c m - f (xInt m).1 (xInt m).2 =
      picardStepResidual Φ Nlin f uPrev c (xInt m).1 (xInt m).2 := by
  rw [picardStepResidual_eq_affine Φ Nlin f uPrev c (xInt m).1 (xInt m).2 hΦ hlin]
  simp only [collocIntMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm]

/-- Initial-condition collocation row identity: `collocICMatrix` evaluates `trialReadout` at
$t = 0$. -/
@[simp, grind =] theorem collocICMatrix_mulVec_apply
    (xIC : Fin NIC → EuclideanSpace ℝ (Fin d)) (c : Fin P → ℝ) (m : Fin NIC) :
    (collocICMatrix Φ xIC).mulVec c m = trialReadout Φ c (xIC m) 0 := by
  simp only [collocICMatrix, trialReadout, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm]

/-- Boundary-condition collocation row identity: `collocBCMatrix` evaluates the linear boundary
operator `Bop` on `trialReadout`. -/
theorem collocBCMatrix_mulVec_apply
    (Bop : (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ → ℝ))
    (xBC : Fin NBC → EuclideanSpace ℝ (Fin d) × ℝ) (c : Fin P → ℝ) (m : Fin NBC)
    (hlin : Bop (trialReadout Φ c) (xBC m).1 (xBC m).2 =
      ∑ q : Fin P, c q * Bop (Φ q) (xBC m).1 (xBC m).2) :
    (collocBCMatrix Φ Bop xBC).mulVec c m =
      Bop (trialReadout Φ c) (xBC m).1 (xBC m).2 := by
  rw [hlin]
  simp only [collocBCMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm]

end CollocationAndPicard

/-! ### 2. Concrete Spatial Differential Operators and L-RFM Trial-Space Assembly -/

section ConcreteOperators

/-- General second-order spatial advection-diffusion-reaction operator
$\mathcal{N}[u](\mathbf{x}, t) = \langle \mathbf{b}(\mathbf{x}, t), \nabla u(\mathbf{x}, t)
\rangle - \nu(\mathbf{x}, t) \Delta u(\mathbf{x}, t) + r(\mathbf{x}, t) u(\mathbf{x}, t)$,
covering Heat ($-\Delta u$), linear advection-diffusion, and Picard-linearized Allen–Cahn /
Burgers steps. -/
noncomputable def advDiffReactOp (vel : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (ν react u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ⟪vel x t, ∇ (fun y ↦ u y t) x⟫ - ν x t * Δ (fun y ↦ u y t) x + react x t * u x t

lemma advDiffReactOp_def (vel : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (ν react u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    advDiffReactOp vel ν react u x t =
      ⟪vel x t, ∇ (fun y ↦ u y t) x⟫ - ν x t * Δ (fun y ↦ u y t) x + react x t * u x t := rfl

/-- Burgers Picard linearization
$\mathcal{N}_{\mathrm{lin}}[u^{(\ell)}; u^{(\ell-1)}](x, t) = u^{(\ell-1)}(x, t) \partial_x
u^{(\ell)}(x, t) - \nu \partial_{xx} u^{(\ell)}(x, t)$ (`sections/03_method.tex:300`) expressed as
an `advDiffReactOp` on $\mathbb{R}^1$. -/
noncomputable def burgersPicardNlin (ν : ℝ) (uPrev u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : ℝ :=
  advDiffReactOp (fun y s ↦ uPrev y s • EuclideanSpace.single 0 1) (fun _ _ ↦ ν) 0 u x t

private lemma gradient_finset_sum_mul {P : ℕ} (Φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (c : Fin P → ℝ) {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hdiff : ∀ q : Fin P, DifferentiableAt ℝ (fun y ↦ Φ q y t) x) :
    ∇ (fun y ↦ ∑ q : Fin P, c q * Φ q y t) x = ∑ q : Fin P, c q • ∇ (fun y ↦ Φ q y t) x := by
  have hsum : ∇ (fun y ↦ ∑ q : Fin P, c q * Φ q y t) x =
      ∑ q : Fin P, ∇ (fun y ↦ c q * Φ q y t) x :=
    PaperLib.Optimization.gradient_sum Finset.univ (fun q y ↦ c q * Φ q y t)
      fun q _ ↦ (hdiff q).const_mul (c q)
  rw [hsum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  apply ext_inner_right ℝ; intro y
  rw [inner_gradient_left, ((hdiff q).hasFDerivAt.const_mul (c q)).fderiv, smul_apply,
    inner_smul_left, RCLike.conj_to_real, inner_gradient_left, smul_eq_mul]

private lemma laplacian_finset_sum_mul {P : ℕ} (Φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (c : Fin P → ℝ) {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hc2 : ∀ q : Fin P, ContDiffAt ℝ 2 (fun y ↦ Φ q y t) x) :
    Δ (fun y ↦ ∑ q : Fin P, c q * Φ q y t) x = ∑ q : Fin P, c q * Δ (fun y ↦ Φ q y t) x := by
  classical
  have haux : ∀ s : Finset (Fin P),
      Δ (fun y ↦ ∑ q ∈ s, c q * Φ q y t) x = ∑ q ∈ s, c q * Δ (fun y ↦ Φ q y t) x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [InnerProductSpace.laplacian_const]
    | @insert q s hqs ih =>
      have hcd_s : ContDiffAt ℝ 2 (fun y ↦ ∑ r ∈ s, c r * Φ r y t) x := by
        simpa only [Finset.sum_apply] using ContDiffAt.sum fun r _ ↦ contDiffAt_const.mul (hc2 r)
      have hcd_q : ContDiffAt ℝ 2 (fun y ↦ c q * Φ q y t) x := contDiffAt_const.mul (hc2 q)
      have hfun : (fun y ↦ ∑ r ∈ insert q s, c r * Φ r y t) =
          (fun y ↦ c q * Φ q y t) + fun y ↦ ∑ r ∈ s, c r * Φ r y t := by
        ext y; simp [Finset.sum_insert hqs]
      rw [hfun, hcd_q.laplacian_add hcd_s, Finset.sum_insert hqs, ih]
      congr 1
      change Δ (c q • fun y ↦ Φ q y t) x = c q * Δ (fun y ↦ Φ q y t) x
      rw [InnerProductSpace.laplacian_smul _ (hc2 q), smul_eq_mul]
  exact haux Finset.univ

/-- On any spatially $C^2$ trial basis `Φ`, `advDiffReactOp` acts linearly on `trialReadout Φ c`
with zero unproved oracle assumptions. -/
theorem advDiffReactOp_trialReadout_eq {P : ℕ}
    (vel : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (ν react : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (Φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (c : Fin P → ℝ) {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hc2 : ∀ q : Fin P, ContDiffAt ℝ 2 (fun y ↦ Φ q y t) x) :
    advDiffReactOp vel ν react (trialReadout Φ c) x t =
      ∑ q : Fin P, c q * advDiffReactOp vel ν react (Φ q) x t := by
  have hdiff : ∀ q : Fin P, DifferentiableAt ℝ (fun y ↦ Φ q y t) x :=
    fun q ↦ (hc2 q).differentiableAt (by norm_num)
  simp only [advDiffReactOp_def, trialReadout_def, gradient_finset_sum_mul Φ c hdiff,
    laplacian_finset_sum_mul Φ c hc2, inner_sum, inner_smul_right, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ by ring

/-- Concrete spatial $C^\infty$ and temporal differentiability verification for global L-RFM
features `fun x t ↦ liquidFeature θ z x t` along a nonsingular affine chart `Pglob`. -/
theorem contDiffAt_globalLiquidFeature {d : ℕ} (Pglob : PatchGeom d) (θ : LiquidParam d)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ContDiffAt ℝ 2 (fun y ↦ liquidFeature θ Pglob.localCoord y t) x ∧
      DifferentiableAt ℝ (liquidFeature θ Pglob.localCoord x) t :=
  ⟨(contDiff_liquidFeature_localCoord Pglob θ t).contDiffAt.of_le (by simp),
    (hasDerivAt_liquidFeature_time θ Pglob.localCoord x t).differentiableAt⟩

/-- Concrete spatial $C^\infty$ and temporal differentiability verification for PoU-localized
L-RFM trial functions `localTrialFun (pouWeight Ppatch k) (Ppatch k) θ` on any covered domain `S`
(`CoversStrictly Ppatch S`). -/
theorem contDiffAt_localTrialFun_of_coversStrictly {d K : ℕ} (Ppatch : Fin K → PatchGeom d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsOpen S) (hcov : CoversStrictly Ppatch S)
    (k : Fin K) (θ : LiquidParam d) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (t : ℝ) :
    ContDiffAt ℝ 2 (fun y ↦ localTrialFun (pouWeight Ppatch k) (Ppatch k) θ y t) x ∧
      DifferentiableAt ℝ (localTrialFun (pouWeight Ppatch k) (Ppatch k) θ x) t := by
  have hψ_on : ContDiffOn ℝ 2 (pouWeight Ppatch k) (⋃ l : Fin K, openPatchBox (Ppatch l)) :=
    (contDiffOn_pouWeight Ppatch k).of_le (by simp)
  have hψ : ContDiffAt ℝ 2 (pouWeight Ppatch k) x :=
    (hψ_on.mono fun _ hy ↦ Set.mem_iUnion.mpr (hcov _ hy)).contDiffAt (hS.mem_nhds hx)
  have hφ : ContDiffAt ℝ 2 (fun y ↦ liquidFeature θ (Ppatch k).localCoord y t) x :=
    (contDiff_liquidFeature_localCoord (Ppatch k) θ t).contDiffAt.of_le (by simp)
  exact ⟨by simpa only [localTrialFun_def] using hψ.mul hφ,
    (hasDerivAt_localTrialFun_time (pouWeight Ppatch k) (Ppatch k) θ x t).differentiableAt⟩

end ConcreteOperators

/-! ### 3. Weighted Residual Least-Squares Block Balancing and Minimizer Existence -/

/-- Auxiliary residual-block scaling weight $\lambda_b = \sqrt{N_{\mathrm{int}} / N_b}$. -/
noncomputable def auxBlockWeight (Nint Nb : ℕ) : ℝ := Real.sqrt ((Nint : ℝ) / (Nb : ℝ))

section Solver

variable {Nint NIC NBC P : ℕ} (Aint : Matrix (Fin Nint) (Fin P) ℝ)
  (AIC : Matrix (Fin NIC) (Fin P) ℝ) (ABC : Matrix (Fin NBC) (Fin P) ℝ)
  (bint : Fin Nint → ℝ) (bIC : Fin NIC → ℝ) (bBC : Fin NBC → ℝ)

/-- Squared Euclidean residual $\|\mathbf{A} \mathbf{v} - \mathbf{b}\|_2^2$ of the row-weighted
stacked collocation system. -/
noncomputable def weightedStackedResidualSq (v : Fin P → ℝ) : ℝ :=
  (∑ i : Fin Nint, (Aint.mulVec v i - bint i) ^ 2) +
    (∑ i : Fin NIC, (auxBlockWeight Nint NIC * (AIC.mulVec v i - bIC i)) ^ 2) +
    (∑ i : Fin NBC, (auxBlockWeight Nint NBC * (ABC.mulVec v i - bBC i)) ^ 2)

/-- Mean-squared-residual block-balancing identity on nonempty PDE, IC, and BC blocks. -/
theorem weightedStackedResidualSq_eq_mean_sq_sum (hNint : 0 < Nint) (hNIC : 0 < NIC)
    (hNBC : 0 < NBC) (v : Fin P → ℝ) : weightedStackedResidualSq Aint AIC ABC bint bIC bBC v =
      (Nint : ℝ) * ((∑ i : Fin Nint, (Aint.mulVec v i - bint i) ^ 2) / (Nint : ℝ) +
        (∑ i : Fin NIC, (AIC.mulVec v i - bIC i) ^ 2) / (NIC : ℝ) +
        (∑ i : Fin NBC, (ABC.mulVec v i - bBC i) ^ 2) / (NBC : ℝ)) := by
  have hIC : auxBlockWeight Nint NIC ^ 2 = (Nint : ℝ) / (NIC : ℝ) := Real.sq_sqrt (by positivity)
  have hBC : auxBlockWeight Nint NBC ^ 2 = (Nint : ℝ) / (NBC : ℝ) := Real.sq_sqrt (by positivity)
  unfold weightedStackedResidualSq
  simp only [mul_pow, ← Finset.mul_sum, hIC, hBC]; field_simp [Nat.cast_ne_zero.mpr hNint.ne']

/-- Least-squares readout optimality minimizing $\|\mathbf{A} \mathbf{v} - \mathbf{b}\|_2$. -/
def IsLeastSquaresReadout (c : Fin P → ℝ) : Prop := ∀ v : Fin P → ℝ,
  weightedStackedResidualSq Aint AIC ABC bint bIC bBC c ≤
    weightedStackedResidualSq Aint AIC ABC bint bIC bBC v

/-- Equivalence between squared-residual minimization and Euclidean residual-norm minimization. -/
theorem isLeastSquaresReadout_iff_norm_le (c : Fin P → ℝ) :
    IsLeastSquaresReadout Aint AIC ABC bint bIC bBC c ↔ ∀ v : Fin P → ℝ,
      Real.sqrt (weightedStackedResidualSq Aint AIC ABC bint bIC bBC c) ≤
        Real.sqrt (weightedStackedResidualSq Aint AIC ABC bint bIC bBC v) :=
  forall_congr' fun _ ↦
    (Real.sqrt_le_sqrt_iff (by unfold weightedStackedResidualSq; positivity)).symm

private noncomputable def stackedLinearMap :
    (Fin P → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin ((Nint + NIC) + NBC)) where
  toFun v := WithLp.toLp 2 <| Fin.addCases
    (Fin.addCases (fun i ↦ Aint.mulVec v i) (fun i ↦ auxBlockWeight Nint NIC * AIC.mulVec v i))
    (fun i ↦ auxBlockWeight Nint NBC * ABC.mulVec v i)
  map_add' u v := by
    ext idx
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) idx
    · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
        simp [Matrix.mulVec_add, mul_add]
    · simp [Matrix.mulVec_add, mul_add]
  map_smul' r v := by
    ext idx
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) idx
    · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simp [Matrix.mulVec_smul]
      · simp [Matrix.mulVec_smul]; ring
    · simp [Matrix.mulVec_smul]; ring

private noncomputable def stackedTargetVec :
    EuclideanSpace ℝ (Fin ((Nint + NIC) + NBC)) :=
  WithLp.toLp 2 <| Fin.addCases
    (Fin.addCases bint (fun i ↦ auxBlockWeight Nint NIC * bIC i))
    (fun i ↦ auxBlockWeight Nint NBC * bBC i)

private lemma weightedStackedResidualSq_eq_norm_sq (v : Fin P → ℝ) :
    weightedStackedResidualSq Aint AIC ABC bint bIC bBC v =
      ‖stackedTargetVec bint bIC bBC - stackedLinearMap Aint AIC ABC v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [stackedTargetVec, stackedLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.sub_apply, Fin.addCases_left, Fin.addCases_right, Real.norm_eq_abs, sq_abs]
  unfold weightedStackedResidualSq
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma exists_linearMap_norm_sq_min {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F) (y : F) :
    ∃ c : E, ∀ v : E, ‖y - L c‖ ^ 2 ≤ ‖y - L v‖ ^ 2 := by
  obtain ⟨w₀, ⟨c, rfl⟩, hw₀_min⟩ :=
    (LinearMap.range L).exists_norm_eq_iInf_of_complete_subspace
      (LinearMap.range L).isClosed_of_finiteDimensional.isComplete y
  refine ⟨c, fun v ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
  rw [hw₀_min]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    (⟨L v, ⟨v, rfl⟩⟩ : LinearMap.range L)

/-- Every row-weighted stacked collocation system admits at least one global least-squares readout
vector $\mathbf{c} \in \mathbb{R}^P$. -/
theorem exists_isLeastSquaresReadout :
    ∃ c : Fin P → ℝ, IsLeastSquaresReadout Aint AIC ABC bint bIC bBC c := by
  obtain ⟨c, hc⟩ := exists_linearMap_norm_sq_min (stackedLinearMap Aint AIC ABC)
    (stackedTargetVec bint bIC bBC)
  refine ⟨c, fun v ↦ ?_⟩
  rw [weightedStackedResidualSq_eq_norm_sq, weightedStackedResidualSq_eq_norm_sq]
  exact hc v

end Solver

/-! ### 4. End-to-End L-RFM Heat and Burgers Picard Collocation Bridges -/

section ConcreteCollocation

/-- End-to-end PoU-localized L-RFM heat collocation bridge ($\partial_t u - \Delta u = f$):
under strict open patch coverage `hcov`, the smooth localized basis
`Φ q x t := localTrialFun (pouWeight Ppatch (patchOf q)) (Ppatch (patchOf q)) (θ q) x t`
automatically satisfies `collocIntMatrix_mulVec_sub_eq_picardStepResidual` and admits a weighted
least-squares readout minimizing the residual norm. -/
theorem exists_isLeastSquaresReadout_heat_localTrialFun {K M Nint NIC NBC : ℕ}
    (Ppatch : Fin K → PatchGeom d) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsOpen S)
    (hcov : CoversStrictly Ppatch S) (patchOf : Fin M → Fin K) (θ : Fin M → LiquidParam d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (xInt : Fin Nint → EuclideanSpace ℝ (Fin d) × ℝ)
    (hxInt : ∀ m, (xInt m).1 ∈ S) (xIC : Fin NIC → EuclideanSpace ℝ (Fin d))
    (xBC : Fin NBC → EuclideanSpace ℝ (Fin d) × ℝ)
    (bIC : Fin NIC → ℝ) (bBC : Fin NBC → ℝ) :
    let Φ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
      fun q x t ↦ localTrialFun (pouWeight Ppatch (patchOf q)) (Ppatch (patchOf q)) (θ q) x t
    let Nheat : (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) →
        (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) := fun _ ↦ advDiffReactOp 0 (fun _ _ ↦ 1) 0
    let Aint := collocIntMatrix Φ (Nheat 0) xInt
    let AIC := collocICMatrix Φ xIC
    let ABC := collocBCMatrix Φ (fun u ↦ u) xBC
    let bint := fun m ↦ f (xInt m).1 (xInt m).2
    (∀ (c : Fin M → ℝ) (m : Fin Nint),
      Aint.mulVec c m - bint m = picardStepResidual Φ Nheat f 0 c (xInt m).1 (xInt m).2) ∧
      ∃ c : Fin M → ℝ, IsLeastSquaresReadout Aint AIC ABC bint bIC bBC c := by
  intro Φ Nheat Aint AIC ABC bint
  refine ⟨fun c m ↦ ?_, exists_isLeastSquaresReadout Aint AIC ABC bint bIC bBC⟩
  have hall : ∀ q : Fin M,
      ContDiffAt ℝ 2 (fun y ↦ Φ q y (xInt m).2) (xInt m).1 ∧
        DifferentiableAt ℝ (Φ q (xInt m).1) (xInt m).2 := fun q ↦
    contDiffAt_localTrialFun_of_coversStrictly Ppatch hS hcov (patchOf q) (θ q) (hxInt m)
      (xInt m).2
  exact collocIntMatrix_mulVec_sub_eq_picardStepResidual Φ Nheat f 0 xInt c m
    (fun q ↦ (hall q).2) (advDiffReactOp_trialReadout_eq 0 (fun _ _ ↦ 1) 0 Φ c
      fun q ↦ (hall q).1)

/-- End-to-end global L-RFM Burgers Picard collocation bridge
($\partial_t u^{(\ell)} + u^{(\ell-1)} \partial_x u^{(\ell)} - \nu \partial_{xx} u^{(\ell)} = f$,
`sections/03_method.tex:300`): the smooth global liquid basis
`Φ q x t := liquidFeature (θ q) Pglob.localCoord x t` automatically satisfies
`collocIntMatrix_mulVec_sub_eq_picardStepResidual` and admits a weighted least-squares readout. -/
theorem exists_isLeastSquaresReadout_burgersPicard_globalFeature {P Nint NIC NBC : ℕ}
    (Pglob : PatchGeom 1) (θ : Fin P → LiquidParam 1) (ν : ℝ)
    (f uPrev : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
    (xInt : Fin Nint → EuclideanSpace ℝ (Fin 1) × ℝ)
    (xIC : Fin NIC → EuclideanSpace ℝ (Fin 1)) (xBC : Fin NBC → EuclideanSpace ℝ (Fin 1) × ℝ)
    (bIC : Fin NIC → ℝ) (bBC : Fin NBC → ℝ) :
    let Φ : Fin P → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
      fun q x t ↦ liquidFeature (θ q) Pglob.localCoord x t
    let Aint := collocIntMatrix Φ (burgersPicardNlin ν uPrev) xInt
    let AIC := collocICMatrix Φ xIC
    let ABC := collocBCMatrix Φ (fun u ↦ u) xBC
    let bint := fun m ↦ f (xInt m).1 (xInt m).2
    (∀ (c : Fin P → ℝ) (m : Fin Nint),
      Aint.mulVec c m - bint m =
        picardStepResidual Φ (burgersPicardNlin ν) f uPrev c (xInt m).1 (xInt m).2) ∧
      ∃ c : Fin P → ℝ, IsLeastSquaresReadout Aint AIC ABC bint bIC bBC c := by
  intro Φ Aint AIC ABC bint
  refine ⟨fun c m ↦ ?_, exists_isLeastSquaresReadout Aint AIC ABC bint bIC bBC⟩
  exact collocIntMatrix_mulVec_sub_eq_picardStepResidual Φ (burgersPicardNlin ν) f uPrev xInt c m
    (fun q ↦ (contDiffAt_globalLiquidFeature Pglob (θ q) (xInt m).1 (xInt m).2).2)
    (advDiffReactOp_trialReadout_eq (fun y s ↦ uPrev y s • EuclideanSpace.single 0 1)
      (fun _ _ ↦ ν) 0 Φ c fun q ↦
      (contDiffAt_globalLiquidFeature Pglob (θ q) (xInt m).1 (xInt m).2).1)

end ConcreteCollocation

/-! ### 5. Space-Time Block Marching and Interface Trace Continuity -/

/-- Active block index in `Fin B` (`0 < B`) for time partition `Tpart : Fin (B + 1) → ℝ`. -/
noncomputable def activeBlock {B : ℕ} (hB : 0 < B) (Tpart : Fin (B + 1) → ℝ) (t : ℝ) : Fin B :=
  let S : Finset (Fin B) := Finset.univ.filter fun b : Fin B ↦ Tpart b.castSucc ≤ t
  if hS : S.Nonempty then S.max' hS else ⟨0, hB⟩

/-- Block-marching solution concatenation across time partition `Tpart : Fin (B + 1) → ℝ`. -/
noncomputable def blockMarchConcat {B : ℕ} (Tpart : Fin (B + 1) → ℝ)
    (uBlock : Fin B → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ℝ := if hB : 0 < B then
    uBlock (activeBlock hB Tpart t) x (t - Tpart (activeBlock hB Tpart t).castSucc) else 0

/-- Single-block reduction (`B = 1`): `blockMarchConcat` reduces to `uBlock 0`. -/
theorem blockMarchConcat_single_block (Tpart : Fin 2 → ℝ)
    (uBlock : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    blockMarchConcat Tpart uBlock x t = uBlock 0 x (t - Tpart 0) := by
  simp only [blockMarchConcat, Nat.one_pos, ↓reduceDIte]
  rw [Subsingleton.elim (activeBlock Nat.one_pos Tpart t) 0]; rfl

/-- Interface trace condition $u_{b+1}(\mathbf{x}, 0) = u_b(\mathbf{x}, T_{b+1} - T_b)$. -/
def TracesMatch {B : ℕ} (Tpart : Fin (B + 1) → ℝ)
    (uBlock : Fin B → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop := ∀ (b : Fin B) (hb : b.1 + 1 < B)
  (x : EuclideanSpace ℝ (Fin d)), uBlock ⟨b.1 + 1, hb⟩ x 0 =
    uBlock b x (Tpart b.succ - Tpart b.castSucc)

section BlockMarch

variable {B : ℕ} {Tpart : Fin (B + 1) → ℝ} (hT : StrictMono Tpart)
  {uBlock : Fin B → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (htrace : TracesMatch Tpart uBlock)

private lemma activeBlock_eq_of_le (hB : 0 < B) (b : Fin B) {t : ℝ} (ht1 : Tpart b.castSucc ≤ t)
    (hle : ∀ c : Fin B, Tpart c.castSucc ≤ t → c ≤ b) : activeBlock hB Tpart t = b := by
  classical
  let S : Finset (Fin B) := Finset.univ.filter fun c : Fin B ↦ Tpart c.castSucc ≤ t
  have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, ht1⟩
  simp only [activeBlock, S, show S.Nonempty from ⟨b, hbS⟩, ↓reduceDIte]
  exact le_antisymm (Finset.max'_le S ⟨b, hbS⟩ b fun c hc ↦ hle c (Finset.mem_filter.mp hc).2)
    (Finset.le_max' S b hbS)

include hT htrace in
/-- Under `StrictMono Tpart` and `TracesMatch Tpart uBlock`, `blockMarchConcat` agrees with
`uBlock b` on `[Tpart b.castSucc, Tpart b.succ]`. -/
theorem blockMarchConcat_eq_on_Icc (b : Fin B) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}
    (ht : t ∈ Set.Icc (Tpart b.castSucc) (Tpart b.succ)) :
    blockMarchConcat Tpart uBlock x t = uBlock b x (t - Tpart b.castSucc) := by
  have hIco : ∀ c : Fin B, Tpart c.castSucc ≤ t → t < Tpart c.succ →
      activeBlock b.pos Tpart t = c := fun c h1 h2 ↦ activeBlock_eq_of_le b.pos c h1 fun _ hc ↦
    Nat.lt_succ_iff.mp (hT.lt_iff_lt.mp (hc.trans_lt h2))
  simp only [blockMarchConcat, b.pos, ↓reduceDIte]
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · rw [hIco b ht.1 hlt]
  · by_cases hb : b.1 + 1 < B
    · let bNext : Fin B := ⟨b.1 + 1, hb⟩
      have hcast : bNext.castSucc = b.succ := Fin.ext rfl
      rw [hIco bNext (by rw [hcast]) (hT (by change b.1 + 1 < b.1 + 1 + 1; omega)),
        hcast, sub_self, htrace b hb x]
    · rw [activeBlock_eq_of_le b.pos b ht.1 fun _ _ ↦ Fin.le_def.mpr (by omega)]

include hT htrace in
/-- At the initial time `Tpart 0`, `blockMarchConcat` evaluates `uBlock ⟨0, hB⟩` at local time
`0`. -/
theorem blockMarchConcat_init (hB : 0 < B) (x : EuclideanSpace ℝ (Fin d)) :
    blockMarchConcat Tpart uBlock x (Tpart 0) = uBlock ⟨0, hB⟩ x 0 := by
  have h0 : Tpart 0 ∈ Set.Icc (Tpart (⟨0, hB⟩ : Fin B).castSucc)
      (Tpart (⟨0, hB⟩ : Fin B).succ) :=
    ⟨le_rfl, (hT (Fin.succ_pos ⟨0, hB⟩)).le⟩
  simpa using blockMarchConcat_eq_on_Icc hT htrace ⟨0, hB⟩ x h0

private lemma Icc_Tpart_eq_iUnion (hB : 0 < B) (hT : StrictMono Tpart) :
    Set.Icc (Tpart 0) (Tpart (Fin.last B)) =
      ⋃ b : Fin B, Set.Icc (Tpart b.castSucc) (Tpart b.succ) := by
  ext t; simp only [Set.mem_Icc, Set.mem_iUnion]
  refine ⟨fun ⟨ht0, htB⟩ ↦ ?_, fun ⟨b, h1, h2⟩ ↦ ⟨(hT.monotone (Fin.zero_le b.castSucc)).trans h1,
    h2.trans (hT.monotone (Fin.le_last b.succ))⟩⟩
  classical
  let S : Finset (Fin B) := Finset.univ.filter fun c : Fin B ↦ Tpart c.castSucc ≤ t
  have hne : S.Nonempty := ⟨⟨0, hB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0⟩⟩
  refine ⟨S.max' hne, (Finset.mem_filter.mp (Finset.max'_mem S hne)).2, ?_⟩
  by_cases hb : (S.max' hne).1 + 1 < B
  · by_contra hgt
    have hle := Finset.le_max' S ⟨(S.max' hne).1 + 1, hb⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (not_le.mp hgt).le⟩)
    simp only [Fin.le_def] at hle; omega
  · rwa [show (S.max' hne).succ = Fin.last B from Fin.ext (by simp; omega)]

include hT htrace in
/-- Global space-time continuity of `blockMarchConcat` on $S \times [T_0, T_B]$ for closed $S$. -/
theorem continuousOn_blockMarchConcat (hB : 0 < B) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsClosed S) (hcont : ∀ b : Fin B,
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ uBlock b p.1 p.2)
        (S ×ˢ Set.Icc 0 (Tpart b.succ - Tpart b.castSucc))) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ blockMarchConcat Tpart uBlock p.1 p.2)
      (S ×ˢ Set.Icc (Tpart 0) (Tpart (Fin.last B))) := by
  rw [Icc_Tpart_eq_iUnion hB hT, Set.prod_iUnion]
  refine (locallyFinite_of_finite _).continuousOn_iUnion (fun _ ↦ hS.prod isClosed_Icc) fun b ↦ ?_
  have hmap : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1, p.2 - Tpart b.castSucc)) :=
    continuous_fst.prodMk (continuous_snd.sub continuous_const)
  exact ((hcont b).comp hmap.continuousOn fun _ (hp : _ ∈ S ×ˢ Set.Icc _ _) ↦
    ⟨hp.1, sub_nonneg.mpr hp.2.1, sub_le_sub_right hp.2.2 _⟩).congr
    fun p hp ↦ blockMarchConcat_eq_on_Icc hT htrace b p.1 hp.2

include hT htrace in
/-- Pointwise space-time continuity of `blockMarchConcat` at every internal block interface. -/
theorem continuousAt_blockMarchConcat_interface
    (hcont : ∀ b : Fin B, Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ uBlock b p.1 p.2))
    (b : Fin B) (hb : b.1 + 1 < B) (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ blockMarchConcat Tpart uBlock p.1 p.2)
      (x, Tpart b.succ) :=
  (continuousOn_blockMarchConcat hT htrace b.pos isClosed_univ
    fun c ↦ (hcont c).continuousOn).continuousAt
    (prod_mem_nhds Filter.univ_mem (Icc_mem_nhds (hT (Fin.succ_pos b))
      (hT (Fin.lt_def.mpr (by simp [Fin.val_last]; omega)))))

end BlockMarch

end Papers.arxiv_2606_15571
