module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Hamblin, Victor Calo, Klaus
   Regenauer-Lieb, "Thermodynamic Invariants of Coupled Channels: A Many-Channel
   Tolman-Ehrenfest Effect", arXiv:2605.15653 (v1), https://arxiv.org/abs/2605.15653v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LegendreHessian
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Thermodynamic Invariants of Coupled Channels: Core Definitions

Core mathematical definitions and non-vacuity witnesses for the multi-channel thermodynamic
framework on `EuclideanSpace ℝ (Fin n)`.

## Main declarations
- `Papers.arxiv_2605_15653.beta`: Conjugate intensity $\beta_i = \partial S / \partial q^i$.
- `Papers.arxiv_2605_15653.temp`: Channel temperature $T_i = \beta_i^{-1}$.
- `Papers.arxiv_2605_15653.ruppeinerMetric`: Ruppeiner metric
  $g_{ij} = -\partial^2 S / \partial q^i \partial q^j$.
- `Papers.arxiv_2605_15653.IsConcaveEntropyOn`: Open domain, $C^2$ regularity, positive
  intensities, and positive-definite Ruppeiner metric.
- `Papers.arxiv_2605_15653.levelSetFlowSlope`: Coordinate-slice level-set slope of Eq. (1).
- `Papers.arxiv_2605_15653.omegaOneForm`, `omegaAltForm`, `omegaPullback`, `zetaAlongPath`:
  Connection 1-form $\omega_i$, pullback, and path-ordered exponential $\zeta_i$.
- `Papers.arxiv_2605_15653.exists_coupled_isConcaveEntropyOn`: Non-vacuity witness on a genuine
  coupled strictly concave entropy surface.

## Source correspondence
- `main.tex:39, 45` (`\beta_i`, `T_i`, Ruppeiner metric `g_{ij}`).
- `main.tex:48-53`: level-set flow slope.
- `main.tex:56-59`: connection 1-form `\omega_i`.
- `main.tex:72-76`: coupling coefficient `\zeta_i`.

## Formalization notes
None in core definitions; see `Papers/arxiv_2605_15653/README.md` (`## Refuted Key Results` and
`## Formalization Notes`) for Case-2 refutations of downstream claims.
-/

namespace Papers.arxiv_2605_15653

public section

noncomputable section

open Matrix
open scoped RealInnerProductSpace

/-- Conjugate intensity $\beta_i(q) = \partial S / \partial q^i$ along coordinate `i`. -/
def beta {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ S q (EuclideanSpace.single i 1)

theorem beta_def {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (q : EuclideanSpace ℝ (Fin n)) :
    beta S i q = fderiv ℝ S q (EuclideanSpace.single i 1) := by
  rw [beta]

/-- Channel temperature $T_i(q) = \beta_i(q)^{-1}$ (meaningful where $\beta_i(q) \neq 0$). -/
def temp {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (beta S i q)⁻¹

theorem temp_def {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (q : EuclideanSpace ℝ (Fin n)) :
    temp S i q = (beta S i q)⁻¹ := by
  rw [temp]

@[simp]
theorem beta_mul_temp {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    {q : EuclideanSpace ℝ (Fin n)} (hβ : beta S i q ≠ 0) :
    beta S i q * temp S i q = 1 := by
  rw [temp_def, mul_inv_cancel₀ hβ]

@[simp]
theorem temp_mul_beta {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    {q : EuclideanSpace ℝ (Fin n)} (hβ : beta S i q ≠ 0) :
    temp S i q * beta S i q = 1 := by
  rw [temp_def, inv_mul_cancel₀ hβ]

/-- Coordinate partial derivative identity $\beta_i(q) = \frac{d}{dt}|_{t=0} S(q + t e_i)$. -/
theorem hasDerivAt_comp_single_eq_beta {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hS : DifferentiableAt ℝ S q) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ S (q + t • EuclideanSpace.single i 1)) (beta S i q) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ q + t • EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single i (1 : ℝ))).const_add q
  have hS0 : HasFDerivAt S (fderiv ℝ S q) (q + (0 : ℝ) • EuclideanSpace.single i 1) := by
    simpa using hS.hasFDerivAt
  have hcomp := hS0.comp_hasDerivAt 0 hline
  change HasDerivAt (fun t : ℝ ↦ S (q + t • EuclideanSpace.single i 1)) (beta S i q) 0
  rwa [beta_def]

/-- Ruppeiner metric matrix $g_{ij}(q) = -\partial^2 S / \partial q^i \partial q^j$, expressed
via the negative Hessian matrix in the standard orthonormal basis of `EuclideanSpace ℝ (Fin n)`. -/
def ruppeinerMetric {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  -TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) S q

theorem ruppeinerMetric_def {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    ruppeinerMetric S q = -TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) S q := by
  rw [ruppeinerMetric]

@[simp]
theorem ruppeinerMetric_apply {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    ruppeinerMetric S q i j =
      -fderiv ℝ (fderiv ℝ S) q (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  simp [ruppeinerMetric_def, TauCeti.hessianMatrix_apply, EuclideanSpace.basisFun_apply]

/-- Symmetry of the Ruppeiner metric for a $C^2$ entropy surface. -/
theorem ruppeinerMetric_isSymm {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hS : ContDiffAt ℝ 2 S q) :
    (ruppeinerMetric S q).IsSymm := by
  rw [Matrix.IsSymm, ruppeinerMetric_def, Matrix.transpose_neg,
    TauCeti.hessianMatrix_transpose _ hS]

theorem ruppeinerMetric_symm_apply {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hS : ContDiffAt ℝ 2 S q) (i j : Fin n) :
    ruppeinerMetric S q i j = ruppeinerMetric S q j i := by
  have hs := (ruppeinerMetric_isSymm hS).apply j i
  simpa using hs

/-- Fréchet derivative of $\beta_i$ at a $C^2$ point $q$: `fderiv ℝ (beta S i) q v` equals
the second derivative of $S$ evaluated on $(v, e_i)$. -/
theorem hasFDerivAt_beta {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hS : ContDiffAt ℝ 2 S q) (i : Fin n) :
    HasFDerivAt (beta S i)
      ((fderiv ℝ (fderiv ℝ S) q).flip (EuclideanSpace.single i 1)) q := by
  have hd : DifferentiableAt ℝ (fderiv ℝ S) q :=
    (hS.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hclm : HasFDerivAt
      (fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))
        (fderiv ℝ S x))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ S) q)) q :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp q
      hd.hasFDerivAt
  have hfun : (fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))
      (fderiv ℝ S x)) = beta S i := by
    ext x
    simp [beta_def]
  have hlin : (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
      (fderiv ℝ (fderiv ℝ S) q) =
      (fderiv ℝ (fderiv ℝ S) q).flip (EuclideanSpace.single i 1) := by
    ext v
    simp [ContinuousLinearMap.flip_apply]
  rwa [hfun, hlin] at hclm

private theorem euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

/-- Expansion of `fderiv ℝ (beta S i) q v` in terms of the Ruppeiner metric:
`∂β_i/∂q(v) = -∑ j, g_{ij} v_j`. -/
theorem fderiv_beta_apply {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hS : ContDiffAt ℝ 2 S q) (i : Fin n)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (beta S i) q v = -∑ j : Fin n, ruppeinerMetric S q i j * v j := by
  rw [(hasFDerivAt_beta hS i).fderiv]
  have hv := euclideanSpace_eq_sum_single v
  calc
    (fderiv ℝ (fderiv ℝ S) q).flip (EuclideanSpace.single i 1) v
      = fderiv ℝ (fderiv ℝ S) q v (EuclideanSpace.single i 1) := rfl
    _ = fderiv ℝ (fderiv ℝ S) q (∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single i 1) := by conv_lhs => rw [hv]
    _ = ∑ j : Fin n, v j *
          fderiv ℝ (fderiv ℝ S) q (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
          simp [map_sum, map_smul, smul_eq_mul]
    _ = -∑ j : Fin n, ruppeinerMetric S q i j * v j := by
          simp [ruppeinerMetric_apply, Finset.sum_neg_distrib, mul_comm]

/-- Partial derivative identity $\partial \beta_i / \partial q^j = -g_{ij}$. -/
theorem hasDerivAt_beta_coord {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hS : ContDiffAt ℝ 2 S q) (i j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ beta S i (q + t • EuclideanSpace.single j 1))
      (-ruppeinerMetric S q i j) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ q + t • EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single j (1 : ℝ))).const_add q
  have hb0 : HasFDerivAt (beta S i)
      ((fderiv ℝ (fderiv ℝ S) q).flip (EuclideanSpace.single i 1))
      (q + (0 : ℝ) • EuclideanSpace.single j 1) := by
    simpa using hasFDerivAt_beta hS i
  have hcomp := hb0.comp_hasDerivAt 0 hline
  have hval : ((fderiv ℝ (fderiv ℝ S) q).flip (EuclideanSpace.single i 1))
      (EuclideanSpace.single j 1) = -ruppeinerMetric S q i j := by
    simp [ruppeinerMetric_apply, ContinuousLinearMap.flip_apply]
  change HasDerivAt (beta S i ∘ fun t : ℝ ↦ q + t • EuclideanSpace.single j 1)
    (-ruppeinerMetric S q i j) 0
  rwa [← hval]

/-- Derivative of $\beta_i \circ \gamma$ along a differentiable curve $\gamma$:
`(β_i ∘ γ)'(t) = -∑ j, g_{ij}(γ(t)) γ_j'(t)`. -/
theorem hasDerivAt_beta_comp {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hS : ContDiffAt ℝ 2 S (γ t)) (hγ : HasDerivAt γ v t) (i : Fin n) :
    HasDerivAt (fun s ↦ beta S i (γ s)) (-∑ j : Fin n, ruppeinerMetric S (γ t) i j * v j) t := by
  have hcomp := (hasFDerivAt_beta hS i).comp_hasDerivAt t hγ
  have hval : ((fderiv ℝ (fderiv ℝ S) (γ t)).flip (EuclideanSpace.single i 1)) v =
      -∑ j : Fin n, ruppeinerMetric S (γ t) i j * v j := by
    rw [← (hasFDerivAt_beta hS i).fderiv]
    exact fderiv_beta_apply hS i v
  change HasDerivAt (beta S i ∘ γ) (-∑ j : Fin n, ruppeinerMetric S (γ t) i j * v j) t
  rwa [← hval]

/-- Derivative of `S ∘ γ` along a differentiable curve $\gamma$:
`(S ∘ γ)'(t) = ∑ j, β_j(γ(t)) γ_j'(t)`. -/
theorem hasDerivAt_entropy_comp {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hS : DifferentiableAt ℝ S (γ t)) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ S (γ s)) (∑ j : Fin n, beta S j (γ t) * v j) t := by
  have hcomp := hS.hasFDerivAt.comp_hasDerivAt t hγ
  have hv := euclideanSpace_eq_sum_single v
  have hsum : ∑ j : Fin n, beta S j (γ t) * v j = fderiv ℝ S (γ t) v := by
    calc
      ∑ j : Fin n, beta S j (γ t) * v j
        = ∑ j : Fin n, v j * fderiv ℝ S (γ t) (EuclideanSpace.single j 1) := by
            simp [beta_def, mul_comm]
      _ = fderiv ℝ S (γ t) (∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ)) := by
            simp [map_sum, map_smul, smul_eq_mul]
      _ = fderiv ℝ S (γ t) v := by rw [← hv]
  simpa [Function.comp_def, hsum] using hcomp

/-- Standing thermodynamic domain assumptions for an entropy surface: `Ω` is open, `S` is $C^2$
on `Ω`, all conjugate intensities $\beta_i$ are strictly positive on `Ω`, and the Ruppeiner
metric $g = -\nabla^2 S$ is positive definite on `Ω`. -/
def IsConcaveEntropyOn {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 2 S Ω ∧
    ∀ q ∈ Ω, (∀ i, 0 < beta S i q) ∧ (ruppeinerMetric S q).PosDef

theorem isConcaveEntropyOn_iff {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsConcaveEntropyOn S Ω ↔
      IsOpen Ω ∧ ContDiffOn ℝ 2 S Ω ∧
        ∀ q ∈ Ω, (∀ i, 0 < beta S i q) ∧ (ruppeinerMetric S q).PosDef := by
  rw [IsConcaveEntropyOn]

theorem IsConcaveEntropyOn.isOpen {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsConcaveEntropyOn S Ω) : IsOpen Ω := h.1

theorem IsConcaveEntropyOn.contDiffOn {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsConcaveEntropyOn S Ω) :
    ContDiffOn ℝ 2 S Ω := h.2.1

theorem IsConcaveEntropyOn.contDiffAt {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsConcaveEntropyOn S Ω)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ Ω) : ContDiffAt ℝ 2 S q :=
  h.2.1.contDiffAt (h.1.mem_nhds hq)

theorem IsConcaveEntropyOn.beta_pos {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsConcaveEntropyOn S Ω)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ Ω) (i : Fin n) : 0 < beta S i q :=
  (h.2.2 q hq).1 i

theorem IsConcaveEntropyOn.posDef {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsConcaveEntropyOn S Ω)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ Ω) : (ruppeinerMetric S q).PosDef :=
  (h.2.2 q hq).2

/-- Level-set flow slope of Eq. (1): $(g_{ii}\beta_j - g_{ij}\beta_i) / \beta_i$. -/
def levelSetFlowSlope {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  (ruppeinerMetric S q i i * beta S j q - ruppeinerMetric S q i j * beta S i q) / beta S i q

theorem levelSetFlowSlope_def {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    levelSetFlowSlope S q i j =
      (ruppeinerMetric S q i i * beta S j q - ruppeinerMetric S q i j * beta S i q) /
        beta S i q := by
  rw [levelSetFlowSlope]

/-- Coefficient of $dq^j$ in the connection 1-form $\omega_i$ of Eq. (2). -/
def omegaCoeff {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  if j = i then 0
  else (ruppeinerMetric S q i i * beta S j q - ruppeinerMetric S q i j * beta S i q) /
    (beta S i q) ^ 2

theorem omegaCoeff_def {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    omegaCoeff S q i j =
      if j = i then 0
      else (ruppeinerMetric S q i i * beta S j q - ruppeinerMetric S q i j * beta S i q) /
        (beta S i q) ^ 2 := by
  rw [omegaCoeff]

@[simp]
theorem omegaCoeff_self {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    omegaCoeff S q i i = 0 := by
  simp [omegaCoeff_def]

@[simp]
theorem omegaCoeff_of_ne {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) {i j : Fin n} (hij : j ≠ i) :
    omegaCoeff S q i j =
      (ruppeinerMetric S q i i * beta S j q - ruppeinerMetric S q i j * beta S i q) /
        (beta S i q) ^ 2 := by
  simp [omegaCoeff_def, hij]

/-- Connection 1-form $\omega_i(q) = \sum_{j \neq i} \frac{g_{ii}\beta_j - g_{ij}\beta_i}
{\beta_i^2}\, dq^j$ as a continuous linear functional on `EuclideanSpace ℝ (Fin n)`. -/
def omegaOneForm {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (q : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ∑ j : Fin n, omegaCoeff S q i j • (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j)

theorem omegaOneForm_def {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (q : EuclideanSpace ℝ (Fin n)) :
    omegaOneForm S i q =
      ∑ j : Fin n, omegaCoeff S q i j • (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j) := by
  rw [omegaOneForm]

@[simp]
theorem omegaOneForm_apply {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (q v : EuclideanSpace ℝ (Fin n)) :
    omegaOneForm S i q v = ∑ j : Fin n, omegaCoeff S q i j * v j := by
  simp [omegaOneForm_def, sum_apply, smul_apply, smul_eq_mul]

/-- The 1-form $\omega_i$ viewed as a `ContinuousAlternatingMap` for exterior differentiation. -/
def omegaAltForm {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (q : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin n)) ℝ (0 : Fin 1)
    (omegaOneForm S i q)

theorem omegaAltForm_def {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (q : EuclideanSpace ℝ (Fin n)) :
    omegaAltForm S i q = ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin n)) ℝ
      (0 : Fin 1) (omegaOneForm S i q) := by
  rw [omegaAltForm]

@[simp]
theorem omegaAltForm_apply {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (q : EuclideanSpace ℝ (Fin n)) (v : Fin 1 → EuclideanSpace ℝ (Fin n)) :
    omegaAltForm S i q v = omegaOneForm S i q (v 0) := by
  simp [omegaAltForm_def]

/-- Pullback coefficient $(\gamma^* \omega_i)(t) = \omega_i(\gamma(t))(\gamma'(t))$. -/
def omegaPullback {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  omegaOneForm S i (γ t) (deriv γ t)

theorem omegaPullback_def {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    omegaPullback S i γ t = omegaOneForm S i (γ t) (deriv γ t) := by
  rw [omegaPullback]

/-- Coupling coefficient $\zeta_i(t) = \lambda_i \exp(\int_a^t \gamma^* \omega_i)$ along a path
`γ` starting at `a`. -/
def zetaAlongPath {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (lam : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a t : ℝ) : ℝ :=
  lam * Real.exp (∫ s in a..t, omegaPullback S i γ s)

theorem zetaAlongPath_def {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (lam : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a t : ℝ) :
    zetaAlongPath S i lam γ a t = lam * Real.exp (∫ s in a..t, omegaPullback S i γ s) := by
  rw [zetaAlongPath]

/-! ### Standing-hypothesis non-vacuity witnesses -/

/-- Explicit coupled quadratic entropy surface $S(q_0, q_1) = 10 q_0 + 10 q_1 - q_0^2 - q_1^2 +
\frac{1}{2} q_0 q_1$ used to verify joint satisfiability of `IsConcaveEntropyOn` with nonzero
off-diagonal Ruppeiner curvature. -/
def coupledQuadEntropy (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  10 * q 0 + 10 * q 1 - (q 0) ^ 2 - (q 1) ^ 2 + (1 / 2 : ℝ) * q 0 * q 1

theorem coupledQuadEntropy_def (q : EuclideanSpace ℝ (Fin 2)) :
    coupledQuadEntropy q =
      10 * q 0 + 10 * q 1 - (q 0) ^ 2 - (q 1) ^ 2 + (1 / 2 : ℝ) * q 0 * q 1 := by
  rw [coupledQuadEntropy]

private theorem coupledQuadEntropy_hasFDerivAt (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt coupledQuadEntropy
      ((10 - 2 * q 0 + (1 / 2 : ℝ) * q 1) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (10 - 2 * q 1 + (1 / 2 : ℝ) * q 0) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) q := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p0 q := by
    simpa [p0] using p0.hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p1 q := by
    simpa [p1] using p1.hasFDerivAt
  have hS : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      10 * x 0 + 10 * x 1 - (x 0) ^ 2 - (x 1) ^ 2 + (1 / 2 : ℝ) * x 0 * x 1)
      (((10 : ℝ) • p0 + (10 : ℝ) • p1 - (2 * q 0) • p0 - (2 * q 1) • p1) +
        (((1 / 2 : ℝ) * q 0) • p1 + (q 1 • ((1 / 2 : ℝ) • p0)))) q := by
    have hmul : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((1 / 2 : ℝ) * x 0) * x 1)
        (((1 / 2 : ℝ) * q 0) • p1 + q 1 • ((1 / 2 : ℝ) • p0)) q :=
      (h0.const_mul (1 / 2 : ℝ)).mul h1
    have hpow0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2) ((2 * q 0) • p0) q := by
      simpa [mul_comm, smul_smul] using h0.pow 2
    have hpow1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1) ^ 2) ((2 * q 1) • p1) q := by
      simpa [mul_comm, smul_smul] using h1.pow 2
    exact ((((h0.const_mul 10).add (h1.const_mul 10)).sub hpow0).sub hpow1).add
      (by simpa [mul_assoc] using hmul)
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      10 * x 0 + 10 * x 1 - (x 0) ^ 2 - (x 1) ^ 2 + (1 / 2 : ℝ) * x 0 * x 1) =
      coupledQuadEntropy := by
    ext x
    rw [coupledQuadEntropy_def]
  rw [heq] at hS
  convert hS using 1
  ext v
  simp [p0, p1]
  ring

private theorem coupledQuadEntropy_contDiff : ContDiff ℝ 2 coupledQuadEntropy := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hc0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := by
    simpa [p0] using p0.contDiff (𝕜 := ℝ) (n := 2)
  have hc1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := by
    simpa [p1] using p1.contDiff (𝕜 := ℝ) (n := 2)
  have hfun : coupledQuadEntropy = fun x : EuclideanSpace ℝ (Fin 2) ↦
      10 * x 0 + 10 * x 1 - (x 0) ^ 2 - (x 1) ^ 2 + (1 / 2 : ℝ) * x 0 * x 1 := by
    ext x
    rw [coupledQuadEntropy_def]
  rw [hfun]
  exact ((((contDiff_const.mul hc0).add (contDiff_const.mul hc1)).sub (hc0.pow 2)).sub
      (hc1.pow 2)).add ((contDiff_const.mul hc0).mul hc1)

@[simp]
theorem beta_coupledQuadEntropy_zero (q : EuclideanSpace ℝ (Fin 2)) :
    beta coupledQuadEntropy 0 q = 10 - 2 * q 0 + (1 / 2 : ℝ) * q 1 := by
  rw [beta_def, (coupledQuadEntropy_hasFDerivAt q).fderiv]
  simp

@[simp]
theorem beta_coupledQuadEntropy_one (q : EuclideanSpace ℝ (Fin 2)) :
    beta coupledQuadEntropy 1 q = 10 - 2 * q 1 + (1 / 2 : ℝ) * q 0 := by
  rw [beta_def, (coupledQuadEntropy_hasFDerivAt q).fderiv]
  simp

theorem ruppeinerMetric_coupledQuadEntropy (q : EuclideanSpace ℝ (Fin 2)) :
    ruppeinerMetric coupledQuadEntropy q = !![(2 : ℝ), -(1 / 2 : ℝ); -(1 / 2 : ℝ), (2 : ℝ)] := by
  have hfd : fderiv ℝ coupledQuadEntropy = fun x ↦
      (10 - 2 * x 0 + (1 / 2 : ℝ) * x 1) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (10 - 2 * x 1 + (1 / 2 : ℝ) * x 0) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
    ext x v
    rw [(coupledQuadEntropy_hasFDerivAt x).fderiv]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p0 q := by
    simpa [p0] using p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p1 q := by
    simpa [p1] using p1.hasFDerivAt
  have hf0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 10 - 2 * x 0 + (1 / 2 : ℝ) * x 1)
      ((-2 : ℝ) • p0 + (1 / 2 : ℝ) • p1) q := by
    convert (((hasFDerivAt_const (10 : ℝ) q).sub (hp0.const_mul 2)).add
      (hp1.const_mul (1 / 2 : ℝ))) using 1
    ext v
    simp [sub_eq_add_neg]
  have hf1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 10 - 2 * x 1 + (1 / 2 : ℝ) * x 0)
      ((-2 : ℝ) • p1 + (1 / 2 : ℝ) • p0) q := by
    convert (((hasFDerivAt_const (10 : ℝ) q).sub (hp1.const_mul 2)).add
      (hp0.const_mul (1 / 2 : ℝ))) using 1
    ext v
    simp [sub_eq_add_neg]
  have hfd2 : HasFDerivAt (fderiv ℝ coupledQuadEntropy)
      (((-2 : ℝ) • p0 + (1 / 2 : ℝ) • p1).smulRight p0 +
        ((-2 : ℝ) • p1 + (1 / 2 : ℝ) • p0).smulRight p1) q := by
    rw [hfd]
    exact (hf0.smul_const p0).add (hf1.smul_const p1)
  ext i j
  rw [ruppeinerMetric_apply, hfd2.fderiv]
  fin_cases i <;> fin_cases j <;>
    simp [p0, p1, ContinuousLinearMap.smulRight_apply]

/-- Non-vacuity witness: the standing hypotheses `IsConcaveEntropyOn` are jointly inhabited
on the open ball `Metric.ball 0 1` by a genuine coupled strictly concave entropy surface with
$g_{01} = -1/2 \neq 0$. -/
theorem exists_coupled_isConcaveEntropyOn :
    ∃ (S : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      IsConcaveEntropyOn S Ω ∧ Ω.Nonempty ∧
        ∀ q ∈ Ω, ruppeinerMetric S q 0 1 ≠ 0 := by
  refine ⟨coupledQuadEntropy, Metric.ball 0 1, ?_, ⟨0, Metric.mem_ball_self zero_lt_one⟩, ?_⟩
  · refine ⟨Metric.isOpen_ball, coupledQuadEntropy_contDiff.contDiffOn, fun q hq ↦ ⟨?_, ?_⟩⟩
    · have hnorm0 : |q 0| < 1 := by
        have h := PiLp.norm_apply_le (p := (2 : ENNReal)) q 0
        rw [Real.norm_eq_abs] at h
        exact lt_of_le_of_lt h (by simpa [Metric.mem_ball, dist_zero_right] using hq)
      have hnorm1 : |q 1| < 1 := by
        have h := PiLp.norm_apply_le (p := (2 : ENNReal)) q 1
        rw [Real.norm_eq_abs] at h
        exact lt_of_le_of_lt h (by simpa [Metric.mem_ball, dist_zero_right] using hq)
      have hb0 := abs_lt.mp hnorm0
      have hb1 := abs_lt.mp hnorm1
      intro i
      fin_cases i <;> dsimp
      · rw [beta_coupledQuadEntropy_zero]; linarith [hb0.2, hb1.1]
      · rw [beta_coupledQuadEntropy_one]; linarith [hb0.1, hb1.2]
    · rw [ruppeinerMetric_coupledQuadEntropy]
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
      · ext i j; fin_cases i <;> fin_cases j <;> norm_num
      · intro x hx
        have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
          by_contra h
          push Not at h
          apply hx
          ext i
          fin_cases i <;> simp [h.1, h.2]
        have hdot : star x ⬝ᵥ (!![(2 : ℝ), -(1 / 2 : ℝ); -(1 / 2 : ℝ), (2 : ℝ)] *ᵥ x) =
            (7 / 4 : ℝ) * (x 0) ^ 2 + (x 1 - (1 / 2 : ℝ) * x 0) ^ 2 + (x 1) ^ 2 := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
          ring
        rw [hdot]
        rcases hne with h0 | h1
        · have hsq : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
          positivity
        · have hsq : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
          positivity
  · intro q _
    rw [ruppeinerMetric_coupledQuadEntropy]
    norm_num

end

end

end Papers.arxiv_2605_15653
