module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Optimization Geometrodynamics:
   Variational Reduction and Interaction Curvature", arXiv:2607.06723,
   https://arxiv.org/abs/2607.06723. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Hidden Response and Schur Effective Curvature

This module formalizes Sections 4.1–4.2 and Appendices A.3–A.4 of *Optimization Geometrodynamics:
Variational Reduction and Interaction Curvature* (`arXiv:2607.06723`), covering smooth stable
variational reduction, the hidden-response law $D_z \sigma_\star = -H^{-1} E_{\sigma z}$, the
envelope theorem $D_z \bar{E} = E_z$, the Schur-complement effective Hessian
$D^2_{zz}\bar{E} = E_{zz} - E_{z\sigma} H^{-1} E_{\sigma z}$, block Schur complement
associativity, reduction-induced interaction curvature $D^2_{uu}\bar{E} = -G^* H^{-1} G \preceq 0$
under affine interventions, and non-smooth concavity of $\bar{E}(y, \cdot)$. Factorial
finite-difference contrasts $\delta_T \bar{E}$ (Corollary 1 and Appendix A.5) are formalized in
`Papers.arxiv_2607_06723.FactorialContrasts` (`Papers/arxiv_2607_06723/FactorialContrasts.lean`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations (in `Papers.arxiv_2607_06723`)

- Partial operators: `gradSigma`, `partialDerivZ`, `hessianSigmaOp`, `crossDerivSigmaZ`,
  `crossDerivZSigma`, `hessianZOp`.
- Reduction & Theorem 3: `SmoothStableReduction`, `minimizerSection`, `reducedEnergy`,
  `hessianSigmaAt`, `hessianSigmaEquiv`, `continuousOn_minimizerSection`,
  `contDiffOn_minimizerSection`, `contDiffOn_reducedEnergy`, `fderiv_minimizerSection_eq`,
  `fderiv_reducedEnergy_eq`, `secondDeriv_reducedEnergy_eq_schur`.
- Block Schur associativity: `schurComplement`, `schurComplement_assoc`,
  `schurComplement_assoc_of_posDef`, `quadratic_min_eq_schurComplement`.
- Interaction curvature (Theorem 4): `interactionGradientMap`, `secondDerivU`,
  `interactionCurvature_eq_neg_adjoint_inv_mul`, `interactionCurvature_nonpos`,
  `pairInteractionCurvature_eq`, `pairInteractionCurvature_eq_zero_iff`, `concaveOn_sInf_affine`,
  `concaveOn_reducedEnergy_of_affine`.
- Factorial contrasts (in `Papers/arxiv_2607_06723/FactorialContrasts.lean`): `factorialContrast`,
  `mixedPartial`, `factorialContrast_eq_integral`, `factorialContrast_reducedEnergy_eq`,
  `pairFactorialContrast_eq_integral`, `not_commute_reduction_factorialContrast`,
  `minimizerSection_eq_of_fiber_const`, `factorialContrast_eq_zero_of_fiber_const`.

## Source correspondence

In `sections/04_response_interaction.tex` and
`appendix/a_reduction_response.tex`:
- : `SmoothStableReduction`, `minimizerSection`, `reducedEnergy`,
  `hessianSigmaAt`, `hessianSigmaEquiv`.
- : `continuousOn_minimizerSection`,
  `contDiffOn_minimizerSection`, `contDiffOn_reducedEnergy`, `fderiv_minimizerSection_eq`,
  `fderiv_reducedEnergy_eq`, `secondDeriv_reducedEnergy_eq_schur`.
- : `schurComplement`, `schurComplement_assoc`,
  `schurComplement_assoc_of_posDef`, `quadratic_min_eq_schurComplement`.
- :
  `interactionGradientMap`, `interactionCurvature_eq_neg_adjoint_inv_mul`,
  `interactionCurvature_nonpos`, `pairInteractionCurvature_eq`,
  `pairInteractionCurvature_eq_zero_iff`, `concaveOn_sInf_affine`,
  `concaveOn_reducedEnergy_of_affine`.
-  /  (moved to
  `Papers/arxiv_2607_06723/FactorialContrasts.lean`): `factorialContrast`, `mixedPartial`,
  `factorialContrast_eq_integral`, `factorialContrast_reducedEnergy_eq`,
  `pairFactorialContrast_eq_integral`, `not_commute_reduction_factorialContrast`,
  `minimizerSection_eq_of_fiber_const`, `factorialContrast_eq_zero_of_fiber_const`.
-/

public section

namespace Papers.arxiv_2607_06723

open Filter Set
open scoped Topology ContDiff Matrix

noncomputable section

/-! ### Partial gradients and second-derivative operators -/

section PartialDerivatives

variable {E_Z E_H : Type*}

section VerticalOps
variable [NormedAddCommGroup E_H] [InnerProductSpace ℝ E_H] [FiniteDimensional ℝ E_H]

/-- Vertical Riesz gradient $\nabla_\sigma E(z, \sigma) \in E_\Sigma$ representing $D_\sigma E$. -/
def gradSigma (E : E_Z × E_H → ℝ) (z : E_Z) (σ : E_H) : E_H :=
  (InnerProductSpace.toDual ℝ E_H).symm (fderiv ℝ (fun τ ↦ E (z, τ)) σ)

/-- Definitional equality for `gradSigma`. -/
theorem gradSigma_def (E : E_Z × E_H → ℝ) (z : E_Z) (σ : E_H) :
    gradSigma E z σ =
      (InnerProductSpace.toDual ℝ E_H).symm (fderiv ℝ (fun τ ↦ E (z, τ)) σ) := by rfl

/-- Inner product characterization of `gradSigma`: $\langle \nabla_\sigma E(z, \sigma), w \rangle =
D_\sigma E(z, \sigma) w$. -/
@[simp]
theorem inner_gradSigma (E : E_Z × E_H → ℝ) (z : E_Z) (σ w : E_H) :
    inner ℝ (gradSigma E z σ) w = fderiv ℝ (fun τ ↦ E (z, τ)) σ w :=
  InnerProductSpace.toDual_symm_apply

/-- Vertical Hessian operator $E_{\sigma\sigma}(z, \sigma) : E_\Sigma \to_L E_\Sigma$. -/
def hessianSigmaOp (E : E_Z × E_H → ℝ) (z : E_Z) (σ : E_H) : E_H →L[ℝ] E_H :=
  fderiv ℝ (fun τ ↦ gradSigma E z τ) σ

/-- Definitional equality for `hessianSigmaOp`. -/
theorem hessianSigmaOp_def (E : E_Z × E_H → ℝ) (z : E_Z) (σ : E_H) :
    hessianSigmaOp E z σ = fderiv ℝ (fun τ ↦ gradSigma E z τ) σ := by rfl

/-- Mixed second derivative $E_{\sigma z}(z, \sigma) : E_Z \to_L E_\Sigma$. -/
def crossDerivSigmaZ [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]
    (E : E_Z × E_H → ℝ) (z : E_Z) (σ : E_H) : E_Z →L[ℝ] E_H :=
  fderiv ℝ (fun z' ↦ gradSigma E z' σ) z

/-- Definitional equality for `crossDerivSigmaZ`. -/
theorem crossDerivSigmaZ_def [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z] (E : E_Z × E_H → ℝ)
    (z : E_Z) (σ : E_H) :
    crossDerivSigmaZ E z σ = fderiv ℝ (fun z' ↦ gradSigma E z' σ) z := by rfl

end VerticalOps

section HorizontalOps
variable [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]

/-- Partial Fréchet derivative $E_z(z, \sigma) = D_z E(z, \sigma) : E_Z \to_L \mathbb{R}$. -/
def partialDerivZ (E : E_Z × E_H → ℝ) (z : E_Z) (σ : E_H) : E_Z →L[ℝ] ℝ :=
  fderiv ℝ (fun z' ↦ E (z', σ)) z

/-- Definitional equality for `partialDerivZ`. -/
theorem partialDerivZ_def (E : E_Z × E_H → ℝ) (z : E_Z) (σ : E_H) :
    partialDerivZ E z σ = fderiv ℝ (fun z' ↦ E (z', σ)) z := by rfl

/-- Mixed second derivative $E_{z\sigma}(z, \sigma) : E_\Sigma \to_L (E_Z \to_L \mathbb{R})$. -/
def crossDerivZSigma [NormedAddCommGroup E_H] [NormedSpace ℝ E_H]
    (E : E_Z × E_H → ℝ) (z : E_Z) (σ : E_H) : E_H →L[ℝ] (E_Z →L[ℝ] ℝ) :=
  fderiv ℝ (fun τ ↦ partialDerivZ E z τ) σ

/-- Definitional equality for `crossDerivZSigma`. -/
theorem crossDerivZSigma_def [NormedAddCommGroup E_H] [NormedSpace ℝ E_H] (E : E_Z × E_H → ℝ)
    (z : E_Z) (σ : E_H) :
    crossDerivZSigma E z σ = fderiv ℝ (fun τ ↦ partialDerivZ E z τ) σ := by rfl

/-- Horizontal Hessian operator $E_{zz}(z, \sigma) : E_Z \to_L (E_Z \to_L \mathbb{R})$. -/
def hessianZOp (E : E_Z × E_H → ℝ) (z : E_Z) (σ : E_H) : E_Z →L[ℝ] (E_Z →L[ℝ] ℝ) :=
  fderiv ℝ (fun z' ↦ partialDerivZ E z' σ) z

/-- Definitional equality for `hessianZOp`. -/
theorem hessianZOp_def (E : E_Z × E_H → ℝ) (z : E_Z) (σ : E_H) :
    hessianZOp E z σ = fderiv ℝ (fun z' ↦ partialDerivZ E z' σ) z := by rfl

end HorizontalOps

private lemma contDiffOn_fderiv_of_succ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W : Set X} (hW : IsOpen W) {f : X → ℝ} {r : ℕ} (hf : ContDiffOn ℝ (r + 1 : ℕ) f W) :
    ContDiffOn ℝ r (fderiv ℝ f) W := fun x hx ↦
  (((by simpa [Nat.cast_add, Nat.cast_one] using hf :
    ContDiffOn ℝ ((r : WithTop ℕ∞) + 1) f W).contDiffAt (hW.mem_nhds hx)).fderiv_right
    le_rfl).contDiffWithinAt

private lemma fderiv_comp_fst {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X × Y → Z} {x : X} {y : Y} (hf : DifferentiableAt ℝ f (x, y)) :
    fderiv ℝ (fun x' ↦ f (x', y)) x = (fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inl ℝ X Y) :=
  (hf.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).fderiv

private lemma fderiv_comp_snd {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X × Y → Z} {x : X} {y : Y} (hf : DifferentiableAt ℝ f (x, y)) :
    fderiv ℝ (fun y' ↦ f (x, y')) y = (fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inr ℝ X Y) :=
  (hf.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))).fderiv

private lemma fderiv_comp_prod {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X × Y → Z} {g : X → Y} {x : X}
    (hf : DifferentiableAt ℝ f (x, g x)) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun x' ↦ f (x', g x')) x =
      (fderiv ℝ f (x, g x)).comp ((ContinuousLinearMap.id ℝ X).prod (fderiv ℝ g x)) :=
  (hf.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hg.hasFDerivAt)).fderiv

/-- Joint $C^r$ regularity of the horizontal derivative `partialDerivZ E` on $U \times V$. -/
lemma contDiffOn_partialDerivZ {E_Z E_H : Type*} [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]
    [NormedAddCommGroup E_H] [NormedSpace ℝ E_H]
    {E : E_Z × E_H → ℝ} {U : Set E_Z} {V : Set E_H} {r : ℕ}
    (hU : IsOpen U) (hV : IsOpen V) (hE : ContDiffOn ℝ (r + 1 : ℕ) E (U ×ˢ V)) :
    ContDiffOn ℝ r (fun p : E_Z × E_H ↦ partialDerivZ E p.1 p.2) (U ×ˢ V) := by
  have hUV : IsOpen (U ×ˢ V) := hU.prod hV
  refine (((ContinuousLinearMap.compL ℝ E_Z (E_Z × E_H) ℝ).flip
    (ContinuousLinearMap.inl ℝ E_Z E_H)).contDiff.comp_contDiffOn
    (contDiffOn_fderiv_of_succ hUV hE)).congr fun p hp ↦ ?_
  have hd : DifferentiableAt ℝ E p := (hE.contDiffAt (hUV.mem_nhds hp)).differentiableAt (by simp)
  simp [partialDerivZ, fderiv_comp_fst hd]

section InnerPartials

variable {E_Z E_H : Type*} [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]
  [NormedAddCommGroup E_H] [InnerProductSpace ℝ E_H] [FiniteDimensional ℝ E_H]
  {E : E_Z × E_H → ℝ} {U : Set E_Z} {V : Set E_H} {r : ℕ}

/-- Joint $C^r$ regularity of the vertical Riesz gradient `gradSigma E` on $U \times V$. -/
lemma contDiffOn_gradSigma
    (hU : IsOpen U) (hV : IsOpen V) (hE : ContDiffOn ℝ (r + 1 : ℕ) E (U ×ˢ V)) :
    ContDiffOn ℝ r (fun p : E_Z × E_H ↦ gradSigma E p.1 p.2) (U ×ˢ V) := by
  have hUV : IsOpen (U ×ˢ V) := hU.prod hV
  refine ((InnerProductSpace.toDual ℝ E_H).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (((ContinuousLinearMap.compL ℝ E_H (E_Z × E_H) ℝ).flip
      (ContinuousLinearMap.inr ℝ E_Z E_H)).contDiff.comp_contDiffOn
      (contDiffOn_fderiv_of_succ hUV hE))).congr fun p hp ↦ ?_
  have hd : DifferentiableAt ℝ E p := (hE.contDiffAt (hUV.mem_nhds hp)).differentiableAt (by simp)
  simp [gradSigma, fderiv_comp_snd hd]

/-- Bilinear form identity for the vertical Hessian operator `hessianSigmaOp E`. -/
lemma inner_hessianSigmaOp
    (hU : IsOpen U) (hV : IsOpen V) (hr : 1 ≤ r) (hE : ContDiffOn ℝ (r + 1 : ℕ) E (U ×ˢ V))
    {z : E_Z} {σ : E_H} (hz : z ∈ U) (hσ : σ ∈ V) (v w : E_H) :
    inner ℝ (hessianSigmaOp E z σ v) w =
      fderiv ℝ (fun τ ↦ fderiv ℝ (fun τ' ↦ E (z, τ')) τ w) σ v := by
  have hg_at : DifferentiableAt ℝ (fun τ ↦ gradSigma E z τ) σ :=
    (((contDiffOn_gradSigma hU hV hE).contDiffAt ((hU.prod hV).mem_nhds ⟨hz, hσ⟩)).comp σ
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by positivity)
  have hinner : HasFDerivAt (fun τ ↦ inner ℝ (gradSigma E z τ) w)
      ((InnerProductSpace.toDual ℝ E_H w).comp (hessianSigmaOp E z σ)) σ := by
    convert hg_at.hasFDerivAt.inner ℝ (hasFDerivAt_const w σ) using 1
    ext u; simp [hessianSigmaOp, real_inner_comm]
  rw [show (fun τ ↦ inner ℝ (gradSigma E z τ) w) = (fun τ ↦ fderiv ℝ (fun τ' ↦ E (z, τ')) τ w)
    from funext fun τ ↦ inner_gradSigma E z τ w] at hinner
  rw [real_inner_comm]; simpa using DFunLike.congr_fun hinner.fderiv.symm v

/-- Symmetry of the vertical Hessian operator `hessianSigmaOp E` on $U \times V$. -/
lemma isSymm_hessianSigmaOp
    (hU : IsOpen U) (hV : IsOpen V) (hr : 1 ≤ r) (hE : ContDiffOn ℝ (r + 1 : ℕ) E (U ×ˢ V))
    {z : E_Z} {σ : E_H} (hz : z ∈ U) (hσ : σ ∈ V) (v w : E_H) :
    inner ℝ (hessianSigmaOp E z σ v) w = inner ℝ v (hessianSigmaOp E z σ w) := by
  rw [inner_hessianSigmaOp hU hV hr hE hz hσ v w, real_inner_comm,
    inner_hessianSigmaOp hU hV hr hE hz hσ w v]
  have hE2 : ContDiffAt ℝ 2 (fun τ' ↦ E (z, τ')) σ :=
    ((hE.contDiffAt ((hU.prod hV).mem_nhds ⟨hz, hσ⟩)).comp σ
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (m := 2)
      (by exact_mod_cast (by omega : 2 ≤ r + 1))
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun τ' ↦ E (z, τ'))) σ :=
    (hE2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfv : ∀ u : E_H, fderiv ℝ (fun τ ↦ fderiv ℝ (fun τ' ↦ E (z, τ')) τ u) σ =
      (ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ (fun τ' ↦ E (z, τ'))) σ) :=
    fun u ↦ by simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp σ hd2.hasFDerivAt).fderiv
  rw [hfv w, hfv v]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hE2.isSymmSndFDerivAt (by simp) v w

/-- Schwarz symmetry relating the mixed second derivatives `crossDerivSigmaZ` and
`crossDerivZSigma`. -/
lemma inner_crossDerivSigmaZ_eq_crossDerivZSigma
    (hU : IsOpen U) (hV : IsOpen V) (hr : 1 ≤ r) (hE : ContDiffOn ℝ (r + 1 : ℕ) E (U ×ˢ V))
    {z : E_Z} {σ : E_H} (hz : z ∈ U) (hσ : σ ∈ V) (dz : E_Z) (dσ : E_H) :
    inner ℝ (crossDerivSigmaZ E z σ dz) dσ = crossDerivZSigma E z σ dσ dz := by
  have hUV : IsOpen (U ×ˢ V) := hU.prod hV
  have hE_at : ContDiffAt ℝ 2 E (z, σ) :=
    (hE.contDiffAt (hUV.mem_nhds ⟨hz, hσ⟩)).of_le (by exact_mod_cast (by omega : 2 ≤ r + 1))
  have hg_z : DifferentiableAt ℝ (fun z' ↦ gradSigma E z' σ) z :=
    (((contDiffOn_gradSigma hU hV hE).contDiffAt (hUV.mem_nhds ⟨hz, hσ⟩)).comp z
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by positivity)
  have hp_σ : DifferentiableAt ℝ (fun τ ↦ partialDerivZ E z τ) σ :=
    (((contDiffOn_partialDerivZ hU hV hE).contDiffAt (hUV.mem_nhds ⟨hz, hσ⟩)).comp σ
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by positivity)
  have h1 : HasFDerivAt (fun z' ↦ fderiv ℝ (fun τ ↦ E (z', τ)) σ dσ)
      ((InnerProductSpace.toDual ℝ E_H dσ).comp (crossDerivSigmaZ E z σ)) z := by
    convert hg_z.hasFDerivAt.inner ℝ (hasFDerivAt_const dσ z) using 1
    · ext z'; exact (inner_gradSigma E z' σ dσ).symm
    · ext u; simp [crossDerivSigmaZ, real_inner_comm]
  have h2 : HasFDerivAt (fun τ ↦ fderiv ℝ (fun z' ↦ E (z', τ)) z dz)
      ((ContinuousLinearMap.apply ℝ ℝ dz).comp (crossDerivZSigma E z σ)) σ :=
    (ContinuousLinearMap.apply ℝ ℝ dz).hasFDerivAt.comp σ hp_σ.hasFDerivAt
  have hdE : ∀ᶠ p in 𝓝 (z, σ), DifferentiableAt ℝ E p :=
    (hE.differentiableOn (by positivity)).eventually_differentiableAt (hUV.mem_nhds ⟨hz, hσ⟩)
  have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ E) (z, σ) :=
    (hE_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h1' : HasFDerivAt (fun z' ↦ fderiv ℝ E (z', σ) ((0 : E_Z), dσ))
      (((ContinuousLinearMap.apply ℝ ℝ ((0 : E_Z), dσ)).comp (fderiv ℝ (fderiv ℝ E) (z, σ))).comp
        (ContinuousLinearMap.inl ℝ E_Z E_H)) z := by
    refine ((hd_fderiv.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : E_Z), dσ) (z, σ))).comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const σ z))).congr_fderiv ?_
    ext u; simp
  have h2' : HasFDerivAt (fun τ ↦ fderiv ℝ E (z, τ) (dz, (0 : E_H)))
      (((ContinuousLinearMap.apply ℝ ℝ (dz, (0 : E_H))).comp (fderiv ℝ (fderiv ℝ E) (z, σ))).comp
        (ContinuousLinearMap.inr ℝ E_Z E_H)) σ := by
    refine ((hd_fderiv.hasFDerivAt.clm_apply (hasFDerivAt_const (dz, (0 : E_H)) (z, σ))).comp σ
      ((hasFDerivAt_const z σ).prodMk (hasFDerivAt_id (𝕜 := ℝ) σ))).congr_fderiv ?_
    ext u; simp
  have heq1 : (fun z' ↦ fderiv ℝ (fun τ ↦ E (z', τ)) σ dσ) =ᶠ[𝓝 z]
      (fun z' ↦ fderiv ℝ E (z', σ) ((0 : E_Z), dσ)) := by
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds : Tendsto (fun z' ↦ (z', σ)) (𝓝 z)
      (𝓝 (z, σ))) hdE] with z' (hz' : DifferentiableAt ℝ E (z', σ))
    rw [fderiv_comp_snd hz']; rfl
  have heq2 : (fun τ ↦ fderiv ℝ (fun z' ↦ E (z', τ)) z dz) =ᶠ[𝓝 σ]
      (fun τ ↦ fderiv ℝ E (z, τ) (dz, (0 : E_H))) := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id : Tendsto (fun τ ↦ (z, τ)) (𝓝 σ)
      (𝓝 (z, σ))) hdE] with τ (hτ : DifferentiableAt ℝ E (z, τ))
    rw [fderiv_comp_fst hτ]; rfl
  have lhs_eq : inner ℝ (crossDerivSigmaZ E z σ dz) dσ =
      fderiv ℝ (fderiv ℝ E) (z, σ) (dz, (0 : E_H)) ((0 : E_Z), dσ) := by
    simpa [real_inner_comm] using
      DFunLike.congr_fun ((h1.congr_of_eventuallyEq heq1.symm).unique h1') dz
  have rhs_eq : crossDerivZSigma E z σ dσ dz =
      fderiv ℝ (fderiv ℝ E) (z, σ) ((0 : E_Z), dσ) (dz, (0 : E_H)) := by
    simpa using DFunLike.congr_fun ((h2.congr_of_eventuallyEq heq2.symm).unique h2') dσ
  rw [lhs_eq, rhs_eq]; exact hE_at.isSymmSndFDerivAt (by simp) (dz, (0 : E_H)) ((0 : E_Z), dσ)

end InnerPartials
end PartialDerivatives

/-! ### Smooth stable reduction and Theorem 3 -/

section SmoothReduction

variable {E_Z E_H : Type*} [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]
  [NormedAddCommGroup E_H] [InnerProductSpace ℝ E_H] [FiniteDimensional ℝ E_H]

/-- Assumption 2: smooth stable variational reduction on
$U \times V \subseteq E_Z \times E_\Sigma$. -/
structure SmoothStableReduction (U : Set E_Z) (V : Set E_H) (E : E_Z × E_H → ℝ) (r : ℕ) : Prop where
  /-- Smoothness order $r \ge 2$. -/
  two_le_r : 2 ≤ r
  /-- Openness of the visible parameter domain $U$. -/
  isOpen_U : IsOpen U
  /-- Openness of the hidden state domain $V$. -/
  isOpen_V : IsOpen V
  /-- Joint $C^{r+1}$ regularity of $E$ on $U \times V$. -/
  contDiffOn_E : ContDiffOn ℝ (r + 1 : ℕ) E (U ×ˢ V)
  /-- Local uniform inf-compactness of sublevel sets in $V$ over compact subsets $K \subseteq U$. -/
  locally_uniformly_infCompact : ∀ K : Set E_Z, K ⊆ U → IsCompact K → ∀ c : ℝ,
    IsCompact (closure {σ ∈ V | ∃ z ∈ K, E (z, σ) ≤ c}) ∧
      closure {σ ∈ V | ∃ z ∈ K, E (z, σ) ≤ c} ⊆ V
  /-- Existence and uniqueness of the interior fiber minimizer in $V$ for each $z \in U$. -/
  existsUnique_minimizer : ∀ z ∈ U, ∃! σ ∈ V, ∀ τ ∈ V, E (z, σ) ≤ E (z, τ)
  /-- Strict positive definiteness of the vertical Hessian $E_{\sigma\sigma}(z, \sigma)$ at each
  fiber minimizer. -/
  posDef_verticalHessian : ∀ z ∈ U, ∀ σ ∈ V, (∀ τ ∈ V, E (z, σ) ≤ E (z, τ)) →
    ∀ w : E_H, w ≠ 0 → 0 < inner ℝ (hessianSigmaOp E z σ w) w

variable {U : Set E_Z} {V : Set E_H} {E : E_Z × E_H → ℝ} {r : ℕ}

section BasicSection
variable (hred : SmoothStableReduction U V E r)

/-- The canonical minimizer section $\sigma_\star(z) = \arg\min_{\sigma \in V} E(z, \sigma)$. -/
def minimizerSection (z : E_Z) : E_H := by
  classical
  exact if hz : z ∈ U then Classical.choose (hred.existsUnique_minimizer z hz) else 0

/-- Definitional equality for `minimizerSection`. -/
theorem minimizerSection_def (z : E_Z) :
    minimizerSection hred z =
      let _ := Classical.propDecidable
      if hz : z ∈ U then Classical.choose (hred.existsUnique_minimizer z hz) else 0 := by rfl

/-- The reduced energy $\bar{E}(z) = E(z, \sigma_\star(z))$. -/
def reducedEnergy (z : E_Z) : ℝ := E (z, minimizerSection hred z)

/-- Definitional equality for `reducedEnergy`. -/
theorem reducedEnergy_def (z : E_Z) :
    reducedEnergy hred z = E (z, minimizerSection hred z) := by rfl

/-- On $U$, `minimizerSection hred z` lies in the open hidden domain $V$. -/
theorem minimizerSection_mem {z : E_Z} (hz : z ∈ U) : minimizerSection hred z ∈ V := by
  classical
  simp only [minimizerSection, hz, ↓reduceDIte]
  exact (Classical.choose_spec (hred.existsUnique_minimizer z hz)).1.1

/-- Global fiber optimality of `minimizerSection hred z` over all $\tau \in V$. -/
theorem minimizerSection_le {z : E_Z} (hz : z ∈ U) {τ : E_H} (hτ : τ ∈ V) :
    E (z, minimizerSection hred z) ≤ E (z, τ) := by
  classical
  simp only [minimizerSection, hz, ↓reduceDIte]
  exact (Classical.choose_spec (hred.existsUnique_minimizer z hz)).1.2 τ hτ

/-- Uniqueness characterization of `minimizerSection hred z` among minimizers in $V$. -/
theorem eq_minimizerSection {z : E_Z} (hz : z ∈ U) {σ : E_H} (hσ : σ ∈ V)
    (hmin : ∀ τ ∈ V, E (z, σ) ≤ E (z, τ)) : σ = minimizerSection hred z := by
  classical
  simp only [minimizerSection, hz, ↓reduceDIte]
  exact (Classical.choose_spec (hred.existsUnique_minimizer z hz)).2 σ ⟨hσ, hmin⟩

/-- First-order stationarity at the interior minimizer:
$\nabla_\sigma E(z, \sigma_\star(z)) = 0$. -/
theorem gradSigma_minimizerSection {z : E_Z} (hz : z ∈ U) :
    gradSigma E z (minimizerSection hred z) = 0 := by
  have hloc : IsLocalMin (fun τ ↦ E (z, τ)) (minimizerSection hred z) := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [hred.isOpen_V.mem_nhds (minimizerSection_mem hred hz)] with τ hτ
    exact minimizerSection_le hred hz hτ
  rw [gradSigma, hloc.fderiv_eq_zero, map_zero]

/-- Vertical Hessian $H(z) := E_{\sigma\sigma}(z, \sigma_\star(z))$ at the canonical minimizer. -/
def hessianSigmaAt (z : E_Z) : E_H →L[ℝ] E_H := hessianSigmaOp E z (minimizerSection hred z)

/-- Definitional equality for `hessianSigmaAt`. -/
theorem hessianSigmaAt_def (z : E_Z) :
    hessianSigmaAt hred z = hessianSigmaOp E z (minimizerSection hred z) := by rfl

/-- Symmetry of the vertical Hessian `hessianSigmaAt hred z` at the canonical minimizer. -/
theorem isSymm_hessianSigmaAt {z : E_Z} (hz : z ∈ U) (v w : E_H) :
    inner ℝ (hessianSigmaAt hred z v) w = inner ℝ v (hessianSigmaAt hred z w) :=
  isSymm_hessianSigmaOp hred.isOpen_U hred.isOpen_V (by have := hred.two_le_r; omega)
    hred.contDiffOn_E hz (minimizerSection_mem hred hz) v w

/-- Strict positive definiteness of `hessianSigmaAt hred z` on nonzero vectors. -/
theorem posDef_hessianSigmaAt {z : E_Z} (hz : z ∈ U) {w : E_H} (hw : w ≠ 0) :
    0 < inner ℝ (hessianSigmaAt hred z w) w :=
  hred.posDef_verticalHessian z hz (minimizerSection hred z) (minimizerSection_mem hred hz)
    (fun _ hτ ↦ minimizerSection_le hred hz hτ) w hw

/-- Positive definiteness in finite dimensions promotes $H(z)$ to a continuous linear
automorphism of $E_\Sigma$. -/
def hessianSigmaEquiv {z : E_Z} (hz : z ∈ U) : E_H ≃L[ℝ] E_H := by
  have hinj : Function.Injective (hessianSigmaAt hred z).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw; by_contra hne
    have hpos := posDef_hessianSigmaAt hred hz hne
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
    rw [hw, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
  exact (LinearEquiv.ofInjectiveEndo (hessianSigmaAt hred z).toLinearMap
    hinj).toContinuousLinearEquiv

/-- Application formula for `hessianSigmaEquiv`. -/
@[simp]
theorem hessianSigmaEquiv_apply {z : E_Z} (hz : z ∈ U) (w : E_H) :
    hessianSigmaEquiv hred hz w = hessianSigmaAt hred z w := by rfl

/-- Symmetry of the inverse vertical Hessian `(hessianSigmaEquiv hred hz).symm`. -/
theorem isSymm_hessianSigmaEquiv_symm {z : E_Z} (hz : z ∈ U) (v w : E_H) :
    inner ℝ ((hessianSigmaEquiv hred hz).symm v) w =
      inner ℝ v ((hessianSigmaEquiv hred hz).symm w) := by
  have hv : hessianSigmaAt hred z ((hessianSigmaEquiv hred hz).symm v) = v := by
    rw [← hessianSigmaEquiv_apply hred hz]; exact (hessianSigmaEquiv hred hz).apply_symm_apply v
  have hw : hessianSigmaAt hred z ((hessianSigmaEquiv hred hz).symm w) = w := by
    rw [← hessianSigmaEquiv_apply hred hz]; exact (hessianSigmaEquiv hred hz).apply_symm_apply w
  calc inner ℝ ((hessianSigmaEquiv hred hz).symm v) w
      = inner ℝ ((hessianSigmaEquiv hred hz).symm v)
          (hessianSigmaAt hred z ((hessianSigmaEquiv hred hz).symm w)) := congr_arg _ hw.symm
    _ = inner ℝ (hessianSigmaAt hred z ((hessianSigmaEquiv hred hz).symm v))
          ((hessianSigmaEquiv hred hz).symm w) :=
        (isSymm_hessianSigmaAt hred hz ((hessianSigmaEquiv hred hz).symm v)
          ((hessianSigmaEquiv hred hz).symm w)).symm
    _ = inner ℝ v ((hessianSigmaEquiv hred hz).symm w) := congr_arg (inner ℝ · _) hv

/-- Positive semidefiniteness of the inverse vertical Hessian `(hessianSigmaEquiv hred hz).symm`. -/
theorem posSemidef_hessianSigmaEquiv_symm {z : E_Z} (hz : z ∈ U) (w : E_H) :
    0 ≤ inner ℝ w ((hessianSigmaEquiv hred hz).symm w) := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hy : (hessianSigmaEquiv hred hz).symm w ≠ 0 :=
      fun h0 ↦ hw (by simpa using congr_arg (hessianSigmaEquiv hred hz) h0)
    have hw' : hessianSigmaAt hred z ((hessianSigmaEquiv hred hz).symm w) = w :=
      (hessianSigmaEquiv_apply hred hz ((hessianSigmaEquiv hred hz).symm w)).symm.trans
        ((hessianSigmaEquiv hred hz).apply_symm_apply w)
    have hpos := (posDef_hessianSigmaAt hred hz hy).le
    rwa [hw'] at hpos

end BasicSection

/-- Continuity of the global minimizer section $\sigma_\star$ on $U$ (Appendix A.3). -/
theorem continuousOn_minimizerSection [FiniteDimensional ℝ E_Z]
    (hred : SmoothStableReduction U V E r) : ContinuousOn (minimizerSection hred) U := by
  intro z₀ hz₀
  refine (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_).continuousWithinAt
  obtain ⟨δ₁, hδ₁, hballU⟩ := Metric.isOpen_iff.mp hred.isOpen_U z₀ hz₀
  have hclosedU : Metric.closedBall z₀ (δ₁ / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hballU
  have hE_cont : ContinuousOn E (U ×ˢ V) := hred.contDiffOn_E.continuousOn
  have hEz_cont : ContinuousOn (fun z ↦ E (z, minimizerSection hred z₀)) U :=
    hE_cont.comp (continuousOn_id.prodMk continuousOn_const) fun z hz ↦
      ⟨hz, minimizerSection_mem hred hz₀⟩
  obtain ⟨δ₂, hδ₂, hballE⟩ := Metric.continuousAt_iff.mp
    (hEz_cont.continuousAt (hred.isOpen_U.mem_nhds hz₀)) 1 zero_lt_one
  set δ := min (δ₁ / 2) δ₂; have hδ : 0 < δ := lt_min (by linarith) hδ₂
  set K := Metric.closedBall z₀ (δ₁ / 2); set c := E (z₀, minimizerSection hred z₀) + 1
  set S := closure {σ ∈ V | ∃ z ∈ K, E (z, σ) ≤ c}
  obtain ⟨hS_comp, hS_sub⟩ :=
    hred.locally_uniformly_infCompact K hclosedU (isCompact_closedBall z₀ _) c
  by_contra hnot; push Not at hnot
  choose u hu_dist hu_ge using
    fun n : ℕ ↦ hnot (min δ (1 / ((n : ℝ) + 1))) (lt_min hδ (by positivity))
  have hu_tendsto : Tendsto u atTop (𝓝 z₀) := by
    rw [Metric.tendsto_atTop]; intro η hη; obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : dist (u n) z₀ < 1 / ((n : ℝ) + 1) := lt_of_lt_of_le (hu_dist n) (min_le_right _ _)
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) < η := by
      rw [div_lt_iff₀ (by positivity)]
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      rw [div_lt_iff₀ hη] at hN; nlinarith
    exact h1.trans h2
  have hu_mem_S : ∀ n, minimizerSection hred (u n) ∈ S := fun n ↦ by
    have hdu : dist (u n) z₀ < δ := lt_of_lt_of_le (hu_dist n) (min_le_left _ _)
    have huK : u n ∈ K := Metric.mem_closedBall.mpr (le_trans hdu.le (min_le_left _ _))
    have huU : u n ∈ U := hclosedU huK
    have hu_b2 : dist (u n) z₀ < δ₂ := lt_of_lt_of_le hdu (min_le_right _ _)
    have hE_le : E (u n, minimizerSection hred z₀) ≤ c := by
      have hdist :=
        Real.dist_eq (E (u n, minimizerSection hred z₀)) (E (z₀, minimizerSection hred z₀))
      linarith [abs_lt.mp (hdist ▸ hballE hu_b2)]
    exact subset_closure ⟨minimizerSection_mem hred huU, u n, huK,
      (minimizerSection_le hred huU (minimizerSection_mem hred hz₀)).trans hE_le⟩
  obtain ⟨σ_bar, hσ_bar_S, φ, hφ_mono, hφ_tendsto⟩ := hS_comp.tendsto_subseq hu_mem_S
  have hσ_bar_V : σ_bar ∈ V := hS_sub hσ_bar_S
  have hσ_bar_eq : σ_bar = minimizerSection hred z₀ := by
    refine eq_minimizerSection hred hz₀ hσ_bar_V fun τ hτ ↦ ?_
    have hle : ∀ k, E (u (φ k), minimizerSection hred (u (φ k))) ≤ E (u (φ k), τ) := fun k ↦ by
      have hdu : dist (u (φ k)) z₀ < δ := lt_of_lt_of_le (hu_dist (φ k)) (min_le_left _ _)
      exact minimizerSection_le hred
        (hclosedU (Metric.mem_closedBall.mpr (le_trans hdu.le (min_le_left _ _)))) hτ
    have ht1 : Tendsto (fun k ↦ E (u (φ k), minimizerSection hred (u (φ k)))) atTop
        (𝓝 (E (z₀, σ_bar))) :=
      (hE_cont.continuousAt ((hred.isOpen_U.prod hred.isOpen_V).mem_nhds
        ⟨hz₀, hσ_bar_V⟩)).tendsto.comp
        ((hu_tendsto.comp hφ_mono.tendsto_atTop).prodMk_nhds hφ_tendsto)
    have ht2 : Tendsto (fun k ↦ E (u (φ k), τ)) atTop (𝓝 (E (z₀, τ))) :=
      (hE_cont.continuousAt ((hred.isOpen_U.prod hred.isOpen_V).mem_nhds ⟨hz₀, hτ⟩)).tendsto.comp
        ((hu_tendsto.comp hφ_mono.tendsto_atTop).prodMk_nhds tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall hle)
  have hlim0 : Tendsto (fun k ↦ dist (minimizerSection hred (u (φ k))) (minimizerSection hred z₀))
      atTop (𝓝 0) := by rw [← hσ_bar_eq]; exact tendsto_iff_dist_tendsto_zero.mp hφ_tendsto
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hlim0 ε hε; have hlt := hK₀ K₀ le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hlt; linarith [hu_ge (φ K₀)]

private lemma SmoothStableReduction.r_ne_zero
    (hred : SmoothStableReduction U V E r) : (r : WithTop ℕ∞) ≠ 0 := by
  have := hred.two_le_r; exact_mod_cast (by omega : r ≠ 0)

/-- Theorem 3 (, part 1): $\sigma_\star$ is $C^r$ on $U$. -/
theorem contDiffOn_minimizerSection [FiniteDimensional ℝ E_Z]
    (hred : SmoothStableReduction U V E r) : ContDiffOn ℝ r (minimizerSection hred) U := by
  intro z₀ hz₀; refine ContDiffAt.contDiffWithinAt ?_
  set σ₀ := minimizerSection hred z₀; have hσ₀ : σ₀ ∈ V := minimizerSection_mem hred hz₀
  have hUV : IsOpen (U ×ˢ V) := hred.isOpen_U.prod hred.isOpen_V
  have hg_cd := contDiffOn_gradSigma hred.isOpen_U hred.isOpen_V hred.contDiffOn_E
  set Φ : E_Z × E_H → E_Z × E_H := fun p ↦ (p.1, gradSigma E p.1 p.2)
  have hΦ_cd : ContDiffAt ℝ r Φ (z₀, σ₀) :=
    contDiffAt_fst.prodMk (hg_cd.contDiffAt (hUV.mem_nhds ⟨hz₀, hσ₀⟩))
  set H : E_H ≃L[ℝ] E_H := hessianSigmaEquiv hred hz₀
  set A : E_Z →L[ℝ] E_H := crossDerivSigmaZ E z₀ σ₀
  set Φ' : (E_Z × E_H) ≃L[ℝ] (E_Z × E_H) :=
    { toFun := fun p ↦ (p.1, A p.1 + H p.2), invFun := fun q ↦ (q.1, H.symm (q.2 - A q.1))
      map_add' := fun p q ↦ by ext <;> simp [add_add_add_comm]
      map_smul' := fun c p ↦ by ext <;> simp [smul_add]
      left_inv := fun p ↦ by ext <;> simp, right_inv := fun q ↦ by ext <;> simp
      continuous_toFun := continuous_fst.prodMk
        ((A.continuous.comp continuous_fst).add (H.continuous.comp continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (H.symm.continuous.comp (continuous_snd.sub (A.continuous.comp continuous_fst))) }
  have hΦ'_eq : fderiv ℝ Φ (z₀, σ₀) = (Φ' : (E_Z × E_H) →L[ℝ] (E_Z × E_H)) := by
    have hg_at : DifferentiableAt ℝ (fun p : E_Z × E_H ↦ gradSigma E p.1 p.2) (z₀, σ₀) :=
      (hg_cd.contDiffAt (hUV.mem_nhds ⟨hz₀, hσ₀⟩)).differentiableAt hred.r_ne_zero
    have hΦ_fderiv : fderiv ℝ Φ (z₀, σ₀) =
        (ContinuousLinearMap.fst ℝ E_Z E_H).prod
          (fderiv ℝ (fun p ↦ gradSigma E p.1 p.2) (z₀, σ₀)) :=
      (hasFDerivAt_fst.prodMk hg_at.hasFDerivAt).fderiv
    rw [hΦ_fderiv]
    refine ContinuousLinearMap.ext fun ⟨dz, dσ⟩ ↦ Prod.ext rfl ?_
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe]
    change fderiv ℝ (fun p ↦ gradSigma E p.1 p.2) (z₀, σ₀) (dz, dσ) = A dz + H dσ
    have hdz : A dz = fderiv ℝ (fun p ↦ gradSigma E p.1 p.2) (z₀, σ₀) (dz, 0) := by
      simp only [A, crossDerivSigmaZ, fderiv_comp_fst hg_at, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply]
    have hdσ : H dσ = fderiv ℝ (fun p ↦ gradSigma E p.1 p.2) (z₀, σ₀) (0, dσ) := by
      simp only [H, σ₀, hessianSigmaEquiv_apply, hessianSigmaAt, hessianSigmaOp,
        fderiv_comp_snd hg_at, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [hdz, hdσ, ← map_add]; congr 1; ext <;> simp
  have hΦ'_has : HasFDerivAt Φ (Φ' : (E_Z × E_H) →L[ℝ] (E_Z × E_H)) (z₀, σ₀) :=
    hΦ'_eq ▸ (hΦ_cd.differentiableAt hred.r_ne_zero).hasFDerivAt
  set ψ := hΦ_cd.localInverse hΦ'_has hred.r_ne_zero
  have hΦ_pt : Φ (z₀, σ₀) = (z₀, 0) := by simp [Φ, σ₀, gradSigma_minimizerSection hred hz₀]
  have hψ_at : ContDiffAt ℝ r ψ (z₀, (0 : E_H)) := by
    have h := hΦ_cd.to_localInverse hΦ'_has hred.r_ne_zero
    rwa [hΦ_pt] at h
  have hψ_cd : ContDiffAt ℝ r (fun z ↦ (ψ (z, (0 : E_H))).2) z₀ :=
    (contDiffAt_snd : ContDiffAt ℝ r Prod.snd (ψ (z₀, (0 : E_H)))).comp z₀
      (hψ_at.comp z₀ (contDiffAt_id.prodMk contDiffAt_const))
  have hleft := (hΦ_cd.hasStrictFDerivAt hΦ'_has hred.r_ne_zero).eventually_left_inverse
  have hcont_sec : ContinuousAt (fun z ↦ (z, minimizerSection hred z)) z₀ :=
    continuousAt_id.prodMk
      ((continuousOn_minimizerSection hred).continuousAt (hred.isOpen_U.mem_nhds hz₀))
  refine hψ_cd.congr_of_eventuallyEq ?_
  filter_upwards [hred.isOpen_U.mem_nhds hz₀, hcont_sec.tendsto.eventually hleft] with z hz hinv
  have hΦz : Φ (z, minimizerSection hred z) = (z, 0) := by
    simp [Φ, gradSigma_minimizerSection hred hz]
  have hinv' : ψ (z, 0) = (z, minimizerSection hred z) := by
    change (hΦ_cd.hasStrictFDerivAt hΦ'_has hred.r_ne_zero).localInverse Φ Φ' (z₀, σ₀) (z, 0) = _
    rwa [← hΦz]
  exact (congr_arg Prod.snd hinv').symm

private lemma differentiableAt_minimizerSection [FiniteDimensional ℝ E_Z]
    (hred : SmoothStableReduction U V E r) {z : E_Z} (hz : z ∈ U) :
    DifferentiableAt ℝ (minimizerSection hred) z :=
  ((contDiffOn_minimizerSection hred).contDiffAt (hred.isOpen_U.mem_nhds hz)).differentiableAt
    hred.r_ne_zero

/-- Theorem 3 (, equation ):
$D_z \sigma_\star(z) = -H(z)^{-1} E_{\sigma z}(z, \sigma_\star(z))$. -/
theorem fderiv_minimizerSection_eq [FiniteDimensional ℝ E_Z]
    (hred : SmoothStableReduction U V E r) {z : E_Z} (hz : z ∈ U) :
    fderiv ℝ (minimizerSection hred) z =
      -((hessianSigmaEquiv hred hz).symm.toContinuousLinearMap.comp
        (crossDerivSigmaZ E z (minimizerSection hred z))) := by
  have hg_diff : DifferentiableAt ℝ (fun p : E_Z × E_H ↦ gradSigma E p.1 p.2)
      (z, minimizerSection hred z) :=
    ((contDiffOn_gradSigma hred.isOpen_U hred.isOpen_V hred.contDiffOn_E).contDiffAt
      ((hred.isOpen_U.prod hred.isOpen_V).mem_nhds
        ⟨hz, minimizerSection_mem hred hz⟩)).differentiableAt hred.r_ne_zero
  have hev_zero : (fun z' ↦ gradSigma E z' (minimizerSection hred z')) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hred.isOpen_U.mem_nhds hz] with z' hz'
    exact gradSigma_minimizerSection hred hz'
  have hchain :
      (fderiv ℝ (fun p : E_Z × E_H ↦ gradSigma E p.1 p.2) (z, minimizerSection hred z)).comp
        ((ContinuousLinearMap.id ℝ E_Z).prod (fderiv ℝ (minimizerSection hred) z)) = 0 := by
    rw [← fderiv_comp_prod hg_diff (differentiableAt_minimizerSection hred hz), hev_zero.fderiv_eq]
    simp
  ext dz; have hdz := DFunLike.congr_fun hchain dz
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply] at hdz
  have hdecomp : fderiv ℝ (fun p : E_Z × E_H ↦ gradSigma E p.1 p.2) (z, minimizerSection hred z)
      (dz, fderiv ℝ (minimizerSection hred) z dz) =
      crossDerivSigmaZ E z (minimizerSection hred z) dz +
        hessianSigmaAt hred z (fderiv ℝ (minimizerSection hred) z dz) := by
    simp only [crossDerivSigmaZ, hessianSigmaAt, hessianSigmaOp, fderiv_comp_fst hg_diff,
      fderiv_comp_snd hg_diff, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply]
    rw [← map_add]; simp
  rw [hdecomp] at hdz
  have h1 := congr_arg (hessianSigmaEquiv hred hz).symm (eq_neg_of_add_eq_zero_right hdz)
  rw [← hessianSigmaEquiv_apply hred hz, ContinuousLinearEquiv.symm_apply_apply, map_neg] at h1
  exact h1

/-- Theorem 3 (, part 2):
the reduced energy $\bar{E}$ is $C^r$ on $U$. -/
theorem contDiffOn_reducedEnergy [FiniteDimensional ℝ E_Z]
    (hred : SmoothStableReduction U V E r) : ContDiffOn ℝ r (reducedEnergy hred) U :=
  (hred.contDiffOn_E.of_le (by exact_mod_cast Nat.le_succ r)).comp
    (contDiffOn_id.prodMk (contDiffOn_minimizerSection hred))
    fun z hz ↦ ⟨hz, minimizerSection_mem hred hz⟩

/-- Theorem 3 (, equation ):
$D_z \bar{E}(z) = D_z E(z, \sigma_\star(z))$. -/
theorem fderiv_reducedEnergy_eq [FiniteDimensional ℝ E_Z]
    (hred : SmoothStableReduction U V E r) {z : E_Z} (hz : z ∈ U) :
    fderiv ℝ (reducedEnergy hred) z = partialDerivZ E z (minimizerSection hred z) := by
  have hE_diff : DifferentiableAt ℝ E (z, minimizerSection hred z) :=
    (hred.contDiffOn_E.contDiffAt ((hred.isOpen_U.prod hred.isOpen_V).mem_nhds
      ⟨hz, minimizerSection_mem hred hz⟩)).differentiableAt (by simp)
  have hstat : fderiv ℝ (fun τ ↦ E (z, τ)) (minimizerSection hred z) = 0 := by
    simpa [gradSigma] using congr_arg (InnerProductSpace.toDual ℝ E_H)
      (gradSigma_minimizerSection hred hz)
  have hred_eq : reducedEnergy hred = fun z' ↦ E (z', minimizerSection hred z') :=
    funext (reducedEnergy_def hred)
  rw [partialDerivZ_def, hred_eq,
    fderiv_comp_prod hE_diff (differentiableAt_minimizerSection hred hz), fderiv_comp_fst hE_diff]
  ext dz; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.inl_apply]
  have hvanish :
      fderiv ℝ E (z, minimizerSection hred z) (0, fderiv ℝ (minimizerSection hred) z dz) = 0 := by
    simpa [fderiv_comp_snd hE_diff] using
      DFunLike.congr_fun hstat (fderiv ℝ (minimizerSection hred) z dz)
  rw [show (dz, fderiv ℝ (minimizerSection hred) z dz) =
    (dz, 0) + (0, fderiv ℝ (minimizerSection hred) z dz) by ext <;> simp, map_add, hvanish]
  exact add_zero _

/-- Theorem 3 (, equation ):
$D^2_{zz}\bar{E}(z) = E_{zz}(z, \sigma_\star(z)) - E_{z\sigma}(z, \sigma_\star(z)) H(z)^{-1}
E_{\sigma z}(z, \sigma_\star(z))$. -/
theorem secondDeriv_reducedEnergy_eq_schur [FiniteDimensional ℝ E_Z]
    (hred : SmoothStableReduction U V E r) {z : E_Z} (hz : z ∈ U) :
    fderiv ℝ (fderiv ℝ (reducedEnergy hred)) z =
      hessianZOp E z (minimizerSection hred z) -
        (crossDerivZSigma E z (minimizerSection hred z)).comp
          ((hessianSigmaEquiv hred hz).symm.toContinuousLinearMap.comp
            (crossDerivSigmaZ E z (minimizerSection hred z))) := by
  have hp_diff : DifferentiableAt ℝ (fun p : E_Z × E_H ↦ partialDerivZ E p.1 p.2)
      (z, minimizerSection hred z) :=
    ((contDiffOn_partialDerivZ hred.isOpen_U hred.isOpen_V hred.contDiffOn_E).contDiffAt
      ((hred.isOpen_U.prod hred.isOpen_V).mem_nhds
        ⟨hz, minimizerSection_mem hred hz⟩)).differentiableAt hred.r_ne_zero
  have hev : fderiv ℝ (reducedEnergy hred) =ᶠ[𝓝 z]
      fun z' ↦ partialDerivZ E z' (minimizerSection hred z') := by
    filter_upwards [hred.isOpen_U.mem_nhds hz] with z' hz'; exact fderiv_reducedEnergy_eq hred hz'
  rw [hev.fderiv_eq, fderiv_comp_prod hp_diff (differentiableAt_minimizerSection hred hz),
    fderiv_minimizerSection_eq hred hz]
  ext dz; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, sub_apply, neg_apply, ContinuousLinearEquiv.coe_coe]
  rw [show (dz, -((hessianSigmaEquiv hred hz).symm
      (crossDerivSigmaZ E z (minimizerSection hred z) dz))) =
    (dz, 0) - (0, (hessianSigmaEquiv hred hz).symm
      (crossDerivSigmaZ E z (minimizerSection hred z) dz)) by ext <;> simp, map_sub]
  simp only [hessianZOp_def, crossDerivZSigma_def, fderiv_comp_fst hp_diff,
    fderiv_comp_snd hp_diff, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, sub_apply]

end SmoothReduction

/-! ### Schur complement associativity -/

section SchurAssociativity

/-- Block Schur complement $A - B D^{-1} C$ eliminating the bottom-right block $D$. -/
def schurComplement {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) : Matrix m m ℝ :=
  A - B * D⁻¹ * C

/-- Definitional equality for `schurComplement`. -/
theorem schurComplement_def {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) :
    schurComplement A B C D = A - B * D⁻¹ * C := by rfl

private lemma blockRow_mul_fromBlocks_mul_blockCol {ι_z ι_α ι_β : Type*}
    [Fintype ι_α] [Fintype ι_β]
    (E_zα : Matrix ι_z ι_α ℝ) (E_zβ : Matrix ι_z ι_β ℝ)
    (E_αz : Matrix ι_α ι_z ℝ) (E_βz : Matrix ι_β ι_z ℝ)
    (P : Matrix ι_α ι_α ℝ) (Q : Matrix ι_α ι_β ℝ) (R : Matrix ι_β ι_α ℝ) (S : Matrix ι_β ι_β ℝ) :
    (Matrix.of fun i ↦ Sum.elim (E_zα i) (E_zβ i)) * Matrix.fromBlocks P Q R S *
      (Matrix.of (Sum.elim E_αz E_βz)) =
    E_zα * P * E_αz + E_zα * Q * E_βz + E_zβ * R * E_αz + E_zβ * S * E_βz := by
  ext i j; simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl,
    Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Finset.sum_add_distrib, add_mul, Finset.sum_mul,
    mul_assoc]; abel

section BlockSchur

variable {ι_z ι_α ι_β : Type*}
  [Fintype ι_α] [Fintype ι_β] [DecidableEq ι_α] [DecidableEq ι_β]
  (E_zz : Matrix ι_z ι_z ℝ) (E_zα : Matrix ι_z ι_α ℝ) (E_αz : Matrix ι_α ι_z ℝ)
  (E_zβ : Matrix ι_z ι_β ℝ) (E_βz : Matrix ι_β ι_z ℝ)
  (H_αα : Matrix ι_α ι_α ℝ) (H_αβ : Matrix ι_α ι_β ℝ)
  (H_βα : Matrix ι_β ι_α ℝ) (H_ββ : Matrix ι_β ι_β ℝ)

/-- Equation : sequential Schur elimination of $\beta$ then $\alpha$
equals joint Schur elimination of $(\alpha, \beta)$. -/
theorem schurComplement_assoc
    (hβ : IsUnit H_ββ) (hα : IsUnit (schurComplement H_αα H_αβ H_βα H_ββ)) :
    schurComplement E_zz (Matrix.of fun i ↦ Sum.elim (E_zα i) (E_zβ i))
      (Matrix.of (Sum.elim E_αz E_βz)) (Matrix.fromBlocks H_αα H_αβ H_βα H_ββ) =
      (schurComplement E_zz E_zβ E_βz H_ββ) -
        (E_zα - E_zβ * H_ββ⁻¹ * H_βα) * (schurComplement H_αα H_αβ H_βα H_ββ)⁻¹ *
          (E_αz - H_αβ * H_ββ⁻¹ * E_βz) := by
  let _ : Invertible H_ββ := hβ.invertible
  let _ : Invertible (H_αα - H_αβ * ⅟H_ββ * H_βα) := by
    simpa [schurComplement, Matrix.invOf_eq_nonsing_inv] using hα.invertible
  let _ : Invertible (Matrix.fromBlocks H_αα H_αβ H_βα H_ββ) :=
    Matrix.fromBlocks₂₂Invertible H_αα H_αβ H_βα H_ββ
  rw [schurComplement, ← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₂₂_eq,
    blockRow_mul_fromBlocks_mul_blockCol, schurComplement, schurComplement,
    ← Matrix.invOf_eq_nonsing_inv, ← Matrix.invOf_eq_nonsing_inv]
  simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel

/-- Under joint positive definiteness of $\mathbb{H}_{(\alpha,\beta),(\alpha,\beta)}$,
sequential and joint Schur elimination coincide unconditionally. -/
theorem schurComplement_assoc_of_posDef
    (hH : (Matrix.fromBlocks H_αα H_αβ H_βα H_ββ).PosDef) :
    schurComplement E_zz (Matrix.of fun i ↦ Sum.elim (E_zα i) (E_zβ i))
      (Matrix.of (Sum.elim E_αz E_βz)) (Matrix.fromBlocks H_αα H_αβ H_βα H_ββ) =
      (schurComplement E_zz E_zβ E_βz H_ββ) -
        (E_zα - E_zβ * H_ββ⁻¹ * H_βα) * (schurComplement H_αα H_αβ H_βα H_ββ)⁻¹ *
          (E_αz - H_αβ * H_ββ⁻¹ * E_βz) := by
  have hβ : H_ββ.PosDef := hH.submatrix (Sum.inr_injective (α := ι_α) (β := ι_β))
  let _ : Invertible H_ββ := hβ.isUnit.invertible
  have hα : IsUnit (schurComplement H_αα H_αβ H_βα H_ββ) := by
    rw [schurComplement, ← Matrix.invOf_eq_nonsing_inv]
    exact Matrix.isUnit_fromBlocks_iff_of_invertible₂₂.mp hH.isUnit
  exact schurComplement_assoc E_zz E_zα E_αz E_zβ E_βz H_αα H_αβ H_βα H_ββ hβ.isUnit hα

end BlockSchur

/-- Variational characterization of the Schur complement (Appendix A.3): minimizing the coupled
quadratic form $\frac{1}{2} z^\top E_{zz} z + z^\top E_{z\sigma} w + \frac{1}{2} w^\top H w$
over $w$ yields $\frac{1}{2} z^\top (E_{zz} - E_{z\sigma} H^{-1} E_{\sigma z}) z$. -/
theorem quadratic_min_eq_schurComplement {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (E_zz : Matrix m m ℝ) (E_zσ : Matrix m n ℝ) (H : Matrix n n ℝ) (hH : H.PosDef) (z : m → ℝ) :
    IsLeast
      (Set.range fun w : n → ℝ ↦
        (1 / 2 : ℝ) * (z ⬝ᵥ (E_zz *ᵥ z)) + z ⬝ᵥ (E_zσ *ᵥ w) + (1 / 2 : ℝ) * (w ⬝ᵥ (H *ᵥ w)))
      ((1 / 2 : ℝ) * (z ⬝ᵥ (schurComplement E_zz E_zσ E_zσᵀ H *ᵥ z))) := by
  let _ : Invertible H := hH.isUnit.invertible
  have hH_symm : Hᵀ = H := by simpa [Matrix.IsHermitian] using hH.1
  let w_star : n → ℝ := -(H⁻¹ *ᵥ (E_zσᵀ *ᵥ z))
  have hHw : H *ᵥ w_star = -(E_zσᵀ *ᵥ z) := by
    simp only [w_star, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.invOf_eq_nonsing_inv,
      ← Matrix.mul_assoc, mul_invOf_self, Matrix.one_mul]
  have hw_star_val : (1 / 2 : ℝ) * (z ⬝ᵥ (E_zz *ᵥ z)) + z ⬝ᵥ (E_zσ *ᵥ w_star) +
      (1 / 2 : ℝ) * (w_star ⬝ᵥ (H *ᵥ w_star)) =
      (1 / 2 : ℝ) * (z ⬝ᵥ (schurComplement E_zz E_zσ E_zσᵀ H *ᵥ z)) := by
    have h1 : z ⬝ᵥ (E_zσ *ᵥ w_star) = -((E_zσᵀ *ᵥ z) ⬝ᵥ (H⁻¹ *ᵥ (E_zσᵀ *ᵥ z))) := by
      dsimp only [w_star]
      rw [Matrix.mulVec_neg, dotProduct_neg, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have h2 : w_star ⬝ᵥ (H *ᵥ w_star) = (E_zσᵀ *ᵥ z) ⬝ᵥ (H⁻¹ *ᵥ (E_zσᵀ *ᵥ z)) := by
      rw [hHw]; dsimp only [w_star]; rw [neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm]
    have h3 : z ⬝ᵥ ((E_zσ * H⁻¹ * E_zσᵀ) *ᵥ z) = (E_zσᵀ *ᵥ z) ⬝ᵥ (H⁻¹ *ᵥ (E_zσᵀ *ᵥ z)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [h1, h2, schurComplement, Matrix.sub_mulVec, dotProduct_sub, h3]; ring
  refine ⟨⟨w_star, hw_star_val⟩, ?_⟩; rintro _ ⟨w, rfl⟩; rw [← hw_star_val]; set δ := w - w_star
  have hcross1 : z ⬝ᵥ (E_zσ *ᵥ δ) = (E_zσᵀ *ᵥ z) ⬝ᵥ δ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hcross2 : δ ⬝ᵥ (H *ᵥ w_star) = -((E_zσᵀ *ᵥ z) ⬝ᵥ δ) := by
    rw [hHw, dotProduct_neg, dotProduct_comm]
  have hcross3 : w_star ⬝ᵥ (H *ᵥ δ) = δ ⬝ᵥ (H *ᵥ w_star) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH_symm, dotProduct_comm]
  have hquad : (1 / 2 : ℝ) * (z ⬝ᵥ (E_zz *ᵥ z)) + z ⬝ᵥ (E_zσ *ᵥ (w_star + δ)) +
      (1 / 2 : ℝ) * ((w_star + δ) ⬝ᵥ (H *ᵥ (w_star + δ))) =
      (1 / 2 : ℝ) * (z ⬝ᵥ (E_zz *ᵥ z)) + z ⬝ᵥ (E_zσ *ᵥ w_star) +
        (1 / 2 : ℝ) * (w_star ⬝ᵥ (H *ᵥ w_star)) + (1 / 2 : ℝ) * (δ ⬝ᵥ (H *ᵥ δ)) := by
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hcross1, hcross3, hcross2]; ring
  have hpsd : 0 ≤ δ ⬝ᵥ (H *ᵥ δ) := by
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hH.posSemidef).2 δ
  dsimp only; rw [show w = w_star + δ by simp [δ], hquad]; linarith

end SchurAssociativity

/-! ### Affine interventions and interaction curvature -/

section InteractionCurvature

/-- The interaction gradient map $G(y, \sigma) : \mathbb{R}^p \to_L E_\Sigma$,
$G a = \sum_{i=1}^p a_i \nabla_\sigma \Delta_i(y, \sigma)$. -/
def interactionGradientMap {E_Y E_H : Type*} [NormedAddCommGroup E_H] [InnerProductSpace ℝ E_H]
    [FiniteDimensional ℝ E_H] {p : ℕ} (Δ : Fin p → E_Y × E_H → ℝ) (y : E_Y) (σ : E_H) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] E_H :=
  ∑ i : Fin p, ((ContinuousLinearMap.proj i).comp
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toContinuousLinearMap).smulRight (gradSigma (Δ i) y σ)

/-- Definitional equality for `interactionGradientMap`. -/
theorem interactionGradientMap_def {E_Y E_H : Type*} [NormedAddCommGroup E_H]
    [InnerProductSpace ℝ E_H] [FiniteDimensional ℝ E_H] {p : ℕ}
    (Δ : Fin p → E_Y × E_H → ℝ) (y : E_Y) (σ : E_H) :
    interactionGradientMap Δ y σ = ∑ i : Fin p, ((ContinuousLinearMap.proj i).comp
      (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toContinuousLinearMap).smulRight
        (gradSigma (Δ i) y σ) := by rfl

/-- Evaluation formula for the interaction gradient map:
$G(y, \sigma) a = \sum_{i=1}^p a_i \nabla_\sigma \Delta_i(y, \sigma)$. -/
@[simp]
theorem interactionGradientMap_apply {E_Y E_H : Type*} [NormedAddCommGroup E_H]
    [InnerProductSpace ℝ E_H] [FiniteDimensional ℝ E_H] {p : ℕ}
    (Δ : Fin p → E_Y × E_H → ℝ) (y : E_Y) (σ : E_H) (a : EuclideanSpace ℝ (Fin p)) :
    interactionGradientMap Δ y σ a = ∑ i : Fin p, a i • gradSigma (Δ i) y σ := by
  simp [interactionGradientMap]

/-- Directional second derivative $D^2_{uu} f(y, u)[a, b]$ along intervention directions $a, b$. -/
def secondDerivU {E_Y : Type*} {p : ℕ} (f : E_Y × EuclideanSpace ℝ (Fin p) → ℝ) (y : E_Y)
    (u a b : EuclideanSpace ℝ (Fin p)) : ℝ :=
  fderiv ℝ (fun u' ↦ fderiv ℝ (fun u'' ↦ f (y, u'')) u' b) u a

/-- Definitional equality for `secondDerivU`. -/
theorem secondDerivU_def {E_Y : Type*} {p : ℕ} (f : E_Y × EuclideanSpace ℝ (Fin p) → ℝ) (y : E_Y)
    (u a b : EuclideanSpace ℝ (Fin p)) :
    secondDerivU f y u a b =
      fderiv ℝ (fun u' ↦ fderiv ℝ (fun u'' ↦ f (y, u'')) u' b) u a := by rfl

section AffineInteraction

variable {E_Y E_H : Type*}
  [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
  [NormedAddCommGroup E_H] [InnerProductSpace ℝ E_H] [FiniteDimensional ℝ E_H]
  {p : ℕ} {U : Set (E_Y × EuclideanSpace ℝ (Fin p))} {V : Set E_H}
  {E E₀ : (E_Y × EuclideanSpace ℝ (Fin p)) × E_H → ℝ}
  {Δ : Fin p → E_Y × E_H → ℝ} {r : ℕ}
  (hred : SmoothStableReduction U V E r)
  (hE_aff : ∀ (y : E_Y) (u : EuclideanSpace ℝ (Fin p)) (σ : E_H),
    E ((y, u), σ) = E₀ ((y, u), σ) + ∑ i : Fin p, u i * Δ i (y, σ))
  (hE₀_indep : ∀ (y : E_Y) (u u' : EuclideanSpace ℝ (Fin p)) (σ : E_H),
    E₀ ((y, u), σ) = E₀ ((y, u'), σ))
  (hE₀_cd : ContDiffOn ℝ (r + 1 : ℕ) E₀ (U ×ˢ V))
  (hΔ_cd : ∀ i : Fin p, ContDiffOn ℝ (r + 1 : ℕ) (fun q : E_Y × E_H ↦ Δ i q)
    ((Prod.fst '' U) ×ˢ V))

include hE_aff hE₀_indep hE₀_cd hΔ_cd

/-- Theorem 4 (, equation ):
$\langle a, D^2_{uu}\bar{E}(y, u) b \rangle = -\langle G a, H^{-1} G b \rangle$. -/
theorem interactionCurvature_eq_neg_adjoint_inv_mul
    {y : E_Y} {u : EuclideanSpace ℝ (Fin p)} (hyu : (y, u) ∈ U)
    (a b : EuclideanSpace ℝ (Fin p)) :
    secondDerivU (reducedEnergy hred) y u a b =
      -inner ℝ (interactionGradientMap Δ y (minimizerSection hred (y, u)) a)
        ((hessianSigmaEquiv hred hyu).symm
          (interactionGradientMap Δ y (minimizerSection hred (y, u)) b)) := by
  have hbarE_cd : ContDiffOn ℝ r (reducedEnergy hred) U := contDiffOn_reducedEnergy hred
  have hbarE_diff : ∀ᶠ u' in 𝓝 u, DifferentiableAt ℝ (reducedEnergy hred) (y, u') := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id : Tendsto (fun u' ↦ (y, u')) (𝓝 u)
      (𝓝 (y, u))) (hred.isOpen_U.mem_nhds hyu)] with u' hu'
    exact (hbarE_cd.contDiffAt (hred.isOpen_U.mem_nhds hu')).differentiableAt hred.r_ne_zero
  have h1st : ∀ᶠ u' in 𝓝 u, fderiv ℝ (fun u'' ↦ reducedEnergy hred (y, u'')) u' b =
      fderiv ℝ (reducedEnergy hred) (y, u') (0, b) := by
    filter_upwards [hbarE_diff] with u' hd'; simp [fderiv_comp_snd hd']
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ (reducedEnergy hred)) (y, u) := by
    have hcd' : ContDiffAt ℝ (((r - 1 : ℕ) : WithTop ℕ∞) + 1) (reducedEnergy hred) (y, u) := by
      have hcast : (((r - 1 : ℕ) : WithTop ℕ∞) + 1) = (r : WithTop ℕ∞) := by
        have := hred.two_le_r; exact_mod_cast (by omega : (r - 1) + 1 = r)
      rw [hcast]; exact hbarE_cd.contDiffAt (hred.isOpen_U.mem_nhds hyu)
    exact (hcd'.fderiv_right le_rfl).differentiableAt
      (by have := hred.two_le_r; exact_mod_cast (by omega : r - 1 ≠ 0))
  have h2nd : HasFDerivAt (fun u' ↦ fderiv ℝ (fun u'' ↦ reducedEnergy hred (y, u'')) u' b)
      (((ContinuousLinearMap.apply ℝ ℝ ((0 : E_Y), b)).comp
        (fderiv ℝ (fderiv ℝ (reducedEnergy hred)) (y, u))).comp
        (ContinuousLinearMap.inr ℝ E_Y (EuclideanSpace ℝ (Fin p)))) u :=
    (((ContinuousLinearMap.apply ℝ ℝ ((0 : E_Y), b)).hasFDerivAt.comp
      (y, u) hf'_diff.hasFDerivAt).comp u
      ((hasFDerivAt_const y u).prodMk (hasFDerivAt_id u))).congr_of_eventuallyEq h1st
  rw [secondDerivU, h2nd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.apply_apply, secondDeriv_reducedEnergy_eq_schur hred hyu, sub_apply]
  have hUV : IsOpen (U ×ˢ V) := hred.isOpen_U.prod hred.isOpen_V
  set σ_star := minimizerSection hred (y, u)
  have hnhds_UV : U ×ˢ V ∈ 𝓝 ((y, u), σ_star) := hUV.mem_nhds ⟨hyu, minimizerSection_mem hred hyu⟩
  have hnhds_YV : (Prod.fst '' U) ×ˢ V ∈ 𝓝 (y, σ_star) :=
    ((isOpenMap_fst _ hred.isOpen_U).prod hred.isOpen_V).mem_nhds
      ⟨⟨(y, u), hyu, rfl⟩, minimizerSection_mem hred hyu⟩
  let proj : Fin p → EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toContinuousLinearMap
  have hEuu : hessianZOp E (y, u) σ_star (0, a) (0, b) = 0 := by
    have hp_diff : DifferentiableAt ℝ (fun z' ↦ partialDerivZ E z' σ_star) (y, u) :=
      (((contDiffOn_partialDerivZ hred.isOpen_U hred.isOpen_V hred.contDiffOn_E).contDiffAt
        hnhds_UV).comp (y, u) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
        hred.r_ne_zero
    have hinner_u : HasFDerivAt (fun u' ↦ partialDerivZ E (y, u') σ_star (0, b))
        (((ContinuousLinearMap.apply ℝ ℝ ((0 : E_Y), b)).comp (hessianZOp E (y, u) σ_star)).comp
          (ContinuousLinearMap.inr ℝ E_Y (EuclideanSpace ℝ (Fin p)))) u :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : E_Y), b)).hasFDerivAt.comp
        (y, u) hp_diff.hasFDerivAt).comp u ((hasFDerivAt_const y u).prodMk (hasFDerivAt_id u))
    have hconst : (fun u' ↦ partialDerivZ E (y, u') σ_star (0, b)) =
        fun _ ↦ ∑ i : Fin p, b i * Δ i (y, σ_star) := by
      ext u'; rw [partialDerivZ]
      have hE_diff : DifferentiableAt ℝ (fun z' ↦ E (z', σ_star)) (y, u') := by
        rw [show (fun z' ↦ E (z', σ_star)) =
            fun z' ↦ E₀ ((z'.1, u), σ_star) + ∑ i : Fin p, z'.2 i * Δ i (z'.1, σ_star) from
          funext fun z' ↦ by dsimp only; rw [hE_aff, hE₀_indep z'.1 z'.2 u σ_star]]
        have hdE₀_z : DifferentiableAt ℝ (fun z' : E_Y × EuclideanSpace ℝ (Fin p) ↦
            E₀ ((z'.1, u), σ_star)) (y, u') :=
          ((hE₀_cd.contDiffAt hnhds_UV).comp (y, u')
            ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_const)).differentiableAt
            (by simp)
        refine hdE₀_z.add (DifferentiableAt.fun_sum fun i _ ↦ ?_)
        have hΔi_at : DifferentiableAt ℝ (fun y' ↦ Δ i (y', σ_star)) y :=
          (((hΔ_cd i).contDiffAt hnhds_YV).comp y
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
        have hΔi_z : DifferentiableAt ℝ (fun z' : E_Y × EuclideanSpace ℝ (Fin p) ↦
            Δ i (z'.1, σ_star)) (y, u') :=
          DifferentiableAt.comp (𝕜 := ℝ) (g := fun y' ↦ Δ i (y', σ_star)) (f := Prod.fst)
            (y, u') hΔi_at differentiableAt_fst
        exact ((proj i).differentiableAt.comp (y, u') differentiableAt_snd).mul hΔi_z
      have h_lin : HasFDerivAt (fun u'' ↦ E ((y, u''), σ_star))
          (∑ i : Fin p, (proj i).smulRight (Δ i (y, σ_star))) u' := by
        rw [show (fun u'' ↦ E ((y, u''), σ_star)) =
            fun u'' ↦ E₀ ((y, u), σ_star) + ∑ i : Fin p, u'' i * Δ i (y, σ_star) from
          funext fun u'' ↦ by dsimp only; rw [hE_aff, hE₀_indep y u'' u σ_star]]
        have hsum_u : HasFDerivAt (fun u'' : EuclideanSpace ℝ (Fin p) ↦
            ∑ i : Fin p, u'' i * Δ i (y, σ_star))
            (∑ i : Fin p, (proj i).smulRight (Δ i (y, σ_star))) u' :=
          HasFDerivAt.fun_sum fun i _ ↦ by
            have hsmul_eq : Δ i (y, σ_star) • proj i = (proj i).smulRight (Δ i (y, σ_star)) := by
              ext x; simp [smul_eq_mul, mul_comm]
            exact hsmul_eq ▸ (proj i).hasFDerivAt.mul_const (Δ i (y, σ_star))
        simpa only [zero_add] using (hasFDerivAt_const (E₀ ((y, u), σ_star)) u').fun_add hsum_u
      have hb0 : ((0 : E_Y), b) = ContinuousLinearMap.inr ℝ E_Y (EuclideanSpace ℝ (Fin p)) b := rfl
      rw [hb0, ← ContinuousLinearMap.comp_apply, ← fderiv_comp_snd hE_diff, h_lin.fderiv]
      simp [proj]
    rw [hconst] at hinner_u
    simpa [hessianZOp] using
      DFunLike.congr_fun (hinner_u.fderiv.symm.trans (fderiv_const_apply _)) a
  have hcross_eq : ∀ v : EuclideanSpace ℝ (Fin p),
      crossDerivSigmaZ E (y, u) σ_star (0, v) = interactionGradientMap Δ y σ_star v := by
    intro v
    have hg_diff : DifferentiableAt ℝ (fun z' ↦ gradSigma E z' σ_star) (y, u) :=
      (((contDiffOn_gradSigma hred.isOpen_U hred.isOpen_V hred.contDiffOn_E).contDiffAt
        hnhds_UV).comp (y, u) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
        hred.r_ne_zero
    have hg_aff : (fun u' ↦ gradSigma E (y, u') σ_star) =
        fun u' ↦ gradSigma (fun q : E_Y × E_H ↦ E₀ ((q.1, u), q.2)) y σ_star +
          interactionGradientMap Δ y σ_star u' := by
      ext u'; apply (InnerProductSpace.toDual ℝ E_H).injective; ext w
      simp only [map_add, InnerProductSpace.toDual_apply_apply, inner_gradSigma,
        interactionGradientMap_apply]
      rw [show (fun τ ↦ E ((y, u'), τ)) =
          fun τ ↦ E₀ ((y, u), τ) + ∑ i : Fin p, u' i * Δ i (y, τ) from
        funext fun τ ↦ by dsimp only; rw [hE_aff, hE₀_indep y u' u τ]]
      have hdE₀ : DifferentiableAt ℝ (fun τ ↦ E₀ ((y, u), τ)) σ_star :=
        ((hE₀_cd.contDiffAt hnhds_UV).comp σ_star
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      have hdΔ : ∀ i, DifferentiableAt ℝ (fun τ ↦ Δ i (y, τ)) σ_star := fun i ↦
        (((hΔ_cd i).contDiffAt hnhds_YV).comp σ_star
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      have hsum_d : HasFDerivAt (fun τ ↦ E₀ ((y, u), τ) + ∑ i : Fin p, u' i * Δ i (y, τ))
          (fderiv ℝ (fun τ ↦ E₀ ((y, u), τ)) σ_star +
            ∑ i : Fin p, u' i • fderiv ℝ (fun τ ↦ Δ i (y, τ)) σ_star) σ_star :=
        hdE₀.hasFDerivAt.fun_add
          (HasFDerivAt.fun_sum fun i _ ↦ (hdΔ i).hasFDerivAt.const_mul (u' i))
      rw [hsum_d.fderiv]; simp
    have h_aff_has : HasFDerivAt (fun u' ↦ gradSigma E (y, u') σ_star)
        (interactionGradientMap Δ y σ_star) u := by
      rw [hg_aff]
      convert
        (hasFDerivAt_const (gradSigma (fun q : E_Y × E_H ↦ E₀ ((q.1, u), q.2)) y σ_star) u).add
          (interactionGradientMap Δ y σ_star).hasFDerivAt using 1
      ext x; simp
    have hv0 : ((0 : E_Y), v) = ContinuousLinearMap.inr ℝ E_Y (EuclideanSpace ℝ (Fin p)) v := rfl
    rw [crossDerivSigmaZ, hv0, ← ContinuousLinearMap.comp_apply, ← fderiv_comp_snd hg_diff,
      h_aff_has.fderiv]
  rw [hEuu, zero_sub]; congr 1
  rw [← inner_crossDerivSigmaZ_eq_crossDerivZSigma hred.isOpen_U hred.isOpen_V
    (by have := hred.two_le_r; omega) hred.contDiffOn_E hyu (minimizerSection_mem hred hyu),
    hcross_eq b, hcross_eq a]
  exact (isSymm_hessianSigmaEquiv_symm hred hyu
    (interactionGradientMap Δ y σ_star b) (interactionGradientMap Δ y σ_star a)).symm.trans
    (real_inner_comm _ _)

/-- Non-positivity of self-interaction curvature: $\langle a, D^2_{uu}\bar{E}(y, u) a \rangle
= -\langle G a, H^{-1} G a \rangle \le 0$. -/
theorem interactionCurvature_nonpos
    {y : E_Y} {u : EuclideanSpace ℝ (Fin p)} (hyu : (y, u) ∈ U) (a : EuclideanSpace ℝ (Fin p)) :
    secondDerivU (reducedEnergy hred) y u a a ≤ 0 := by
  rw [interactionCurvature_eq_neg_adjoint_inv_mul hred hE_aff hE₀_indep hE₀_cd hΔ_cd hyu a a]
  linarith [posSemidef_hessianSigmaEquiv_symm hred hyu
    (interactionGradientMap Δ y (minimizerSection hred (y, u)) a)]

/-- Equation : coordinate-wise pairwise interaction
curvature $\partial^2_{u_i u_j}\bar{E}(y, u) = -\langle \nabla_\sigma \Delta_i,
H^{-1} \nabla_\sigma \Delta_j \rangle$. -/
theorem pairInteractionCurvature_eq
    {y : E_Y} {u : EuclideanSpace ℝ (Fin p)} (hyu : (y, u) ∈ U) (i j : Fin p) :
    secondDerivU (reducedEnergy hred) y u
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      -inner ℝ (gradSigma (Δ i) y (minimizerSection hred (y, u)))
        ((hessianSigmaEquiv hred hyu).symm (gradSigma (Δ j) y (minimizerSection hred (y, u)))) := by
  rw [interactionCurvature_eq_neg_adjoint_inv_mul hred hE_aff hE₀_indep hE₀_cd hΔ_cd hyu]
  simp [EuclideanSpace.single, PiLp.single_apply]

/-- Pointwise mixed interaction vanishes iff $\nabla_\sigma \Delta_i$ and $\nabla_\sigma \Delta_j$
are orthogonal in the $H^{-1}$-metric. -/
theorem pairInteractionCurvature_eq_zero_iff
    {y : E_Y} {u : EuclideanSpace ℝ (Fin p)} (hyu : (y, u) ∈ U) (i j : Fin p) :
    secondDerivU (reducedEnergy hred) y u
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 ↔
      inner ℝ (gradSigma (Δ i) y (minimizerSection hred (y, u)))
        ((hessianSigmaEquiv hred hyu).symm
          (gradSigma (Δ j) y (minimizerSection hred (y, u)))) = 0 := by
  rw [pairInteractionCurvature_eq hred hE_aff hE₀_indep hE₀_cd hΔ_cd hyu i j, neg_eq_zero]

end AffineInteraction

/-- Without smoothness, $u \mapsto \inf_{\sigma \in S} (E_0(\sigma) + \sum_i u_i \Delta_i(\sigma))$
is concave on any convex set $C$ where it is finite-valued (Theorem 4 remark / Appendix A.4). -/
theorem concaveOn_sInf_affine {α : Type*} {p : ℕ} (S : Set α) (hS : S.Nonempty)
    (E₀ : α → ℝ) (Δ : Fin p → α → ℝ) (C : Set (EuclideanSpace ℝ (Fin p))) (hC : Convex ℝ C)
    (hbdd : ∀ u ∈ C, BddBelow ((fun σ ↦ E₀ σ + ∑ i : Fin p, u i * Δ i σ) '' S)) :
    ConcaveOn ℝ C (fun u ↦ sInf ((fun σ ↦ E₀ σ + ∑ i : Fin p, u i * Δ i σ) '' S)) := by
  refine ⟨hC, fun u hu v hv a b ha hb hab ↦ ?_⟩
  set w := a • u + b • v; refine le_csInf (hS.image _) ?_; rintro _ ⟨σ, hσ, rfl⟩
  have haff : a * (E₀ σ + ∑ i : Fin p, u i * Δ i σ) + b * (E₀ σ + ∑ i : Fin p, v i * Δ i σ) =
      E₀ σ + ∑ i : Fin p, w i * Δ i σ := by
    simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    rw [← add_assoc, add_right_comm (a * E₀ σ),
      show a * E₀ σ + b * E₀ σ = E₀ σ by linear_combination E₀ σ * hab, add_assoc,
      ← Finset.sum_add_distrib]
    exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
  calc a * sInf ((fun τ ↦ E₀ τ + ∑ i : Fin p, u i * Δ i τ) '' S) +
        b * sInf ((fun τ ↦ E₀ τ + ∑ i : Fin p, v i * Δ i τ) '' S)
      ≤ a * (E₀ σ + ∑ i : Fin p, u i * Δ i σ) + b * (E₀ σ + ∑ i : Fin p, v i * Δ i σ) :=
        add_le_add (mul_le_mul_of_nonneg_left (csInf_le (hbdd u hu) ⟨σ, hσ, rfl⟩) ha)
          (mul_le_mul_of_nonneg_left (csInf_le (hbdd v hv) ⟨σ, hσ, rfl⟩) hb)
    _ = E₀ σ + ∑ i : Fin p, w i * Δ i σ := haff

/-- Under `SmoothStableReduction` and affine perturbations, $u \mapsto \bar{E}(y, u)$ is concave
on every convex slice $C$ with $\{y\} \times C \subseteq U$. -/
theorem concaveOn_reducedEnergy_of_affine {E_Y E_H : Type*}
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [NormedAddCommGroup E_H]
    [InnerProductSpace ℝ E_H] [FiniteDimensional ℝ E_H] {p : ℕ}
    {U : Set (E_Y × EuclideanSpace ℝ (Fin p))} {V : Set E_H}
    {E : (E_Y × EuclideanSpace ℝ (Fin p)) × E_H → ℝ} (E₀ : E_Y × E_H → ℝ)
    (Δ : Fin p → E_Y × E_H → ℝ) {r : ℕ} (hred : SmoothStableReduction U V E r)
    (hE_aff : ∀ (y : E_Y) (u : EuclideanSpace ℝ (Fin p)) (σ : E_H),
      E ((y, u), σ) = E₀ (y, σ) + ∑ i : Fin p, u i * Δ i (y, σ))
    {y : E_Y} {C : Set (EuclideanSpace ℝ (Fin p))} (hC : Convex ℝ C) (hyC : ∀ u ∈ C, (y, u) ∈ U) :
    ConcaveOn ℝ C (fun u ↦ reducedEnergy hred (y, u)) := by
  by_cases hC_empty : C = ∅
  · subst hC_empty; exact ⟨hC, fun _ hu ↦ False.elim (Set.notMem_empty _ hu)⟩
  obtain ⟨u₀, hu₀⟩ := Set.nonempty_iff_ne_empty.mpr hC_empty
  have hV_ne : V.Nonempty := ⟨minimizerSection hred (y, u₀), minimizerSection_mem hred (hyC u₀ hu₀)⟩
  have hle : ∀ u ∈ C, ∀ σ ∈ V,
      reducedEnergy hred (y, u) ≤ E₀ (y, σ) + ∑ i : Fin p, u i * Δ i (y, σ) := fun u hu σ hσ ↦ by
    rw [reducedEnergy_def, ← hE_aff]; exact minimizerSection_le hred (hyC u hu) hσ
  have hbdd : ∀ u ∈ C, BddBelow ((fun σ ↦ E₀ (y, σ) + ∑ i : Fin p, u i * Δ i (y, σ)) '' V) :=
    fun u hu ↦ ⟨reducedEnergy hred (y, u), by rintro _ ⟨σ, hσ, rfl⟩; exact hle u hu σ hσ⟩
  refine (concaveOn_sInf_affine V hV_ne (fun σ ↦ E₀ (y, σ)) (fun i σ ↦ Δ i (y, σ)) C hC hbdd).congr
    fun u hu ↦ ?_
  have hval : reducedEnergy hred (y, u) = E₀ (y, minimizerSection hred (y, u)) +
      ∑ i : Fin p, u i * Δ i (y, minimizerSection hred (y, u)) := by
    rw [reducedEnergy_def, hE_aff]
  exact le_antisymm
    (hval ▸ csInf_le (hbdd u hu)
      ⟨minimizerSection hred (y, u), minimizerSection_mem hred (hyC u hu), rfl⟩)
    (le_csInf (hV_ne.image _) (by rintro _ ⟨σ, hσ, rfl⟩; exact hle u hu σ hσ))

end InteractionCurvature

end

end Papers.arxiv_2607_06723
