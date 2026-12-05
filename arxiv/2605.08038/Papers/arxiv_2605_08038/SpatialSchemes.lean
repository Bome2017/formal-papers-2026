module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartolomeo Fanizza, Florent Renac,
   "Invariant domain preserving limiting of time explicit and time implicit discretizations for
   systems of conservation laws", arXiv:2605.08038, https://arxiv.org/abs/2605.08038. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08038.Defs
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.EntropyScaling
public import PaperLib.NumericalAnalysis.SummationByParts.GaussLobattoSBP
public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Spatial Discretizations and Antidiffusive Fluxes (FV, DG, and 2D DGSEM)

Formalization of Section 4 (`sec:FV-DG_IDP_limiters`) of Fanizza and Renac (`arXiv:2605.08038`),
deriving skew-symmetric antidiffusive fluxes, invariant domain preservation, and global
conservation for three spatial discretizations under standard Lean axioms:

1. **Finite Volume (FV) schemes** (`sec:FV_schemes`): multi-dimensional Rusanov flux
   `rusanovNormalFlux` (`laxFriedrichsFlux` and `rusanovFlux` in 1D), HO/LO residuals
   `fvHOResidual`/`fvLOResidual`, skew-symmetric `fvAntidiffusiveFlux`, `fv_isAntidiffusiveDecomp`,
   `fv_limitedUpdate_mem_domain`, and `fv_global_conservation`.
2. **Discontinuous Galerkin (DG) schemes** (`sec:DG_schemes`): `dgCellAvg`, `dgWeakResidual`,
   `dgWeakResidual_const_test`, `inducedFaceMeasure`/`inducedNormal` with
   `sum_inducedFaceMeasure_smul_inducedNormal_eq_zero`, `dgCellAvg_isAntidiffusiveDecomp`, IDP,
   and global conservation.
3. **2D GLL DGSEM** (`sec:DGSEM_IDP_limiter`): `dgsemVolumeResidual` (`gllDiffMatrix`,
   `gllRefWeights`) with `dgsemVolumeResidual_const_eq_zero` (`SatisfiesMetricIdentities`) and
   `sum_dgsemVolumeResidual_eq_boundaryPhysFlux` (`gll_sbp_identity`,
   `tensorInner_one_curvilinearFluxDiff`); Euclidean-`L²` graph viscosity `dgsemGraphViscosity`
   (`sum_dgsemGraphViscosity_eq_zero`); `dgsemCellAvg_isAntidiffusiveDecomp`; nodal lifting
   `dgsemLiftedDOF`; and Zhang–Shu scaling `dgsemZhangShuLim` (`entropyScalingPath`).

## Source correspondence

* `article_FCT_limiter_for_systems.tex` (`arXiv:2605.08038`):
  - Sec. 4.1 (`sec:FV_schemes`, `eq:HO_FV_scheme`–`eq:IDP_limiter_FVM`), plus
    `stencil_first_order_FVM.tex`.
  - Sec. 4.2 (`sec:DG_schemes`, `eq:DG_num_sol`–`eq:AD_fluxes_DGM`).
  - Sec. 4.3 (`sec:DGSEM_IDP_limiter`, `eq:DGSEM_num_sol`–`eq:pos_limiter`).
-/

@[expose] public section

namespace Papers.arxiv_2605_08038

open NumericalAnalysis.DiscontinuousGalerkin
open NumericalAnalysis.FiniteVolume
open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### Section 4.1: Finite Volume Schemes (`sec:FV_schemes`) -/

section FiniteVolumeSchemes

section RusanovNormalFlux

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Multi-dimensional Rusanov / local Lax–Friedrichs numerical flux in direction `n : Fin d → ℝ`
with dissipation speed `α : ℝ` and directional physical fluxes `f : Fin d → E → E`. -/
noncomputable def rusanovNormalFlux (f : Fin d → E → E) (α : ℝ) (uL uR : E)
    (n : Fin d → ℝ) : E :=
  (1 / 2 : ℝ) • (∑ a : Fin d, n a • (f a uL + f a uR)) - (α / 2) • (uR - uL)

/-- Evaluation formula for `rusanovNormalFlux`. -/
@[simp, grind =]
lemma rusanovNormalFlux_apply (f : Fin d → E → E) (α : ℝ) (uL uR : E) (n : Fin d → ℝ) :
    rusanovNormalFlux f α uL uR n =
      (1 / 2 : ℝ) • (∑ a : Fin d, n a • (f a uL + f a uR)) - (α / 2) • (uR - uL) := rfl

/-- Diagonal consistency of `rusanovNormalFlux`: when `uL = uR = u`, it recovers `f(u) · n`. -/
theorem rusanovNormalFlux_self (f : Fin d → E → E) (α : ℝ) (u : E) (n : Fin d → ℝ) :
    rusanovNormalFlux f α u u n = ∑ a : Fin d, n a • f a u := by
  rw [rusanovNormalFlux_apply, sub_self, smul_zero, sub_zero, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← two_smul ℝ (f a u), smul_smul, smul_smul]
  congr 1
  ring

/-- Flux conservation (skew-symmetry under interface reversal) of `rusanovNormalFlux` when the
dissipation coefficient is symmetric (`αL = αR`): `h(uL, uR, n) = -h(uR, uL, -n)`. -/
theorem rusanovNormalFlux_conservative (f : Fin d → E → E) {αL αR : ℝ} (hα : αL = αR)
    (uL uR : E) (n : Fin d → ℝ) :
    rusanovNormalFlux f αL uL uR n = -rusanovNormalFlux f αR uR uL (-n) := by
  subst hα
  rw [rusanovNormalFlux_apply, rusanovNormalFlux_apply]
  have hsum : ∑ a : Fin d, (-n) a • (f a uR + f a uL) =
      -(∑ a : Fin d, n a • (f a uL + f a uR)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Pi.neg_apply, neg_smul, add_comm]
  rw [hsum, smul_neg]
  module

/-- In 1D with unit outward normal `![1]`, `rusanovNormalFlux` coincides with
`NumericalAnalysis.FiniteVolume.laxFriedrichsFlux`. -/
theorem rusanovNormalFlux_fin1_eq_laxFriedrichsFlux (f : E → E) (α : ℝ) (uL uR : E) :
    rusanovNormalFlux (fun _ : Fin 1 ↦ f) α uL uR ![1] =
      NumericalAnalysis.FiniteVolume.laxFriedrichsFlux f α uL uR := by
  rw [rusanovNormalFlux_apply, NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def,
    Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, one_smul]
  module

/-- In 1D scalar form with unit outward normal `![1]`, `rusanovNormalFlux` coincides with
`rusanovFlux`. -/
theorem rusanovNormalFlux_fin1_eq_rusanovFlux (f : ℝ → ℝ) (α uL uR : ℝ) :
    rusanovNormalFlux (fun _ : Fin 1 ↦ f) α uL uR ![1] = rusanovFlux f α uL uR := by
  rw [rusanovNormalFlux_fin1_eq_laxFriedrichsFlux, laxFriedrichsFlux_eq_rusanovFlux]

end RusanovNormalFlux

section FVResidualsAndLimiter

variable {ι Q E : Type*} {d : ℕ} [AddCommGroup E] [Module ℝ E]

/-- High-order finite-volume space residual at cell `κ` (`eq:HO_FV_scheme`). -/
def fvHOResidual [Fintype Q] (stencil : ι → Finset ι) (quadW : ι → ι → Q → ℝ)
    (faceArea : ι → ι → ℝ) (faceNormal : ι → ι → (Fin d → ℝ))
    (h : E → E → (Fin d → ℝ) → E) (uHOMinus uHOPlus : ι → ι → Q → E) (κ : ι) : E :=
  ∑ κ' ∈ stencil κ, ∑ k : Q,
    (quadW κ κ' k * faceArea κ κ') • h (uHOMinus κ κ' k) (uHOPlus κ κ' k) (faceNormal κ κ')

/-- Evaluation formula for `fvHOResidual`. -/
@[simp, grind =]
lemma fvHOResidual_apply [Fintype Q] (stencil : ι → Finset ι) (quadW : ι → ι → Q → ℝ)
    (faceArea : ι → ι → ℝ) (faceNormal : ι → ι → (Fin d → ℝ))
    (h : E → E → (Fin d → ℝ) → E) (uHOMinus uHOPlus : ι → ι → Q → E) (κ : ι) :
    fvHOResidual stencil quadW faceArea faceNormal h uHOMinus uHOPlus κ =
      ∑ κ' ∈ stencil κ, ∑ k : Q,
        (quadW κ κ' k * faceArea κ κ') • h (uHOMinus κ κ' k) (uHOPlus κ κ' k) (faceNormal κ κ') :=
  rfl

/-- First-order low-order finite-volume space residual at cell `κ` (`eq:LO_FV_scheme`). -/
def fvLOResidual (stencil : ι → Finset ι) (faceArea : ι → ι → ℝ)
    (faceNormal : ι → ι → (Fin d → ℝ)) (h : E → E → (Fin d → ℝ) → E)
    (uLO : ι → E) (κ : ι) : E :=
  ∑ κ' ∈ stencil κ, faceArea κ κ' • h (uLO κ) (uLO κ') (faceNormal κ κ')

/-- Evaluation formula for `fvLOResidual`. -/
@[simp, grind =]
lemma fvLOResidual_apply (stencil : ι → Finset ι) (faceArea : ι → ι → ℝ)
    (faceNormal : ι → ι → (Fin d → ℝ)) (h : E → E → (Fin d → ℝ) → E)
    (uLO : ι → E) (κ : ι) :
    fvLOResidual stencil faceArea faceNormal h uLO κ =
      ∑ κ' ∈ stencil κ, faceArea κ κ' • h (uLO κ) (uLO κ') (faceNormal κ κ') := rfl

/-- Finite-volume antidiffusive flux between cell `κ` and neighbor `κ'` (`eq:AD_fluxes_FVM`). -/
def fvAntidiffusiveFlux [Fintype Q] (quadW : ι → ι → Q → ℝ) (faceArea : ι → ι → ℝ)
    (faceNormal : ι → ι → (Fin d → ℝ)) (h : E → E → (Fin d → ℝ) → E)
    (uLO : ι → E) (uHOMinus uHOPlus : ι → ι → Q → E) (κ κ' : ι) : E :=
  ∑ k : Q, (quadW κ κ' k * faceArea κ κ') •
    (h (uLO κ) (uLO κ') (faceNormal κ κ') -
      h (uHOMinus κ κ' k) (uHOPlus κ κ' k) (faceNormal κ κ'))

/-- Evaluation formula for `fvAntidiffusiveFlux`. -/
@[simp, grind =]
lemma fvAntidiffusiveFlux_apply [Fintype Q] (quadW : ι → ι → Q → ℝ) (faceArea : ι → ι → ℝ)
    (faceNormal : ι → ι → (Fin d → ℝ)) (h : E → E → (Fin d → ℝ) → E)
    (uLO : ι → E) (uHOMinus uHOPlus : ι → ι → Q → E) (κ κ' : ι) :
    fvAntidiffusiveFlux quadW faceArea faceNormal h uLO uHOMinus uHOPlus κ κ' =
      ∑ k : Q, (quadW κ κ' k * faceArea κ κ') •
        (h (uLO κ) (uLO κ') (faceNormal κ κ') -
          h (uHOMinus κ κ' k) (uHOPlus κ κ' k) (faceNormal κ κ')) := rfl

/-- When face quadrature weights sum to `1` on every face `κ' ∈ stencil κ`, the FV residual
difference `R_{κ,LO} - R_{κ,HO}` equals the stencil sum of `fvAntidiffusiveFlux`. -/
theorem fvLOResidual_sub_fvHOResidual [Fintype Q] {stencil : ι → Finset ι}
    {quadW : ι → ι → Q → ℝ} {faceArea : ι → ι → ℝ} {faceNormal : ι → ι → (Fin d → ℝ)}
    {h : E → E → (Fin d → ℝ) → E} {uLO : ι → E} {uHOMinus uHOPlus : ι → ι → Q → E} {κ : ι}
    (hquadSum : ∀ κ' ∈ stencil κ, ∑ k : Q, quadW κ κ' k = 1) :
    fvLOResidual stencil faceArea faceNormal h uLO κ -
        fvHOResidual stencil quadW faceArea faceNormal h uHOMinus uHOPlus κ =
      ∑ κ' ∈ stencil κ,
        fvAntidiffusiveFlux quadW faceArea faceNormal h uLO uHOMinus uHOPlus κ κ' := by
  rw [fvLOResidual_apply, fvHOResidual_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun κ' hκ' ↦ ?_
  rw [fvAntidiffusiveFlux_apply]
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_mul,
    hquadSum κ' hκ', one_mul]

/-- Skew-symmetry of `fvAntidiffusiveFlux` (`eq:AD_fluxes_FVM`) from numerical flux conservation
`h(u⁻, u⁺, n) = -h(u⁺, u⁻, -n)`, symmetric face areas, reversed normals, matching quadrature
weights, and opposing face traces. -/
theorem fvAntidiffusiveFlux_skew [Fintype Q] {quadW : ι → ι → Q → ℝ} {faceArea : ι → ι → ℝ}
    {faceNormal : ι → ι → (Fin d → ℝ)} {h : E → E → (Fin d → ℝ) → E}
    {uLO : ι → E} {uHOMinus uHOPlus : ι → ι → Q → E}
    (hcons : ∀ u v n, h u v n = -h v u (-n))
    (harea : ∀ κ κ', faceArea κ κ' = faceArea κ' κ)
    (hnorm : ∀ κ κ', faceNormal κ' κ = -faceNormal κ κ')
    (hquad : ∀ κ κ' k, quadW κ' κ k = quadW κ κ' k)
    (htrace : ∀ κ κ' k, uHOMinus κ' κ k = uHOPlus κ κ' k ∧ uHOPlus κ' κ k = uHOMinus κ κ' k)
    (κ κ' : ι) :
    fvAntidiffusiveFlux quadW faceArea faceNormal h uLO uHOMinus uHOPlus κ κ' =
      -fvAntidiffusiveFlux quadW faceArea faceNormal h uLO uHOMinus uHOPlus κ' κ := by
  rw [fvAntidiffusiveFlux_apply, fvAntidiffusiveFlux_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hquad κ κ' k, ← harea κ κ', hnorm κ κ', (htrace κ κ' k).1, (htrace κ κ' k).2,
    hcons (uLO κ) (uLO κ') (faceNormal κ κ'),
    hcons (uHOMinus κ κ' k) (uHOPlus κ κ' k) (faceNormal κ κ')]
  module

/-- Antidiffusive flux decomposition `IsAntidiffusiveDecomp` for the HO and LO finite-volume
schemes (`eq:HO_FV_scheme`, `eq:LO_FV_scheme`, `eq:AD_fluxes_FVM`). -/
theorem fv_isAntidiffusiveDecomp [Fintype Q] {cellVol : ι → ℝ} {dt : ℝ}
    {stencil : ι → Finset ι} {quadW : ι → ι → Q → ℝ} {faceArea : ι → ι → ℝ}
    {faceNormal : ι → ι → (Fin d → ℝ)} {h : E → E → (Fin d → ℝ) → E}
    {uPrev uLONext uHONext uLOStage : ι → E} {uHOMinus uHOPlus : ι → ι → Q → E}
    (hHO : hoEulerStep cellVol dt uPrev uHONext
      (fvHOResidual stencil quadW faceArea faceNormal h uHOMinus uHOPlus))
    (hLO : loEulerStep cellVol dt uPrev uLONext
      (fvLOResidual stencil faceArea faceNormal h uLOStage))
    (hquadSum : ∀ κ, ∀ κ' ∈ stencil κ, ∑ k : Q, quadW κ κ' k = 1)
    (hcons : ∀ u v n, h u v n = -h v u (-n))
    (harea : ∀ κ κ', faceArea κ κ' = faceArea κ' κ)
    (hnorm : ∀ κ κ', faceNormal κ' κ = -faceNormal κ κ')
    (hquad : ∀ κ κ' k, quadW κ' κ k = quadW κ κ' k)
    (htrace : ∀ κ κ' k, uHOMinus κ' κ k = uHOPlus κ κ' k ∧ uHOPlus κ' κ k = uHOMinus κ κ' k) :
    IsAntidiffusiveDecomp cellVol dt stencil uLONext uHONext
      (fvAntidiffusiveFlux quadW faceArea faceNormal h uLOStage uHOMinus uHOPlus) :=
  isAntidiffusiveDecomp_of_residuals hHO hLO
    (fun κ ↦ fvLOResidual_sub_fvHOResidual (hquadSum κ))
    (fvAntidiffusiveFlux_skew hcons harea hnorm hquad htrace)

/-- Invariant domain preservation for the limited finite-volume update (`eq:IDP_limiter_FVM`)
using `safeSymmetricCoeff`. -/
theorem fv_limitedUpdate_mem_domain [Fintype Q] {D : Set E} (hD : Convex ℝ D)
    {cellVol : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {quadW : ι → ι → Q → ℝ} {faceArea : ι → ι → ℝ} {faceNormal : ι → ι → (Fin d → ℝ)}
    {h : E → E → (Fin d → ℝ) → E} {uLONext uLOStage : ι → E}
    {uHOMinus uHOPlus : ι → ι → Q → E} {k : ι → ι → ℝ} {κ : ι}
    (hne : (stencil κ).Nonempty) (huLO : uLONext κ ∈ D)
    (htent : ∀ κ' ∈ stencil κ,
      tentativeContribution cellVol dt uLONext
        (fvAntidiffusiveFlux quadW faceArea faceNormal h uLOStage uHOMinus uHOPlus) k κ κ' ∈ D) :
    limitedUpdate cellVol dt stencil uLONext
      (fvAntidiffusiveFlux quadW faceArea faceNormal h uLOStage uHOMinus uHOPlus)
      (safeSymmetricCoeff stencil k) κ ∈ D :=
  limitedUpdate_safeSymmetricCoeff_mem_domain hD hne huLO htent

/-- Global conservation of the limited finite-volume update (`eq:IDP_limiter_FVM`) with symmetric
limiting coefficients `l κ κ' = l κ' κ`. -/
theorem fv_global_conservation [Fintype ι] [Fintype Q] {cellVol : ι → ℝ} {dt : ℝ}
    {stencil : ι → Finset ι} {quadW : ι → ι → Q → ℝ} {faceArea : ι → ι → ℝ}
    {faceNormal : ι → ι → (Fin d → ℝ)} {h : E → E → (Fin d → ℝ) → E}
    (uLONext : ι → E) {uLOStage : ι → E} {uHOMinus uHOPlus : ι → ι → Q → E}
    {l : ι → ι → ℝ} (hm : ∀ κ, cellVol κ ≠ 0)
    (hstencil : ∀ κ κ', κ' ∈ stencil κ ↔ κ ∈ stencil κ')
    (hcons : ∀ u v n, h u v n = -h v u (-n))
    (harea : ∀ κ κ', faceArea κ κ' = faceArea κ' κ)
    (hnorm : ∀ κ κ', faceNormal κ' κ = -faceNormal κ κ')
    (hquad : ∀ κ κ' k, quadW κ' κ k = quadW κ κ' k)
    (htrace : ∀ κ κ' k, uHOMinus κ' κ k = uHOPlus κ κ' k ∧ uHOPlus κ' κ k = uHOMinus κ κ' k)
    (hl : ∀ κ κ', l κ κ' = l κ' κ) :
    ∑ κ : ι, cellVol κ • limitedUpdate cellVol dt stencil uLONext
        (fvAntidiffusiveFlux quadW faceArea faceNormal h uLOStage uHOMinus uHOPlus) l κ =
      ∑ κ : ι, cellVol κ • uLONext κ :=
  sum_mass_smul_limitedUpdate_eq uLONext hm hstencil
    (fvAntidiffusiveFlux_skew hcons harea hnorm hquad htrace) hl

end FVResidualsAndLimiter

end FiniteVolumeSchemes

/-! ### Section 4.2: Discontinuous Galerkin Schemes (`sec:DG_schemes`) -/

section DiscontinuousGalerkinSchemes

variable {ι V Q E : Type*} {d : ℕ} [AddCommGroup E] [Module ℝ E]

/-- Quadrature cell average over an element (`sec:DG_schemes`):
`⟨u_h⟩_κ = |κ|⁻¹ • ∑ j, (ω_κ^j * J_κ^j) • u_h(x_κ^j)`. -/
noncomputable def dgCellAvg [Fintype V] (cellVol : ℝ) (volW volJ : V → ℝ) (u : V → E) : E :=
  cellVol⁻¹ • ∑ j : V, (volW j * volJ j) • u j

/-- Evaluation formula for `dgCellAvg`. -/
@[simp, grind =]
lemma dgCellAvg_apply [Fintype V] (cellVol : ℝ) (volW volJ : V → ℝ) (u : V → E) :
    dgCellAvg cellVol volW volJ u = cellVol⁻¹ • ∑ j : V, (volW j * volJ j) • u j := rfl

/-- The quadrature cell average of a constant state `c` equals `c` whenever
`∑ j, volW j * volJ j = cellVol ≠ 0`. -/
theorem dgCellAvg_const [Fintype V] {cellVol : ℝ} {volW volJ : V → ℝ}
    (hvol : ∑ j : V, volW j * volJ j = cellVol) (hne : cellVol ≠ 0) (c : E) :
    dgCellAvg cellVol volW volJ (fun _ ↦ c) = c := by
  rw [dgCellAvg_apply, ← Finset.sum_smul, hvol, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Weak discontinuous Galerkin space residual (`eqn:weakDG`) for a test function with nodal
gradients `gradPhi` and face values `facePhi`. -/
def dgWeakResidual [Fintype V] [Fintype Q] (volW volJ : V → ℝ) (physFlux : Fin d → E → E)
    (uVol : V → E) (gradPhi : V → Fin d → ℝ) (faces : Finset ι)
    (faceW faceJ facePhi : ι → Q → ℝ) (faceNormal : ι → Q → (Fin d → ℝ))
    (h : E → E → (Fin d → ℝ) → E) (uMinus uPlus : ι → Q → E) : E :=
  -(∑ j : V, (volW j * volJ j) • ∑ a : Fin d, gradPhi j a • physFlux a (uVol j)) +
    ∑ κ' ∈ faces, ∑ k : Q,
      (facePhi κ' k * faceW κ' k * faceJ κ' k) •
        h (uMinus κ' k) (uPlus κ' k) (faceNormal κ' k)

/-- Definitional unfolding of `dgWeakResidual`. -/
lemma dgWeakResidual_def [Fintype V] [Fintype Q] (volW volJ : V → ℝ) (physFlux : Fin d → E → E)
    (uVol : V → E) (gradPhi : V → Fin d → ℝ) (faces : Finset ι)
    (faceW faceJ facePhi : ι → Q → ℝ) (faceNormal : ι → Q → (Fin d → ℝ))
    (h : E → E → (Fin d → ℝ) → E) (uMinus uPlus : ι → Q → E) :
    dgWeakResidual volW volJ physFlux uVol gradPhi faces faceW faceJ facePhi faceNormal h uMinus
        uPlus =
      -(∑ j : V, (volW j * volJ j) • ∑ a : Fin d, gradPhi j a • physFlux a (uVol j)) +
        ∑ κ' ∈ faces, ∑ k : Q,
          (facePhi κ' k * faceW κ' k * faceJ κ' k) •
            h (uMinus κ' k) (uPlus κ' k) (faceNormal κ' k) := rfl

/-- When the test function is identically `1` (`∇φ = 0` in the volume and `φ = 1` on faces), the
volume sum in `dgWeakResidual` vanishes and only the boundary numerical flux integral remains
(`eqn:weakDG` → `eq:fully-discr_DG_average`). -/
theorem dgWeakResidual_const_test [Fintype V] [Fintype Q] (volW volJ : V → ℝ)
    (physFlux : Fin d → E → E) (uVol : V → E) {gradPhi : V → Fin d → ℝ} (faces : Finset ι)
    (faceW faceJ : ι → Q → ℝ) {facePhi : ι → Q → ℝ} (faceNormal : ι → Q → (Fin d → ℝ))
    (h : E → E → (Fin d → ℝ) → E) (uMinus uPlus : ι → Q → E)
    (hgrad : ∀ j a, gradPhi j a = 0) (hface : ∀ κ' ∈ faces, ∀ k, facePhi κ' k = 1) :
    dgWeakResidual volW volJ physFlux uVol gradPhi faces faceW faceJ facePhi faceNormal h uMinus
        uPlus =
      ∑ κ' ∈ faces, ∑ k : Q,
        (faceW κ' k * faceJ κ' k) • h (uMinus κ' k) (uPlus κ' k) (faceNormal κ' k) := by
  rw [dgWeakResidual_def]
  have hvol0 :
      ∑ j : V, (volW j * volJ j) • ∑ a : Fin d, gradPhi j a • physFlux a (uVol j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [Finset.sum_eq_zero fun a _ ↦ by rw [hgrad j a, zero_smul], smul_zero]
  rw [hvol0, neg_zero, zero_add]
  refine Finset.sum_congr rfl fun κ' hκ' ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hface κ' hκ' k, one_mul]

/-- Cell-averaged DG time update (`eq:fully-discr_DG_average`): testing the DG scheme against
`φ ≡ 1` yields `⟨u_HO^{n+1}⟩_κ = ⟨u_h^n⟩_κ - (Δt / |κ|) • ∑_e ∑_k ω_e^k J_e^k h(u^-, u^+, n_e^k)`.
-/
theorem dgCellAvg_update_of_const_test [Fintype V] [Fintype Q] {cellVol dt : ℝ}
    (hvol : cellVol ≠ 0) (hdt : dt ≠ 0) {uAvgPrev uAvgNext : E}
    (volW volJ : V → ℝ) (physFlux : Fin d → E → E) (uVol : V → E)
    {gradPhi : V → Fin d → ℝ} (faces : Finset ι) (faceW faceJ : ι → Q → ℝ)
    {facePhi : ι → Q → ℝ} (faceNormal : ι → Q → (Fin d → ℝ))
    (h : E → E → (Fin d → ℝ) → E) (uMinus uPlus : ι → Q → E)
    (hgrad : ∀ j a, gradPhi j a = 0) (hface : ∀ κ' ∈ faces, ∀ k, facePhi κ' k = 1)
    (hstep : (cellVol / dt) • (uAvgNext - uAvgPrev) +
      dgWeakResidual volW volJ physFlux uVol gradPhi faces faceW faceJ facePhi faceNormal h
        uMinus uPlus = 0) :
    uAvgNext = uAvgPrev - (dt / cellVol) • ∑ κ' ∈ faces, ∑ k : Q,
      (faceW κ' k * faceJ κ' k) • h (uMinus κ' k) (uPlus κ' k) (faceNormal κ' k) := by
  rw [dgWeakResidual_const_test volW volJ physFlux uVol faces faceW faceJ faceNormal
    h uMinus uPlus hgrad hface] at hstep
  have h1 : (cellVol / dt) • (uAvgNext - uAvgPrev) =
      -(∑ κ' ∈ faces, ∑ k : Q,
        (faceW κ' k * faceJ κ' k) • h (uMinus κ' k) (uPlus κ' k) (faceNormal κ' k)) :=
    eq_neg_of_add_eq_zero_left hstep
  have hinv : (dt / cellVol) * (cellVol / dt) = 1 := by field_simp [hvol, hdt]
  have h2 := congrArg ((dt / cellVol) • ·) h1
  rw [smul_smul, hinv, one_smul, smul_neg, sub_eq_iff_eq_add] at h2
  rw [h2, sub_eq_add_neg, add_comm]

/-- Induced straight-sided FV face measure (`sec:DG_schemes`): `|e| := ∑ k, ω_e^k J_e^k`. -/
def inducedFaceMeasure [Fintype Q] (faceW faceJ : Q → ℝ) : ℝ :=
  ∑ k : Q, faceW k * faceJ k

/-- Definitional unfolding of `inducedFaceMeasure`. -/
lemma inducedFaceMeasure_def [Fintype Q] (faceW faceJ : Q → ℝ) :
    inducedFaceMeasure faceW faceJ = ∑ k : Q, faceW k * faceJ k := rfl

/-- Induced straight-sided FV outward normal (`sec:DG_schemes`):
`n_e := |e|⁻¹ • ∑ k, (ω_e^k J_e^k) • n_e^k`. -/
noncomputable def inducedNormal [Fintype Q] (faceW faceJ : Q → ℝ)
    (faceNormal : Q → (Fin d → ℝ)) : Fin d → ℝ :=
  (inducedFaceMeasure faceW faceJ)⁻¹ • ∑ k : Q, (faceW k * faceJ k) • faceNormal k

/-- Definitional unfolding of `inducedNormal`. -/
lemma inducedNormal_def [Fintype Q] (faceW faceJ : Q → ℝ) (faceNormal : Q → (Fin d → ℝ)) :
    inducedNormal faceW faceJ faceNormal =
      (inducedFaceMeasure faceW faceJ)⁻¹ • ∑ k : Q, (faceW k * faceJ k) • faceNormal k := rfl

/-- Scaling the induced outward normal by nonzero `inducedFaceMeasure` recovers
`∑ k, (ω_e^k J_e^k) • n_e^k`. -/
theorem inducedFaceMeasure_smul_inducedNormal [Fintype Q] {faceW faceJ : Q → ℝ}
    (hne : inducedFaceMeasure faceW faceJ ≠ 0) (faceNormal : Q → (Fin d → ℝ)) :
    inducedFaceMeasure faceW faceJ • inducedNormal faceW faceJ faceNormal =
      ∑ k : Q, (faceW k * faceJ k) • faceNormal k := by
  rw [inducedNormal_def, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Closed straight-sided FV element identity (`sec:DG_schemes`):
`∑_{e ∈ ∂κ} |e| • n_e = ∑_{e ∈ ∂κ} ∑_k (ω_e^k J_e^k) • n_e^k = 0`. -/
theorem sum_inducedFaceMeasure_smul_inducedNormal_eq_zero [Fintype Q] {faces : Finset ι}
    {faceW faceJ : ι → Q → ℝ} {faceNormal : ι → Q → (Fin d → ℝ)}
    (hne : ∀ e ∈ faces, inducedFaceMeasure (faceW e) (faceJ e) ≠ 0)
    (hclosed : ∑ e ∈ faces, ∑ k : Q, (faceW e k * faceJ e k) • faceNormal e k = 0) :
    ∑ e ∈ faces,
        inducedFaceMeasure (faceW e) (faceJ e) •
          inducedNormal (faceW e) (faceJ e) (faceNormal e) = 0 :=
  (Finset.sum_congr rfl fun e he ↦
    inducedFaceMeasure_smul_inducedNormal (hne e he) _).trans hclosed

/-- Symmetry of `inducedFaceMeasure` across an interface with matching weights and Jacobians. -/
theorem inducedFaceMeasure_symm [Fintype Q] {faceW faceJ : ι → ι → Q → ℝ}
    (hW : ∀ κ κ' k, faceW κ' κ k = faceW κ κ' k)
    (hJ : ∀ κ κ' k, faceJ κ' κ k = faceJ κ κ' k) (κ κ' : ι) :
    inducedFaceMeasure (faceW κ κ') (faceJ κ κ') =
      inducedFaceMeasure (faceW κ' κ) (faceJ κ' κ) := by
  rw [inducedFaceMeasure_def, inducedFaceMeasure_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hW κ κ' k, hJ κ κ' k]

/-- Reversal of `inducedNormal` across an interface with matching weights/Jacobians and opposite
pointwise normals. -/
theorem inducedNormal_neg [Fintype Q] {faceW faceJ : ι → ι → Q → ℝ}
    {faceNormal : ι → ι → Q → (Fin d → ℝ)}
    (hW : ∀ κ κ' k, faceW κ' κ k = faceW κ κ' k)
    (hJ : ∀ κ κ' k, faceJ κ' κ k = faceJ κ κ' k)
    (hn : ∀ κ κ' k, faceNormal κ' κ k = -faceNormal κ κ' k) (κ κ' : ι) :
    inducedNormal (faceW κ' κ) (faceJ κ' κ) (faceNormal κ' κ) =
      -inducedNormal (faceW κ κ') (faceJ κ κ') (faceNormal κ κ') := by
  rw [inducedNormal_def, inducedNormal_def, ← inducedFaceMeasure_symm hW hJ κ κ', ← smul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hW κ κ' k, hJ κ κ' k, hn κ κ' k, smul_neg]

/-- Cell-averaged DG boundary residual (`eq:fully-discr_DG_average`). -/
def dgCellAvgResidual [Fintype Q] (stencil : ι → Finset ι) (faceW faceJ : ι → ι → Q → ℝ)
    (faceNormal : ι → ι → Q → (Fin d → ℝ)) (h : E → E → (Fin d → ℝ) → E)
    (uHOMinus uHOPlus : ι → ι → Q → E) (κ : ι) : E :=
  ∑ κ' ∈ stencil κ, ∑ k : Q,
    (faceW κ κ' k * faceJ κ κ' k) • h (uHOMinus κ κ' k) (uHOPlus κ κ' k) (faceNormal κ κ' k)

/-- Evaluation formula for `dgCellAvgResidual`. -/
@[simp, grind =]
lemma dgCellAvgResidual_apply [Fintype Q] (stencil : ι → Finset ι) (faceW faceJ : ι → ι → Q → ℝ)
    (faceNormal : ι → ι → Q → (Fin d → ℝ)) (h : E → E → (Fin d → ℝ) → E)
    (uHOMinus uHOPlus : ι → ι → Q → E) (κ : ι) :
    dgCellAvgResidual stencil faceW faceJ faceNormal h uHOMinus uHOPlus κ =
      ∑ κ' ∈ stencil κ, ∑ k : Q,
        (faceW κ κ' k * faceJ κ κ' k) •
          h (uHOMinus κ κ' k) (uHOPlus κ κ' k) (faceNormal κ κ' k) := rfl

/-- Antidiffusive flux between the induced straight-sided LO FV scheme and the cell-averaged HO
DG scheme (`eq:AD_fluxes_DGM-b`). -/
noncomputable def dgAntidiffusiveFlux [Fintype Q] (faceW faceJ : ι → ι → Q → ℝ)
    (faceNormal : ι → ι → Q → (Fin d → ℝ)) (h : E → E → (Fin d → ℝ) → E)
    (uLO : ι → E) (uHOMinus uHOPlus : ι → ι → Q → E) (κ κ' : ι) : E :=
  ∑ k : Q, (faceW κ κ' k * faceJ κ κ' k) •
    (h (uLO κ) (uLO κ') (inducedNormal (faceW κ κ') (faceJ κ κ') (faceNormal κ κ')) -
      h (uHOMinus κ κ' k) (uHOPlus κ κ' k) (faceNormal κ κ' k))

/-- Evaluation formula for `dgAntidiffusiveFlux`. -/
@[simp, grind =]
lemma dgAntidiffusiveFlux_apply [Fintype Q] (faceW faceJ : ι → ι → Q → ℝ)
    (faceNormal : ι → ι → Q → (Fin d → ℝ)) (h : E → E → (Fin d → ℝ) → E)
    (uLO : ι → E) (uHOMinus uHOPlus : ι → ι → Q → E) (κ κ' : ι) :
    dgAntidiffusiveFlux faceW faceJ faceNormal h uLO uHOMinus uHOPlus κ κ' =
      ∑ k : Q, (faceW κ κ' k * faceJ κ κ' k) •
        (h (uLO κ) (uLO κ') (inducedNormal (faceW κ κ') (faceJ κ κ') (faceNormal κ κ')) -
          h (uHOMinus κ κ' k) (uHOPlus κ κ' k) (faceNormal κ κ' k)) := rfl

/-- Skew-symmetry of `dgAntidiffusiveFlux` (`eq:AD_fluxes_DGM-b`). -/
theorem dgAntidiffusiveFlux_skew [Fintype Q] {faceW faceJ : ι → ι → Q → ℝ}
    {faceNormal : ι → ι → Q → (Fin d → ℝ)} {h : E → E → (Fin d → ℝ) → E}
    {uLO : ι → E} {uHOMinus uHOPlus : ι → ι → Q → E}
    (hcons : ∀ u v n, h u v n = -h v u (-n))
    (hW : ∀ κ κ' k, faceW κ' κ k = faceW κ κ' k)
    (hJ : ∀ κ κ' k, faceJ κ' κ k = faceJ κ κ' k)
    (hn : ∀ κ κ' k, faceNormal κ' κ k = -faceNormal κ κ' k)
    (htrace : ∀ κ κ' k, uHOMinus κ' κ k = uHOPlus κ κ' k ∧ uHOPlus κ' κ k = uHOMinus κ κ' k)
    (κ κ' : ι) :
    dgAntidiffusiveFlux faceW faceJ faceNormal h uLO uHOMinus uHOPlus κ κ' =
      -dgAntidiffusiveFlux faceW faceJ faceNormal h uLO uHOMinus uHOPlus κ' κ := by
  rw [dgAntidiffusiveFlux_apply, dgAntidiffusiveFlux_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hW κ κ' k, hJ κ κ' k, inducedNormal_neg hW hJ hn κ κ', hn κ κ' k,
    (htrace κ κ' k).1, (htrace κ κ' k).2,
    hcons (uLO κ) (uLO κ') (inducedNormal (faceW κ κ') (faceJ κ κ') (faceNormal κ κ')),
    hcons (uHOMinus κ κ' k) (uHOPlus κ κ' k) (faceNormal κ κ' k)]
  module

/-- Antidiffusive flux decomposition for the cell-averaged DG scheme paired with the induced
straight-sided LO FV scheme (`eq:AD_fluxes_DGM`). -/
theorem dgCellAvg_isAntidiffusiveDecomp [Fintype Q] {cellVol : ι → ℝ} {dt : ℝ}
    {stencil : ι → Finset ι} {faceW faceJ : ι → ι → Q → ℝ}
    {faceNormal : ι → ι → Q → (Fin d → ℝ)} {h : E → E → (Fin d → ℝ) → E}
    {uPrev uLONext uHOAvgNext uLOStage : ι → E} {uHOMinus uHOPlus : ι → ι → Q → E}
    (hHO : hoEulerStep cellVol dt uPrev uHOAvgNext
      (dgCellAvgResidual stencil faceW faceJ faceNormal h uHOMinus uHOPlus))
    (hLO : loEulerStep cellVol dt uPrev uLONext
      (fvLOResidual stencil
        (fun κ κ' ↦ inducedFaceMeasure (faceW κ κ') (faceJ κ κ'))
        (fun κ κ' ↦ inducedNormal (faceW κ κ') (faceJ κ κ') (faceNormal κ κ'))
        h uLOStage))
    (hcons : ∀ u v n, h u v n = -h v u (-n))
    (hW : ∀ κ κ' k, faceW κ' κ k = faceW κ κ' k)
    (hJ : ∀ κ κ' k, faceJ κ' κ k = faceJ κ κ' k)
    (hn : ∀ κ κ' k, faceNormal κ' κ k = -faceNormal κ κ' k)
    (htrace : ∀ κ κ' k, uHOMinus κ' κ k = uHOPlus κ κ' k ∧ uHOPlus κ' κ k = uHOMinus κ κ' k) :
    IsAntidiffusiveDecomp cellVol dt stencil uLONext uHOAvgNext
      (dgAntidiffusiveFlux faceW faceJ faceNormal h uLOStage uHOMinus uHOPlus) := by
  refine isAntidiffusiveDecomp_of_residuals hHO hLO (fun κ ↦ ?_)
    (dgAntidiffusiveFlux_skew hcons hW hJ hn htrace)
  rw [fvLOResidual_apply, dgCellAvgResidual_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun κ' _ ↦ ?_
  rw [dgAntidiffusiveFlux_apply, inducedFaceMeasure_def]
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]

/-- Invariant domain preservation for the limited DG cell-average update. -/
theorem dgCellAvg_limitedUpdate_mem_domain [Fintype Q] {D : Set E} (hD : Convex ℝ D)
    {cellVol : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {faceW faceJ : ι → ι → Q → ℝ} {faceNormal : ι → ι → Q → (Fin d → ℝ)}
    {h : E → E → (Fin d → ℝ) → E} {uLONext uLOStage : ι → E}
    {uHOMinus uHOPlus : ι → ι → Q → E} {k : ι → ι → ℝ} {κ : ι}
    (hne : (stencil κ).Nonempty) (huLO : uLONext κ ∈ D)
    (htent : ∀ κ' ∈ stencil κ,
      tentativeContribution cellVol dt uLONext
        (dgAntidiffusiveFlux faceW faceJ faceNormal h uLOStage uHOMinus uHOPlus) k κ κ' ∈ D) :
    limitedUpdate cellVol dt stencil uLONext
      (dgAntidiffusiveFlux faceW faceJ faceNormal h uLOStage uHOMinus uHOPlus)
      (safeSymmetricCoeff stencil k) κ ∈ D :=
  limitedUpdate_safeSymmetricCoeff_mem_domain hD hne huLO htent

/-- Global conservation of the limited DG cell-average update with symmetric limiting
coefficients `l κ κ' = l κ' κ`. -/
theorem dgCellAvg_global_conservation [Fintype ι] [Fintype Q] {cellVol : ι → ℝ} {dt : ℝ}
    {stencil : ι → Finset ι} {faceW faceJ : ι → ι → Q → ℝ}
    {faceNormal : ι → ι → Q → (Fin d → ℝ)} {h : E → E → (Fin d → ℝ) → E}
    (uLONext : ι → E) {uLOStage : ι → E} {uHOMinus uHOPlus : ι → ι → Q → E}
    {l : ι → ι → ℝ} (hm : ∀ κ, cellVol κ ≠ 0)
    (hstencil : ∀ κ κ', κ' ∈ stencil κ ↔ κ ∈ stencil κ')
    (hcons : ∀ u v n, h u v n = -h v u (-n))
    (hW : ∀ κ κ' k, faceW κ' κ k = faceW κ κ' k)
    (hJ : ∀ κ κ' k, faceJ κ' κ k = faceJ κ κ' k)
    (hn : ∀ κ κ' k, faceNormal κ' κ k = -faceNormal κ κ' k)
    (htrace : ∀ κ κ' k, uHOMinus κ' κ k = uHOPlus κ κ' k ∧ uHOPlus κ' κ k = uHOMinus κ κ' k)
    (hl : ∀ κ κ', l κ κ' = l κ' κ) :
    ∑ κ : ι, cellVol κ • limitedUpdate cellVol dt stencil uLONext
        (dgAntidiffusiveFlux faceW faceJ faceNormal h uLOStage uHOMinus uHOPlus) l κ =
      ∑ κ : ι, cellVol κ • uLONext κ :=
  sum_mass_smul_limitedUpdate_eq uLONext hm hstencil
    (dgAntidiffusiveFlux_skew hcons hW hJ hn htrace) hl

end DiscontinuousGalerkinSchemes

/-! ### Section 4.3: 2D Tensor-Product GLL DGSEM, Graph Viscosity & Zhang–Shu Limiter -/

section DGSEM2D

section GraphViscosity

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Averaged contravariant metric vector `n_κ^{(i,k)j}` along `ξ₁` (`sec:DGSEM_IDP_limiter`). -/
noncomputable def dgsemAvgMetric1 {p : ℕ}
    (metric1 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ))
    (i k j : Fin (p + 1)) : Fin 2 → ℝ :=
  (1 / 2 : ℝ) • (metric1 i j + metric1 k j)

/-- Evaluation formula for `dgsemAvgMetric1`. -/
@[simp, grind =]
lemma dgsemAvgMetric1_apply {p : ℕ} (metric1 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ))
    (i k j : Fin (p + 1)) :
    dgsemAvgMetric1 metric1 i k j = (1 / 2 : ℝ) • (metric1 i j + metric1 k j) := rfl

/-- Symmetry of `dgsemAvgMetric1` in `(i, k)`. -/
theorem dgsemAvgMetric1_symm {p : ℕ} (metric1 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ))
    (i k j : Fin (p + 1)) :
    dgsemAvgMetric1 metric1 i k j = dgsemAvgMetric1 metric1 k i j := by
  rw [dgsemAvgMetric1_apply, dgsemAvgMetric1_apply, add_comm]

/-- Averaged contravariant metric vector `n_κ^{i(j,k)}` along `ξ₂` (`sec:DGSEM_IDP_limiter`). -/
noncomputable def dgsemAvgMetric2 {p : ℕ}
    (metric2 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ))
    (i j k : Fin (p + 1)) : Fin 2 → ℝ :=
  (1 / 2 : ℝ) • (metric2 i j + metric2 i k)

/-- Evaluation formula for `dgsemAvgMetric2`. -/
@[simp, grind =]
lemma dgsemAvgMetric2_apply {p : ℕ} (metric2 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ))
    (i j k : Fin (p + 1)) :
    dgsemAvgMetric2 metric2 i j k = (1 / 2 : ℝ) • (metric2 i j + metric2 i k) := rfl

/-- Symmetry of `dgsemAvgMetric2` in `(j, k)`. -/
theorem dgsemAvgMetric2_symm {p : ℕ} (metric2 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ))
    (i j k : Fin (p + 1)) :
    dgsemAvgMetric2 metric2 i j k = dgsemAvgMetric2 metric2 i k j := by
  rw [dgsemAvgMetric2_apply, dgsemAvgMetric2_apply, add_comm]

/-- Graph viscosity stabilization operator `V_κ^{n_{ij}}` for 2D LO DGSEM
(`eqn:fully-discr_LO_DG`), using the Euclidean `L²` norm `‖WithLp.toLp 2 ·‖` of the averaged
contravariant metric vectors. -/
noncomputable def dgsemGraphViscosity (p : ℕ) (dκ : ℝ)
    (metric1 metric2 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ))
    (U : Fin (p + 1) → Fin (p + 1) → E) (i j : Fin (p + 1)) : E :=
  (dκ * gllRefWeights p i * gllRefWeights p j) •
    ∑ k : Fin (p + 1),
      ((gllRefWeights p k / 2 * ‖WithLp.toLp 2 (dgsemAvgMetric1 metric1 i k j)‖) •
          (U i j - U k j) +
        (gllRefWeights p k / 2 * ‖WithLp.toLp 2 (dgsemAvgMetric2 metric2 i j k)‖) •
          (U i j - U i k))

/-- Evaluation formula for `dgsemGraphViscosity`. -/
@[simp, grind =]
lemma dgsemGraphViscosity_apply (p : ℕ) (dκ : ℝ)
    (metric1 metric2 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ))
    (U : Fin (p + 1) → Fin (p + 1) → E) (i j : Fin (p + 1)) :
    dgsemGraphViscosity p dκ metric1 metric2 U i j =
      (dκ * gllRefWeights p i * gllRefWeights p j) •
        ∑ k : Fin (p + 1),
          ((gllRefWeights p k / 2 * ‖WithLp.toLp 2 (dgsemAvgMetric1 metric1 i k j)‖) •
              (U i j - U k j) +
            (gllRefWeights p k / 2 * ‖WithLp.toLp 2 (dgsemAvgMetric2 metric2 i j k)‖) •
              (U i j - U i k)) := rfl

private lemma sum_symm_smul_sub_eq_zero {N : ℕ} {w : Fin N → Fin N → ℝ}
    (hw : ∀ a b, w a b = w b a) (v : Fin N → E) :
    ∑ a : Fin N, ∑ b : Fin N, w a b • (v a - v b) = 0 := by
  have hswap :
      (∑ a : Fin N, ∑ b : Fin N, w a b • (v a - v b)) =
        -(∑ a : Fin N, ∑ b : Fin N, w a b • (v a - v b)) := by
    calc
      ∑ a : Fin N, ∑ b : Fin N, w a b • (v a - v b)
          = ∑ b : Fin N, ∑ a : Fin N, w a b • (v a - v b) := Finset.sum_comm
      _ = ∑ b : Fin N, ∑ a : Fin N, -(w b a • (v b - v a)) :=
            Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
              rw [hw a b, ← smul_neg, neg_sub]
      _ = -(∑ b : Fin N, ∑ a : Fin N, w b a • (v b - v a)) := by
            simp [Finset.sum_neg_distrib]
  have h2 : (2 : ℝ) • (∑ a : Fin N, ∑ b : Fin N, w a b • (v a - v b)) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hswap
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Graph viscosity conservation (cancellation)**: summing `dgsemGraphViscosity` over all 2D GLL
nodes `(i, j)` yields `0`, so adding graph viscosity preserves the cell-average balance. -/
theorem sum_dgsemGraphViscosity_eq_zero (p : ℕ) (dκ : ℝ)
    (metric1 metric2 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ))
    (U : Fin (p + 1) → Fin (p + 1) → E) :
    ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), dgsemGraphViscosity p dκ metric1 metric2 U i j = 0 := by
  simp_rw [dgsemGraphViscosity_apply, Finset.sum_add_distrib, smul_add, Finset.sum_add_distrib]
  let n1 : Fin (p + 1) → Fin (p + 1) → Fin (p + 1) → ℝ :=
    fun i k j ↦ ‖WithLp.toLp 2 (dgsemAvgMetric1 metric1 i k j)‖
  let n2 : Fin (p + 1) → Fin (p + 1) → Fin (p + 1) → ℝ :=
    fun i j k ↦ ‖WithLp.toLp 2 (dgsemAvgMetric2 metric2 i j k)‖
  have h1 :
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        (dκ * gllRefWeights p i * gllRefWeights p j) •
          ∑ k : Fin (p + 1), (gllRefWeights p k / 2 * n1 i k j) • (U i j - U k j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hrew :
        ∑ i : Fin (p + 1), (dκ * gllRefWeights p i * gllRefWeights p j) •
            ∑ k : Fin (p + 1), (gllRefWeights p k / 2 * n1 i k j) • (U i j - U k j) =
          ∑ i : Fin (p + 1), ∑ k : Fin (p + 1),
            ((dκ * gllRefWeights p j / 2) *
              (gllRefWeights p i * gllRefWeights p k) * n1 i k j) • (U i j - U k j) :=
      Finset.sum_congr rfl fun i _ ↦ (Finset.smul_sum ..).trans <|
        Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]; congr 1; ring
    rw [hrew]
    exact sum_symm_smul_sub_eq_zero
      (fun a b ↦ by simp only [n1]; rw [mul_comm (gllRefWeights p a), dgsemAvgMetric1_symm])
      (fun a ↦ U a j)
  have h2 :
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        (dκ * gllRefWeights p i * gllRefWeights p j) •
          ∑ k : Fin (p + 1), (gllRefWeights p k / 2 * n2 i j k) • (U i j - U i k) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hrew :
        ∑ j : Fin (p + 1), (dκ * gllRefWeights p i * gllRefWeights p j) •
            ∑ k : Fin (p + 1), (gllRefWeights p k / 2 * n2 i j k) • (U i j - U i k) =
          ∑ j : Fin (p + 1), ∑ k : Fin (p + 1),
            ((dκ * gllRefWeights p i / 2) *
              (gllRefWeights p j * gllRefWeights p k) * n2 i j k) • (U i j - U i k) :=
      Finset.sum_congr rfl fun j _ ↦ (Finset.smul_sum ..).trans <|
        Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]; congr 1; ring
    rw [hrew]
    exact sum_symm_smul_sub_eq_zero
      (fun a b ↦ by simp only [n2]; rw [mul_comm (gllRefWeights p a), dgsemAvgMetric2_symm])
      (fun a ↦ U i a)
  rw [h1, h2, add_zero]

end GraphViscosity

section SBPVolumeAndSurfaceReduction

/-- Normal-projected two-point volume flux `h_ec(u, v, n) = ∑ l : Fin 2, n l • Fnum l u v`
(`eq:semi-discr_DGSEM-res`). -/
def dgsemNormalECFlux {m : ℕ} (Fnum : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (u v : Fin m → ℝ) (n : Fin 2 → ℝ) : Fin m → ℝ :=
  ∑ l : Fin 2, n l • Fnum l u v

/-- Evaluation formula for `dgsemNormalECFlux`. -/
@[simp, grind =]
lemma dgsemNormalECFlux_apply {m : ℕ} (Fnum : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (u v : Fin m → ℝ) (n : Fin 2 → ℝ) :
    dgsemNormalECFlux Fnum u v n = ∑ l : Fin 2, n l • Fnum l u v := rfl

/-- Tensor-product metric array `Ja` for `CurvilinearTensor` induced by `(metric1, metric2)`. -/
def dgsemMetricTensor {p : ℕ} (metric1 metric2 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ)) :
    Fin 2 → Fin 2 → (Fin 2 → Fin (p + 1)) → ℝ :=
  fun α l idx ↦ if α = 0 then metric1 (idx 0) (idx 1) l else metric2 (idx 0) (idx 1) l

/-- Evaluation formula for `dgsemMetricTensor`. -/
@[simp, grind =]
lemma dgsemMetricTensor_apply {p : ℕ} (metric1 metric2 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ))
    (α l : Fin 2) (idx : Fin 2 → Fin (p + 1)) :
    dgsemMetricTensor metric1 metric2 α l idx =
      if α = 0 then metric1 (idx 0) (idx 1) l else metric2 (idx 0) (idx 1) l := rfl

/-- 2D GLL DGSEM split-form volume residual at node `(i, j)` (`eq:semi-discr_DGSEM-res`). -/
noncomputable def dgsemVolumeResidual {m : ℕ} (p : ℕ)
    (metric1 metric2 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ))
    (Fnum : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (U : Fin (p + 1) → Fin (p + 1) → (Fin m → ℝ)) (i j : Fin (p + 1)) : Fin m → ℝ :=
  (2 * gllRefWeights p i * gllRefWeights p j) •
    ((∑ k : Fin (p + 1),
        gllDiffMatrix p i k • dgsemNormalECFlux Fnum (U i j) (U k j)
          (dgsemAvgMetric1 metric1 i k j)) +
      (∑ k : Fin (p + 1),
        gllDiffMatrix p j k • dgsemNormalECFlux Fnum (U i j) (U i k)
          (dgsemAvgMetric2 metric2 i j k)))

/-- Evaluation formula for `dgsemVolumeResidual`. -/
@[simp, grind =]
lemma dgsemVolumeResidual_apply {m : ℕ} (p : ℕ)
    (metric1 metric2 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ))
    (Fnum : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (U : Fin (p + 1) → Fin (p + 1) → (Fin m → ℝ)) (i j : Fin (p + 1)) :
    dgsemVolumeResidual p metric1 metric2 Fnum U i j =
      (2 * gllRefWeights p i * gllRefWeights p j) •
        ((∑ k : Fin (p + 1),
            gllDiffMatrix p i k • dgsemNormalECFlux Fnum (U i j) (U k j)
              (dgsemAvgMetric1 metric1 i k j)) +
          (∑ k : Fin (p + 1),
            gllDiffMatrix p j k • dgsemNormalECFlux Fnum (U i j) (U i k)
              (dgsemAvgMetric2 metric2 i j k))) := rfl

/-- Exact bridge between `dgsemVolumeResidual` and `CurvilinearTensor.curvilinearFluxDiff` on
`Fin 2 → Fin (p + 1)`. -/
theorem dgsemVolumeResidual_eq_tensorWeight_mul_curvilinearFluxDiff {m : ℕ} (p : ℕ)
    (metric1 metric2 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ))
    (Fnum : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (U : Fin (p + 1) → Fin (p + 1) → (Fin m → ℝ)) (i j : Fin (p + 1)) (c : Fin m) :
    dgsemVolumeResidual p metric1 metric2 Fnum U i j c =
      tensorWeight (gllRefWeights p) ![i, j] *
        curvilinearFluxDiff (gllDiffMatrix p) (dgsemMetricTensor metric1 metric2) Fnum
          (fun idx ↦ U (idx 0) (idx 1)) ![i, j] c := by
  have hupd0 : ∀ k : Fin (p + 1),
      Function.update (![i, j] : Fin 2 → Fin (p + 1)) 0 k = ![k, j] := fun k ↦ by
    ext α; fin_cases α <;> simp
  have hupd1 : ∀ k : Fin (p + 1),
      Function.update (![i, j] : Fin 2 → Fin (p + 1)) 1 k = ![i, k] := fun k ↦ by
    ext α; fin_cases α <;> simp
  rw [dgsemVolumeResidual_apply, tensorWeight_apply, curvilinearFluxDiff_apply,
    Fin.prod_univ_two, Fin.sum_univ_two,
    curvilinearFluxDiffDir_apply, curvilinearFluxDiffDir_apply]
  simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, dgsemNormalECFlux_apply,
    dgsemAvgMetric1_apply, dgsemAvgMetric2_apply, dgsemMetricTensor_apply,
    hupd0, hupd1, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    ↓reduceIte, one_ne_zero]
  have hS1 :
      ∑ k : Fin (p + 1), gllDiffMatrix p i k *
          ∑ l : Fin 2, 1 / 2 * (metric1 i j l + metric1 k j l) * Fnum l (U i j) (U k j) c =
        ∑ k : Fin (p + 1), gllDiffMatrix p i k *
          ∑ l : Fin 2, (metric1 i j l + metric1 k j l) / 2 * Fnum l (U i j) (U k j) c :=
    Finset.sum_congr rfl fun k _ ↦ by
      congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hS2 :
      ∑ k : Fin (p + 1), gllDiffMatrix p j k *
          ∑ l : Fin 2, 1 / 2 * (metric2 i j l + metric2 i k l) * Fnum l (U i j) (U i k) c =
        ∑ k : Fin (p + 1), gllDiffMatrix p j k *
          ∑ l : Fin 2, (metric2 i j l + metric2 i k l) / 2 * Fnum l (U i j) (U i k) c :=
    Finset.sum_congr rfl fun k _ ↦ by
      congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hS1, hS2]
  ring

/-- **Free-stream preservation of 2D DGSEM volume residual** (`sec:DGSEM_IDP_limiter`): under
Kopriva's discrete metric identities
`SatisfiesMetricIdentities (gllDiffMatrix p) (dgsemMetricTensor metric1 metric2)` and consistent
`Fnum`, `dgsemVolumeResidual` vanishes on every uniform state `fun _ _ ↦ u₀` with `u₀ ∈ Ω`. -/
theorem dgsemVolumeResidual_const_eq_zero {m p : ℕ}
    {metric1 metric2 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ)}
    {Ω : Set (Fin m → ℝ)} {f : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ)}
    {Fnum : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} {u₀ : Fin m → ℝ}
    (hcons : ∀ l, IsConsistentFlux Ω (f l) (Fnum l)) (hu₀ : u₀ ∈ Ω)
    (hmetric : SatisfiesMetricIdentities (gllDiffMatrix p) (dgsemMetricTensor metric1 metric2))
    (i j : Fin (p + 1)) :
    dgsemVolumeResidual p metric1 metric2 Fnum (fun _ _ ↦ u₀) i j = 0 := by
  ext c
  rw [dgsemVolumeResidual_eq_tensorWeight_mul_curvilinearFluxDiff, Pi.zero_apply]
  have hzero :=
    curvilinearFluxDiff_const_eq_zero (q₀ := u₀) hcons hu₀ (sum_gllDiffMatrix_row p) hmetric
  rw [hzero, Pi.zero_apply, Pi.zero_apply, mul_zero]

/-- Physical normal flux `f(u) · n = ∑ l : Fin 2, n l • f l u` in 2D. -/
def dgsemNormalPhysFlux {m : ℕ} (f : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ))
    (u : Fin m → ℝ) (n : Fin 2 → ℝ) : Fin m → ℝ :=
  ∑ l : Fin 2, n l • f l u

/-- Evaluation formula for `dgsemNormalPhysFlux`. -/
@[simp, grind =]
lemma dgsemNormalPhysFlux_apply {m : ℕ} (f : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ))
    (u : Fin m → ℝ) (n : Fin 2 → ℝ) :
    dgsemNormalPhysFlux f u n = ∑ l : Fin 2, n l • f l u := rfl

/-- Mapping each of the 4 reference faces (`0`: West `ξ₁=-1`, `1`: East `ξ₁=+1`, `2`: South
`ξ₂=-1`, `3`: North `ξ₂=+1`) and 1D GLL node `k` to its 2D element node `(i, j)`. -/
def dgsemFaceNode (p : ℕ) (face : Fin 4) (k : Fin (p + 1)) : Fin (p + 1) × Fin (p + 1) :=
  match face with
  | ⟨0, _⟩ => (0, k) | ⟨1, _⟩ => (Fin.last p, k)
  | ⟨2, _⟩ => (k, 0) | ⟨3, _⟩ => (k, Fin.last p)

/-- Outward scaled face normal `J_e^k n_e^k` on each of the 4 faces of `[-1, 1]²`. -/
def dgsemFaceScaledNormal {p : ℕ} (metric1 metric2 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ))
    (face : Fin 4) (k : Fin (p + 1)) : Fin 2 → ℝ :=
  match face with
  | ⟨0, _⟩ => -metric1 0 k | ⟨1, _⟩ => metric1 (Fin.last p) k
  | ⟨2, _⟩ => -metric2 k 0 | ⟨3, _⟩ => metric2 k (Fin.last p)

/-- **SBP volume-to-boundary reduction for 2D GLL DGSEM** (`eq:semi-discr_DGSEM-res`):
for `1 ≤ p`, using `gll_sbp_identity` and consistent symmetric two-point fluxes `Fnum`, summing
`dgsemVolumeResidual` over all `(i, j)` collapses identically to the sum of physical normal
fluxes `ω_p^k • f(U_face) · (J_e^k n_e^k)` over all 4 element faces. -/
theorem sum_dgsemVolumeResidual_eq_boundaryPhysFlux {m p : ℕ} (hp : 1 ≤ p)
    {metric1 metric2 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ)}
    {Ω : Set (Fin m → ℝ)} {f : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ)}
    {Fnum : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {U : Fin (p + 1) → Fin (p + 1) → (Fin m → ℝ)}
    (hcons : ∀ l, IsConsistentFlux Ω (f l) (Fnum l))
    (hsym : ∀ l, IsSymmetricFlux Ω (Fnum l)) (hU : ∀ i j, U i j ∈ Ω) :
    ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), dgsemVolumeResidual p metric1 metric2 Fnum U i j =
      ∑ face : Fin 4, ∑ k : Fin (p + 1),
        gllRefWeights p k •
          dgsemNormalPhysFlux f
            (U (dgsemFaceNode p face k).1 (dgsemFaceNode p face k).2)
            (dgsemFaceScaledNormal metric1 metric2 face k) := by
  have hN : 2 ≤ p + 1 := by omega
  have h0_ne_last : (0 : Fin (p + 1)) ≠ Fin.last p := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  let b : Fin (p + 1) → ℝ := fun s ↦ sbpBoundaryOp (p + 1) s s
  have hsbp_diag :
      stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) +
          (stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p))ᵀ =
        Matrix.diagonal b := by
    rw [gll_sbp_identity hp, sbpBoundaryOp_eq_diagonal hN]
    ext r s; simp [b, sbpBoundaryOp_apply_of_two_le hN, Matrix.diagonal_apply]
  have hsum_b : ∀ g : Fin (p + 1) → ℝ,
      ∑ s : Fin (p + 1), b s * g s = g (Fin.last p) - g 0 := fun g ↦ by
    rw [Finset.sum_eq_add (0 : Fin (p + 1)) (Fin.last p) h0_ne_last]
    · rw [show b 0 = -1 from sbpBoundaryOp_apply_zero_zero hN,
        show b (Fin.last p) = 1 from sbpBoundaryOp_apply_last_last hN]; ring
    · intro s _ ⟨hs0, hsl⟩
      have hs0' : 0 < s.1 := Nat.pos_of_ne_zero fun h ↦ hs0 (Fin.ext h)
      have hsl' : s.1 < p := lt_of_le_of_ne (Nat.lt_succ_iff.mp s.2) fun h ↦ hsl (Fin.ext h)
      rw [show b s = 0 from sbpBoundaryOp_apply_interior hN hs0' (by omega), zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  ext c; simp only [Finset.sum_apply]
  have heq :
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), dgsemVolumeResidual p metric1 metric2 Fnum U i j c =
        ∑ idx : Fin 2 → Fin (p + 1),
          tensorWeight (gllRefWeights p) idx *
            curvilinearFluxDiff (gllDiffMatrix p) (dgsemMetricTensor metric1 metric2) Fnum
              (fun idx ↦ U (idx 0) (idx 1)) idx c := by
    have hpair := Fintype.sum_equiv (finTwoArrowEquiv (Fin (p + 1)))
      (fun idx : Fin 2 → Fin (p + 1) ↦
        tensorWeight (gllRefWeights p) idx *
          curvilinearFluxDiff (gllDiffMatrix p) (dgsemMetricTensor metric1 metric2) Fnum
            (fun idx ↦ U (idx 0) (idx 1)) idx c)
      (fun ij : Fin (p + 1) × Fin (p + 1) ↦
        tensorWeight (gllRefWeights p) ![ij.1, ij.2] *
          curvilinearFluxDiff (gllDiffMatrix p) (dgsemMetricTensor metric1 metric2) Fnum
            (fun idx ↦ U (idx 0) (idx 1)) ![ij.1, ij.2] c)
      fun idx ↦ by
        have hidx : ![idx 0, idx 1] = idx := by ext α; fin_cases α <;> rfl
        simp [finTwoArrowEquiv, hidx]
    rw [hpair, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      dgsemVolumeResidual_eq_tensorWeight_mul_curvilinearFluxDiff p metric1 metric2 Fnum U i j c
  rw [heq, tensorInner_one_curvilinearFluxDiff hsbp_diag hcons hsym (fun idx ↦ hU _ _) c,
    Fin.sum_univ_two]
  have hα0 :
      ∑ idx : Fin 2 → Fin (p + 1),
          (∏ β ∈ Finset.univ.erase (0 : Fin 2), gllRefWeights p (idx β)) * b (idx 0) *
            (∑ l : Fin 2, dgsemMetricTensor metric1 metric2 0 l idx *
              f l (U (idx 0) (idx 1)) c) =
        ∑ k : Fin (p + 1), gllRefWeights p k *
          ((∑ l : Fin 2, metric1 (Fin.last p) k l * f l (U (Fin.last p) k) c) -
            (∑ l : Fin 2, metric1 0 k l * f l (U 0 k) c)) := by
    rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin (p + 1))) _
      (fun ij : Fin (p + 1) × Fin (p + 1) ↦ gllRefWeights p ij.2 * b ij.1 *
        ∑ l : Fin 2, metric1 ij.1 ij.2 l * f l (U ij.1 ij.2) c) (fun idx ↦ by
        have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
        simp [finTwoArrowEquiv, herase, dgsemMetricTensor_apply]),
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hsum_b (fun i ↦ ∑ l : Fin 2, metric1 i k l * f l (U i k) c), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hα1 :
      ∑ idx : Fin 2 → Fin (p + 1),
          (∏ β ∈ Finset.univ.erase (1 : Fin 2), gllRefWeights p (idx β)) * b (idx 1) *
            (∑ l : Fin 2, dgsemMetricTensor metric1 metric2 1 l idx *
              f l (U (idx 0) (idx 1)) c) =
        ∑ k : Fin (p + 1), gllRefWeights p k *
          ((∑ l : Fin 2, metric2 k (Fin.last p) l * f l (U k (Fin.last p)) c) -
            (∑ l : Fin 2, metric2 k 0 l * f l (U k 0) c)) := by
    rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin (p + 1))) _
      (fun ij : Fin (p + 1) × Fin (p + 1) ↦ gllRefWeights p ij.1 * b ij.2 *
        ∑ l : Fin 2, metric2 ij.1 ij.2 l * f l (U ij.1 ij.2) c) (fun idx ↦ by
        have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
        simp [finTwoArrowEquiv, herase, dgsemMetricTensor_apply]),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hsum_b (fun j ↦ ∑ l : Fin 2, metric2 k j l * f l (U k j) c), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hα0, hα1, Fin.sum_univ_four]
  simp only [dgsemFaceNode, dgsemFaceScaledNormal, dgsemNormalPhysFlux_apply,
    Pi.smul_apply, Pi.neg_apply, Finset.sum_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
  have hdiff : ∀ (A B : Fin (p + 1) → ℝ),
      ∑ k : Fin (p + 1), gllRefWeights p k * (A k - B k) =
        (∑ k : Fin (p + 1), gllRefWeights p k * -B k) +
          ∑ k : Fin (p + 1), gllRefWeights p k * A k := fun A B ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiff, hdiff]
  ring

/-- Surface-penalty term of the 2D GLL DGSEM residual (`eq:semi-discr_DGSEM-res`), encoding
`φ^{ij}(x_e^k) = δ_{(i,j), dgsemFaceNode p e k}`. -/
noncomputable def dgsemSurfacePenalty {m : ℕ} (p : ℕ)
    (metric1 metric2 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ))
    (f : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ))
    (faceJ : Fin 4 → Fin (p + 1) → ℝ) (faceNormal : Fin 4 → Fin (p + 1) → (Fin 2 → ℝ))
    (hSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin 2 → ℝ) → (Fin m → ℝ))
    (U : Fin (p + 1) → Fin (p + 1) → (Fin m → ℝ))
    (uPlus : Fin 4 → Fin (p + 1) → (Fin m → ℝ)) (i j : Fin (p + 1)) : Fin m → ℝ :=
  ∑ face : Fin 4, ∑ k : Fin (p + 1),
    if (i, j) = dgsemFaceNode p face k then
      gllRefWeights p k •
        (faceJ face k • hSurf (U i j) (uPlus face k) (faceNormal face k) -
          dgsemNormalPhysFlux f (U i j) (dgsemFaceScaledNormal metric1 metric2 face k))
    else 0

/-- High-order 2D GLL DGSEM space residual `R_{κ,HO}^{n_{ij}}` (`eq:semi-discr_DGSEM-res`). -/
noncomputable def dgsemHOResidual {m : ℕ} (p : ℕ)
    (metric1 metric2 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ))
    (f : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ))
    (Fnum : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (faceJ : Fin 4 → Fin (p + 1) → ℝ) (faceNormal : Fin 4 → Fin (p + 1) → (Fin 2 → ℝ))
    (hSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin 2 → ℝ) → (Fin m → ℝ))
    (U : Fin (p + 1) → Fin (p + 1) → (Fin m → ℝ))
    (uPlus : Fin 4 → Fin (p + 1) → (Fin m → ℝ)) (i j : Fin (p + 1)) : Fin m → ℝ :=
  dgsemVolumeResidual p metric1 metric2 Fnum U i j +
    dgsemSurfacePenalty p metric1 metric2 f faceJ faceNormal hSurf U uPlus i j

/-- Full low-order 2D GLL DGSEM space residual `R_{κ,HO}^{n_{ij}} + V_κ^{n_{ij}}`
(`eqn:fully-discr_LO_DG`). -/
noncomputable def dgsemLOResidual {m : ℕ} (p : ℕ) (dκ : ℝ)
    (metric1 metric2 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ))
    (f : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ))
    (Fnum : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (faceJ : Fin 4 → Fin (p + 1) → ℝ) (faceNormal : Fin 4 → Fin (p + 1) → (Fin 2 → ℝ))
    (hSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin 2 → ℝ) → (Fin m → ℝ))
    (U : Fin (p + 1) → Fin (p + 1) → (Fin m → ℝ))
    (uPlus : Fin 4 → Fin (p + 1) → (Fin m → ℝ)) (i j : Fin (p + 1)) : Fin m → ℝ :=
  dgsemHOResidual p metric1 metric2 f Fnum faceJ faceNormal hSurf U uPlus i j +
    dgsemGraphViscosity p dκ metric1 metric2 U i j

/-- **Exact SBP cancellation of the 2D HO DGSEM residual**: summing `dgsemHOResidual` over all
`(i, j)` cancels the volume residual against the boundary physical-flux penalty, leaving purely
the surface numerical flux sum over all 4 element faces (`eq:AD_fluxes_DGSEM`). -/
theorem sum_dgsemHOResidual_eq_surfaceFlux {m p : ℕ} (hp : 1 ≤ p)
    {metric1 metric2 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ)}
    {Ω : Set (Fin m → ℝ)} {f : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ)}
    {Fnum : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (faceJ : Fin 4 → Fin (p + 1) → ℝ) (faceNormal : Fin 4 → Fin (p + 1) → (Fin 2 → ℝ))
    (hSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin 2 → ℝ) → (Fin m → ℝ))
    {U : Fin (p + 1) → Fin (p + 1) → (Fin m → ℝ)}
    (uPlus : Fin 4 → Fin (p + 1) → (Fin m → ℝ))
    (hcons : ∀ l, IsConsistentFlux Ω (f l) (Fnum l))
    (hsym : ∀ l, IsSymmetricFlux Ω (Fnum l)) (hU : ∀ i j, U i j ∈ Ω) :
    ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        dgsemHOResidual p metric1 metric2 f Fnum faceJ faceNormal hSurf U uPlus i j =
      ∑ face : Fin 4, ∑ k : Fin (p + 1),
        (gllRefWeights p k * faceJ face k) •
          hSurf (U (dgsemFaceNode p face k).1 (dgsemFaceNode p face k).2)
            (uPlus face k) (faceNormal face k) := by
  simp_rw [dgsemHOResidual, Finset.sum_add_distrib]
  rw [sum_dgsemVolumeResidual_eq_boundaryPhysFlux hp hcons hsym hU]
  have hsurf :
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          dgsemSurfacePenalty p metric1 metric2 f faceJ faceNormal hSurf U uPlus i j =
        (∑ face : Fin 4, ∑ k : Fin (p + 1),
            (gllRefWeights p k * faceJ face k) •
              hSurf (U (dgsemFaceNode p face k).1 (dgsemFaceNode p face k).2)
                (uPlus face k) (faceNormal face k)) -
          ∑ face : Fin 4, ∑ k : Fin (p + 1),
            gllRefWeights p k •
              dgsemNormalPhysFlux f
                (U (dgsemFaceNode p face k).1 (dgsemFaceNode p face k).2)
                (dgsemFaceScaledNormal metric1 metric2 face k) := by
    have hpair :
        ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            dgsemSurfacePenalty p metric1 metric2 f faceJ faceNormal hSurf U uPlus i j =
          ∑ ij : Fin (p + 1) × Fin (p + 1),
            dgsemSurfacePenalty p metric1 metric2 f faceJ faceNormal hSurf U uPlus ij.1 ij.2 :=
      (Fintype.sum_prod_type (fun ij : Fin (p + 1) × Fin (p + 1) ↦
        dgsemSurfacePenalty p metric1 metric2 f faceJ faceNormal hSurf U uPlus ij.1 ij.2)).symm
    rw [hpair]
    simp_rw [dgsemSurfacePenalty]
    rw [Finset.sum_comm]
    have hswap :
        ∑ face : Fin 4, ∑ ij : Fin (p + 1) × Fin (p + 1), ∑ k : Fin (p + 1),
            (if ij = dgsemFaceNode p face k then
              gllRefWeights p k •
                (faceJ face k • hSurf (U ij.1 ij.2) (uPlus face k) (faceNormal face k) -
                  dgsemNormalPhysFlux f (U ij.1 ij.2)
                    (dgsemFaceScaledNormal metric1 metric2 face k))
            else 0) =
          ∑ face : Fin 4, ∑ k : Fin (p + 1),
            gllRefWeights p k •
              (faceJ face k •
                  hSurf (U (dgsemFaceNode p face k).1 (dgsemFaceNode p face k).2)
                    (uPlus face k) (faceNormal face k) -
                dgsemNormalPhysFlux f
                  (U (dgsemFaceNode p face k).1 (dgsemFaceNode p face k).2)
                  (dgsemFaceScaledNormal metric1 metric2 face k)) := by
      refine Finset.sum_congr rfl fun face _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hswap]
    simp_rw [smul_sub, smul_smul, Finset.sum_sub_distrib]
  rw [hsurf]
  abel

/-- **Exact SBP + graph-viscosity reduction of the 2D LO DGSEM residual**: summing
`dgsemLOResidual` over all `(i, j)` cancels both the volume residual (via SBP) and the graph
viscosity (via `sum_dgsemGraphViscosity_eq_zero`), leaving purely the LO surface numerical flux
sum over all 4 element faces (`eqn:fully-discr_LO_DG`, `eq:AD_fluxes_DGSEM`). -/
theorem sum_dgsemLOResidual_eq_surfaceFlux {m p : ℕ} (hp : 1 ≤ p) (dκ : ℝ)
    {metric1 metric2 : Fin (p + 1) → Fin (p + 1) → (Fin 2 → ℝ)}
    {Ω : Set (Fin m → ℝ)} {f : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ)}
    {Fnum : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (faceJ : Fin 4 → Fin (p + 1) → ℝ) (faceNormal : Fin 4 → Fin (p + 1) → (Fin 2 → ℝ))
    (hSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin 2 → ℝ) → (Fin m → ℝ))
    {U : Fin (p + 1) → Fin (p + 1) → (Fin m → ℝ)}
    (uPlus : Fin 4 → Fin (p + 1) → (Fin m → ℝ))
    (hcons : ∀ l, IsConsistentFlux Ω (f l) (Fnum l))
    (hsym : ∀ l, IsSymmetricFlux Ω (Fnum l)) (hU : ∀ i j, U i j ∈ Ω) :
    ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        dgsemLOResidual p dκ metric1 metric2 f Fnum faceJ faceNormal hSurf U uPlus i j =
      ∑ face : Fin 4, ∑ k : Fin (p + 1),
        (gllRefWeights p k * faceJ face k) •
          hSurf (U (dgsemFaceNode p face k).1 (dgsemFaceNode p face k).2)
            (uPlus face k) (faceNormal face k) := by
  simp_rw [dgsemLOResidual, Finset.sum_add_distrib]
  rw [sum_dgsemHOResidual_eq_surfaceFlux hp faceJ faceNormal hSurf uPlus hcons hsym hU,
    sum_dgsemGraphViscosity_eq_zero, add_zero]

end SBPVolumeAndSurfaceReduction

section DGSEMAntidiffusiveAndLifting

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- 2D GLL nodal mass weight `M_κ^{n_{ij}} = ω_p^i ω_p^j J_κ^{n_{ij}}`
(`eqn:fully-discr_LO_DG`). -/
noncomputable def dgsemNodeMass (p : ℕ) (nodeJ : Fin (p + 1) × Fin (p + 1) → ℝ)
    (ij : Fin (p + 1) × Fin (p + 1)) : ℝ :=
  gllRefWeights p ij.1 * gllRefWeights p ij.2 * nodeJ ij

/-- Evaluation formula for `dgsemNodeMass`. -/
@[simp, grind =]
lemma dgsemNodeMass_apply (p : ℕ) (nodeJ : Fin (p + 1) × Fin (p + 1) → ℝ)
    (ij : Fin (p + 1) × Fin (p + 1)) :
    dgsemNodeMass p nodeJ ij = gllRefWeights p ij.1 * gllRefWeights p ij.2 * nodeJ ij := rfl

/-- 2D GLL weighted cell average `⟨U⟩_κ = |κ|⁻¹ • ∑ ij, M_κ^{ij} • U ij`. -/
noncomputable def dgsemCellAvg (p : ℕ) (cellVol : ℝ)
    (nodeJ : Fin (p + 1) × Fin (p + 1) → ℝ)
    (U : Fin (p + 1) × Fin (p + 1) → E) : E :=
  cellVol⁻¹ • ∑ ij : Fin (p + 1) × Fin (p + 1), dgsemNodeMass p nodeJ ij • U ij

/-- Evaluation formula for `dgsemCellAvg`. -/
@[simp, grind =]
lemma dgsemCellAvg_apply (p : ℕ) (cellVol : ℝ) (nodeJ : Fin (p + 1) × Fin (p + 1) → ℝ)
    (U : Fin (p + 1) × Fin (p + 1) → E) :
    dgsemCellAvg p cellVol nodeJ U =
      cellVol⁻¹ • ∑ ij : Fin (p + 1) × Fin (p + 1), dgsemNodeMass p nodeJ ij • U ij := rfl

/-- Scaling `dgsemCellAvg` by nonzero `cellVol` recovers the nodal mass-weighted sum. -/
theorem cellVol_smul_dgsemCellAvg {p : ℕ} {cellVol : ℝ} (hvol : cellVol ≠ 0)
    (nodeJ : Fin (p + 1) × Fin (p + 1) → ℝ) (U : Fin (p + 1) × Fin (p + 1) → E) :
    cellVol • dgsemCellAvg p cellVol nodeJ U =
      ∑ ij : Fin (p + 1) × Fin (p + 1), dgsemNodeMass p nodeJ ij • U ij := by
  rw [dgsemCellAvg_apply, smul_smul, mul_inv_cancel₀ hvol, one_smul]

/-- `dgsemCellAvg` preserves constant nodal fields whenever `∑ ij, M_κ^{ij} = cellVol ≠ 0`. -/
theorem dgsemCellAvg_const {p : ℕ} {cellVol : ℝ} {nodeJ : Fin (p + 1) × Fin (p + 1) → ℝ}
    (hsum : ∑ ij : Fin (p + 1) × Fin (p + 1), dgsemNodeMass p nodeJ ij = cellVol)
    (hvol : cellVol ≠ 0) (c : E) :
    dgsemCellAvg p cellVol nodeJ (fun _ ↦ c) = c := by
  rw [dgsemCellAvg_apply, ← Finset.sum_smul, hsum, smul_smul, inv_mul_cancel₀ hvol, one_smul]

/-- Summing nodal HO and LO DGSEM time-step equations expresses
`(|κ| / Δt) • (⟨u_HO^{n+1}⟩_κ - ⟨u_LO^{n+1}⟩_κ)` as the summed residual difference
(`eq:AD_fluxes_DGSEM`). -/
theorem dgsemCellAvg_ho_sub_lo_eq_sum_residual_diff {p : ℕ} {cellVol dt : ℝ}
    (hvol : cellVol ≠ 0) {nodeJ : Fin (p + 1) × Fin (p + 1) → ℝ}
    {UPrev ULO UHO resLO resHO : Fin (p + 1) × Fin (p + 1) → E}
    (hHO : hoEulerStep (dgsemNodeMass p nodeJ) dt UPrev UHO resHO)
    (hLO : loEulerStep (dgsemNodeMass p nodeJ) dt UPrev ULO resLO) :
    (cellVol / dt) • (dgsemCellAvg p cellVol nodeJ UHO - dgsemCellAvg p cellVol nodeJ ULO) =
      (∑ ij : Fin (p + 1) × Fin (p + 1), resLO ij) -
        ∑ ij : Fin (p + 1) × Fin (p + 1), resHO ij := by
  have hlhs :
      (cellVol / dt) • (dgsemCellAvg p cellVol nodeJ UHO - dgsemCellAvg p cellVol nodeJ ULO) =
        ∑ ij : Fin (p + 1) × Fin (p + 1),
          (dgsemNodeMass p nodeJ ij / dt) • (UHO ij - ULO ij) := by
    rw [div_eq_mul_inv, mul_comm, ← smul_smul, smul_sub,
      cellVol_smul_dgsemCellAvg hvol, cellVol_smul_dgsemCellAvg hvol,
      ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun ij _ ↦ by
      rw [← smul_sub, smul_smul, mul_comm dt⁻¹, ← div_eq_mul_inv]
  rw [hlhs, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ij _ ↦ ho_sub_lo_eq_residual_diff hHO hLO ij

/-- Element-to-element antidiffusive flux for the 2D DGSEM scheme (`eq:AD_fluxes_DGSEM-b`). -/
noncomputable def dgsemAntidiffusiveFlux {d : ℕ} (p : ℕ)
    (faceJ : ι → ι → Fin (p + 1) → ℝ) (faceNormal : ι → ι → Fin (p + 1) → (Fin d → ℝ))
    (h : E → E → (Fin d → ℝ) → E)
    (uLOMinus uLOPlus uHOMinus uHOPlus : ι → ι → Fin (p + 1) → E) (κ κ' : ι) : E :=
  ∑ k : Fin (p + 1), (gllRefWeights p k * faceJ κ κ' k) •
    (h (uLOMinus κ κ' k) (uLOPlus κ κ' k) (faceNormal κ κ' k) -
      h (uHOMinus κ κ' k) (uHOPlus κ κ' k) (faceNormal κ κ' k))

/-- Evaluation formula for `dgsemAntidiffusiveFlux`. -/
@[simp, grind =]
lemma dgsemAntidiffusiveFlux_apply {d : ℕ} (p : ℕ)
    (faceJ : ι → ι → Fin (p + 1) → ℝ) (faceNormal : ι → ι → Fin (p + 1) → (Fin d → ℝ))
    (h : E → E → (Fin d → ℝ) → E)
    (uLOMinus uLOPlus uHOMinus uHOPlus : ι → ι → Fin (p + 1) → E) (κ κ' : ι) :
    dgsemAntidiffusiveFlux p faceJ faceNormal h uLOMinus uLOPlus uHOMinus uHOPlus κ κ' =
      ∑ k : Fin (p + 1), (gllRefWeights p k * faceJ κ κ' k) •
        (h (uLOMinus κ κ' k) (uLOPlus κ κ' k) (faceNormal κ κ' k) -
          h (uHOMinus κ κ' k) (uHOPlus κ κ' k) (faceNormal κ κ' k)) := rfl

/-- Skew-symmetry of `dgsemAntidiffusiveFlux` from numerical flux conservation across shared
element interfaces (`eq:AD_fluxes_DGSEM-b`). -/
theorem dgsemAntidiffusiveFlux_skew {d : ℕ} (p : ℕ)
    {faceJ : ι → ι → Fin (p + 1) → ℝ} {faceNormal : ι → ι → Fin (p + 1) → (Fin d → ℝ)}
    {h : E → E → (Fin d → ℝ) → E}
    {uLOMinus uLOPlus uHOMinus uHOPlus : ι → ι → Fin (p + 1) → E}
    (hcons : ∀ u v n, h u v n = -h v u (-n))
    (hJ : ∀ κ κ' k, faceJ κ' κ k = faceJ κ κ' k)
    (hn : ∀ κ κ' k, faceNormal κ' κ k = -faceNormal κ κ' k)
    (htraceLO : ∀ κ κ' k,
      uLOMinus κ' κ k = uLOPlus κ κ' k ∧ uLOPlus κ' κ k = uLOMinus κ κ' k)
    (htraceHO : ∀ κ κ' k,
      uHOMinus κ' κ k = uHOPlus κ κ' k ∧ uHOPlus κ' κ k = uHOMinus κ κ' k)
    (κ κ' : ι) :
    dgsemAntidiffusiveFlux p faceJ faceNormal h uLOMinus uLOPlus uHOMinus uHOPlus κ κ' =
      -dgsemAntidiffusiveFlux p faceJ faceNormal h uLOMinus uLOPlus uHOMinus uHOPlus κ' κ := by
  rw [dgsemAntidiffusiveFlux_apply, dgsemAntidiffusiveFlux_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hJ κ κ' k, hn κ κ' k, (htraceLO κ κ' k).1, (htraceLO κ κ' k).2,
    (htraceHO κ κ' k).1, (htraceHO κ κ' k).2,
    hcons (uLOMinus κ κ' k) (uLOPlus κ κ' k) (faceNormal κ κ' k),
    hcons (uHOMinus κ κ' k) (uHOPlus κ κ' k) (faceNormal κ κ' k)]
  module

/-- Antidiffusive flux decomposition `IsAntidiffusiveDecomp` for the 2D DGSEM cell averages
(`eq:AD_fluxes_DGSEM`). -/
theorem dgsemCellAvg_isAntidiffusiveDecomp {d p : ℕ} {cellVol : ι → ℝ} {dt : ℝ}
    {stencil : ι → Finset ι} {nodeJ : ι → Fin (p + 1) × Fin (p + 1) → ℝ}
    {faceJ : ι → ι → Fin (p + 1) → ℝ} {faceNormal : ι → ι → Fin (p + 1) → (Fin d → ℝ)}
    {h : E → E → (Fin d → ℝ) → E}
    {UPrev ULO UHO resLO resHO : ι → Fin (p + 1) × Fin (p + 1) → E}
    {uLOMinus uLOPlus uHOMinus uHOPlus : ι → ι → Fin (p + 1) → E}
    (hvol : ∀ κ, cellVol κ ≠ 0)
    (hHO : ∀ κ, hoEulerStep (dgsemNodeMass p (nodeJ κ)) dt (UPrev κ) (UHO κ) (resHO κ))
    (hLO : ∀ κ, loEulerStep (dgsemNodeMass p (nodeJ κ)) dt (UPrev κ) (ULO κ) (resLO κ))
    (hsumHO : ∀ κ, ∑ ij : Fin (p + 1) × Fin (p + 1), resHO κ ij =
      ∑ κ' ∈ stencil κ, ∑ k : Fin (p + 1),
        (gllRefWeights p k * faceJ κ κ' k) •
          h (uHOMinus κ κ' k) (uHOPlus κ κ' k) (faceNormal κ κ' k))
    (hsumLO : ∀ κ, ∑ ij : Fin (p + 1) × Fin (p + 1), resLO κ ij =
      ∑ κ' ∈ stencil κ, ∑ k : Fin (p + 1),
        (gllRefWeights p k * faceJ κ κ' k) •
          h (uLOMinus κ κ' k) (uLOPlus κ κ' k) (faceNormal κ κ' k))
    (hcons : ∀ u v n, h u v n = -h v u (-n))
    (hJ : ∀ κ κ' k, faceJ κ' κ k = faceJ κ κ' k)
    (hn : ∀ κ κ' k, faceNormal κ' κ k = -faceNormal κ κ' k)
    (htraceLO : ∀ κ κ' k,
      uLOMinus κ' κ k = uLOPlus κ κ' k ∧ uLOPlus κ' κ k = uLOMinus κ κ' k)
    (htraceHO : ∀ κ κ' k,
      uHOMinus κ' κ k = uHOPlus κ κ' k ∧ uHOPlus κ' κ k = uHOMinus κ κ' k) :
    IsAntidiffusiveDecomp cellVol dt stencil
      (fun κ ↦ dgsemCellAvg p (cellVol κ) (nodeJ κ) (ULO κ))
      (fun κ ↦ dgsemCellAvg p (cellVol κ) (nodeJ κ) (UHO κ))
      (dgsemAntidiffusiveFlux p faceJ faceNormal h uLOMinus uLOPlus uHOMinus uHOPlus) := by
  refine ⟨fun κ ↦ ?_, dgsemAntidiffusiveFlux_skew p hcons hJ hn htraceLO htraceHO⟩
  rw [dgsemCellAvg_ho_sub_lo_eq_sum_residual_diff (hvol κ) (hHO κ) (hLO κ), hsumLO κ, hsumHO κ,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun κ' _ ↦ ?_
  rw [dgsemAntidiffusiveFlux_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm

/-- Nodal DOF lifting for the cell-average-limited DGSEM update (`eq:IDP_limiter_DGSEM`). -/
noncomputable def dgsemLiftedDOF (p : ℕ) (cellVol : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (UHO : ι → Fin (p + 1) × Fin (p + 1) → E) (A : ι → ι → E) (l : ι → ι → ℝ)
    (κ : ι) (ij : Fin (p + 1) × Fin (p + 1)) : E :=
  UHO κ ij + (dt / cellVol κ) • ∑ κ' ∈ stencil κ, (l κ κ' - 1) • A κ κ'

/-- Evaluation formula for `dgsemLiftedDOF`. -/
@[simp, grind =]
lemma dgsemLiftedDOF_apply (p : ℕ) (cellVol : ι → ℝ) (dt : ℝ) (stencil : ι → Finset ι)
    (UHO : ι → Fin (p + 1) × Fin (p + 1) → E) (A : ι → ι → E) (l : ι → ι → ℝ)
    (κ : ι) (ij : Fin (p + 1) × Fin (p + 1)) :
    dgsemLiftedDOF p cellVol dt stencil UHO A l κ ij =
      UHO κ ij + (dt / cellVol κ) • ∑ κ' ∈ stencil κ, (l κ κ' - 1) • A κ κ' := rfl

/-- Equivalent residual form of `dgsemLiftedDOF` (`eq:IDP_limiter_DGSEM`). -/
theorem cellVol_div_dt_smul_dgsemLiftedDOF_sub {p : ℕ} {cellVol : ι → ℝ} {dt : ℝ}
    (stencil : ι → Finset ι) (UHO : ι → Fin (p + 1) × Fin (p + 1) → E)
    (A : ι → ι → E) (l : ι → ι → ℝ) {κ : ι} (hvol : cellVol κ ≠ 0) (hdt : dt ≠ 0)
    (ij : Fin (p + 1) × Fin (p + 1)) :
    (cellVol κ / dt) • (dgsemLiftedDOF p cellVol dt stencil UHO A l κ ij - UHO κ ij) =
      ∑ κ' ∈ stencil κ, (l κ κ' - 1) • A κ κ' := by
  have hinv : (cellVol κ / dt) * (dt / cellVol κ) = 1 := by field_simp [hvol, hdt]
  rw [dgsemLiftedDOF_apply, add_sub_cancel_left, smul_smul, hinv, one_smul]

/-- Exact weighted cell-average match for `dgsemLiftedDOF`: the cell average of the lifted DOFs
equals `limitedUpdate` of the cell-averaged LO solution (`eq:IDP_limiter_DGSEM`). -/
theorem dgsemLiftedDOF_cellAvg_eq {p : ℕ} {cellVol : ι → ℝ} {dt : ℝ}
    {stencil : ι → Finset ι} {nodeJ : ι → Fin (p + 1) × Fin (p + 1) → ℝ}
    {ULO UHO : ι → Fin (p + 1) × Fin (p + 1) → E} {A : ι → ι → E} {l : ι → ι → ℝ} {κ : ι}
    (hsumMass : ∑ ij : Fin (p + 1) × Fin (p + 1), dgsemNodeMass p (nodeJ κ) ij = cellVol κ)
    (hvol : cellVol κ ≠ 0) (hdt : dt ≠ 0)
    (hdecomp : IsAntidiffusiveDecomp cellVol dt stencil
      (fun m ↦ dgsemCellAvg p (cellVol m) (nodeJ m) (ULO m))
      (fun m ↦ dgsemCellAvg p (cellVol m) (nodeJ m) (UHO m)) A) :
    dgsemCellAvg p (cellVol κ) (nodeJ κ) (dgsemLiftedDOF p cellVol dt stencil UHO A l κ) =
      limitedUpdate cellVol dt stencil
        (fun m ↦ dgsemCellAvg p (cellVol m) (nodeJ m) (ULO m)) A l κ := by
  set shift : E := (dt / cellVol κ) • ∑ κ' ∈ stencil κ, (l κ κ' - 1) • A κ κ'
  have havg :
      dgsemCellAvg p (cellVol κ) (nodeJ κ) (dgsemLiftedDOF p cellVol dt stencil UHO A l κ) =
        dgsemCellAvg p (cellVol κ) (nodeJ κ) (UHO κ) + shift := by
    rw [dgsemCellAvg_apply, dgsemCellAvg_apply]
    have hsum :
        ∑ ij : Fin (p + 1) × Fin (p + 1),
            dgsemNodeMass p (nodeJ κ) ij • dgsemLiftedDOF p cellVol dt stencil UHO A l κ ij =
          (∑ ij : Fin (p + 1) × Fin (p + 1), dgsemNodeMass p (nodeJ κ) ij • UHO κ ij) +
            cellVol κ • shift := by
      simp_rw [dgsemLiftedDOF_apply, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
        hsumMass]
      rfl
    rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ hvol, one_smul]
  have hshift :
      shift = (dt / cellVol κ) • ∑ κ' ∈ stencil κ, l κ κ' • A κ κ' -
        (dgsemCellAvg p (cellVol κ) (nodeJ κ) (UHO κ) -
          dgsemCellAvg p (cellVol κ) (nodeJ κ) (ULO κ)) := by
    have hsplit :
        ∑ κ' ∈ stencil κ, (l κ κ' - 1) • A κ κ' =
          (∑ κ' ∈ stencil κ, l κ κ' • A κ κ') - ∑ κ' ∈ stencil κ, A κ κ' := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun κ' _ ↦ by rw [sub_smul, one_smul]
    have hinv : (dt / cellVol κ) * (cellVol κ / dt) = 1 := by field_simp [hvol, hdt]
    simp only [shift]
    rw [hsplit, smul_sub, ← hdecomp.1 κ, smul_smul, hinv, one_smul]
  rw [havg, hshift, limitedUpdate_apply]
  abel

/-- Global mass conservation of the lifted DGSEM nodal solution with symmetric limiting
coefficients `l κ κ' = l κ' κ`. -/
theorem dgsemLiftedDOF_global_conservation [Fintype ι] {p : ℕ} {cellVol : ι → ℝ} {dt : ℝ}
    {stencil : ι → Finset ι} {nodeJ : ι → Fin (p + 1) × Fin (p + 1) → ℝ}
    {ULO UHO : ι → Fin (p + 1) × Fin (p + 1) → E} {A : ι → ι → E} {l : ι → ι → ℝ}
    (hsumMass : ∀ κ, ∑ ij : Fin (p + 1) × Fin (p + 1), dgsemNodeMass p (nodeJ κ) ij = cellVol κ)
    (hvol : ∀ κ, cellVol κ ≠ 0) (hdt : dt ≠ 0)
    (hstencil : ∀ κ κ', κ' ∈ stencil κ ↔ κ ∈ stencil κ')
    (hdecomp : IsAntidiffusiveDecomp cellVol dt stencil
      (fun m ↦ dgsemCellAvg p (cellVol m) (nodeJ m) (ULO m))
      (fun m ↦ dgsemCellAvg p (cellVol m) (nodeJ m) (UHO m)) A)
    (hl : ∀ κ κ', l κ κ' = l κ' κ) :
    ∑ κ : ι, cellVol κ •
        dgsemCellAvg p (cellVol κ) (nodeJ κ) (dgsemLiftedDOF p cellVol dt stencil UHO A l κ) =
      ∑ κ : ι, cellVol κ • dgsemCellAvg p (cellVol κ) (nodeJ κ) (ULO κ) :=
  (Finset.sum_congr rfl fun κ _ ↦ by
    rw [dgsemLiftedDOF_cellAvg_eq (hsumMass κ) (hvol κ) hdt hdecomp]).trans
    (sum_mass_smul_limitedUpdate_eq (fun m ↦ dgsemCellAvg p (cellVol m) (nodeJ m) (ULO m))
      hvol hstencil hdecomp.2 hl)

end DGSEMAntidiffusiveAndLifting

section ZhangShuScalingLimiter

section BasicScaling

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Zhang–Shu nodal linear scaling limiter (`eq:pos_limiter`) defined directly via
`NumericalAnalysis.DiscontinuousGalerkin.entropyScalingPath`. -/
def dgsemZhangShuLim (p : ℕ) (uBar : E) (U : Fin (p + 1) × Fin (p + 1) → E)
    (θ : ℝ) (ij : Fin (p + 1) × Fin (p + 1)) : E :=
  entropyScalingPath uBar U θ ij

/-- Evaluation formula for `dgsemZhangShuLim`. -/
@[simp, grind =]
lemma dgsemZhangShuLim_apply (p : ℕ) (uBar : E) (U : Fin (p + 1) × Fin (p + 1) → E)
    (θ : ℝ) (ij : Fin (p + 1) × Fin (p + 1)) :
    dgsemZhangShuLim p uBar U θ ij = uBar + θ • (U ij - uBar) := rfl

/-- Exact match to `eq:pos_limiter`: `Ũ_κ^{ij} = θ • U_κ^{ij} + (1 - θ) • uBar`. -/
theorem dgsemZhangShuLim_eq_convex_comb (p : ℕ) (uBar : E)
    (U : Fin (p + 1) × Fin (p + 1) → E) (θ : ℝ) (ij : Fin (p + 1) × Fin (p + 1)) :
    dgsemZhangShuLim p uBar U θ ij = θ • U ij + (1 - θ) • uBar := by
  change entropyScalingPath uBar U θ ij = _
  rw [entropyScalingPath_eq_convex_comb, add_comm]

/-- **Exact weighted cell-average preservation** of the Zhang–Shu linear scaling limiter for every
real parameter `θ : ℝ`. -/
theorem dgsemZhangShuLim_cellAvg_eq {p : ℕ} {cellVol : ℝ}
    {nodeJ : Fin (p + 1) × Fin (p + 1) → ℝ} (U : Fin (p + 1) × Fin (p + 1) → E)
    (hsumMass : ∑ ij : Fin (p + 1) × Fin (p + 1), dgsemNodeMass p nodeJ ij = cellVol)
    (hvol : cellVol ≠ 0) (θ : ℝ) :
    let uBar := dgsemCellAvg p cellVol nodeJ U
    dgsemCellAvg p cellVol nodeJ (dgsemZhangShuLim p uBar U θ) = uBar := by
  intro uBar
  rw [dgsemCellAvg_apply]
  have hsum :
      ∑ ij : Fin (p + 1) × Fin (p + 1),
          dgsemNodeMass p nodeJ ij • dgsemZhangShuLim p uBar U θ ij =
        cellVol • uBar +
          ∑ ij : Fin (p + 1) × Fin (p + 1), dgsemNodeMass p nodeJ ij • (θ • (U ij - uBar)) := by
    simp_rw [dgsemZhangShuLim_apply, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
      hsumMass]
  have hdev :
      ∑ ij : Fin (p + 1) × Fin (p + 1), dgsemNodeMass p nodeJ ij • (θ • (U ij - uBar)) = 0 := by
    have hrew :
        ∑ ij : Fin (p + 1) × Fin (p + 1), dgsemNodeMass p nodeJ ij • (θ • (U ij - uBar)) =
          θ • ((∑ ij : Fin (p + 1) × Fin (p + 1), dgsemNodeMass p nodeJ ij • U ij) -
            (∑ ij : Fin (p + 1) × Fin (p + 1), dgsemNodeMass p nodeJ ij) • uBar) := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun ij _ ↦ by rw [← smul_sub, smul_comm]
    rw [hrew, hsumMass, ← cellVol_smul_dgsemCellAvg hvol nodeJ U, sub_self, smul_zero]
  rw [hsum, hdev, add_zero, smul_smul, inv_mul_cancel₀ hvol, one_smul]

end BasicScaling

section NormedAdmissibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous measure-theoretic cell-average preservation of `entropyScalingPath` over any
finite nonzero-measure element `K`, directly delegating to `setAverage_entropyScalingPath`. -/
theorem dgsemZhangShu_setAverage_eq {X : Type*} [MeasurableSpace X] [CompleteSpace E]
    {μ : MeasureTheory.Measure X} {K : Set X} {u : X → E}
    (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤) (hu : MeasureTheory.IntegrableOn u K μ) (θ : ℝ) :
    ⨍ x in K, entropyScalingPath (⨍ y in K, u y ∂μ) u θ x ∂μ = ⨍ y in K, u y ∂μ :=
  setAverage_entropyScalingPath hK0 hKtop hu θ

/-- Maximal nodal Zhang–Shu linear scaling parameter `θ_max = min_{i,j} maximalLimitCoeff D uBar
(U^{ij} - uBar)` over all 2D GLL nodes of an element (`eq:pos_limiter`). -/
noncomputable def dgsemZhangShuParam (p : ℕ) (D : Set E) (uBar : E)
    (U : Fin (p + 1) × Fin (p + 1) → E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun ij ↦ maximalLimitCoeff D uBar (U ij - uBar)

/-- Definitional unfolding of `dgsemZhangShuParam`. -/
lemma dgsemZhangShuParam_def (p : ℕ) (D : Set E) (uBar : E)
    (U : Fin (p + 1) × Fin (p + 1) → E) :
    dgsemZhangShuParam p D uBar U =
      Finset.univ.inf' Finset.univ_nonempty fun ij ↦ maximalLimitCoeff D uBar (U ij - uBar) := rfl

/-- Whenever `uBar ∈ D`, the maximal Zhang–Shu scaling parameter satisfies `0 ≤ θ_max ≤ 1`. -/
theorem dgsemZhangShuParam_mem_Icc (p : ℕ) {D : Set E} {uBar : E}
    (U : Fin (p + 1) × Fin (p + 1) → E) (huBar : uBar ∈ D) :
    dgsemZhangShuParam p D uBar U ∈ Set.Icc (0 : ℝ) 1 := by
  rw [dgsemZhangShuParam_def, Set.mem_Icc]
  refine ⟨Finset.le_inf' _ _ fun ij _ ↦
    (maximalLimitCoeff_mem_Icc uBar (U ij - uBar) huBar).1, ?_⟩
  exact Finset.inf'_le_of_le _ (Finset.mem_univ (0, 0))
    (maximalLimitCoeff_mem_Icc uBar (U (0, 0) - uBar) huBar).2

/-- If every nodal value already lies in `D`, no scaling is needed (`dgsemZhangShuParam = 1`). -/
theorem dgsemZhangShuParam_eq_one_of_mem (p : ℕ) {D : Set E} {uBar : E}
    {U : Fin (p + 1) × Fin (p + 1) → E} (hU : ∀ ij, U ij ∈ D) :
    dgsemZhangShuParam p D uBar U = 1 := by
  rw [dgsemZhangShuParam_def]
  have hall : ∀ ij : Fin (p + 1) × Fin (p + 1), maximalLimitCoeff D uBar (U ij - uBar) = 1 :=
    fun ij ↦ maximalLimitCoeff_eq_one_of_mem uBar (U ij - uBar) (by simpa using hU ij)
  exact le_antisymm
    (Finset.inf'_le_of_le _ (Finset.mem_univ (0, 0)) (hall (0, 0)).le)
    (Finset.le_inf' _ _ fun ij _ ↦ (hall ij).ge)

/-- **Nodal invariant domain preservation for closed convex `D`** (`eq:pos_limiter`):
for every `θ ∈ [0, dgsemZhangShuParam p D uBar U]` and every 2D GLL node `ij`, the scaled state
`dgsemZhangShuLim p uBar U θ ij` lies in `D`. -/
theorem dgsemZhangShuLim_mem_domain_of_isClosed {p : ℕ} {D : Set E}
    (hD_conv : Convex ℝ D) (hD_closed : IsClosed D) {uBar : E}
    (U : Fin (p + 1) × Fin (p + 1) → E) (huBar : uBar ∈ D)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ dgsemZhangShuParam p D uBar U)
    (ij : Fin (p + 1) × Fin (p + 1)) :
    dgsemZhangShuLim p uBar U θ ij ∈ D := by
  set k : ℝ := maximalLimitCoeff D uBar (U ij - uBar)
  have hk_mem : uBar + k • (U ij - uBar) ∈ D :=
    add_maximalLimitCoeff_smul_mem_of_isClosed hD_closed huBar
  have hθ_le_k : θ ≤ k :=
    hθ.trans (Finset.inf'_le (fun x ↦ maximalLimitCoeff D uBar (U x - uBar)) (Finset.mem_univ ij))
  by_cases hk0 : k = 0
  · have hθ_eq : θ = 0 := le_antisymm (hk0 ▸ hθ_le_k) hθ0
    simpa [dgsemZhangShuLim_apply, hθ_eq] using huBar
  · have hk_nonneg : 0 ≤ k := (maximalLimitCoeff_mem_Icc uBar (U ij - uBar) huBar).1
    have hk_pos : 0 < k := lt_of_le_of_ne hk_nonneg (Ne.symm hk0)
    have ht : θ / k ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hθ0 hk_pos.le, (div_le_one hk_pos).mpr hθ_le_k⟩
    have hstep :=
      entropyScalingPath_mem hD_conv huBar hk_mem ht
        (u := fun x ↦ uBar + k • (U x - uBar)) (x := ij)
    have hrew :
        entropyScalingPath uBar (fun x ↦ uBar + k • (U x - uBar)) (θ / k) ij =
          dgsemZhangShuLim p uBar U θ ij := by
      rw [entropyScalingPath_apply, dgsemZhangShuLim_apply, add_sub_cancel_left, smul_smul,
        div_mul_cancel₀ _ hk_pos.ne']
    rwa [hrew] at hstep

/-- **Existence of an admissible Zhang–Shu scaling parameter `θ ∈ [0, 1]`** (`eq:pos_limiter`). -/
theorem exists_dgsemZhangShuLim_mem_domain {p : ℕ} {D : Set E} {uBar : E}
    (U : Fin (p + 1) × Fin (p + 1) → E) (huBar : uBar ∈ D) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ ij : Fin (p + 1) × Fin (p + 1),
      dgsemZhangShuLim p uBar U θ ij ∈ D :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, fun ij ↦ by simpa [dgsemZhangShuLim_apply] using huBar⟩

/-- **Strictly positive admissible Zhang–Shu parameter for interior cell averages**: whenever
`Metric.closedBall uBar r ⊆ D` with `0 < r` (e.g. `uBar ∈ interior D`), there exists `θ ∈ (0, 1]`
keeping every nodal value `dgsemZhangShuLim p uBar U θ ij` in `D`. -/
theorem exists_pos_dgsemZhangShuLim_mem_domain {p : ℕ} {D : Set E} {uBar : E} {r : ℝ}
    (U : Fin (p + 1) × Fin (p + 1) → E) (hr : 0 < r) (hball : Metric.closedBall uBar r ⊆ D) :
    ∃ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ ij : Fin (p + 1) × Fin (p + 1),
      dgsemZhangShuLim p uBar U θ ij ∈ D := by
  let θ : ℝ :=
    Finset.univ.inf' Finset.univ_nonempty fun ij ↦ min 1 (r / (‖U ij - uBar‖ + 1))
  have hθ_pos : 0 < θ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ij _ ↦
      lt_min zero_lt_one (div_pos hr (by positivity))
  have hθ_le_one : θ ≤ 1 :=
    Finset.inf'_le_of_le _ (Finset.mem_univ (0, 0)) (min_le_left _ _)
  refine ⟨θ, ⟨hθ_pos, hθ_le_one⟩, fun ij ↦ hball ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, dgsemZhangShuLim_apply, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg hθ_pos.le]
  have hθ_ij : θ ≤ r / (‖U ij - uBar‖ + 1) :=
    (Finset.inf'_le (fun x ↦ min 1 (r / (‖U x - uBar‖ + 1))) (Finset.mem_univ ij)).trans
      (min_le_right _ _)
  calc
    θ * ‖U ij - uBar‖ ≤ (r / (‖U ij - uBar‖ + 1)) * ‖U ij - uBar‖ :=
      mul_le_mul_of_nonneg_right hθ_ij (norm_nonneg _)
    _ ≤ (r / (‖U ij - uBar‖ + 1)) * (‖U ij - uBar‖ + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = r := div_mul_cancel₀ r (by positivity)

end NormedAdmissibility

end ZhangShuScalingLimiter

end DGSEM2D

end Papers.arxiv_2605_08038
