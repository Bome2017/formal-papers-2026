module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Aksamit, Małgorzata M. O'Reilly,
   Zbigniew Palmowski, "Sensitivity analysis of Stochastic Fluid Models: Stationary and
   transient quantities with applications", arXiv:2605.21209, https://arxiv.org/abs/2605.21209.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21209.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Transient First-Passage Matrices and Parametric Derivatives (Lemmas 1 and 2)

First-passage Laplace transform matrices `G^{(x,y)}(s; θ)` and `H^{(x,y)}(s; θ)` for a stochastic
fluid model on `(0, y)` via the Bean–O'Reilly–Taylor `[BOT05]` block relation, continuous
diagonal extensions `G^{(x,x)}`, `H^{(x,x)}` as `y → x`, and parametric derivative formulas
(`Lemma 1` and `Lemma 2` of Section 4).

## Main declarations

* `sfmFreeG`, `sfmFreeH`: boundary-free first-passage Laplace transform matrices `G^{(x)}(s; θ)`
  and `H^{(x)}(s; θ)` with `@[simp]` block-evaluation lemmas and parametric derivatives.
* `sfmFirstPassageNum`, `sfmFirstPassageDen`, `sfmFirstPassagePair`, `sfmFirstPassageG`,
  `sfmFirstPassageH`, `sfmFirstPassageHmp`, `sfmFirstPassageHpp`: first-passage matrices
  `G^{(x,y)}(s; θ)`, `H^{(x,y)}(s; θ)` and their subblocks on `(0, y)`, together with their
  continuous diagonal limits as `y → x`.
* `paramDeriv_sfmFirstPassagePair_lemma1`, `paramDeriv_psi_mul_exp_D`, `paramDeriv_xi_mul_exp_U`,
  `laplace_expDeriv_eq_D`, `laplace_expDeriv_eq_U`, `laplace_expDeriv_eq_U_shifted`: `Lemma 1`.
* `sfmFirstPassagePair_mul_den`, `paramDeriv_sfmFirstPassagePair_lemma2`,
  `paramDeriv_sfmFirstPassagePair_lemma2_inv`: `Lemma 2`.

## Source correspondence

`sens_sfms_2024_v32.tex` (`arXiv:2605.21209`):
* Section 4 (`L1936-2197`): definitions of `G^{(x,y)}`, `H^{(x,y)}`, `G^{(x)}`, `H^{(x)}`, and
  `Lemma 1`, including the `y ↓ x` limit at `L2195`.
* Section 4 (`L2198-2488`): `[BOT05]` identity and `Lemma 2`.

## Formalization Notes

In `Lemma 1` (`L2027-2047`), the right factor of the first product-rule term omits the inverse
superscript `⁻¹` on the `4 × 4` block matrix `M_den(y; θ)` (contrast `L2089` and `L2223`/`L2260`,
which include `⁻¹`, and `Lemma 2` at `L2354`, which writes `(I ⊗ M_den(y; θ))⁻¹`). We state and
prove `paramDeriv_sfmFirstPassagePair_lemma1` with
`((1 : Matrix ι ι ℂ) ⊗ₖ (sfmFirstPassageDen ...)⁻¹)`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Topology
open scoped BigOperators Kronecker Matrix Topology

namespace Papers.arxiv_2605_21209

/-! ### 1. Boundary-Free First-Passage Matrices `G^{(x)}` and `H^{(x)}` -/

section FreeFirstPassage

variable {Spos Sneg : Type*}

/-- Boundary-free Laplace transform matrix `G^{(x)}(s; θ)` of the first hitting time of level `0`
from level `x` without an upper barrier (`L1965-1975`):
`[[0_{++}, Ψ(s; θ) e^{D(s; θ) x}], [0_{-+}, e^{D(s; θ) x}]]`. -/
def sfmFreeG [Fintype Sneg] [DecidableEq Sneg]
    (D : Matrix Sneg Sneg ℂ) (Ψ : Matrix Spos Sneg ℂ) (x : ℝ) :
    Matrix (Spos ⊕ Sneg) (Spos ⊕ Sneg) ℂ :=
  Matrix.fromBlocks 0 (Ψ * NormedSpace.exp (x • D)) 0 (NormedSpace.exp (x • D))

/-- Boundary-free Laplace transform matrix `H^{(x)}(s; θ)` of the first hitting time of level `y`
from level `y - x` without a lower barrier (`L1977-1984`):
`[[e^{U(s; θ) x}, 0_{+-}], [Ξ(s; θ) e^{U(s; θ) x}, 0_{--}]]`. -/
def sfmFreeH [Fintype Spos] [DecidableEq Spos]
    (U : Matrix Spos Spos ℂ) (Ξ : Matrix Sneg Spos ℂ) (x : ℝ) :
    Matrix (Spos ⊕ Sneg) (Spos ⊕ Sneg) ℂ :=
  Matrix.fromBlocks (NormedSpace.exp (x • U)) 0 (Ξ * NormedSpace.exp (x • U)) 0

lemma sfmFreeG_def [Fintype Sneg] [DecidableEq Sneg]
    (D : Matrix Sneg Sneg ℂ) (Ψ : Matrix Spos Sneg ℂ) (x : ℝ) :
    sfmFreeG D Ψ x =
      Matrix.fromBlocks 0 (Ψ * NormedSpace.exp (x • D)) 0 (NormedSpace.exp (x • D)) := by
  unfold sfmFreeG; rfl

lemma sfmFreeH_def [Fintype Spos] [DecidableEq Spos]
    (U : Matrix Spos Spos ℂ) (Ξ : Matrix Sneg Spos ℂ) (x : ℝ) :
    sfmFreeH U Ξ x =
      Matrix.fromBlocks (NormedSpace.exp (x • U)) 0 (Ξ * NormedSpace.exp (x • U)) 0 := by
  unfold sfmFreeH; rfl

@[simp] lemma sfmFreeG_apply_inl_inl [Fintype Sneg] [DecidableEq Sneg]
    (D : Matrix Sneg Sneg ℂ) (Ψ : Matrix Spos Sneg ℂ) (x : ℝ) (i₁ i₂ : Spos) :
    sfmFreeG D Ψ x (.inl i₁) (.inl i₂) = 0 := by
  rw [sfmFreeG_def]; rfl

@[simp] lemma sfmFreeG_apply_inl_inr [Fintype Sneg] [DecidableEq Sneg]
    (D : Matrix Sneg Sneg ℂ) (Ψ : Matrix Spos Sneg ℂ) (x : ℝ) (i : Spos) (j : Sneg) :
    sfmFreeG D Ψ x (.inl i) (.inr j) = (Ψ * NormedSpace.exp (x • D)) i j := by
  rw [sfmFreeG_def]; rfl

@[simp] lemma sfmFreeG_apply_inr_inl [Fintype Sneg] [DecidableEq Sneg]
    (D : Matrix Sneg Sneg ℂ) (Ψ : Matrix Spos Sneg ℂ) (x : ℝ) (j : Sneg) (i : Spos) :
    sfmFreeG D Ψ x (.inr j) (.inl i) = 0 := by
  rw [sfmFreeG_def]; rfl

@[simp] lemma sfmFreeG_apply_inr_inr [Fintype Sneg] [DecidableEq Sneg]
    (D : Matrix Sneg Sneg ℂ) (Ψ : Matrix Spos Sneg ℂ) (x : ℝ) (j₁ j₂ : Sneg) :
    sfmFreeG D Ψ x (.inr j₁) (.inr j₂) = NormedSpace.exp (x • D) j₁ j₂ := by
  rw [sfmFreeG_def]; rfl

@[simp] lemma sfmFreeH_apply_inl_inl [Fintype Spos] [DecidableEq Spos]
    (U : Matrix Spos Spos ℂ) (Ξ : Matrix Sneg Spos ℂ) (x : ℝ) (i₁ i₂ : Spos) :
    sfmFreeH U Ξ x (.inl i₁) (.inl i₂) = NormedSpace.exp (x • U) i₁ i₂ := by
  rw [sfmFreeH_def]; rfl

@[simp] lemma sfmFreeH_apply_inl_inr [Fintype Spos] [DecidableEq Spos]
    (U : Matrix Spos Spos ℂ) (Ξ : Matrix Sneg Spos ℂ) (x : ℝ) (i : Spos) (j : Sneg) :
    sfmFreeH U Ξ x (.inl i) (.inr j) = 0 := by
  rw [sfmFreeH_def]; rfl

@[simp] lemma sfmFreeH_apply_inr_inl [Fintype Spos] [DecidableEq Spos]
    (U : Matrix Spos Spos ℂ) (Ξ : Matrix Sneg Spos ℂ) (x : ℝ) (j : Sneg) (i : Spos) :
    sfmFreeH U Ξ x (.inr j) (.inl i) = (Ξ * NormedSpace.exp (x • U)) j i := by
  rw [sfmFreeH_def]; rfl

@[simp] lemma sfmFreeH_apply_inr_inr [Fintype Spos] [DecidableEq Spos]
    (U : Matrix Spos Spos ℂ) (Ξ : Matrix Sneg Spos ℂ) (x : ℝ) (j₁ j₂ : Sneg) :
    sfmFreeH U Ξ x (.inr j₁) (.inr j₂) = 0 := by
  rw [sfmFreeH_def]; rfl

section FreeParamDeriv

variable {ι : Type*} [DecidableEq ι]

/-- Parametric derivative of `Ψ(s; θ) e^{D(s; θ) y}` (`L2095-2115`). -/
theorem paramDeriv_psi_mul_exp_D [Fintype ι] [Fintype Sneg] [DecidableEq Sneg]
    {D : (ι → ℝ) → Matrix Sneg Sneg ℂ} {Ψ : (ι → ℝ) → Matrix Spos Sneg ℂ} {θ : ι → ℝ}
    (hD : IsParamDiffAt D θ) (hΨ : IsParamDiffAt Ψ θ) (y : ℝ) :
    paramDeriv (fun θ' ↦ Ψ θ' * NormedSpace.exp (y • D θ')) θ =
      paramDeriv Ψ θ * ((1 : Matrix ι ι ℂ) ⊗ₖ NormedSpace.exp (y • D θ)) +
        Ψ θ * paramDeriv (fun θ' ↦ NormedSpace.exp (y • D θ')) θ :=
  matrixProductDeriv hΨ (hD.exp_smul y)

/-- Parametric derivative of `Ξ(s; θ) e^{U(s; θ) y}` (`L2117-2137`). -/
theorem paramDeriv_xi_mul_exp_U [Fintype ι] [Fintype Spos] [DecidableEq Spos]
    {U : (ι → ℝ) → Matrix Spos Spos ℂ} {Ξ : (ι → ℝ) → Matrix Sneg Spos ℂ} {θ : ι → ℝ}
    (hU : IsParamDiffAt U θ) (hΞ : IsParamDiffAt Ξ θ) (y : ℝ) :
    paramDeriv (fun θ' ↦ Ξ θ' * NormedSpace.exp (y • U θ')) θ =
      paramDeriv Ξ θ * ((1 : Matrix ι ι ℂ) ⊗ₖ NormedSpace.exp (y • U θ)) +
        Ξ θ * paramDeriv (fun θ' ↦ NormedSpace.exp (y • U θ')) θ :=
  matrixProductDeriv hΞ (hU.exp_smul y)

theorem isParamDiffAt_sfmFreeG [Fintype Sneg] [DecidableEq Sneg]
    {D : (ι → ℝ) → Matrix Sneg Sneg ℂ} {Ψ : (ι → ℝ) → Matrix Spos Sneg ℂ} {θ : ι → ℝ}
    (hD : IsParamDiffAt D θ) (hΨ : IsParamDiffAt Ψ θ) (x : ℝ) :
    IsParamDiffAt (fun θ' ↦ sfmFreeG (D θ') (Ψ θ') x) θ := by
  have heq : (fun θ' ↦ sfmFreeG (D θ') (Ψ θ') x) = fun θ' ↦
      Matrix.fromBlocks 0 (Ψ θ' * NormedSpace.exp (x • D θ')) 0 (NormedSpace.exp (x • D θ')) := by
    funext θ'; exact sfmFreeG_def (D θ') (Ψ θ') x
  rw [heq]
  exact (isParamDiffAt_zero θ).fromBlocks (hΨ.mul (hD.exp_smul x))
    (isParamDiffAt_zero θ) (hD.exp_smul x)

theorem isParamDiffAt_sfmFreeH [Fintype Spos] [DecidableEq Spos]
    {U : (ι → ℝ) → Matrix Spos Spos ℂ} {Ξ : (ι → ℝ) → Matrix Sneg Spos ℂ} {θ : ι → ℝ}
    (hU : IsParamDiffAt U θ) (hΞ : IsParamDiffAt Ξ θ) (x : ℝ) :
    IsParamDiffAt (fun θ' ↦ sfmFreeH (U θ') (Ξ θ') x) θ := by
  have heq : (fun θ' ↦ sfmFreeH (U θ') (Ξ θ') x) = fun θ' ↦
      Matrix.fromBlocks (NormedSpace.exp (x • U θ')) 0 (Ξ θ' * NormedSpace.exp (x • U θ')) 0 := by
    funext θ'; exact sfmFreeH_def (U θ') (Ξ θ') x
  rw [heq]
  exact (hU.exp_smul x).fromBlocks (isParamDiffAt_zero θ)
    (hΞ.mul (hU.exp_smul x)) (isParamDiffAt_zero θ)

theorem paramDeriv_sfmFreeG [Fintype ι] [Fintype Sneg] [DecidableEq Sneg]
    {D : (ι → ℝ) → Matrix Sneg Sneg ℂ} {Ψ : (ι → ℝ) → Matrix Spos Sneg ℂ} {θ : ι → ℝ}
    (hD : IsParamDiffAt D θ) (hΨ : IsParamDiffAt Ψ θ) (x : ℝ) :
    paramDeriv (fun θ' ↦ sfmFreeG (D θ') (Ψ θ') x) θ =
      Matrix.reindex (Equiv.refl (Spos ⊕ Sneg)) (colBlockShuffle ι Spos Sneg)
        (Matrix.fromBlocks 0
          (paramDeriv Ψ θ * ((1 : Matrix ι ι ℂ) ⊗ₖ NormedSpace.exp (x • D θ)) +
            Ψ θ * paramDeriv (fun θ' ↦ NormedSpace.exp (x • D θ')) θ)
          0
          (paramDeriv (fun θ' ↦ NormedSpace.exp (x • D θ')) θ)) := by
  have heq : (fun θ' ↦ sfmFreeG (D θ') (Ψ θ') x) = fun θ' ↦
      Matrix.fromBlocks 0 (Ψ θ' * NormedSpace.exp (x • D θ')) 0 (NormedSpace.exp (x • D θ')) := by
    funext θ'; exact sfmFreeG_def (D θ') (Ψ θ') x
  rw [heq,
    paramDeriv_fromBlocks (isParamDiffAt_zero θ) (hΨ.mul (hD.exp_smul x))
      (isParamDiffAt_zero θ) (hD.exp_smul x),
    paramDeriv_const, paramDeriv_const, paramDeriv_psi_mul_exp_D hD hΨ x]

theorem paramDeriv_sfmFreeH [Fintype ι] [Fintype Spos] [DecidableEq Spos]
    {U : (ι → ℝ) → Matrix Spos Spos ℂ} {Ξ : (ι → ℝ) → Matrix Sneg Spos ℂ} {θ : ι → ℝ}
    (hU : IsParamDiffAt U θ) (hΞ : IsParamDiffAt Ξ θ) (x : ℝ) :
    paramDeriv (fun θ' ↦ sfmFreeH (U θ') (Ξ θ') x) θ =
      Matrix.reindex (Equiv.refl (Spos ⊕ Sneg)) (colBlockShuffle ι Spos Sneg)
        (Matrix.fromBlocks
          (paramDeriv (fun θ' ↦ NormedSpace.exp (x • U θ')) θ)
          0
          (paramDeriv Ξ θ * ((1 : Matrix ι ι ℂ) ⊗ₖ NormedSpace.exp (x • U θ)) +
            Ξ θ * paramDeriv (fun θ' ↦ NormedSpace.exp (x • U θ')) θ)
          0) := by
  have heq : (fun θ' ↦ sfmFreeH (U θ') (Ξ θ') x) = fun θ' ↦
      Matrix.fromBlocks (NormedSpace.exp (x • U θ')) 0 (Ξ θ' * NormedSpace.exp (x • U θ')) 0 := by
    funext θ'; exact sfmFreeH_def (U θ') (Ξ θ') x
  rw [heq,
    paramDeriv_fromBlocks (hU.exp_smul x) (isParamDiffAt_zero θ)
      (hΞ.mul (hU.exp_smul x)) (isParamDiffAt_zero θ),
    paramDeriv_const, paramDeriv_const, paramDeriv_xi_mul_exp_U hU hΞ x]

/-- Laplace transform of `∂_θ e^{D(s, θ) x}` (`L2139-2163`). -/
theorem laplace_expDeriv_eq_D [Fintype ι] [Fintype Sneg] [DecidableEq Sneg]
    {D : (ι → ℝ) → Matrix Sneg Sneg ℂ} {θ : ι → ℝ} (hD : IsParamDiffAt D θ)
    {C M v : ℝ} (hg : HasExpGrowthBound (D θ) C M) (hv : M < v) (i j : Sneg) (k : ι) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-v * x) •
        paramDeriv (fun θ' ↦ NormedSpace.exp (x • D θ')) θ i (k, j) =
      ((D θ - (v : ℂ) • (1 : Matrix Sneg Sneg ℂ))⁻¹ * paramDeriv D θ *
        ((1 : Matrix ι ι ℂ) ⊗ₖ (D θ - (v : ℂ) • (1 : Matrix Sneg Sneg ℂ))⁻¹)) i (k, j) :=
  laplace_expDeriv_eq hD hg hv i j k

/-- Laplace transform of `∂_θ e^{U(s, θ) y}` (`L2165-2193`). -/
theorem laplace_expDeriv_eq_U [Fintype ι] [Fintype Spos] [DecidableEq Spos]
    {U : (ι → ℝ) → Matrix Spos Spos ℂ} {θ : ι → ℝ} (hU : IsParamDiffAt U θ)
    {C M v : ℝ} (hg : HasExpGrowthBound (U θ) C M) (hv : M < v) (i j : Spos) (k : ι) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-v * y) •
        paramDeriv (fun θ' ↦ NormedSpace.exp (y • U θ')) θ i (k, j) =
      ((U θ - (v : ℂ) • (1 : Matrix Spos Spos ℂ))⁻¹ * paramDeriv U θ *
        ((1 : Matrix ι ι ℂ) ⊗ₖ (U θ - (v : ℂ) • (1 : Matrix Spos Spos ℂ))⁻¹)) i (k, j) :=
  laplace_expDeriv_eq hU hg hv i j k

/-- Shifted Laplace integral `∫_{y=x}^∞ e^{-v(y-x)} ∂_θ e^{U(s, θ)(y-x)} dy` (`L2173-2193`). -/
theorem laplace_expDeriv_eq_U_shifted [Fintype ι] [Fintype Spos] [DecidableEq Spos]
    {U : (ι → ℝ) → Matrix Spos Spos ℂ} {θ : ι → ℝ} (hU : IsParamDiffAt U θ)
    {C M v : ℝ} (hg : HasExpGrowthBound (U θ) C M) (hv : M < v) (x : ℝ) (i j : Spos) (k : ι) :
    ∫ y in Set.Ioi x, Real.exp (-v * (y - x)) •
        paramDeriv (fun θ' ↦ NormedSpace.exp ((y - x) • U θ')) θ i (k, j) =
      ((U θ - (v : ℂ) • (1 : Matrix Spos Spos ℂ))⁻¹ * paramDeriv U θ *
        ((1 : Matrix ι ι ℂ) ⊗ₖ (U θ - (v : ℂ) • (1 : Matrix Spos Spos ℂ))⁻¹)) i (k, j) := by
  let g : ℝ → ℂ := fun u ↦ Real.exp (-v * u) •
    paramDeriv (fun θ' ↦ NormedSpace.exp (u • U θ')) θ i (k, j)
  let e : ℝ ≃ᵐ ℝ :=
    { toFun := fun u ↦ u + x
      invFun := fun y ↦ y - x
      left_inv := fun u ↦ add_sub_cancel_right u x
      right_inv := fun y ↦ sub_add_cancel y x
      measurable_toFun := measurable_id.add_const x
      measurable_invFun := measurable_id.sub_const x }
  have hmp : MeasurePreserving e volume volume := MeasureTheory.measurePreserving_add_right volume x
  have himg : e '' Set.Ioi (0 : ℝ) = Set.Ioi x := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi, e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    exact ⟨fun ⟨u, hu, huy⟩ ↦ by linarith, fun hy ↦ ⟨y - x, by linarith, sub_add_cancel y x⟩⟩
  have hshift : ∫ y in Set.Ioi x, g (y - x) = ∫ u in Set.Ioi (0 : ℝ), g u := by
    rw [← himg, hmp.setIntegral_image_emb e.measurableEmbedding]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp [e, g, add_sub_cancel_right]
  exact hshift.trans (laplace_expDeriv_eq_U hU hg hv i j k)

end FreeParamDeriv

end FreeFirstPassage

/-! ### 2. First-Passage Matrices `G^{(x,y)}` and `H^{(x,y)}` on `(0, y)` -/

section IntervalFirstPassage

variable {Spos Sneg : Type*} [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]

/-- Numerator block matrix `[G^{(x)}(s; θ) | H^{(y-x)}(s; θ)]` in the `[BOT05]` relation
(`L2007-2019`, `L2227-2239`). -/
def sfmFirstPassageNum (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (x y : ℝ) :
    Matrix (Spos ⊕ Sneg) ((Spos ⊕ Sneg) ⊕ (Spos ⊕ Sneg)) ℂ :=
  Matrix.fromCols (sfmFreeG D Ψ x) (sfmFreeH U Ξ (y - x))

/-- Denominator `2 × 2` block matrix `[[I, H^{(y)}(s; θ)], [G^{(y)}(s; θ), I]]` in the
`[BOT05]` relation (`L2028-2046`, `L2242-2260`). -/
def sfmFirstPassageDen (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (y : ℝ) :
    Matrix ((Spos ⊕ Sneg) ⊕ (Spos ⊕ Sneg)) ((Spos ⊕ Sneg) ⊕ (Spos ⊕ Sneg)) ℂ :=
  Matrix.fromBlocks 1 (sfmFreeH U Ξ y) (sfmFreeG D Ψ y) 1

/-- Combined first-passage matrix `[G^{(x,y)}(s; θ) | H^{(x,y)}(s; θ)] = A_num * M_den⁻¹`
(`L2201-2260`). -/
def sfmFirstPassagePair (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (x y : ℝ) :
    Matrix (Spos ⊕ Sneg) ((Spos ⊕ Sneg) ⊕ (Spos ⊕ Sneg)) ℂ :=
  sfmFirstPassageNum D U Ψ Ξ x y * (sfmFirstPassageDen D U Ψ Ξ y)⁻¹

/-- First-passage downward exit matrix `G^{(x,y)}(s; θ)` (`L1938-1948`). -/
def sfmFirstPassageG (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (x y : ℝ) :
    Matrix (Spos ⊕ Sneg) (Spos ⊕ Sneg) ℂ :=
  Matrix.of fun a b ↦ sfmFirstPassagePair D U Ψ Ξ x y a (.inl b)

/-- First-passage upward exit matrix `H^{(x,y)}(s; θ)` (`L1950-1957`). -/
def sfmFirstPassageH (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (x y : ℝ) :
    Matrix (Spos ⊕ Sneg) (Spos ⊕ Sneg) ℂ :=
  Matrix.of fun a b ↦ sfmFirstPassagePair D U Ψ Ξ x y a (.inr b)

/-- Subblock `H_{-+}^{(x,y)}(s; θ)` entering from `S_-` and hitting `y` in `S_+` before `0`. -/
def sfmFirstPassageHmp (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (x y : ℝ) :
    Matrix Sneg Spos ℂ :=
  Matrix.of fun j i ↦ sfmFirstPassageH D U Ψ Ξ x y (.inr j) (.inl i)

/-- Subblock `H_{++}^{(x,y)}(s; θ)` entering from `S_+` and hitting `y` in `S_+` before `0`. -/
def sfmFirstPassageHpp (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (x y : ℝ) :
    Matrix Spos Spos ℂ :=
  Matrix.of fun i₁ i₂ ↦ sfmFirstPassageH D U Ψ Ξ x y (.inl i₁) (.inl i₂)

lemma sfmFirstPassageNum_def (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (x y : ℝ) :
    sfmFirstPassageNum D U Ψ Ξ x y =
      Matrix.fromCols (sfmFreeG D Ψ x) (sfmFreeH U Ξ (y - x)) := by
  unfold sfmFirstPassageNum; rfl

lemma sfmFirstPassageDen_def (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (y : ℝ) :
    sfmFirstPassageDen D U Ψ Ξ y = Matrix.fromBlocks 1 (sfmFreeH U Ξ y) (sfmFreeG D Ψ y) 1 := by
  unfold sfmFirstPassageDen; rfl

lemma sfmFirstPassagePair_def (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (x y : ℝ) :
    sfmFirstPassagePair D U Ψ Ξ x y =
      sfmFirstPassageNum D U Ψ Ξ x y * (sfmFirstPassageDen D U Ψ Ξ y)⁻¹ := by
  unfold sfmFirstPassagePair; rfl

@[simp] lemma sfmFirstPassageG_apply (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (x y : ℝ) (a b : Spos ⊕ Sneg) :
    sfmFirstPassageG D U Ψ Ξ x y a b = sfmFirstPassagePair D U Ψ Ξ x y a (.inl b) := by
  unfold sfmFirstPassageG; rfl

@[simp] lemma sfmFirstPassageH_apply (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (x y : ℝ) (a b : Spos ⊕ Sneg) :
    sfmFirstPassageH D U Ψ Ξ x y a b = sfmFirstPassagePair D U Ψ Ξ x y a (.inr b) := by
  unfold sfmFirstPassageH; rfl

@[simp] lemma sfmFirstPassageHmp_apply (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (x y : ℝ) (j : Sneg) (i : Spos) :
    sfmFirstPassageHmp D U Ψ Ξ x y j i = sfmFirstPassageH D U Ψ Ξ x y (.inr j) (.inl i) := by
  unfold sfmFirstPassageHmp; rfl

@[simp] lemma sfmFirstPassageHpp_apply (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (x y : ℝ) (i₁ i₂ : Spos) :
    sfmFirstPassageHpp D U Ψ Ξ x y i₁ i₂ = sfmFirstPassageH D U Ψ Ξ x y (.inl i₁) (.inl i₂) := by
  unfold sfmFirstPassageHpp; rfl

/-- `[G^{(x,y)} | H^{(x,y)}] = sfmFirstPassagePair` (`L2201-2207`). -/
theorem fromCols_sfmFirstPassageG_sfmFirstPassageH (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (x y : ℝ) :
    Matrix.fromCols (sfmFirstPassageG D U Ψ Ξ x y) (sfmFirstPassageH D U Ψ Ξ x y) =
      sfmFirstPassagePair D U Ψ Ξ x y := by
  ext a (b | b) <;> simp

/-- Right-multiplying `[G^{(x,y)} | H^{(x,y)}]` by `M_den(y)` recovers `[G^{(x)} | H^{(y-x)}]`
whenever `M_den(y)` is invertible (`L2359-2403`). -/
theorem sfmFirstPassagePair_mul_den {D : Matrix Sneg Sneg ℂ} {U : Matrix Spos Spos ℂ}
    {Ψ : Matrix Spos Sneg ℂ} {Ξ : Matrix Sneg Spos ℂ} {x y : ℝ}
    (hu : IsUnit (sfmFirstPassageDen D U Ψ Ξ y)) :
    sfmFirstPassagePair D U Ψ Ξ x y * sfmFirstPassageDen D U Ψ Ξ y =
      sfmFirstPassageNum D U Ψ Ξ x y := by
  rw [sfmFirstPassagePair_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.mul_one]

/-- Structural zero blocks of `G^{(x,y)}` and `H^{(x,y)}` (`L1938-1957`):
`G_{++} = 0`, `G_{-+} = 0`, `H_{+-} = 0`, and `H_{--} = 0` whenever `M_den(y)` is invertible. -/
theorem sfmFirstPassage_zero_blocks {D : Matrix Sneg Sneg ℂ} {U : Matrix Spos Spos ℂ}
    {Ψ : Matrix Spos Sneg ℂ} {Ξ : Matrix Sneg Spos ℂ} {x y : ℝ}
    (hu : IsUnit (sfmFirstPassageDen D U Ψ Ξ y)) :
    (∀ i₁ i₂ : Spos, sfmFirstPassageG D U Ψ Ξ x y (.inl i₁) (.inl i₂) = 0) ∧
    (∀ j : Sneg, ∀ i : Spos, sfmFirstPassageG D U Ψ Ξ x y (.inr j) (.inl i) = 0) ∧
    (∀ i : Spos, ∀ j : Sneg, sfmFirstPassageH D U Ψ Ξ x y (.inl i) (.inr j) = 0) ∧
    (∀ j₁ j₂ : Sneg, sfmFirstPassageH D U Ψ Ξ x y (.inr j₁) (.inr j₂) = 0) := by
  have hmul := sfmFirstPassagePair_mul_den (x := x) hu
  have hcol_inl (i : Spos) :
      (sfmFirstPassageDen D U Ψ Ξ y) *ᵥ Pi.single (.inl (.inl i)) (1 : ℂ) =
        Pi.single (.inl (.inl i)) (1 : ℂ) := by
    ext ((a | a) | (a | a)) <;>
      simp [sfmFirstPassageDen_def, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply]
  have hcol_inr (j : Sneg) :
      (sfmFirstPassageDen D U Ψ Ξ y) *ᵥ Pi.single (.inr (.inr j)) (1 : ℂ) =
        Pi.single (.inr (.inr j)) (1 : ℂ) := by
    ext ((a | a) | (a | a)) <;>
      simp [sfmFirstPassageDen_def, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply]
  have hP_inl (a : Spos ⊕ Sneg) (i : Spos) :
      sfmFirstPassagePair D U Ψ Ξ x y a (.inl (.inl i)) = 0 := by
    have h1 : (sfmFirstPassagePair D U Ψ Ξ x y * sfmFirstPassageDen D U Ψ Ξ y) a
        (.inl (.inl i)) = 0 := by
      rw [hmul]; rcases a with a' | a' <;> simp [sfmFirstPassageNum_def]
    have h2 : (sfmFirstPassagePair D U Ψ Ξ x y * sfmFirstPassageDen D U Ψ Ξ y) a
        (.inl (.inl i)) = sfmFirstPassagePair D U Ψ Ξ x y a (.inl (.inl i)) := by
      have hv := congr_fun (Matrix.mulVec_mulVec
        (Pi.single (.inl (.inl i)) (1 : ℂ))
        (sfmFirstPassagePair D U Ψ Ξ x y) (sfmFirstPassageDen D U Ψ Ξ y)) a
      rw [hcol_inl i] at hv
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hv.symm
    exact h2.symm.trans h1
  have hP_inr (a : Spos ⊕ Sneg) (j : Sneg) :
      sfmFirstPassagePair D U Ψ Ξ x y a (.inr (.inr j)) = 0 := by
    have h1 : (sfmFirstPassagePair D U Ψ Ξ x y * sfmFirstPassageDen D U Ψ Ξ y) a
        (.inr (.inr j)) = 0 := by
      rw [hmul]; rcases a with a' | a' <;> simp [sfmFirstPassageNum_def]
    have h2 : (sfmFirstPassagePair D U Ψ Ξ x y * sfmFirstPassageDen D U Ψ Ξ y) a
        (.inr (.inr j)) = sfmFirstPassagePair D U Ψ Ξ x y a (.inr (.inr j)) := by
      have hv := congr_fun (Matrix.mulVec_mulVec
        (Pi.single (.inr (.inr j)) (1 : ℂ))
        (sfmFirstPassagePair D U Ψ Ξ x y) (sfmFirstPassageDen D U Ψ Ξ y)) a
      rw [hcol_inr j] at hv
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hv.symm
    exact h2.symm.trans h1
  exact ⟨fun i₁ i₂ ↦ hP_inl (.inl i₁) i₂, fun j i ↦ hP_inl (.inr j) i,
    fun i j ↦ hP_inr (.inl i) j, fun j₁ j₂ ↦ hP_inr (.inr j₁) j₂⟩

/-! ### 3. Diagonal Limits `G^{(x,x)}` and `H^{(x,x)}` as `y → x` (`L2195`) -/

section DiagonalLimit

open scoped Matrix.Norms.L2Operator in
private lemma continuous_exp_smul_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) : Continuous (fun y : ℝ ↦ NormedSpace.exp (y • B)) := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n ℂ) := TauCeti.normedAlgebraRatOfReal
  fun_prop

private lemma continuousAt_matrix_inv_complex {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hu : IsUnit M) :
    ContinuousAt (Inv.inv : Matrix n n ℂ → Matrix n n ℂ) M := by
  have hdet : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hu)
  exact continuousAt_matrix_inv M (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)

/-- Continuity of `y ↦ sfmFirstPassagePair D U Ψ Ξ x y` at `y = x` whenever `M_den(x)` is
invertible, establishing `G^{(x,x)} = lim_{y → x} G^{(x,y)}` and
`H^{(x,x)} = lim_{y → x} H^{(x,y)}` (`L2195`). -/
theorem continuousAt_sfmFirstPassagePair {D : Matrix Sneg Sneg ℂ} {U : Matrix Spos Spos ℂ}
    {Ψ : Matrix Spos Sneg ℂ} {Ξ : Matrix Sneg Spos ℂ} {x : ℝ}
    (hu : IsUnit (sfmFirstPassageDen D U Ψ Ξ x)) :
    ContinuousAt (fun y : ℝ ↦ sfmFirstPassagePair D U Ψ Ξ x y) x := by
  have hexpU := continuous_exp_smul_matrix U
  have hexpD := continuous_exp_smul_matrix D
  have hexpU_shift : Continuous (fun y : ℝ ↦ NormedSpace.exp ((y - x) • U)) :=
    hexpU.comp (continuous_id.sub continuous_const)
  have hnum : Continuous (fun y : ℝ ↦ sfmFirstPassageNum D U Ψ Ξ x y) := by
    refine continuous_matrix fun a b ↦ ?_
    rcases a with i | j <;> rcases b with (i' | j') | (i' | j') <;>
      simp only [sfmFirstPassageNum_def, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
        sfmFreeG_apply_inl_inl, sfmFreeG_apply_inl_inr, sfmFreeG_apply_inr_inl,
        sfmFreeG_apply_inr_inr, sfmFreeH_apply_inl_inl, sfmFreeH_apply_inl_inr,
        sfmFreeH_apply_inr_inl, sfmFreeH_apply_inr_inr, Matrix.mul_apply]
    all_goals first
      | exact continuous_const
      | exact (continuous_apply_apply _ _).comp hexpU_shift
      | exact by
          have : Continuous (fun y : ℝ ↦ NormedSpace.exp ((y - x) • U)) := hexpU_shift
          fun_prop
  have hden : Continuous (fun y : ℝ ↦ sfmFirstPassageDen D U Ψ Ξ y) := by
    refine continuous_matrix fun a b ↦ ?_
    rcases a with (i | j) | (i | j) <;> rcases b with (i' | j') | (i' | j') <;>
      simp only [sfmFirstPassageDen_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
        sfmFreeG_apply_inl_inl, sfmFreeG_apply_inl_inr, sfmFreeG_apply_inr_inl,
        sfmFreeG_apply_inr_inr, sfmFreeH_apply_inl_inl, sfmFreeH_apply_inl_inr,
        sfmFreeH_apply_inr_inl, sfmFreeH_apply_inr_inr, Matrix.mul_apply]
    all_goals first
      | exact continuous_const
      | exact (continuous_apply_apply _ _).comp hexpU
      | exact (continuous_apply_apply _ _).comp hexpD
      | exact by
          have : Continuous (fun y : ℝ ↦ NormedSpace.exp (y • U)) := hexpU
          fun_prop
  have hinv_den : ContinuousAt (fun y : ℝ ↦ (sfmFirstPassageDen D U Ψ Ξ y)⁻¹) x :=
    (continuousAt_matrix_inv_complex hu).comp hden.continuousAt
  have heq : (fun y : ℝ ↦ sfmFirstPassagePair D U Ψ Ξ x y) = fun y : ℝ ↦
      sfmFirstPassageNum D U Ψ Ξ x y * (sfmFirstPassageDen D U Ψ Ξ y)⁻¹ := by
    funext y; exact sfmFirstPassagePair_def D U Ψ Ξ x y
  rw [heq]
  refine continuousAt_pi.mpr fun a ↦ continuousAt_pi.mpr fun c ↦ ?_
  simp only [Matrix.mul_apply]
  induction (Finset.univ : Finset ((Spos ⊕ Sneg) ⊕ (Spos ⊕ Sneg))) using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (((continuous_apply_apply a j).continuousAt.comp hnum.continuousAt).mul
      ((continuous_apply_apply j c).continuousAt.comp hinv_den)).add ih

theorem tendsto_sfmFirstPassageG_diag {D : Matrix Sneg Sneg ℂ} {U : Matrix Spos Spos ℂ}
    {Ψ : Matrix Spos Sneg ℂ} {Ξ : Matrix Sneg Spos ℂ} {x : ℝ}
    (hu : IsUnit (sfmFirstPassageDen D U Ψ Ξ x)) :
    Tendsto (fun y : ℝ ↦ sfmFirstPassageG D U Ψ Ξ x y) (𝓝[>] x)
      (𝓝 (sfmFirstPassageG D U Ψ Ξ x x)) := by
  have hpair : ContinuousAt (fun y : ℝ ↦ sfmFirstPassagePair D U Ψ Ξ x y) x :=
    continuousAt_sfmFirstPassagePair hu
  have hc : ContinuousAt (fun y : ℝ ↦ sfmFirstPassageG D U Ψ Ξ x y) x :=
    continuousAt_pi.mpr fun a ↦ continuousAt_pi.mpr fun b ↦
      (continuousAt_pi.mp (continuousAt_pi.mp hpair a) (.inl b))
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

theorem tendsto_sfmFirstPassageH_diag {D : Matrix Sneg Sneg ℂ} {U : Matrix Spos Spos ℂ}
    {Ψ : Matrix Spos Sneg ℂ} {Ξ : Matrix Sneg Spos ℂ} {x : ℝ}
    (hu : IsUnit (sfmFirstPassageDen D U Ψ Ξ x)) :
    Tendsto (fun y : ℝ ↦ sfmFirstPassageH D U Ψ Ξ x y) (𝓝[>] x)
      (𝓝 (sfmFirstPassageH D U Ψ Ξ x x)) := by
  have hpair : ContinuousAt (fun y : ℝ ↦ sfmFirstPassagePair D U Ψ Ξ x y) x :=
    continuousAt_sfmFirstPassagePair hu
  have hc : ContinuousAt (fun y : ℝ ↦ sfmFirstPassageH D U Ψ Ξ x y) x :=
    continuousAt_pi.mpr fun a ↦ continuousAt_pi.mpr fun b ↦
      (continuousAt_pi.mp (continuousAt_pi.mp hpair a) (.inr b))
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

end DiagonalLimit

/-! ### 4. Parametric Derivatives of `G^{(x,y)}` and `H^{(x,y)}` (Lemmas 1 and 2) -/

section IntervalParamDeriv

variable {ι : Type*} [DecidableEq ι]
  {D : (ι → ℝ) → Matrix Sneg Sneg ℂ} {U : (ι → ℝ) → Matrix Spos Spos ℂ}
  {Ψ : (ι → ℝ) → Matrix Spos Sneg ℂ} {Ξ : (ι → ℝ) → Matrix Sneg Spos ℂ}
  {θ : ι → ℝ}

theorem isParamDiffAt_sfmFirstPassageNum (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) (x y : ℝ) :
    IsParamDiffAt (fun θ' ↦ sfmFirstPassageNum (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ := by
  have heq : (fun θ' ↦ sfmFirstPassageNum (D θ') (U θ') (Ψ θ') (Ξ θ') x y) = fun θ' ↦
      Matrix.fromCols (sfmFreeG (D θ') (Ψ θ') x) (sfmFreeH (U θ') (Ξ θ') (y - x)) := by
    funext θ'; exact sfmFirstPassageNum_def _ _ _ _ x y
  rw [heq]
  exact (isParamDiffAt_sfmFreeG hD hΨ x).hcat (isParamDiffAt_sfmFreeH hU hΞ (y - x))

theorem isParamDiffAt_sfmFirstPassageDen (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) (y : ℝ) :
    IsParamDiffAt (fun θ' ↦ sfmFirstPassageDen (D θ') (U θ') (Ψ θ') (Ξ θ') y) θ := by
  have heq : (fun θ' ↦ sfmFirstPassageDen (D θ') (U θ') (Ψ θ') (Ξ θ') y) = fun θ' ↦
      Matrix.fromBlocks 1 (sfmFreeH (U θ') (Ξ θ') y) (sfmFreeG (D θ') (Ψ θ') y) 1 := by
    funext θ'; exact sfmFirstPassageDen_def _ _ _ _ y
  rw [heq]
  exact (isParamDiffAt_const 1 θ).fromBlocks (isParamDiffAt_sfmFreeH hU hΞ y)
    (isParamDiffAt_sfmFreeG hD hΨ y) (isParamDiffAt_const 1 θ)

theorem isParamDiffAt_sfmFirstPassagePair (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) {x y : ℝ}
    (hu : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) y)) :
    IsParamDiffAt (fun θ' ↦ sfmFirstPassagePair (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ := by
  have heq : (fun θ' ↦ sfmFirstPassagePair (D θ') (U θ') (Ψ θ') (Ξ θ') x y) = fun θ' ↦
      sfmFirstPassageNum (D θ') (U θ') (Ψ θ') (Ξ θ') x y *
        (sfmFirstPassageDen (D θ') (U θ') (Ψ θ') (Ξ θ') y)⁻¹ := by
    funext θ'; exact sfmFirstPassagePair_def _ _ _ _ x y
  rw [heq]
  exact (isParamDiffAt_sfmFirstPassageNum hD hU hΨ hΞ x y).mul
    ((isParamDiffAt_sfmFirstPassageDen hD hU hΨ hΞ y).inv hu)

theorem isParamDiffAt_sfmFirstPassageG (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) {x y : ℝ}
    (hu : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) y)) :
    IsParamDiffAt (fun θ' ↦ sfmFirstPassageG (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ :=
  fun k a b ↦ isParamDiffAt_sfmFirstPassagePair hD hU hΨ hΞ hu k a (.inl b)

theorem isParamDiffAt_sfmFirstPassageH (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) {x y : ℝ}
    (hu : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) y)) :
    IsParamDiffAt (fun θ' ↦ sfmFirstPassageH (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ :=
  fun k a b ↦ isParamDiffAt_sfmFirstPassagePair hD hU hΨ hΞ hu k a (.inr b)

theorem isParamDiffAt_sfmFirstPassageHmp (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) {x y : ℝ}
    (hu : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) y)) :
    IsParamDiffAt (fun θ' ↦ sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ :=
  fun k j i ↦ isParamDiffAt_sfmFirstPassageH hD hU hΨ hΞ hu k (.inr j) (.inl i)

theorem isParamDiffAt_sfmFirstPassageHpp (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) {x y : ℝ}
    (hu : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) y)) :
    IsParamDiffAt (fun θ' ↦ sfmFirstPassageHpp (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ :=
  fun k i₁ i₂ ↦ isParamDiffAt_sfmFirstPassageH hD hU hΨ hΞ hu k (.inl i₁) (.inl i₂)

/-- `Lemma 1` (`\label{lem:GHder}`, `L1991-2092`): product-rule expansion of
`∂_θ [G^{(x,y)}(s; θ) | H^{(x,y)}(s; θ)]` with the repaired inverse `(I ⊗ M_den(y; θ)⁻¹)` on
the first summand. -/
theorem paramDeriv_sfmFirstPassagePair_lemma1 [Fintype ι]
    (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) {x y : ℝ}
    (hu : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) y)) :
    paramDeriv (fun θ' ↦ sfmFirstPassagePair (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ =
      paramDeriv (fun θ' ↦ sfmFirstPassageNum (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ *
          ((1 : Matrix ι ι ℂ) ⊗ₖ (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) y)⁻¹) +
        sfmFirstPassageNum (D θ) (U θ) (Ψ θ) (Ξ θ) x y *
          paramDeriv (fun θ' ↦ (sfmFirstPassageDen (D θ') (U θ') (Ψ θ') (Ξ θ') y)⁻¹) θ := by
  have heq : (fun θ' ↦ sfmFirstPassagePair (D θ') (U θ') (Ψ θ') (Ξ θ') x y) = fun θ' ↦
      sfmFirstPassageNum (D θ') (U θ') (Ψ θ') (Ξ θ') x y *
        (sfmFirstPassageDen (D θ') (U θ') (Ψ θ') (Ξ θ') y)⁻¹ := by
    funext θ'; exact sfmFirstPassagePair_def _ _ _ _ x y
  rw [heq]
  exact matrixProductDeriv (isParamDiffAt_sfmFirstPassageNum hD hU hΨ hΞ x y)
    ((isParamDiffAt_sfmFirstPassageDen hD hU hΨ hΞ y).inv hu)

/-- `Lemma 2` (`L2266-2355`, `I ⊗ M_den(y)⁻¹` form): implicit differentiation of the `[BOT05]`
equation `[G^{(x,y)} | H^{(x,y)}] * M_den(y) = A_num(x, y)`. -/
theorem paramDeriv_sfmFirstPassagePair_lemma2 [Fintype ι]
    (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) {x y : ℝ}
    (hu : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) y)) :
    paramDeriv (fun θ' ↦ sfmFirstPassagePair (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ =
      (paramDeriv (fun θ' ↦ sfmFirstPassageNum (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ -
        sfmFirstPassagePair (D θ) (U θ) (Ψ θ) (Ξ θ) x y *
          paramDeriv (fun θ' ↦ sfmFirstPassageDen (D θ') (U θ') (Ψ θ') (Ξ θ') y) θ) *
      ((1 : Matrix ι ι ℂ) ⊗ₖ (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) y)⁻¹) := by
  rw [paramDeriv_sfmFirstPassagePair_lemma1 hD hU hΨ hΞ hu,
    matrixInverseDeriv (isParamDiffAt_sfmFirstPassageDen hD hU hΨ hΞ y) hu,
    Matrix.sub_mul, sub_eq_add_neg, sfmFirstPassagePair_def]
  congr 1
  rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

/-- `Lemma 2` (`L2332-2354`, `(I ⊗ M_den(y))⁻¹` form): equivalent form with the matrix inverse
written outside the Kronecker product via `Matrix.inv_kronecker`. -/
theorem paramDeriv_sfmFirstPassagePair_lemma2_inv [Fintype ι]
    (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) {x y : ℝ}
    (hu : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) y)) :
    paramDeriv (fun θ' ↦ sfmFirstPassagePair (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ =
      (paramDeriv (fun θ' ↦ sfmFirstPassageNum (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ -
        sfmFirstPassagePair (D θ) (U θ) (Ψ θ) (Ξ θ) x y *
          paramDeriv (fun θ' ↦ sfmFirstPassageDen (D θ') (U θ') (Ψ θ') (Ξ θ') y) θ) *
      ((1 : Matrix ι ι ℂ) ⊗ₖ sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) y)⁻¹ := by
  rw [paramDeriv_sfmFirstPassagePair_lemma2 hD hU hΨ hΞ hu, Matrix.inv_kronecker, inv_one]

/-- Block-shuffled connection between `[∂_θ G^{(x,y)} | ∂_θ H^{(x,y)}]` (`L1995-2000`) and
`paramDeriv sfmFirstPassagePair` (`L2270-2277`). -/
theorem paramDeriv_sfmFirstPassagePair_eq_reindex
    (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) {x y : ℝ}
    (hu : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) y)) :
    paramDeriv (fun θ' ↦ sfmFirstPassagePair (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ =
      Matrix.reindex (Equiv.refl (Spos ⊕ Sneg))
        (colBlockShuffle ι (Spos ⊕ Sneg) (Spos ⊕ Sneg))
        (Matrix.fromCols
          (paramDeriv (fun θ' ↦ sfmFirstPassageG (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ)
          (paramDeriv (fun θ' ↦ sfmFirstPassageH (D θ') (U θ') (Ψ θ') (Ξ θ') x y) θ)) := by
  have heq : (fun θ' ↦ sfmFirstPassagePair (D θ') (U θ') (Ψ θ') (Ξ θ') x y) = fun θ' ↦
      Matrix.fromCols
        (sfmFirstPassageG (D θ') (U θ') (Ψ θ') (Ξ θ') x y)
        (sfmFirstPassageH (D θ') (U θ') (Ψ θ') (Ξ θ') x y) := by
    funext θ'; exact (fromCols_sfmFirstPassageG_sfmFirstPassageH _ _ _ _ x y).symm
  rw [heq]
  exact paramDeriv_fromCols (isParamDiffAt_sfmFirstPassageG hD hU hΨ hΞ hu)
    (isParamDiffAt_sfmFirstPassageH hD hU hΨ hΞ hu)

end IntervalParamDeriv

end IntervalFirstPassage

/-! ### 5. Non-Vacuous Two-Phase Witness -/

section Witness

/-- Non-vacuous witness on `Spos = Unit`, `Sneg = Unit` with `D = -2`, `U = -3`, `Ψ = 1/2`,
`Ξ = 1/3` (corresponding to `twoPhaseGen 3 2` at `s = 1`): `sfmFirstPassageDen` is invertible at
`y = 0`, and `G^{(0,0)}` and `H^{(0,0)}` evaluate to `[[0, 0], [0, 1]]` and `[[1, 0], [0, 0]]`. -/
theorem sfmFirstPassage_unit_witness :
    let D : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (-2 : ℂ)
    let U : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (-3 : ℂ)
    let Ψ : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (1 / 2 : ℂ)
    let Ξ : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (1 / 3 : ℂ)
    IsUnit (sfmFirstPassageDen D U Ψ Ξ 0) ∧
      sfmFirstPassageG D U Ψ Ξ 0 0 (.inl ()) (.inr ()) = 0 ∧
      sfmFirstPassageG D U Ψ Ξ 0 0 (.inr ()) (.inr ()) = 1 ∧
      sfmFirstPassageH D U Ψ Ξ 0 0 (.inl ()) (.inl ()) = 1 ∧
      sfmFirstPassageH D U Ψ Ξ 0 0 (.inr ()) (.inl ()) = 0 := by
  intro D U Ψ Ξ
  let invM : Matrix ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ℂ :=
    Matrix.fromBlocks
      (Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 : ℂ)) (Matrix.of fun _ _ ↦ (3 / 5 : ℂ))
        0 (Matrix.of fun _ _ ↦ (6 / 5 : ℂ)))
      (Matrix.fromBlocks (Matrix.of fun _ _ ↦ (-6 / 5 : ℂ)) 0
        (Matrix.of fun _ _ ↦ (-2 / 5 : ℂ)) 0)
      (Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ (-3 / 5 : ℂ))
        0 (Matrix.of fun _ _ ↦ (-6 / 5 : ℂ)))
      (Matrix.fromBlocks (Matrix.of fun _ _ ↦ (6 / 5 : ℂ)) 0
        (Matrix.of fun _ _ ↦ (2 / 5 : ℂ)) (Matrix.of fun _ _ ↦ (1 : ℂ)))
  have hmul : sfmFirstPassageDen D U Ψ Ξ 0 * invM = 1 := by
    ext ((_ | _) | (_ | _)) ((_ | _) | (_ | _)) <;>
      simp [sfmFirstPassageDen_def, invM, D, U, Ψ, Ξ, Matrix.mul_apply, Fintype.sum_sum_type] <;>
      norm_num
  have hmul' : invM * sfmFirstPassageDen D U Ψ Ξ 0 = 1 := by
    ext ((_ | _) | (_ | _)) ((_ | _) | (_ | _)) <;>
      simp [sfmFirstPassageDen_def, invM, D, U, Ψ, Ξ, Matrix.mul_apply, Fintype.sum_sum_type] <;>
      norm_num
  have hu : IsUnit (sfmFirstPassageDen D U Ψ Ξ 0) :=
    ⟨⟨sfmFirstPassageDen D U Ψ Ξ 0, invM, hmul, hmul'⟩, rfl⟩
  have hinv_eq : (sfmFirstPassageDen D U Ψ Ξ 0)⁻¹ = invM :=
    Matrix.inv_eq_right_inv hmul
  refine ⟨hu, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [sfmFirstPassageG_apply, sfmFirstPassageH_apply, sfmFirstPassagePair_def, hinv_eq]
    simp [sfmFirstPassageNum_def, invM, D, U, Ψ, Ξ, Matrix.mul_apply, Fintype.sum_sum_type]
    norm_num

end Witness

end Papers.arxiv_2605_21209
