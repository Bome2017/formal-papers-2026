module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew LeDuc, "An RKHS Framework for Fixed
   Effects in Permanental Process Models", arXiv:2608.17908, https://arxiv.org/abs/2608.17908.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Topology.CompactOpen

/-!
# Permanental Process Intensity, α-Permanent, and Fixed-Effects Design Operators

Formalization of Section 1 and the fixed-effects design setup of Section 2.1 from
`arXiv:2608.17908v3`:

1. **$\alpha$-weighted permanent**: `alphaPermanent` weighting each permutation `σ` by
   `α ^ (#cycles of σ)` (nontrivial cycles plus fixed points), recovering `Matrix.permanent` at
   `α = 1` and evaluating on diagonal/identity matrices.
2. **Fixed-effects predictor and permanental intensity**: `fixedEffectsPredictor` and
   `permanentalIntensity`.
3. **Continuous and $L^2(\Omega, \mu)$ design operators**: `fixedEffectsCLM`,
   `injective_fixedEffectsCLM_iff`, `fixedEffectsLpCLM`, `injective_fixedEffectsLpCLM`,
   `exists_pos_mul_norm_le_fixedEffectsLpCLM`, and the pointwise covariate vector
   `fixedEffectsVec`.

## Main declarations

* `Papers.arxiv_2608_17908.alphaPermanent`,
  `Papers.arxiv_2608_17908.alphaPermanent_one_eq_permanent`,
  `Papers.arxiv_2608_17908.alphaPermanent_diagonal`,
  `Papers.arxiv_2608_17908.alphaPermanent_one`.
* `Papers.arxiv_2608_17908.fixedEffectsPredictor`,
  `Papers.arxiv_2608_17908.permanentalIntensity`.
* `Papers.arxiv_2608_17908.fixedEffectsCLM`,
  `Papers.arxiv_2608_17908.injective_fixedEffectsCLM_iff`,
  `Papers.arxiv_2608_17908.fixedEffectsLpCLM`,
  `Papers.arxiv_2608_17908.injective_fixedEffectsLpCLM`,
  `Papers.arxiv_2608_17908.exists_pos_mul_norm_le_fixedEffectsLpCLM`,
  `Papers.arxiv_2608_17908.fixedEffectsVec`,
  `Papers.arxiv_2608_17908.inner_fixedEffectsVec`,
  `Papers.arxiv_2608_17908.continuous_fixedEffectsVec`.

## Source correspondence

* `arXiv:2608.17908v3`:
  - Section 1 (Eq. (1.5)–(1.6)):
    `alphaPermanent`, `fixedEffectsPredictor`, `permanentalIntensity`.
  - Section 2.1 (Eq. (2.2)):
    `fixedEffectsCLM`, `injective_fixedEffectsCLM_iff`, `fixedEffectsLpCLM`,
    `injective_fixedEffectsLpCLM`, `exists_pos_mul_norm_le_fixedEffectsLpCLM`.
-/

namespace Papers.arxiv_2608_17908

public section

/-! ### 1. α-Weighted Permanent -/

section AlphaPermanent

open scoped Matrix

variable {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [CommSemiring R]

/-- The $\alpha$-weighted permanent of a square matrix `M`, weighting each permutation `σ` by
`α ^ (#cycles of σ)`, where `#cycles` counts nontrivial cycles (`Multiset.card σ.cycleType`)
together with fixed points (`Fintype.card (Function.fixedPoints σ)`). -/
def alphaPermanent (α : R) (M : Matrix n n R) : R :=
  ∑ σ : Equiv.Perm n,
    α ^ (Multiset.card σ.cycleType + Fintype.card (Function.fixedPoints σ)) * ∏ i, M i (σ i)

/-- Unfolding formula for `alphaPermanent`. -/
theorem alphaPermanent_def (α : R) (M : Matrix n n R) :
    alphaPermanent α M =
      ∑ σ : Equiv.Perm n,
        α ^ (Multiset.card σ.cycleType + Fintype.card (Function.fixedPoints σ)) *
          ∏ i, M i (σ i) := by
  rfl

/-- Transposing a matrix preserves its $\alpha$-weighted permanent. -/
@[simp, grind =]
theorem alphaPermanent_transpose (α : R) (M : Matrix n n R) :
    alphaPermanent α Mᵀ = alphaPermanent α M := by
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ ↦ ?_
  have hcyc : Multiset.card σ⁻¹.cycleType = Multiset.card σ.cycleType := by
    rw [Equiv.Perm.cycleType_inv]
  have hfix : Fintype.card (Function.fixedPoints (σ⁻¹ : Equiv.Perm n)) =
      Fintype.card (Function.fixedPoints σ) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun x ↦ ⟨x.1, by
          rw [Function.mem_fixedPoints_iff]
          exact (Equiv.Perm.inv_eq_iff_eq.mp (Function.mem_fixedPoints_iff.mp x.2)).symm⟩
        invFun := fun x ↦ ⟨x.1, by
          rw [Function.mem_fixedPoints_iff]
          exact Equiv.Perm.inv_eq_iff_eq.mpr (Function.mem_fixedPoints_iff.mp x.2).symm⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [Equiv.inv_apply, hcyc, hfix]
  congr 1
  refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
  simp [Matrix.transpose_apply]

/-- At weight `α = 1`, the $\alpha$-weighted permanent equals `Matrix.permanent`. -/
@[simp, grind =]
theorem alphaPermanent_one_eq_permanent (M : Matrix n n R) :
    alphaPermanent (1 : R) M = M.permanent := by
  rw [alphaPermanent_def, Matrix.permanent]
  simp only [one_pow, one_mul]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ ↦ ?_
  refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
  simp

/-- The $\alpha$-weighted permanent of a diagonal matrix `Matrix.diagonal d` is
`∏ i, (α * d i)`. -/
@[simp, grind =]
theorem alphaPermanent_diagonal (α : R) (d : n → R) :
    alphaPermanent α (Matrix.diagonal d) = ∏ i, (α * d i) := by
  rw [alphaPermanent_def, Finset.sum_eq_single (1 : Equiv.Perm n)]
  · have hfix : Fintype.card (Function.fixedPoints (1 : Equiv.Perm n)) = Fintype.card n := by
      rw [Fintype.card_eq_nat_card, Nat.card_eq_fintype_card]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun x ↦ x.1
          invFun := fun x ↦ ⟨x, by simp⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    simp only [Equiv.Perm.cycleType_one, Multiset.card_zero, zero_add, hfix,
      Equiv.Perm.one_apply, Matrix.diagonal_apply_eq]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  · intro σ _ hσ
    obtain ⟨x, hx⟩ := not_forall.mp (mt Equiv.ext hσ)
    have hprod : ∏ i : n, Matrix.diagonal d i (σ i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) (Matrix.diagonal_apply_ne d (Ne.symm hx))
    rw [hprod, mul_zero]
  · intro h
    exact (h (Finset.mem_univ 1)).elim

/-- The $\alpha$-weighted permanent of the identity matrix is `α ^ Fintype.card n`. -/
@[simp, grind =]
theorem alphaPermanent_one (α : R) :
    alphaPermanent α (1 : Matrix n n R) = α ^ Fintype.card n := by
  rw [← Matrix.diagonal_one, alphaPermanent_diagonal]
  simp

end AlphaPermanent

/-! ### 2. Fixed-Effects Predictor, Intensity, and Design Operators -/

open ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section

section Intensity

variable {Ω : Type*} [TopologicalSpace Ω] {p : ℕ}

/-- Latent fixed-effects predictor `s ↦ X β s + g s` decomposing a spatial/temporal latent
process into a parametric linear fixed-effects term `X β` and a nonparametric random-effect
function `g`. -/
def fixedEffectsPredictor (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ))
    (β : EuclideanSpace ℝ (Fin p)) (g : Ω → ℝ) (s : Ω) : ℝ :=
  X β s + g s

/-- Unfolding formula for `fixedEffectsPredictor`. -/
theorem fixedEffectsPredictor_def (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ))
    (β : EuclideanSpace ℝ (Fin p)) (g : Ω → ℝ) (s : Ω) :
    fixedEffectsPredictor X β g s = X β s + g s := by
  rfl

omit [TopologicalSpace Ω] in
/-- Permanental Cox-process intensity `λ(s) = (c / 2) * f(s)^2` associated with a latent
function `f : Ω → ℝ` and scale parameter `c : ℝ`. -/
def permanentalIntensity (c : ℝ) (f : Ω → ℝ) (s : Ω) : ℝ :=
  (c / 2) * (f s) ^ 2

omit [TopologicalSpace Ω] in
/-- Unfolding formula for `permanentalIntensity`. -/
theorem permanentalIntensity_def (c : ℝ) (f : Ω → ℝ) (s : Ω) :
    permanentalIntensity c f s = (c / 2) * (f s) ^ 2 := by
  rfl

end Intensity

section FixedEffectsDesign

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] {p : ℕ}

/-- Fixed-effects design operator `EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)` built from a finite
tuple of continuous basis covariates `x : Fin p → C(Ω, ℝ)` via `β ↦ ∑ j, β j • x j`. -/
def fixedEffectsCLM (x : Fin p → C(Ω, ℝ)) : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ) :=
  ({ toFun := fun β ↦ ∑ j : Fin p, β j • x j
     map_add' := fun β₁ β₂ ↦ by
       simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
     map_smul' := fun r β ↦ by
       simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] } :
    EuclideanSpace ℝ (Fin p) →ₗ[ℝ] C(Ω, ℝ)).toContinuousLinearMap

omit [CompactSpace Ω] in
/-- Unfolding formula for `fixedEffectsCLM`. -/
theorem fixedEffectsCLM_def (x : Fin p → C(Ω, ℝ)) (β : EuclideanSpace ℝ (Fin p)) :
    fixedEffectsCLM x β = ∑ j : Fin p, β j • x j := by
  rfl

omit [CompactSpace Ω] in
/-- Pointwise evaluation of `fixedEffectsCLM`. -/
@[simp, grind =]
theorem fixedEffectsCLM_apply (x : Fin p → C(Ω, ℝ)) (β : EuclideanSpace ℝ (Fin p)) (s : Ω) :
    fixedEffectsCLM x β s = ∑ j : Fin p, β j * x j s := by
  rw [fixedEffectsCLM_def]
  simp [ContinuousMap.coe_sum, Finset.sum_apply]

omit [CompactSpace Ω] in
/-- Any continuous linear design operator `X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)` is
induced by its basis covariates `j ↦ X (EuclideanSpace.basisFun (Fin p) ℝ j)`. -/
theorem fixedEffectsCLM_basisFun (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) :
    fixedEffectsCLM (fun j ↦ X (EuclideanSpace.basisFun (Fin p) ℝ j)) = X := by
  ext β s
  rw [fixedEffectsCLM_apply]
  have hrepr : β = ∑ j : Fin p, β j • EuclideanSpace.basisFun (Fin p) ℝ j := by
    have h := ((EuclideanSpace.basisFun (Fin p) ℝ).sum_repr' β).symm
    refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp [PiLp.inner_apply]
  conv_rhs => rw [hrepr]
  simp [map_sum, map_smul, ContinuousMap.coe_sum, Finset.sum_apply]

omit [CompactSpace Ω] in
/-- The design operator `fixedEffectsCLM x` is injective if and only if the basis functions
`x : Fin p → C(Ω, ℝ)` are linearly independent over `ℝ`. -/
theorem injective_fixedEffectsCLM_iff (x : Fin p → C(Ω, ℝ)) :
    Function.Injective (fixedEffectsCLM x) ↔ LinearIndependent ℝ x := by
  rw [injective_iff_map_eq_zero, Fintype.linearIndependent_iff]
  constructor
  · intro h g hg
    let β : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 g
    have hβ : fixedEffectsCLM x β = 0 := by
      rw [fixedEffectsCLM_def]
      simpa [β] using hg
    have h0 := h β hβ
    intro j
    simpa [β] using congrFun (congrArg WithLp.ofLp h0) j
  · intro h β hβ
    rw [fixedEffectsCLM_def] at hβ
    have hg := h (fun j ↦ β j) hβ
    ext j
    exact hg j

/-- Pointwise fixed-effects covariate vector `x(s) ∈ EuclideanSpace ℝ (Fin p)` associated with
`X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)` at `s : Ω`, satisfying
`⟪fixedEffectsVec X s, β⟫_ℝ = X β s`. -/
def fixedEffectsVec (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (s : Ω) :
    EuclideanSpace ℝ (Fin p) :=
  ((ContinuousMap.evalCLM ℝ s).comp X).adjoint 1

omit [CompactSpace Ω] in
/-- Unfolding formula for `fixedEffectsVec`. -/
theorem fixedEffectsVec_def (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (s : Ω) :
    fixedEffectsVec X s = ((ContinuousMap.evalCLM ℝ s).comp X).adjoint 1 := by
  rfl

omit [CompactSpace Ω] in
/-- Inner product with `fixedEffectsVec X s` evaluates `X β` at `s`. -/
@[simp, grind =]
theorem inner_fixedEffectsVec (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (s : Ω)
    (β : EuclideanSpace ℝ (Fin p)) :
    ⟪fixedEffectsVec X s, β⟫_ℝ = X β s := by
  rw [fixedEffectsVec_def, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply, RCLike.inner_apply, conj_trivial,
    mul_one]

omit [CompactSpace Ω] in
/-- The covariate map `s ↦ fixedEffectsVec X s` is continuous on `Ω`. -/
theorem continuous_fixedEffectsVec (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) :
    Continuous (fixedEffectsVec X) := by
  have heq : fixedEffectsVec X = fun s ↦ ∑ j : Fin p,
      (X (EuclideanSpace.basisFun (Fin p) ℝ j) s) • EuclideanSpace.basisFun (Fin p) ℝ j := by
    ext1 s
    have hsum := ((EuclideanSpace.basisFun (Fin p) ℝ).sum_repr' (fixedEffectsVec X s)).symm
    refine hsum.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [real_inner_comm, inner_fixedEffectsVec]
  rw [heq]
  exact continuous_finsetSum _ fun j _ ↦
    (X (EuclideanSpace.basisFun (Fin p) ℝ j)).continuous.smul continuous_const

end FixedEffectsDesign

section FixedEffectsLp

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {p : ℕ}

/-- The $L^2(\Omega, \mu)$-valued fixed-effects design operator obtained by composing
`X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)` with the continuous-to-$L^2$ inclusion
`ContinuousMap.toLp 2 μ ℝ`. -/
def fixedEffectsLpCLM (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (μ : Measure Ω)
    [IsFiniteMeasure μ] : EuclideanSpace ℝ (Fin p) →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousMap.toLp 2 μ ℝ).comp X

/-- Unfolding formula for `fixedEffectsLpCLM`. -/
theorem fixedEffectsLpCLM_def (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (μ : Measure Ω)
    [IsFiniteMeasure μ] :
    fixedEffectsLpCLM X μ = (ContinuousMap.toLp 2 μ ℝ).comp X := by
  rfl

/-- Evaluation formula for `fixedEffectsLpCLM`. -/
@[simp, grind =]
theorem fixedEffectsLpCLM_apply (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (μ : Measure Ω)
    [IsFiniteMeasure μ] (β : EuclideanSpace ℝ (Fin p)) :
    fixedEffectsLpCLM X μ β = (X β).toLp 2 μ ℝ := by
  rfl

/-- Almost-everywhere representative of `fixedEffectsLpCLM X μ β`. -/
theorem coeFn_fixedEffectsLpCLM (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (μ : Measure Ω)
    [IsFiniteMeasure μ] (β : EuclideanSpace ℝ (Fin p)) :
    fixedEffectsLpCLM X μ β =ᵐ[μ] X β :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (X β)

/-- Under an open-positive finite Borel measure `μ`, injectivity of `X` into `C(Ω, ℝ)` implies
injectivity of `fixedEffectsLpCLM X μ` into `Lp ℝ 2 μ`. -/
theorem injective_fixedEffectsLpCLM {μ : Measure Ω} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)} (hX : Function.Injective X) :
    Function.Injective (fixedEffectsLpCLM X μ) :=
  (ContinuousMap.toLp_injective (E := ℝ) (p := 2) (𝕜 := ℝ) μ).comp hX

/-- Under an open-positive finite Borel measure `μ`, an injective finite-rank design operator `X`
is bounded below on $L^2(\Omega, \mu)$: there exists `m > 0` with
`m * ‖β‖ ≤ ‖fixedEffectsLpCLM X μ β‖` for all `β`. -/
theorem exists_pos_mul_norm_le_fixedEffectsLpCLM {μ : Measure Ω} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)}
    (hX : Function.Injective X) :
    ∃ m > 0, ∀ β : EuclideanSpace ℝ (Fin p), m * ‖β‖ ≤ ‖fixedEffectsLpCLM X μ β‖ := by
  have hinj : Function.Injective (fixedEffectsLpCLM X μ) := injective_fixedEffectsLpCLM hX
  obtain ⟨K, hK_pos, hK⟩ := (fixedEffectsLpCLM X μ).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr (by exact_mod_cast hK_pos), fun β ↦ ?_⟩
  have hle : ‖β‖ ≤ (K : ℝ) * ‖fixedEffectsLpCLM X μ β‖ :=
    ZeroHomClass.bound_of_antilipschitz (fixedEffectsLpCLM X μ).toLinearMap hK β
  rw [inv_mul_le_iff₀ (by exact_mod_cast hK_pos)]
  exact hle

end FixedEffectsLp

end

end

end Papers.arxiv_2608_17908
