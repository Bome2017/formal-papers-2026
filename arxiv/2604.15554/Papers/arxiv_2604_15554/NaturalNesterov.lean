module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Nouy, Agustín Somacal, "Natural
   gradient descent with momentum", arXiv:2604.15554 (v1), https://arxiv.org/abs/2604.15554.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2604_15554.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Natural Nesterov Momentum Discretizations and PDE Benchmark Identities

Formalization of classical and natural Nesterov momentum algorithms on parametrized function
manifolds, step-size clipping, physics-informed boundary ansätze, and exact PDE benchmark
identities from `arXiv:2604.15554v1` (Sections 4.1, 4.3, 5.1, 5.3, and Appendix C): classical
Nesterov updates, cross-Gram and functional-difference tangent drift projections, two-retraction
Natural Nesterov I (`NN-I`, `NN-I-FD`), single-retraction Natural Nesterov II (`NN-II`,
`NN-II-FD`) with ambient and embedded Riesz representations, un-retracted tangent evaluation,
Quasi-Natural Nesterov (`QNN-I`, `QNN-II`), exact coincidence of all six functional Nesterov
variants on linear spaces, gradient-clipping bounds, and Dirichlet/Neumann neural ansätze and
exact PDE solutions. All declarations are proved under standard Lean axioms.

## Main declarations

- **Classical Nesterov & drifts**: `classicalNesterovLookahead`, `classicalNesterovStep`,
  `classicalNesterovStep_eq_combined`, `nesterovDriftCross`, `nesterovDriftFD`,
  `tangentCombine_nesterovDriftCross`, `tangentCombine_nesterovDriftFD`.
- **Natural Nesterov I & II**: `nesterovLookahead`, `nnIParamStep`, `nnICrossParamStep`,
  `nnIFDParamStep`, `nnILookaheadFunc`, `nnIFuncStep`, `nnICross_retraction_compat`,
  `nnIFD_retraction_compat`, `shiftedGradVec`, `shiftedManifoldGrad`,
  `existsUnique_riesz_shiftedGradVec`, `riesz_shiftedGradVec_embedded`, `nnIIParamStep`,
  `nnIICrossParamStep`, `nnIIFDParamStep`, `nnIIFuncStep`, `nnIICross_retraction_compat`,
  `nnIIFD_retraction_compat`.
- **Variants, linear reduction & PDEs**: `nnTangentParamStep`, `qnnIParamStep`, `qnnIIParamStep`,
  `nesterovDriftCross_clm_eq_nesterovDriftFD`, `linearSpace_all_six_variants_func_eq`,
  `nesterovDriftCross_clm_eq_sub_of_linearIndependent`,
  `nnCrossParamStep_clm_eq_classicalNesterovStep_of_orthonormal`, `clippedStepSize`,
  `dirichletAnsatz`, `advDiffPrintedSol`, `advDiffExactSol`, `reacDiffExactSol`, `neumannAnsatz`.

## Source correspondence

- `main.tex` (`arXiv:2604.15554v1`): Section 4.1 lines 709–725;
  Section 4.3 (`\label{sec:nesterov}`, lines 978–1055: `\label{eq:dk-nesterov}`, Definition 4.7,
  line 1035); Section 5 (`\label{sec:numerics}`, lines 1075–1260);
  Appendix C (`\label{sec:appendix-nesterov}`, lines 1405–1435: `QNN-I`, `QNN-II`).

## Formalization Notes

1. Section 5.3.1 (`main.tex`, line 1216): `advDiffPrintedSol` is nonzero at `x = 0`
   (`advDiffPrintedSol_one_fifth_zero_ne_zero` at `μ = 1 / 5`). For `μ ≠ 0`, `advDiffExactSol`
   solves `-μ u''(x) + u'(x) = 1` with `u(0) = u(1) = 0` (`advDiffExactSol_pde`).
2. Section 5.3.2 (`main.tex`, line 1241): for `u(x) = cos(π x)` (`reacDiffExactSol`),
   `-u''(x) + u(x)^3` equals `π^2 cos(π x) + cos^3(π x)` rather than `π^2 cos(π x) - cos^3(π x)`
   (`reacDiffExactSol_printed_rhs_counterexample`, `reacDiffExactSol_pde_add`).
-/

public section

namespace Papers.arxiv_2604_15554

open Matrix Optimization Set Submodule
open scoped ContDiff InnerProductSpace

/-! ### Classical Nesterov Discretization (Section 4.1, lines 709–725) -/

section ClassicalNesterov
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Extrapolated Nesterov lookahead point `θk + βk • (θk - θkm)`. -/
def classicalNesterovLookahead (βk : ℝ) (θk θkm : E) : E := θk + βk • (θk - θkm)
/-- Unapplied definitional unfolding of `classicalNesterovLookahead`. -/
theorem classicalNesterovLookahead_def (βk : ℝ) (θk : E) :
    classicalNesterovLookahead βk θk = fun θkm ↦ θk + βk • (θk - θkm) := by rfl
/-- Pointwise evaluation of `classicalNesterovLookahead`. -/
@[simp, grind =] theorem classicalNesterovLookahead_apply (βk : ℝ) (θk θkm : E) :
    classicalNesterovLookahead βk θk θkm = θk + βk • (θk - θkm) := by rfl

/-- Classical Nesterov update step evaluating `g` at `classicalNesterovLookahead βk θk θkm`. -/
def classicalNesterovStep (g : E → E) (αk βk : ℝ) (θk θkm : E) : E :=
  classicalNesterovLookahead βk θk θkm - αk • g (classicalNesterovLookahead βk θk θkm)
/-- Definitional unfolding of `classicalNesterovStep`. -/
theorem classicalNesterovStep_def (g : E → E) (αk βk : ℝ) (θk θkm : E) :
    classicalNesterovStep g αk βk θk θkm = classicalNesterovLookahead βk θk θkm -
      αk • g (classicalNesterovLookahead βk θk θkm) := by rfl
/-- Combined single-step Nesterov recursion eliminating the intermediate lookahead variable. -/
theorem classicalNesterovStep_eq_combined (g : E → E) (αk βk : ℝ) (θk θkm : E) :
    classicalNesterovStep g αk βk θk θkm =
      θk + βk • (θk - θkm) - αk • g (θk + βk • (θk - θkm)) := by rfl
end ClassicalNesterov

/-! ### Natural Nesterov Drifts -/

section DriftAndNNI
variable {d : ℕ} {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private lemma tangentSpan_tangentGen_eq_tangentSpace
    (D : EuclideanSpace ℝ (Fin d) → X) (θ : EuclideanSpace ℝ (Fin d)) :
    tangentSpan (tangentGen D θ) = tangentSpace D θ := by rw [tangentSpan_def, tangentSpace_def]
private lemma dotProduct_covariancePseudoInverse_eq_zero_of_tangentCombine_eq_zero
    (ψW : Fin d → W) (b : Fin d → ℝ) {c : EuclideanSpace ℝ (Fin d)}
    (hc : tangentCombine ψW c = 0) :
    c.ofLp ⬝ᵥ ((Matrix.gram ℝ ψW).covariancePseudoInverse *ᵥ b) = 0 := by
  set GW := Matrix.gram ℝ ψW
  have hGWc : GW *ᵥ c.ofLp = 0 := (gram_mulVec_eq_zero_iff ψW c).mpr hc
  have hpen : GW.covariancePseudoInverse =
      (GW.covariancePseudoInverse * GW.covariancePseudoInverse) * GW := by
    calc GW.covariancePseudoInverse
        = GW.covariancePseudoInverse * (GW * GW.covariancePseudoInverse) := by
          rw [← Matrix.mul_assoc, Matrix.covariancePseudoInverse_mul_self_mul]
      _ = (GW.covariancePseudoInverse * GW.covariancePseudoInverse) * GW := by
          rw [(Matrix.commute_covariancePseudoInverse GW).eq, Matrix.mul_assoc]
  have hGdag_c : GW.covariancePseudoInverse *ᵥ c.ofLp = 0 := by
    conv_lhs => rw [hpen]
    rw [← mulVec_mulVec, hGWc, mulVec_zero]
  have hGt : (GW.covariancePseudoInverse)ᵀ = GW.covariancePseudoInverse :=
    (Matrix.posSemidef_covariancePseudoInverse GW).isHermitian.eq
  rw [dotProduct_mulVec, ← mulVec_transpose, hGt, hGdag_c, zero_dotProduct]

/-- Cross-Gram natural Nesterov drift `G_X(θk)† G_X(θk, θkm) (θk - θkm)`. -/
noncomputable def nesterovDriftCross (D : EuclideanSpace ℝ (Fin d) → X)
    (θk θkm : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
    (crossGram (tangentGen D θk) (tangentGen D θkm) *ᵥ (θk - θkm).ofLp))
/-- Definitional unfolding of `nesterovDriftCross`. -/
theorem nesterovDriftCross_def (D : EuclideanSpace ℝ (Fin d) → X)
    (θk θkm : EuclideanSpace ℝ (Fin d)) : nesterovDriftCross D θk θkm =
      WithLp.toLp 2 ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
        (crossGram (tangentGen D θk) (tangentGen D θkm) *ᵥ (θk - θkm).ofLp)) := by rfl
/-- Coordinate representation of `nesterovDriftCross`. -/
@[simp, grind =] theorem nesterovDriftCross_ofLp (D : EuclideanSpace ℝ (Fin d) → X)
    (θk θkm : EuclideanSpace ℝ (Fin d)) : (nesterovDriftCross D θk θkm).ofLp =
      (Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
        (crossGram (tangentGen D θk) (tangentGen D θkm) *ᵥ (θk - θkm).ofLp) := by rfl

/-- Functional-difference natural Nesterov drift `G_X(θk)† (ψ(θk), D θk - D θkm)_X`. -/
noncomputable def nesterovDriftFD (D : EuclideanSpace ℝ (Fin d) → X)
    (θk θkm : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
    innerVec (tangentGen D θk) (D θk - D θkm))
/-- Definitional unfolding of `nesterovDriftFD`. -/
theorem nesterovDriftFD_def (D : EuclideanSpace ℝ (Fin d) → X)
    (θk θkm : EuclideanSpace ℝ (Fin d)) : nesterovDriftFD D θk θkm =
      WithLp.toLp 2 ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
        innerVec (tangentGen D θk) (D θk - D θkm)) := by rfl
/-- Coordinate representation of `nesterovDriftFD`. -/
@[simp, grind =] theorem nesterovDriftFD_ofLp (D : EuclideanSpace ℝ (Fin d) → X)
    (θk θkm : EuclideanSpace ℝ (Fin d)) : (nesterovDriftFD D θk θkm).ofLp =
      (Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
        innerVec (tangentGen D θk) (D θk - D θkm) := by rfl

/-- Orthogonal projection identity for `nesterovDriftCross` on `tangentSpan (tangentGen D θk)`. -/
theorem tangentCombine_nesterovDriftCross (D : EuclideanSpace ℝ (Fin d) → X)
    (θk θkm : EuclideanSpace ℝ (Fin d)) :
    tangentCombine (tangentGen D θk) (nesterovDriftCross D θk θkm) =
      (tangentSpan (tangentGen D θk)).starProjection
        (tangentCombine (tangentGen D θkm) (θk - θkm)) :=
  tangentCombine_covariancePseudoInverse_crossGram_eq_starProjection _ _ _
/-- Orthogonal projection identity for `nesterovDriftFD` onto `tangentSpan (tangentGen D θk)`. -/
theorem tangentCombine_nesterovDriftFD (D : EuclideanSpace ℝ (Fin d) → X)
    (θk θkm : EuclideanSpace ℝ (Fin d)) :
    tangentCombine (tangentGen D θk) (nesterovDriftFD D θk θkm) =
      (tangentSpan (tangentGen D θk)).starProjection (D θk - D θkm) :=
  tangentCombine_covariancePseudoInverse_innerVec_eq_starProjection _ _

/-! ### Natural Nesterov I (`\label{def:nn-I}`, NN-I and NN-I-FD, lines 1002–1016) -/

/-- Parameter-space lookahead point `yk = θk + βk • dk` shifted along a drift vector `dk`. -/
def nesterovLookahead (βk : ℝ) (θk dk : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  θk + βk • dk
/-- Unapplied definitional unfolding of `nesterovLookahead`. -/
theorem nesterovLookahead_def (βk : ℝ) (θk : EuclideanSpace ℝ (Fin d)) :
    nesterovLookahead βk θk = fun dk ↦ θk + βk • dk := by rfl
/-- Pointwise evaluation of `nesterovLookahead`. -/
@[simp, grind =] theorem nesterovLookahead_apply (βk : ℝ) (θk dk : EuclideanSpace ℝ (Fin d)) :
    nesterovLookahead βk θk dk = θk + βk • dk := by rfl

/-- Parameter-space update of Natural Nesterov I: `yk - αk • G_W(yk)† ∇L(yk)`. -/
noncomputable def nnIParamStep {V : Type*} (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (ψWy : Fin d → W) (αk βk : ℝ) (θk dk : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let yk := nesterovLookahead βk θk dk
  yk - αk • natGradDir ψWy (paramGrad L D yk)
/-- Definitional unfolding of `nnIParamStep`. -/
theorem nnIParamStep_def {V : Type*} (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (ψWy : Fin d → W) (αk βk : ℝ) (θk dk : EuclideanSpace ℝ (Fin d)) :
    nnIParamStep L D ψWy αk βk θk dk = nesterovLookahead βk θk dk -
      αk • natGradDir ψWy (paramGrad L D (nesterovLookahead βk θk dk)) := by rfl

/-- Cross-Gram Natural Nesterov I (`NN-I`) parameter update (`dk = nesterovDriftCross`). -/
noncomputable def nnICrossParamStep (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X)
    (ψWy : Fin d → W) (αk βk : ℝ) (θk θkm : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := nnIParamStep L D ψWy αk βk θk (nesterovDriftCross D θk θkm)
/-- Definitional unfolding of `nnICrossParamStep`. -/
theorem nnICrossParamStep_def (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X) (ψWy : Fin d → W)
    (αk βk : ℝ) (θk θkm : EuclideanSpace ℝ (Fin d)) : nnICrossParamStep L D ψWy αk βk θk θkm =
      nnIParamStep L D ψWy αk βk θk (nesterovDriftCross D θk θkm) := by rfl
/-- Functional-difference Natural Nesterov I (`NN-I-FD`) parameter update. -/
noncomputable def nnIFDParamStep (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X)
    (ψWy : Fin d → W) (αk βk : ℝ) (θk θkm : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := nnIParamStep L D ψWy αk βk θk (nesterovDriftFD D θk θkm)
/-- Definitional unfolding of `nnIFDParamStep`. -/
theorem nnIFDParamStep_def (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X) (ψWy : Fin d → W)
    (αk βk : ℝ) (θk θkm : EuclideanSpace ℝ (Fin d)) : nnIFDParamStep L D ψWy αk βk θk θkm =
      nnIParamStep L D ψWy αk βk θk (nesterovDriftFD D θk θkm) := by rfl

/-- First function-space retraction `wk = R(vk + βk P^X_{T_{vk}}(mkm))` of Natural Nesterov I. -/
noncomputable def nnILookaheadFunc (D : EuclideanSpace ℝ (Fin d) → X) (βk : ℝ)
    (θk : EuclideanSpace ℝ (Fin d)) (mkm : X) : X :=
  tangentRetraction D θk (βk • (tangentSpan (tangentGen D θk)).starProjection mkm)
/-- Definitional unfolding of `nnILookaheadFunc`. -/
theorem nnILookaheadFunc_def (D : EuclideanSpace ℝ (Fin d) → X) (βk : ℝ)
    (θk : EuclideanSpace ℝ (Fin d)) (mkm : X) : nnILookaheadFunc D βk θk mkm =
      tangentRetraction D θk (βk • (tangentSpan (tangentGen D θk)).starProjection mkm) := by rfl
/-- Second function-space retraction `vkp = R(wk - αk grad_M L(wk))` of Natural Nesterov I. -/
noncomputable def nnIFuncStep (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X) (ψWy : Fin d → W)
    (αk : ℝ) (yk : EuclideanSpace ℝ (Fin d)) : X :=
  tangentRetraction D yk (-αk • manifoldGrad L D ψWy yk)
/-- Definitional unfolding of `nnIFuncStep`. -/
theorem nnIFuncStep_def (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X) (ψWy : Fin d → W)
    (αk : ℝ) (yk : EuclideanSpace ℝ (Fin d)) :
    nnIFuncStep L D ψWy αk yk = tangentRetraction D yk (-αk • manifoldGrad L D ψWy yk) := by rfl

private lemma nnILookaheadFunc_eq_of_ortho_ker (D : EuclideanSpace ℝ (Fin d) → X) (βk : ℝ)
    (θk dk : EuclideanSpace ℝ (Fin d)) (mkm : X)
    (hproj : tangentCombine (tangentGen D θk) dk =
      (tangentSpan (tangentGen D θk)).starProjection mkm)
    (hdk : ∀ c : EuclideanSpace ℝ (Fin d),
      tangentCombine (tangentGen D θk) c = 0 → c.ofLp ⬝ᵥ dk.ofLp = 0) :
    nnILookaheadFunc D βk θk mkm = D (nesterovLookahead βk θk dk) := by
  rw [nnILookaheadFunc_def, ← hproj, ← tangentCombine_smul]
  refine tangentRetraction_tangentCombine_eq_of_ortho_ker D θk (βk • dk) fun c hc ↦ ?_
  change c.ofLp ⬝ᵥ (βk • dk.ofLp) = 0; rw [dotProduct_smul, hdk c hc, smul_zero]
private lemma nnIFuncStep_eq_of_ker_iff (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X)
    (ψWy : Fin d → W) (αk βk : ℝ) (θk dk : EuclideanSpace ℝ (Fin d))
    (hker : ∀ c : EuclideanSpace ℝ (Fin d),
      tangentCombine (tangentGen D (nesterovLookahead βk θk dk)) c = 0 ↔
        tangentCombine ψWy c = 0) :
    nnIFuncStep L D ψWy αk (nesterovLookahead βk θk dk) =
      D (nnIParamStep L D ψWy αk βk θk dk) := by
  set yk := nesterovLookahead βk θk dk
  have hmg : -αk • manifoldGrad L D ψWy yk =
      tangentCombine (tangentGen D yk) (-(αk • natGradDir ψWy (paramGrad L D yk))) := by
    rw [manifoldGrad_def, ← tangentCombine_def, neg_smul, ← tangentCombine_smul,
      ← tangentCombine_neg]
  rw [nnIFuncStep_def, hmg]
  have hret := tangentRetraction_tangentCombine_eq_of_ortho_ker D yk
    (-(αk • natGradDir ψWy (paramGrad L D yk))) fun c hc ↦ by
      have h0 := dotProduct_covariancePseudoInverse_eq_zero_of_tangentCombine_eq_zero
        ψWy (paramGrad L D yk).ofLp ((hker c).mp hc)
      change c.ofLp ⬝ᵥ (-(αk • (natGradDir ψWy (paramGrad L D yk)).ofLp)) = 0
      simp [dotProduct_smul, h0]
  rw [hret, nnIParamStep_def, sub_eq_add_neg]

/-- Exact two-retraction compatibility for Cross-Gram Natural Nesterov I (`NN-I`). -/
theorem nnICross_retraction_compat (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X)
    (ψWy : Fin d → W) (αk βk : ℝ) (θk θkm : EuclideanSpace ℝ (Fin d))
    (hker : ∀ c : EuclideanSpace ℝ (Fin d),
      tangentCombine (tangentGen D
        (nesterovLookahead βk θk (nesterovDriftCross D θk θkm))) c = 0 ↔
        tangentCombine ψWy c = 0) :
    let yk := nesterovLookahead βk θk (nesterovDriftCross D θk θkm)
    nnILookaheadFunc D βk θk (tangentCombine (tangentGen D θkm) (θk - θkm)) = D yk ∧
      nnIFuncStep L D ψWy αk yk = D (nnICrossParamStep L D ψWy αk βk θk θkm) :=
  ⟨nnILookaheadFunc_eq_of_ortho_ker D βk θk _ _ (tangentCombine_nesterovDriftCross D θk θkm)
    fun _ hc ↦ dotProduct_covariancePseudoInverse_eq_zero_of_tangentCombine_eq_zero _ _ hc,
    nnIFuncStep_eq_of_ker_iff L D ψWy αk βk θk (nesterovDriftCross D θk θkm) hker⟩
/-- Two-retraction compatibility for Functional-Difference Natural Nesterov I (`NN-I-FD`). -/
theorem nnIFD_retraction_compat (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X)
    (ψWy : Fin d → W) (αk βk : ℝ) (θk θkm : EuclideanSpace ℝ (Fin d))
    (hker : ∀ c : EuclideanSpace ℝ (Fin d),
      tangentCombine (tangentGen D
        (nesterovLookahead βk θk (nesterovDriftFD D θk θkm))) c = 0 ↔
        tangentCombine ψWy c = 0) :
    let yk := nesterovLookahead βk θk (nesterovDriftFD D θk θkm)
    nnILookaheadFunc D βk θk (D θk - D θkm) = D yk ∧
      nnIFuncStep L D ψWy αk yk = D (nnIFDParamStep L D ψWy αk βk θk θkm) :=
  ⟨nnILookaheadFunc_eq_of_ortho_ker D βk θk _ _ (tangentCombine_nesterovDriftFD D θk θkm)
    fun _ hc ↦ dotProduct_covariancePseudoInverse_eq_zero_of_tangentCombine_eq_zero _ _ hc,
    nnIFuncStep_eq_of_ker_iff L D ψWy αk βk θk (nesterovDriftFD D θk θkm) hker⟩
end DriftAndNNI

/-! ### Natural Nesterov II (NN-II and NN-II-FD, lines 1017–1033) -/

section NaturalNesterovII
variable {d : ℕ} {V X W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Shifted directional-derivative covector `i ↦ fderiv ℝ L wk (tangentGen D θk i)`. -/
noncomputable def shiftedGradVec (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (wk : V) (θk : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ fderiv ℝ L wk (tangentGen D θk i))
/-- Definitional unfolding of `shiftedGradVec`. -/
theorem shiftedGradVec_def (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (wk : V) (θk : EuclideanSpace ℝ (Fin d)) :
    shiftedGradVec L D wk θk = WithLp.toLp 2 (fun i ↦ fderiv ℝ L wk (tangentGen D θk i)) := by rfl
/-- Coordinatewise evaluation of `shiftedGradVec`. -/
@[simp, grind =] theorem shiftedGradVec_ofLp_apply (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (wk : V) (θk : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (shiftedGradVec L D wk θk).ofLp i = fderiv ℝ L wk (tangentGen D θk i) := by rfl

/-- Basepoint tangent Riesz representer `ψ(θk)^T G_W(θk)† L'(wk)(ψ(θk)) ∈ tangentSpace D θk`. -/
noncomputable def shiftedManifoldGrad (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (ψWk : Fin d → W) (wk : V) (θk : EuclideanSpace ℝ (Fin d)) : V :=
  ∑ i : Fin d, (natGradDir ψWk (shiftedGradVec L D wk θk)).ofLp i • tangentGen D θk i
/-- Definitional unfolding of `shiftedManifoldGrad`. -/
theorem shiftedManifoldGrad_def (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V) (ψWk : Fin d → W)
    (wk : V) (θk : EuclideanSpace ℝ (Fin d)) : shiftedManifoldGrad L D ψWk wk θk =
      ∑ i, (natGradDir ψWk (shiftedGradVec L D wk θk)).ofLp i • tangentGen D θk i := by rfl

/-- Riesz characterization of `manifoldGradW (tangentGen D θk) (shiftedGradVec L D wk θk)`. -/
theorem eq_manifoldGradW_shiftedGradVec_iff (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X)
    (wk : X) (θk : EuclideanSpace ℝ (Fin d)) (r : X) :
    (r ∈ tangentSpace D θk ∧ ∀ z ∈ tangentSpace D θk, ⟪r, z⟫_ℝ = fderiv ℝ L wk z) ↔
      r = manifoldGradW (tangentGen D θk) (shiftedGradVec L D wk θk) := by
  rw [← tangentSpan_tangentGen_eq_tangentSpace, manifoldGradW_def, natGradDir_def,
    shiftedGradVec_def]
  exact ⟨fun ⟨hr, hinner⟩ ↦ eq_tangentCombine_covariancePseudoInverse_of_inner_eq
      (tangentGen D θk) (fderiv ℝ L wk) hr hinner,
    fun h ↦ h ▸ ⟨tangentCombine_mem_tangentSpan _ _, fun _ hz ↦
      inner_tangentCombine_covariancePseudoInverse_eq (tangentGen D θk) (fderiv ℝ L wk) hz⟩⟩

/-- Unique Riesz representation of `fderiv ℝ L wk` on `tangentSpace D θk`. -/
theorem existsUnique_riesz_shiftedGradVec (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X)
    (wk : X) (θk : EuclideanSpace ℝ (Fin d)) :
    ∃! r : X, r ∈ tangentSpace D θk ∧ ∀ z ∈ tangentSpace D θk, ⟪r, z⟫_ℝ = fderiv ℝ L wk z :=
  ⟨manifoldGradW (tangentGen D θk) (shiftedGradVec L D wk θk),
    (eq_manifoldGradW_shiftedGradVec_iff L D wk θk _).mpr rfl,
    fun r hr ↦ (eq_manifoldGradW_shiftedGradVec_iff L D wk θk r).mp hr⟩

/-- Embedded Riesz representation for `ι : W →L[ℝ] V` when `ι (ψWk i) = tangentGen D θk i`. -/
theorem riesz_shiftedGradVec_embedded (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (ι : W →L[ℝ] V) (ψWk : Fin d → W) (wk : V) (θk : EuclideanSpace ℝ (Fin d))
    (hψ : ∀ i : Fin d, ι (ψWk i) = tangentGen D θk i) :
    let rW := manifoldGradW ψWk (shiftedGradVec L D wk θk)
    rW ∈ tangentSpan ψWk ∧ (∀ z ∈ tangentSpan ψWk, ⟪rW, z⟫_ℝ = fderiv ℝ L wk (ι z)) ∧
      (∀ u ∈ tangentSpan ψWk, (∀ z ∈ tangentSpan ψWk, ⟪u, z⟫_ℝ = fderiv ℝ L wk (ι z)) → u = rW) ∧
      ι rW = shiftedManifoldGrad L D ψWk wk θk := by
  let ℓ : W →L[ℝ] ℝ := (fderiv ℝ L wk).comp ι
  have hb : (shiftedGradVec L D wk θk).ofLp = fun i ↦ ℓ (ψWk i) := by ext i; simp [ℓ, hψ i]
  have hrW : manifoldGradW ψWk (shiftedGradVec L D wk θk) = tangentCombine ψWk
      (WithLp.toLp 2 ((Matrix.gram ℝ ψWk).covariancePseudoInverse *ᵥ fun i ↦ ℓ (ψWk i))) := by
    rw [manifoldGradW_def, natGradDir_def, hb]
  refine ⟨manifoldGradW_mem_tangentSpan ψWk _, fun z hz ↦ ?_, fun u hu hinner ↦ ?_, ?_⟩
  · rw [hrW]; exact inner_tangentCombine_covariancePseudoInverse_eq ψWk ℓ hz
  · rw [hrW]; exact eq_tangentCombine_covariancePseudoInverse_of_inner_eq ψWk ℓ hu hinner
  · simp [manifoldGradW_def, tangentCombine_def, shiftedManifoldGrad_def, map_sum, map_smul, hψ]

/-- Parameter-space update of Natural Nesterov II using the single Gram pseudoinverse at `θk`. -/
noncomputable def nnIIParamStep (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V) (ψWk : Fin d → W)
    (αk βk : ℝ) (θk dk : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let yk := nesterovLookahead βk θk dk
  yk - αk • natGradDir ψWk (shiftedGradVec L D (D yk) θk)
/-- Definitional unfolding of `nnIIParamStep`. -/
theorem nnIIParamStep_def (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V) (ψWk : Fin d → W)
    (αk βk : ℝ) (θk dk : EuclideanSpace ℝ (Fin d)) : nnIIParamStep L D ψWk αk βk θk dk =
      nesterovLookahead βk θk dk -
        αk • natGradDir ψWk (shiftedGradVec L D (D (nesterovLookahead βk θk dk)) θk) := by rfl

/-- Cross-Gram Natural Nesterov II (`NN-II`) parameter update (`dk = nesterovDriftCross`). -/
noncomputable def nnIICrossParamStep (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X)
    (ψWk : Fin d → W) (αk βk : ℝ) (θk θkm : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := nnIIParamStep L D ψWk αk βk θk (nesterovDriftCross D θk θkm)
/-- Definitional unfolding of `nnIICrossParamStep`. -/
theorem nnIICrossParamStep_def (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X) (ψWk : Fin d → W)
    (αk βk : ℝ) (θk θkm : EuclideanSpace ℝ (Fin d)) : nnIICrossParamStep L D ψWk αk βk θk θkm =
      nnIIParamStep L D ψWk αk βk θk (nesterovDriftCross D θk θkm) := by rfl
/-- Functional-difference Natural Nesterov II (`NN-II-FD`) parameter update. -/
noncomputable def nnIIFDParamStep (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X)
    (ψWk : Fin d → W) (αk βk : ℝ) (θk θkm : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := nnIIParamStep L D ψWk αk βk θk (nesterovDriftFD D θk θkm)
/-- Definitional unfolding of `nnIIFDParamStep`. -/
theorem nnIIFDParamStep_def (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X) (ψWk : Fin d → W)
    (αk βk : ℝ) (θk θkm : EuclideanSpace ℝ (Fin d)) : nnIIFDParamStep L D ψWk αk βk θk θkm =
      nnIIParamStep L D ψWk αk βk θk (nesterovDriftFD D θk θkm) := by rfl

/-- Single-basepoint function-space iteration `R(vk + Δk - αk R_{T_{vk}} L'(wk))` of NN-II. -/
noncomputable def nnIIFuncStep (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X) (ψWk : Fin d → W)
    (αk βk : ℝ) (θk : EuclideanSpace ℝ (Fin d)) (mkm : X) : X :=
  let Δk := βk • (tangentSpan (tangentGen D θk)).starProjection mkm
  tangentRetraction D θk (Δk - αk • shiftedManifoldGrad L D ψWk (tangentRetraction D θk Δk) θk)
/-- Definitional unfolding of `nnIIFuncStep`. -/
theorem nnIIFuncStep_def (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X) (ψWk : Fin d → W)
    (αk βk : ℝ) (θk : EuclideanSpace ℝ (Fin d)) (mkm : X) : nnIIFuncStep L D ψWk αk βk θk mkm =
      tangentRetraction D θk (βk • (tangentSpan (tangentGen D θk)).starProjection mkm -
        αk • shiftedManifoldGrad L D ψWk
          (tangentRetraction D θk (βk • (tangentSpan (tangentGen D θk)).starProjection mkm))
          θk) := by rfl

/-- General single-basepoint retraction compatibility for Natural Nesterov II. -/
theorem nnIIFuncStep_eq_of_ortho_ker (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X)
    (ψWk : Fin d → W) (αk βk : ℝ) (θk dk : EuclideanSpace ℝ (Fin d)) (mkm : X)
    (hproj : tangentCombine (tangentGen D θk) dk =
      (tangentSpan (tangentGen D θk)).starProjection mkm)
    (hdk : ∀ c : EuclideanSpace ℝ (Fin d),
      tangentCombine (tangentGen D θk) c = 0 → c.ofLp ⬝ᵥ dk.ofLp = 0)
    (hker : ∀ c : EuclideanSpace ℝ (Fin d),
      tangentCombine (tangentGen D θk) c = 0 ↔ tangentCombine ψWk c = 0) :
    nnIIFuncStep L D ψWk αk βk θk mkm = D (nnIIParamStep L D ψWk αk βk θk dk) := by
  have hwk : tangentRetraction D θk (βk • (tangentSpan (tangentGen D θk)).starProjection mkm) =
      D (nesterovLookahead βk θk dk) := nnILookaheadFunc_eq_of_ortho_ker D βk θk dk mkm hproj hdk
  set yk := nesterovLookahead βk θk dk
  set gdir := natGradDir ψWk (shiftedGradVec L D (D yk) θk)
  have hcomb : βk • (tangentSpan (tangentGen D θk)).starProjection mkm -
      αk • shiftedManifoldGrad L D ψWk (D yk) θk =
      tangentCombine (tangentGen D θk) (βk • dk - αk • gdir) := by
    rw [← hproj, ← tangentCombine_smul, shiftedManifoldGrad_def, ← tangentCombine_def,
      ← tangentCombine_smul, ← tangentCombine_sub]
  rw [nnIIFuncStep_def, hwk, hcomb]
  have hret := tangentRetraction_tangentCombine_eq_of_ortho_ker D θk (βk • dk - αk • gdir)
    fun c hc ↦ by
      have h2 := dotProduct_covariancePseudoInverse_eq_zero_of_tangentCombine_eq_zero
        ψWk (shiftedGradVec L D (D yk) θk).ofLp ((hker c).mp hc)
      change c.ofLp ⬝ᵥ (βk • dk.ofLp - αk • gdir.ofLp) = 0
      simp [gdir, dotProduct_sub, dotProduct_smul, hdk c hc, h2]
  rw [hret, nnIIParamStep_def]; dsimp only [gdir, yk]; rw [nesterovLookahead_apply, add_sub_assoc]

/-- Exact single-basepoint retraction compatibility for Cross-Gram Natural Nesterov II. -/
theorem nnIICross_retraction_compat (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X)
    (ψWk : Fin d → W) (αk βk : ℝ) (θk θkm : EuclideanSpace ℝ (Fin d))
    (hker : ∀ c : EuclideanSpace ℝ (Fin d),
      tangentCombine (tangentGen D θk) c = 0 ↔ tangentCombine ψWk c = 0) :
    nnIIFuncStep L D ψWk αk βk θk (tangentCombine (tangentGen D θkm) (θk - θkm)) =
      D (nnIICrossParamStep L D ψWk αk βk θk θkm) :=
  nnIIFuncStep_eq_of_ortho_ker L D ψWk αk βk θk (nesterovDriftCross D θk θkm) _
    (tangentCombine_nesterovDriftCross D θk θkm)
    (fun _ hc ↦ dotProduct_covariancePseudoInverse_eq_zero_of_tangentCombine_eq_zero _ _ hc) hker

/-- Single-basepoint retraction compatibility for Functional-Difference NN-II (`NN-II-FD`). -/
theorem nnIIFD_retraction_compat (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) → X)
    (ψWk : Fin d → W) (αk βk : ℝ) (θk θkm : EuclideanSpace ℝ (Fin d))
    (hker : ∀ c : EuclideanSpace ℝ (Fin d),
      tangentCombine (tangentGen D θk) c = 0 ↔ tangentCombine ψWk c = 0) :
    nnIIFuncStep L D ψWk αk βk θk (D θk - D θkm) = D (nnIIFDParamStep L D ψWk αk βk θk θkm) :=
  nnIIFuncStep_eq_of_ortho_ker L D ψWk αk βk θk (nesterovDriftFD D θk θkm) _
    (tangentCombine_nesterovDriftFD D θk θkm)
    (fun _ hc ↦ dotProduct_covariancePseudoInverse_eq_zero_of_tangentCombine_eq_zero _ _ hc) hker

/-! ### Tangent Evaluation, Quasi-Natural Nesterov, and Linear-Space Reduction -/

/-- Un-retracted tangent-evaluation Natural Nesterov update evaluating `L'` at `D θk + Δk`. -/
noncomputable def nnTangentParamStep (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (ψWk : Fin d → W) (αk βk : ℝ) (θk dk : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let Δk := ∑ i : Fin d, (βk • dk).ofLp i • tangentGen D θk i
  nesterovLookahead βk θk dk - αk • natGradDir ψWk (shiftedGradVec L D (D θk + Δk) θk)
/-- Definitional unfolding of `nnTangentParamStep`. -/
theorem nnTangentParamStep_def (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (ψWk : Fin d → W) (αk βk : ℝ) (θk dk : EuclideanSpace ℝ (Fin d)) :
    nnTangentParamStep L D ψWk αk βk θk dk = nesterovLookahead βk θk dk - αk • natGradDir ψWk
      (shiftedGradVec L D (D θk + ∑ i : Fin d, (βk • dk).ofLp i • tangentGen D θk i) θk) := by rfl

/-- Quasi-Natural Nesterov I (`QNN-I`) parameter update with `dk = θk - θkm`. -/
noncomputable def qnnIParamStep {U : Type*} (L : U → ℝ) (D : EuclideanSpace ℝ (Fin d) → U)
    (ψWy : Fin d → W) (αk βk : ℝ) (θk θkm : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := nnIParamStep L D ψWy αk βk θk (θk - θkm)
/-- Definitional unfolding of `qnnIParamStep`. -/
theorem qnnIParamStep_def {U : Type*} (L : U → ℝ) (D : EuclideanSpace ℝ (Fin d) → U)
    (ψWy : Fin d → W) (αk βk : ℝ) (θk θkm : EuclideanSpace ℝ (Fin d)) :
    qnnIParamStep L D ψWy αk βk θk θkm = nnIParamStep L D ψWy αk βk θk (θk - θkm) := by rfl
/-- Quasi-Natural Nesterov II (`QNN-II`) parameter update with `dk = θk - θkm`. -/
noncomputable def qnnIIParamStep (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (ψWk : Fin d → W) (αk βk : ℝ) (θk θkm : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := nnIIParamStep L D ψWk αk βk θk (θk - θkm)
/-- Definitional unfolding of `qnnIIParamStep`. -/
theorem qnnIIParamStep_def (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (ψWk : Fin d → W) (αk βk : ℝ) (θk θkm : EuclideanSpace ℝ (Fin d)) :
    qnnIIParamStep L D ψWk αk βk θk θkm = nnIIParamStep L D ψWk αk βk θk (θk - θkm) := by rfl

private lemma tangentGen_clm (D : EuclideanSpace ℝ (Fin d) →L[ℝ] V)
    (θ : EuclideanSpace ℝ (Fin d)) :
    tangentGen D θ = fun i ↦ D (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  ext i; rw [tangentGen_apply, D.fderiv]
private lemma tangentCombine_tangentGen_clm (D : EuclideanSpace ℝ (Fin d) →L[ℝ] X)
    (θ c : EuclideanSpace ℝ (Fin d)) : tangentCombine (tangentGen D θ) c = D c := by
  rw [tangentCombine_def, ← fderiv_eq_sum_tangentGen D.differentiableAt c, D.fderiv]

/-- On continuous linear `D`, `nesterovDriftCross D θk θkm` equals `nesterovDriftFD D θk θkm`. -/
theorem nesterovDriftCross_clm_eq_nesterovDriftFD
    (D : EuclideanSpace ℝ (Fin d) →L[ℝ] X) (θk θkm : EuclideanSpace ℝ (Fin d)) :
    nesterovDriftCross D θk θkm = nesterovDriftFD D θk θkm := by
  rw [nesterovDriftCross_def, nesterovDriftFD_def, ← innerVec_tangentCombine,
    tangentCombine_tangentGen_clm, map_sub]
/-- On a continuous linear parameterization `D`, `nnTangentParamStep` equals `nnIIParamStep`. -/
theorem nnTangentParamStep_clm_eq_nnIIParamStep (L : V → ℝ)
    (D : EuclideanSpace ℝ (Fin d) →L[ℝ] V) (ψWk : Fin d → W)
    (αk βk : ℝ) (θk dk : EuclideanSpace ℝ (Fin d)) :
    nnTangentParamStep L D ψWk αk βk θk dk = nnIIParamStep L D ψWk αk βk θk dk := by
  rw [nnTangentParamStep_def, nnIIParamStep_def, ← fderiv_eq_sum_tangentGen D.differentiableAt,
    D.fderiv, nesterovLookahead_apply, map_add]

/-- Linear-space functional Nesterov reduction (`W = X`): for continuous linear `D` and `L`
differentiable at `wk = D θk + βk • (D θk - D θkm)`, all six variants (`NN-I`, `NN-I-FD`, `NN-II`,
`NN-II-FD`, `QNN-I`, `QNN-II`) yield the exact same `(wk, vkp)` in function space. -/
theorem linearSpace_all_six_variants_func_eq (L : X → ℝ) (D : EuclideanSpace ℝ (Fin d) →L[ℝ] X)
    (αk βk : ℝ) (θk θkm : EuclideanSpace ℝ (Fin d))
    (hL : DifferentiableAt ℝ L (D θk + βk • (D θk - D θkm))) :
    let wk := D θk + βk • (D θk - D θkm)
    let ykCross := nesterovLookahead βk θk (nesterovDriftCross D θk θkm)
    let ykFD := nesterovLookahead βk θk (nesterovDriftFD D θk θkm)
    let ykQNN := classicalNesterovLookahead βk θk θkm
    let vkp := wk - αk • manifoldGrad L D (tangentGen D ykCross) ykCross
    (D ykCross = wk ∧ D ykFD = wk ∧ D ykQNN = wk) ∧
      manifoldGrad L D (tangentGen D ykFD) ykFD =
        manifoldGrad L D (tangentGen D ykCross) ykCross ∧
      manifoldGrad L D (tangentGen D ykQNN) ykQNN =
        manifoldGrad L D (tangentGen D ykCross) ykCross ∧
      D (nnICrossParamStep L D (tangentGen D ykCross) αk βk θk θkm) = vkp ∧
      D (nnIFDParamStep L D (tangentGen D ykFD) αk βk θk θkm) = vkp ∧
      D (nnIICrossParamStep L D (tangentGen D θk) αk βk θk θkm) = vkp ∧
      D (nnIIFDParamStep L D (tangentGen D θk) αk βk θk θkm) = vkp ∧
      D (qnnIParamStep L D (tangentGen D ykQNN) αk βk θk θkm) = vkp ∧
      D (qnnIIParamStep L D (tangentGen D θk) αk βk θk θkm) = vkp := by
  intro wk ykCross ykFD ykQNN vkp
  have hykFD_eq : ykFD = ykCross := by
    simp [ykFD, ykCross, nesterovDriftCross_clm_eq_nesterovDriftFD]
  have hykQNN_eq : nesterovLookahead βk θk (θk - θkm) = ykQNN := by simp [ykQNN]
  have hD_drift : D (nesterovDriftCross D θk θkm) = D θk - D θkm := by
    rw [← tangentCombine_tangentGen_clm D θk, tangentCombine_nesterovDriftCross,
      tangentCombine_tangentGen_clm, map_sub]
    refine Submodule.starProjection_eq_self_iff.mpr ?_
    rw [← map_sub, ← tangentCombine_tangentGen_clm D θk]; exact tangentCombine_mem_tangentSpan _ _
  have hykCross : D ykCross = wk := by simp [ykCross, wk, map_add, map_smul, hD_drift]
  have hykFD : D ykFD = wk := hykFD_eq ▸ hykCross
  have hykQNN : D ykQNN = wk := by simp [ykQNN, wk, map_add, map_smul, map_sub]
  have hdir_eq : ∀ y : EuclideanSpace ℝ (Fin d), D y = wk →
      natGradDir (tangentGen D y) (paramGrad L D y) =
        natGradDir (tangentGen D θk) (shiftedGradVec L D wk θk) := fun y hy ↦ by
    have hgrad : paramGrad L D y = shiftedGradVec L D wk θk := by
      ext i; rw [paramGrad_apply (hy.symm ▸ hL) D.differentiableAt, shiftedGradVec_ofLp_apply, hy,
        tangentGen_clm D y, tangentGen_clm D θk]
    rw [hgrad, tangentGen_clm D y, tangentGen_clm D θk]
  have hmg_eq : ∀ y : EuclideanSpace ℝ (Fin d), D y = wk → manifoldGrad L D (tangentGen D y) y =
      D (natGradDir (tangentGen D θk) (shiftedGradVec L D wk θk)) := fun y hy ↦ by
    rw [manifoldGrad_def, ← tangentCombine_def, tangentCombine_tangentGen_clm, hdir_eq y hy]
  have hvkp : vkp = wk - αk • D (natGradDir (tangentGen D θk) (shiftedGradVec L D wk θk)) := by
    dsimp only [vkp]; rw [hmg_eq ykCross hykCross]
  have stepI : ∀ y δ : EuclideanSpace ℝ (Fin d), nesterovLookahead βk θk δ = y → D y = wk →
      D (nnIParamStep L D (tangentGen D y) αk βk θk δ) = vkp := fun y δ hy hDy ↦ by
    rw [nnIParamStep_def, hy, map_sub, map_smul, hDy, hdir_eq y hDy, hvkp]
  have stepII : ∀ δ : EuclideanSpace ℝ (Fin d), D (nesterovLookahead βk θk δ) = wk →
      D (nnIIParamStep L D (tangentGen D θk) αk βk θk δ) = vkp := fun δ hD ↦ by
    rw [nnIIParamStep_def, map_sub, map_smul, hD, hvkp]
  exact ⟨⟨hykCross, hykFD, hykQNN⟩, by rw [hykFD_eq],
    by rw [hmg_eq ykQNN hykQNN, hmg_eq ykCross hykCross],
    stepI ykCross _ rfl hykCross, stepI ykFD _ rfl hykFD, stepII _ hykCross, stepII _ hykFD,
    stepI ykQNN _ hykQNN_eq hykQNN, stepII _ (hykQNN_eq.symm ▸ hykQNN)⟩

/-- When `D : EuclideanSpace ℝ (Fin d) →L[ℝ] X` has linearly independent basis images `D (e_i)`,
both natural Nesterov drifts equal `θk - θkm` and `yk` equals `classicalNesterovLookahead`. -/
theorem nesterovDriftCross_clm_eq_sub_of_linearIndependent (D : EuclideanSpace ℝ (Fin d) →L[ℝ] X)
    (hlin : LinearIndependent ℝ (fun i ↦ D (EuclideanSpace.basisFun (Fin d) ℝ i)))
    (βk : ℝ) (θk θkm : EuclideanSpace ℝ (Fin d)) :
    nesterovDriftCross D θk θkm = θk - θkm ∧ nesterovDriftFD D θk θkm = θk - θkm ∧
      nesterovLookahead βk θk (nesterovDriftCross D θk θkm) =
        classicalNesterovLookahead βk θk θkm := by
  have hcross : nesterovDriftCross D θk θkm = θk - θkm := by
    have hmul := covariancePseudoInverse_mul_gram_mulVec_of_ortho_ker
      (fun i ↦ D (EuclideanSpace.basisFun (Fin d) ℝ i)) (b := (θk - θkm).ofLp) fun c hc ↦ by
        rw [tangentCombine_def] at hc
        have hc0 : c.ofLp = 0 := funext (Fintype.linearIndependent_iff.mp hlin c.ofLp hc)
        rw [hc0, zero_dotProduct]
    ext i; rw [nesterovDriftCross_ofLp, tangentGen_clm D θk, tangentGen_clm D θkm,
      crossGram_self_eq_gram, mulVec_mulVec]; exact congrFun hmul i
  exact ⟨hcross, (nesterovDriftCross_clm_eq_nesterovDriftFD D θk θkm).symm.trans hcross,
    by rw [nesterovLookahead_apply, hcross, classicalNesterovLookahead_apply]⟩

/-- When `D : EuclideanSpace ℝ (Fin d) →L[ℝ] X` has `X`-orthonormal columns `D (e_i)` and `L` is
differentiable, `nnICrossParamStep` and `nnIICrossParamStep` equal `classicalNesterovStep`. -/
theorem nnCrossParamStep_clm_eq_classicalNesterovStep_of_orthonormal
    {L : X → ℝ} (hL : Differentiable ℝ L) (D : EuclideanSpace ℝ (Fin d) →L[ℝ] X)
    (horth : Orthonormal ℝ (fun i ↦ D (EuclideanSpace.basisFun (Fin d) ℝ i)))
    (αk βk : ℝ) (θk θkm : EuclideanSpace ℝ (Fin d)) :
    let yk := nesterovLookahead βk θk (nesterovDriftCross D θk θkm)
    nnICrossParamStep L D (tangentGen D yk) αk βk θk θkm =
        classicalNesterovStep (paramGrad L D) αk βk θk θkm ∧
      nnIICrossParamStep L D (tangentGen D θk) αk βk θk θkm =
        classicalNesterovStep (paramGrad L D) αk βk θk θkm := by
  intro yk
  let ψ : Fin d → X := fun i ↦ D (EuclideanSpace.basisFun (Fin d) ℝ i)
  have hlin : LinearIndependent ℝ ψ := horth.linearIndependent
  have hyk := (nesterovDriftCross_clm_eq_sub_of_linearIndependent D hlin βk θk θkm).2.2
  have hgram : Matrix.gram ℝ ψ = 1 := by
    ext i j; rw [Matrix.gram_apply, orthonormal_iff_ite.mp horth, Matrix.one_apply]
  have hpinv : ∀ g : EuclideanSpace ℝ (Fin d), natGradDir ψ g = g := fun g ↦ by
    have hmul := covariancePseudoInverse_mul_gram_mulVec_of_ortho_ker ψ (b := g.ofLp)
      fun c hc ↦ by
        rw [tangentCombine_def] at hc
        have hc0 : c.ofLp = 0 := funext (Fintype.linearIndependent_iff.mp hlin c.ofLp hc)
        rw [hc0, zero_dotProduct]
    rw [hgram, Matrix.mul_one] at hmul; ext i; rw [natGradDir_ofLp, hgram]; exact congrFun hmul i
  have hshift : shiftedGradVec L D (D yk) θk = paramGrad L D yk := by
    ext i; rw [shiftedGradVec_ofLp_apply, paramGrad_apply (hL (D yk)) D.differentiableAt,
      tangentGen_clm D θk, tangentGen_clm D yk]
  refine ⟨by rw [nnICrossParamStep_def, nnIParamStep_def, tangentGen_clm D yk, hpinv, hyk,
    classicalNesterovStep_def], ?_⟩
  rw [nnIICrossParamStep_def, nnIIParamStep_def, tangentGen_clm D θk]
  change yk - αk • natGradDir ψ (shiftedGradVec L D (D yk) θk) = _
  rw [hshift, hpinv]; dsimp only [yk]; rw [hyk, classicalNesterovStep_def]
end NaturalNesterovII

/-! ### Gradient Norm Clipping, PINN Ansätze, and PDE Benchmarks (Section 5.1 & Section 5.3) -/

/-- Clipped step size `min (1 / ‖g‖, 1 / 10)` for `g ≠ 0` and `1 / 10` at `g = 0`. -/
noncomputable def clippedStepSize {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if g = 0 then (1 / 10 : ℝ) else min (1 / ‖g‖) (1 / 10)
/-- Definitional unfolding of `clippedStepSize`. -/
theorem clippedStepSize_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) :
    clippedStepSize g = if g = 0 then (1 / 10 : ℝ) else min (1 / ‖g‖) (1 / 10) := by rfl
/-- At `g = 0`, `clippedStepSize` takes the ceiling step size `1 / 10`. -/
@[simp] theorem clippedStepSize_zero {d : ℕ} :
    clippedStepSize (0 : EuclideanSpace ℝ (Fin d)) = (1 / 10 : ℝ) := by simp [clippedStepSize_def]
/-- For `g ≠ 0`, `clippedStepSize g = min (1 / ‖g‖) (1 / 10)`. -/
theorem clippedStepSize_of_ne_zero {d : ℕ} {g : EuclideanSpace ℝ (Fin d)} (hg : g ≠ 0) :
    clippedStepSize g = min (1 / ‖g‖) (1 / 10) := by
  rw [clippedStepSize_def, ite_eq_right_iff.mpr fun h ↦ absurd h hg]
/-- `clippedStepSize g` always belongs to `Set.Ioc 0 (1 / 10)`. -/
theorem clippedStepSize_mem_Ioc {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) :
    clippedStepSize g ∈ Set.Ioc 0 (1 / 10 : ℝ) := by
  rw [clippedStepSize_def]; split_ifs with hg
  · exact ⟨by norm_num, le_rfl⟩
  · exact ⟨lt_min (div_pos one_pos (norm_pos_iff.mpr hg)) (by norm_num), min_le_right _ _⟩
/-- Gradient norm clipping bounds the Euclidean step length `clippedStepSize g * ‖g‖` by `1`. -/
theorem clippedStepSize_mul_norm_le_one {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) :
    clippedStepSize g * ‖g‖ ≤ 1 := by
  rw [clippedStepSize_def]; split_ifs with hg
  · subst hg; simp
  · have hpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hpos.le).trans_eq
      (one_div_mul_cancel hpos.ne')

/-- Homogeneous Dirichlet-enforcing PINN ansatz `x * (1 - x) * N x` on `[0, 1]`. -/
def dirichletAnsatz (N : ℝ → ℝ) (x : ℝ) : ℝ := x * (1 - x) * N x
/-- Unapplied definitional unfolding of `dirichletAnsatz`. -/
theorem dirichletAnsatz_def (N : ℝ → ℝ) : dirichletAnsatz N = fun x ↦ x * (1 - x) * N x := by rfl
/-- Pointwise evaluation of `dirichletAnsatz`. -/
@[simp, grind =] theorem dirichletAnsatz_apply (N : ℝ → ℝ) (x : ℝ) :
    dirichletAnsatz N x = x * (1 - x) * N x := by rfl
/-- `dirichletAnsatz N` vanishes at `x = 0` for every `N : ℝ → ℝ`. -/
theorem dirichletAnsatz_zero (N : ℝ → ℝ) : dirichletAnsatz N 0 = 0 := by simp
/-- `dirichletAnsatz N` vanishes at `x = 1` for every `N : ℝ → ℝ`. -/
theorem dirichletAnsatz_one (N : ℝ → ℝ) : dirichletAnsatz N 1 = 0 := by simp

/-- Printed advection–diffusion formula `-exp(1 / μ) / (exp(1 / μ) - 1) + x + exp(1 / μ) - 1`. -/
noncomputable def advDiffPrintedSol (μ x : ℝ) : ℝ :=
  -Real.exp (1 / μ) / (Real.exp (1 / μ) - 1) + x + Real.exp (1 / μ) - 1
/-- Unapplied definitional unfolding of `advDiffPrintedSol`. -/
theorem advDiffPrintedSol_def (μ : ℝ) : advDiffPrintedSol μ =
    fun x ↦ -Real.exp (1 / μ) / (Real.exp (1 / μ) - 1) + x + Real.exp (1 / μ) - 1 := by rfl
/-- Pointwise evaluation of `advDiffPrintedSol`. -/
@[simp, grind =] theorem advDiffPrintedSol_apply (μ x : ℝ) : advDiffPrintedSol μ x =
    -Real.exp (1 / μ) / (Real.exp (1 / μ) - 1) + x + Real.exp (1 / μ) - 1 := by rfl
/-- Counterexample at `μ = 1 / 5` (`0.2`): `advDiffPrintedSol (1 / 5) 0 ≠ 0`. -/
theorem advDiffPrintedSol_one_fifth_zero_ne_zero : advDiffPrintedSol (1 / 5 : ℝ) 0 ≠ 0 := by
  rw [advDiffPrintedSol_apply, show (1 : ℝ) / (1 / 5 : ℝ) = 5 by norm_num]
  set E := Real.exp 5
  have hE : 6 < E := by linarith [Real.add_one_lt_exp (by norm_num : (5 : ℝ) ≠ 0)]
  have hEm1 : 0 < E - 1 := by linarith
  rw [show -E / (E - 1) + 0 + E - 1 = (E * (E - 3) + 1) / (E - 1) by field_simp [hEm1.ne']; ring]
  exact (div_pos (by nlinarith) hEm1).ne'

/-- Exact solution `x - (exp(x / μ) - 1) / (exp(1 / μ) - 1)` of `-μ u''(x) + u'(x) = 1`. -/
noncomputable def advDiffExactSol (μ x : ℝ) : ℝ :=
  x - (Real.exp (x / μ) - 1) / (Real.exp (1 / μ) - 1)
/-- Unapplied definitional unfolding of `advDiffExactSol`. -/
theorem advDiffExactSol_def (μ : ℝ) :
    advDiffExactSol μ = fun x ↦ x - (Real.exp (x / μ) - 1) / (Real.exp (1 / μ) - 1) := by rfl
/-- Pointwise evaluation of `advDiffExactSol`. -/
@[simp, grind =] theorem advDiffExactSol_apply (μ x : ℝ) :
    advDiffExactSol μ x = x - (Real.exp (x / μ) - 1) / (Real.exp (1 / μ) - 1) := by rfl
/-- `advDiffExactSol μ` satisfies `u(0) = 0`. -/
theorem advDiffExactSol_zero (μ : ℝ) : advDiffExactSol μ 0 = 0 := by simp
private lemma exp_one_div_sub_one_ne_zero {μ : ℝ} (hμ : μ ≠ 0) : Real.exp (1 / μ) - 1 ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ one_div_ne_zero hμ (Real.exp_injective (h.trans Real.exp_zero.symm))
/-- For every `μ ≠ 0`, `advDiffExactSol μ` satisfies `u(1) = 0`. -/
theorem advDiffExactSol_one {μ : ℝ} (hμ : μ ≠ 0) : advDiffExactSol μ 1 = 0 := by
  rw [advDiffExactSol_apply, div_self (exp_one_div_sub_one_ne_zero hμ), sub_self]
/-- `advDiffExactSol μ` is infinitely smooth (`ContDiff ℝ ⊤`) on `ℝ`. -/
theorem contDiff_advDiffExactSol (μ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (advDiffExactSol μ) := by
  rw [advDiffExactSol_def]
  exact contDiff_id.sub
    (((Real.contDiff_exp.comp (contDiff_id.div_const μ)).sub contDiff_const).div_const _)
private lemma hasDerivAt_advDiffExactSol (μ x : ℝ) :
    HasDerivAt (advDiffExactSol μ)
      (1 - Real.exp (x / μ) * (1 / μ) / (Real.exp (1 / μ) - 1)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t / μ) (1 / μ) x :=
    ((hasDerivAt_id x).div_const μ).congr_deriv (by ring)
  exact (hasDerivAt_id x).sub (((hlin.exp).sub_const 1).div_const (Real.exp (1 / μ) - 1))
/-- For `μ ≠ 0`, `advDiffExactSol μ` solves `-μ u''(x) + u'(x) = 1` on `ℝ`. -/
theorem advDiffExactSol_pde {μ : ℝ} (hμ : μ ≠ 0) (x : ℝ) :
    -μ * deriv (deriv (advDiffExactSol μ)) x + deriv (advDiffExactSol μ) x = 1 := by
  have hd2 : HasDerivAt (deriv (advDiffExactSol μ))
      (0 - Real.exp (x / μ) * (1 / μ) * (1 / μ) / (Real.exp (1 / μ) - 1)) x := by
    rw [funext fun t ↦ (hasDerivAt_advDiffExactSol μ t).deriv]
    have hlin : HasDerivAt (fun t : ℝ ↦ t / μ) (1 / μ) x :=
      ((hasDerivAt_id x).div_const μ).congr_deriv (by ring)
    exact (hasDerivAt_const x (1 : ℝ)).sub
      (((hlin.exp).mul_const (1 / μ)).div_const (Real.exp (1 / μ) - 1))
  rw [hd2.deriv, (hasDerivAt_advDiffExactSol μ x).deriv]
  have hne1 := exp_one_div_sub_one_ne_zero hμ; field_simp [hμ, hne1]; ring

/-- Exact benchmark profile `cos(π x)` for the 1D nonlinear reaction–diffusion PDE. -/
noncomputable def reacDiffExactSol (x : ℝ) : ℝ := Real.cos (Real.pi * x)
/-- Unapplied definitional unfolding of `reacDiffExactSol`. -/
theorem reacDiffExactSol_def : reacDiffExactSol = fun x ↦ Real.cos (Real.pi * x) := by rfl
/-- Pointwise evaluation of `reacDiffExactSol`. -/
@[simp, grind =] theorem reacDiffExactSol_apply (x : ℝ) :
    reacDiffExactSol x = Real.cos (Real.pi * x) := by rfl
private lemma deriv_reacDiffExactSol (x : ℝ) :
    deriv reacDiffExactSol x = -Real.pi * Real.sin (Real.pi * x) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x :=
    ((hasDerivAt_id x).const_mul Real.pi).congr_deriv (mul_one Real.pi)
  rw [reacDiffExactSol_def, (hlin.cos).deriv]; ring
private lemma deriv2_reacDiffExactSol (x : ℝ) :
    deriv (deriv reacDiffExactSol) x = -Real.pi ^ 2 * Real.cos (Real.pi * x) := by
  rw [funext deriv_reacDiffExactSol]
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x :=
    ((hasDerivAt_id x).const_mul Real.pi).congr_deriv (mul_one Real.pi)
  rw [((hlin.sin).const_mul (-Real.pi)).deriv]; ring
/-- `reacDiffExactSol` satisfies the left homogeneous Neumann boundary condition at `x = -1`. -/
@[simp] theorem deriv_reacDiffExactSol_neg_one : deriv reacDiffExactSol (-1) = 0 := by
  rw [deriv_reacDiffExactSol]; simp [Real.sin_pi]
/-- `reacDiffExactSol` satisfies the right homogeneous Neumann boundary condition at `x = 1`. -/
@[simp] theorem deriv_reacDiffExactSol_one : deriv reacDiffExactSol 1 = 0 := by
  rw [deriv_reacDiffExactSol]; simp [Real.sin_pi]
/-- Counterexample at `x = 0` showing `-u''(0) + u(0)^3 = π^2 + 1 ≠ π^2 cos(0) - cos^3(0)`. -/
theorem reacDiffExactSol_printed_rhs_counterexample :
    -deriv (deriv reacDiffExactSol) 0 + (reacDiffExactSol 0) ^ 3 = Real.pi ^ 2 + 1 ∧
      -deriv (deriv reacDiffExactSol) 0 + (reacDiffExactSol 0) ^ 3 ≠
        Real.pi ^ 2 * Real.cos (Real.pi * 0) - (Real.cos (Real.pi * 0)) ^ 3 := by
  have hval : -deriv (deriv reacDiffExactSol) 0 + (reacDiffExactSol 0) ^ 3 = Real.pi ^ 2 + 1 := by
    rw [deriv2_reacDiffExactSol, reacDiffExactSol_apply]; simp
  refine ⟨hval, ?_⟩; rw [hval]; simp only [mul_zero, Real.cos_zero, mul_one, one_pow]; linarith
/-- Repaired reaction–diffusion identity `-u''(x) + u(x)^3 = π^2 cos(π x) + cos^3(π x)`. -/
theorem reacDiffExactSol_pde_add (x : ℝ) :
    -deriv (deriv reacDiffExactSol) x + (reacDiffExactSol x) ^ 3 =
      Real.pi ^ 2 * Real.cos (Real.pi * x) + (Real.cos (Real.pi * x)) ^ 3 := by
  rw [deriv2_reacDiffExactSol, reacDiffExactSol_apply]; ring
/-- Dual repaired identity `-u''(x) - u(x)^3 = π^2 cos(π x) - cos^3(π x)` for all `x : ℝ`. -/
theorem reacDiffExactSol_pde_sub (x : ℝ) :
    -deriv (deriv reacDiffExactSol) x - (reacDiffExactSol x) ^ 3 =
      Real.pi ^ 2 * Real.cos (Real.pi * x) - (Real.cos (Real.pi * x)) ^ 3 := by
  rw [deriv2_reacDiffExactSol, reacDiffExactSol_apply]; ring

/-- Neumann-enforcing PINN ansatz `N x * (1 - x)^2 * (1 + x)^2 + c + a * (x^3 / 3 - x)`. -/
noncomputable def neumannAnsatz (N : ℝ → ℝ) (a c x : ℝ) : ℝ :=
  N x * (1 - x) ^ 2 * (1 + x) ^ 2 + c + a * (x ^ 3 / 3 - x)
/-- Unapplied definitional unfolding of `neumannAnsatz`. -/
theorem neumannAnsatz_def (N : ℝ → ℝ) (a c : ℝ) : neumannAnsatz N a c =
    fun x ↦ N x * (1 - x) ^ 2 * (1 + x) ^ 2 + c + a * (x ^ 3 / 3 - x) := by rfl
/-- Pointwise evaluation of `neumannAnsatz`. -/
@[simp, grind =] theorem neumannAnsatz_apply (N : ℝ → ℝ) (a c x : ℝ) :
    neumannAnsatz N a c x = N x * (1 - x) ^ 2 * (1 + x) ^ 2 + c + a * (x ^ 3 / 3 - x) := by rfl
private lemma hasDerivAt_neumannAnsatz {N : ℝ → ℝ} {a c x d : ℝ} (hN : HasDerivAt N d x) :
    HasDerivAt (neumannAnsatz N a c)
      ((d * (1 - x) ^ 2 + N x * (2 * (1 - x) ^ 1 * (0 - 1))) * (1 + x) ^ 2 +
        N x * (1 - x) ^ 2 * (2 * (1 + x) ^ 1 * (0 + 1)) +
        a * (3 * x ^ (3 - 1) * 1 / 3 - 1)) x := by
  have hp1 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 2
  have hp2 := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).pow 2
  have hcub := ((((hasDerivAt_id x).pow 3).div_const 3).sub (hasDerivAt_id x)).const_mul a
  exact (((hN.mul hp1).mul hp2 |>.add_const c).add hcub).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
/-- Every differentiable `N : ℝ → ℝ` gives `deriv (neumannAnsatz N a c) (±1) = 0`. -/
theorem deriv_neumannAnsatz_boundary {N : ℝ → ℝ} (hN : Differentiable ℝ N) (a c : ℝ) :
    deriv (neumannAnsatz N a c) (-1) = 0 ∧ deriv (neumannAnsatz N a c) 1 = 0 :=
  ⟨by rw [(hasDerivAt_neumannAnsatz (hN (-1)).hasDerivAt).deriv]; ring,
    by rw [(hasDerivAt_neumannAnsatz (hN 1).hasDerivAt).deriv]; ring⟩

end Papers.arxiv_2604_15554
