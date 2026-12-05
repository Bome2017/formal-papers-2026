module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanakorn Udomworarat, Ignacio Brevis,
   Kristoffer G. van der Zee, Sergio Rojas, "Neural network approximation in discrete dual norms
   with adaptive test spaces", arXiv:2606.20972, https://arxiv.org/abs/2606.20972. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.DirichletNeumann
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.AdaptiveMarking
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elliptic Model Formulations, Practical Adaptive RVPINN Algorithm, and Benchmark Solutions

This module formalizes the motivational second-order elliptic Dirichlet formulations and the
practical adaptive algorithm and analytical benchmark solutions for robust variational
physics-informed neural networks (RVPINNs):

1. **Strong-BC elliptic formulation**: uniform ellipticity bounds `0 < a_min ≤ a(x) ≤ a_max`,
   weighted energy inner-product form `strongEnergyForm V₀ := innerSL ℝ`, boundedness with
   constant `μ = 1`, exact nonzero-supremum and inf-sup stability with `α = 1`, adjoint
   nondegeneracy, and unique solvability of the strong Dirichlet problem.
2. **Composite residual weak-BC formulation**: boundary-augmented graph embedding
   `augmentedEmbedding γ : U₀ →L[ℝ] WithLp 2 (U₀ × T_trace)` satisfying
   `‖Φ w‖ ^ 2 = ‖w‖ ^ 2 + ‖γ w‖ ^ 2`, product test space `WithLp 2 (γ.ker × V_Γ)`, composite
   bilinear form `compositeBilinForm γ pairing`, boundedness with `μ = 1`, orthogonal harmonic
   decomposition `w = w₀ + H_a (γ w)`, intermediate dual-norm identity
   `‖b_comp w‖ = Real.sqrt (‖w₀‖ ^ 2 + ‖γ w‖ ^ 2)`, trial norm comparison with
   `C = Real.sqrt (max 1 (1 + C_H ^ 2))`, inf-sup stability with `α = C⁻¹`, adjoint
   nondegeneracy, and a concrete non-degenerate witness on `WithLp 2 (ℝ × ℝ)`.
3. **Practical adaptive algorithm and benchmark PDE solutions**: equivalence of Dörfler bulk
   marking with `FiniteElement.IsDorflerMarked`, existence of minimal-cardinality Dörfler marked
   subsets, composite two-grid estimators with balanced separate domain/boundary marking
   bounded by `2 * min M_Ω.card M_Γ.card`, and exact analytical PDE identities for the smooth
   Poisson, radial kink interface, and L-shaped singular Poisson benchmarks.

## Main declarations

* `Papers.arxiv_2606_20972.IsUniformlyElliptic`,
  `Papers.arxiv_2606_20972.IsUniformlyElliptic.mul_norm_sq_bounds`: uniform ellipticity and
  weighted energy norm bounds.
* `Papers.arxiv_2606_20972.strongEnergyForm`,
  `Papers.arxiv_2606_20972.sSup_strongEnergyForm_eq_norm`,
  `Papers.arxiv_2606_20972.strongEnergyForm_satisfiesInfSupWith`,
  `Papers.arxiv_2606_20972.strongEnergyForm_isAdjointNondegenerate`: strong-BC weighted energy
  formulation.
* `Papers.arxiv_2606_20972.augmentedEmbedding`,
  `Papers.arxiv_2606_20972.compositeBilinForm`,
  `Papers.arxiv_2606_20972.norm_compositeBilinForm_apply`,
  `Papers.arxiv_2606_20972.compositeBilinForm_infSup_bound`,
  `Papers.arxiv_2606_20972.compositeBilinForm_isAdjointNondegenerate`,
  `Papers.arxiv_2606_20972.exists_compositeBilinForm_planeL2_witness`: composite residual
  weak-BC formulation and concrete witness.
* `Papers.arxiv_2606_20972.isDorflerMarked_sqrt_iff`,
  `Papers.arxiv_2606_20972.exists_minimal_dorfler_marking`,
  `Papers.arxiv_2606_20972.compositeGlobalEstimator`,
  `Papers.arxiv_2606_20972.balancedSeparateMark`,
  `Papers.arxiv_2606_20972.card_balancedSeparateMark_le`: adaptive marking and two-grid
  composite estimators.
* `Papers.arxiv_2606_20972.smoothPoissonSol_pde`,
  `Papers.arxiv_2606_20972.interfaceRadialSol_continuousAt`,
  `Papers.arxiv_2606_20972.interfaceRadialSol_radial_pde_branch`,
  `Papers.arxiv_2606_20972.singularPolarSol_polar_laplace`: exact analytical identities for the
  three benchmark problems.

## Source correspondence

Corresponds to `ex_article.tex`, Sections 2 and 6:
* `\eqref{eq:ellipticity_a}`: `IsUniformlyElliptic`, `IsUniformlyElliptic.mul_norm_sq_bounds`,
  `IsUniformlyElliptic.sqrt_smul_norm_sq_bounds`.
* `\eqref{eq:strong_bc_model}`–`\eqref{eq:bound_inf_sup_strong_impose}`: `strongEnergyForm`,
  `strongEnergyForm_le`, `sSup_strongEnergyForm_eq_norm`, `strongEnergyForm_satisfiesInfSupWith`,
  `strongEnergyForm_isAdjointNondegenerate`, `existsUnique_strongDirichlet`.
* `\eqref{eq:U_norm_weak_bc}`–`\eqref{eq:composite_infsup}` and Remark in Section 3.1:
  `augmentedEmbedding`, `norm_augmentedEmbedding_sq`, `compositeBilinForm`,
  `compositeBilinForm_le`, `zeroTracePart`, `inner_zeroTracePart_harmonicLift`,
  `norm_sq_eq_norm_zeroTracePart_sq_add_norm_harmonicLift_sq`, `norm_compositeBilinForm_apply`,
  `norm_augmentedEmbedding_le`, `compositeBilinForm_infSup_bound`,
  `compositeBilinForm_isAdjointNondegenerate`.
* `\eqref{Dorfler marking}` and Algorithm 1: `isDorflerMarked_sqrt_iff`,
  `exists_minimal_dorfler_marking`.
* `\eqref{Poisson smooth}`: `smoothPoissonSol`, `smoothPoissonSol_pde`,
  `smoothPoissonSol_eq_zero_of_left_mem`, `smoothPoissonSol_eq_zero_of_right_mem`.
* `\eqref{elliptic interface}`–`\eqref{Eq: sol interface}`: `interfaceRadialSol`,
  `interfaceRadialSol_continuousAt`, `interfaceRadialSol_flux_left`,
  `interfaceRadialSol_flux_right`, `interfaceRadialSol_deriv_jump`,
  `interfaceRadialSol_radial_pde_branch`.
* `\eqref{Poisson problem}`–`\eqref{Eq: L-shape sol}` and `\eqref{Eq: two-grid indicator2}`–
  `\eqref{Eq: global estimator2}`: `singularPolarSol`, `singularPolarSol_polar_laplace`,
  `compositeLocalIndicatorSq`, `compositeGlobalEstimator`, `balancedSeparateMark`,
  `card_balancedSeparateMark_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2606_20972

/-! ### 1. Strong-BC Elliptic Formulation -/

section UniformEllipticity

variable {Ω : Type*}

/-- Uniform ellipticity `0 < a_min ≤ a(x) ≤ a_max` of a scalar diffusion coefficient `a : Ω → ℝ`. -/
def IsUniformlyElliptic (a : Ω → ℝ) (a_min a_max : ℝ) : Prop :=
  0 < a_min ∧ ∀ x : Ω, a_min ≤ a x ∧ a x ≤ a_max

/-- Definitional expansion of `IsUniformlyElliptic`. -/
lemma isUniformlyElliptic_def (a : Ω → ℝ) (a_min a_max : ℝ) :
    IsUniformlyElliptic a a_min a_max =
      (0 < a_min ∧ ∀ x : Ω, a_min ≤ a x ∧ a x ≤ a_max) := by rfl

/-- Equivalence characterization of `IsUniformlyElliptic`. -/
@[simp, grind =]
lemma isUniformlyElliptic_iff {a : Ω → ℝ} {a_min a_max : ℝ} :
    IsUniformlyElliptic a a_min a_max ↔
      0 < a_min ∧ ∀ x : Ω, a_min ≤ a x ∧ a x ≤ a_max := by rfl

/-- Pointwise weighted energy norm bounds `a_min * ‖g‖ ^ 2 ≤ a(x) * ‖g‖ ^ 2 ≤ a_max * ‖g‖ ^ 2`
from uniform ellipticity. -/
theorem IsUniformlyElliptic.mul_norm_sq_bounds {a : Ω → ℝ} {a_min a_max : ℝ}
    (ha : IsUniformlyElliptic a a_min a_max) {E : Type*} [SeminormedAddCommGroup E]
    (x : Ω) (g : E) :
    a_min * ‖g‖ ^ 2 ≤ a x * ‖g‖ ^ 2 ∧ a x * ‖g‖ ^ 2 ≤ a_max * ‖g‖ ^ 2 :=
  ⟨mul_le_mul_of_nonneg_right (ha.2 x).1 (sq_nonneg _),
   mul_le_mul_of_nonneg_right (ha.2 x).2 (sq_nonneg _)⟩

/-- Pointwise weighted gradient norm bounds `a_min * ‖g‖ ^ 2 ≤ ‖√(a x) • g‖ ^ 2 ≤ a_max * ‖g‖ ^ 2`
for the `a^{1/2}`-weighted energy expression. -/
theorem IsUniformlyElliptic.sqrt_smul_norm_sq_bounds {a : Ω → ℝ} {a_min a_max : ℝ}
    (ha : IsUniformlyElliptic a a_min a_max) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x : Ω) (g : E) :
    a_min * ‖g‖ ^ 2 ≤ ‖Real.sqrt (a x) • g‖ ^ 2 ∧
      ‖Real.sqrt (a x) • g‖ ^ 2 ≤ a_max * ‖g‖ ^ 2 := by
  have hax : 0 ≤ a x := le_trans ha.1.le (ha.2 x).1
  have hsq : ‖Real.sqrt (a x) • g‖ ^ 2 = a x * ‖g‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hax]
  rw [hsq]
  exact ha.mul_norm_sq_bounds x g

end UniformEllipticity

section StrongBC

/-- The strong-BC bilinear form `b₀(w, v) = ⟪w, v⟫_ℝ` on a real Hilbert space `V₀` equipped with
the weighted energy inner product. -/
def strongEnergyForm (V₀ : Type*) [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] :
    V₀ →L[ℝ] V₀ →L[ℝ] ℝ :=
  innerSL ℝ

/-- Definitional expansion of `strongEnergyForm`. -/
lemma strongEnergyForm_def (V₀ : Type*) [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] :
    strongEnergyForm V₀ = innerSL ℝ := by rfl

variable {V₀ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]

/-- Pointwise evaluation of `strongEnergyForm`. -/
@[simp, grind =]
lemma strongEnergyForm_apply (w v : V₀) :
    strongEnergyForm V₀ w v = ⟪w, v⟫_ℝ := by rfl

/-- Boundedness of `strongEnergyForm V₀` with constant `μ = 1`: `b₀ w v ≤ 1 * ‖w‖ * ‖v‖`. -/
theorem strongEnergyForm_le (w v : V₀) :
    strongEnergyForm V₀ w v ≤ 1 * ‖w‖ * ‖v‖ := by
  rw [strongEnergyForm_apply, one_mul]
  exact real_inner_le_norm w v

/-- Exact dual norm identity `‖strongEnergyForm V₀ w‖ = ‖w‖` by Riesz isometry. -/
@[simp]
theorem norm_strongEnergyForm_apply [CompleteSpace V₀] (w : V₀) :
    ‖strongEnergyForm V₀ w‖ = ‖w‖ := by
  have heq : strongEnergyForm V₀ w = InnerProductSpace.toDual ℝ V₀ w := by
    ext v
    rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ V₀).norm_map w

/-- Exact nonzero-supremum identity `sSup { b₀ w v / ‖v‖ | v ≠ 0 } = ‖w‖` for the strong-BC
energy form. -/
theorem sSup_strongEnergyForm_eq_norm (w : V₀) :
    sSup { r : ℝ | ∃ v : V₀, v ≠ 0 ∧ r = strongEnergyForm V₀ w v / ‖v‖ } = ‖w‖ := by
  set S : Set ℝ := { r : ℝ | ∃ v : V₀, v ≠ 0 ∧ r = strongEnergyForm V₀ w v / ‖v‖ }
  have hbdd : BddAbove S := by
    refine ⟨‖w‖, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    rw [div_le_iff₀ (norm_pos_iff.mpr hv), strongEnergyForm_apply]
    exact real_inner_le_norm w v
  rcases eq_or_ne w 0 with rfl | hw
  · have hsub : S ⊆ {0} := by
      rintro _ ⟨v, _, rfl⟩
      simp
    rcases S.eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · refine le_antisymm (csSup_le hne fun r hr ↦ ?_) ?_
      · have hr0 : r = 0 := by simpa using hsub hr
        rw [norm_zero]
        exact le_of_eq hr0
      · obtain ⟨r, hr⟩ := hne
        have hr0 : r = 0 := by simpa using hsub hr
        rw [norm_zero, ← hr0]
        exact le_csSup hbdd hr
  · have hmem : ‖w‖ ∈ S := by
      refine ⟨w, hw, ?_⟩
      rw [strongEnergyForm_apply, real_inner_self_eq_norm_sq, sq,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hw)]
    exact le_antisymm (csSup_le ⟨‖w‖, hmem⟩ fun _ ⟨v, hv, hr⟩ ↦ by
      rw [hr, div_le_iff₀ (norm_pos_iff.mpr hv), strongEnergyForm_apply]
      exact real_inner_le_norm w v) (le_csSup hbdd hmem)

/-- Inf-sup stability of `strongEnergyForm V₀` with constant `α = 1`. -/
theorem strongEnergyForm_satisfiesInfSupWith [CompleteSpace V₀] :
    (strongEnergyForm V₀).SatisfiesInfSupWith 1 :=
  ContinuousLinearMap.satisfiesInfSupWith_iff.mpr
    ⟨zero_lt_one, fun w ↦ by rw [one_mul, norm_strongEnergyForm_apply]⟩

/-- Adjoint nondegeneracy of `strongEnergyForm V₀`. -/
theorem strongEnergyForm_isAdjointNondegenerate :
    (strongEnergyForm V₀).IsAdjointNondegenerate :=
  ContinuousLinearMap.isAdjointNondegenerate_iff.mpr fun v hv ↦ by
    have hvv : ⟪v, v⟫_ℝ = 0 := hv v
    exact inner_self_eq_zero.mp hvv

/-- Unique variational solvability of the strong-BC Dirichlet problem `b₀(u₀, v) = l₀(v)`. -/
theorem existsUnique_strongDirichlet [CompleteSpace V₀] (l₀ : StrongDual ℝ V₀) :
    ∃! u₀ : V₀, ∀ v : V₀, strongEnergyForm V₀ u₀ v = l₀ v :=
  (strongEnergyForm V₀).existsUnique_of_satisfiesInfSupWith
    strongEnergyForm_satisfiesInfSupWith strongEnergyForm_isAdjointNondegenerate l₀

end StrongBC

/-! ### 2. Composite Residual Weak-BC Formulation -/

section CompositeBasic

variable {U₀ T_trace V_Γ : Type*}
  [NormedAddCommGroup U₀] [InnerProductSpace ℝ U₀]
  [NormedAddCommGroup T_trace] [NormedSpace ℝ T_trace]
  [NormedAddCommGroup V_Γ] [InnerProductSpace ℝ V_Γ]

/-- Boundary-augmented graph embedding `Φ : U₀ →L[ℝ] WithLp 2 (U₀ × T_trace)` sending
`w ↦ WithLp.toLp 2 (w, γ w)`. -/
def augmentedEmbedding (γ : U₀ →L[ℝ] T_trace) : U₀ →L[ℝ] WithLp 2 (U₀ × T_trace) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ U₀ T_trace).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ U₀).prod γ)

/-- Definitional expansion of `augmentedEmbedding`. -/
lemma augmentedEmbedding_def (γ : U₀ →L[ℝ] T_trace) :
    augmentedEmbedding γ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ U₀ T_trace).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ U₀).prod γ) := by rfl

/-- Pointwise evaluation of `augmentedEmbedding`. -/
@[simp, grind =]
lemma augmentedEmbedding_apply (γ : U₀ →L[ℝ] T_trace) (w : U₀) :
    augmentedEmbedding γ w = WithLp.toLp 2 (w, γ w) := by rfl

/-- Squared boundary-augmented trial norm `‖Φ w‖ ^ 2 = ‖w‖ ^ 2 + ‖γ w‖ ^ 2`. -/
theorem norm_augmentedEmbedding_sq (γ : U₀ →L[ℝ] T_trace) (w : U₀) :
    ‖augmentedEmbedding γ w‖ ^ 2 = ‖w‖ ^ 2 + ‖γ w‖ ^ 2 := by
  rw [augmentedEmbedding_apply, WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- Coercive lower norm comparison `1 * ‖w‖ ≤ ‖Φ w‖` for the graph embedding. -/
theorem norm_le_norm_augmentedEmbedding (γ : U₀ →L[ℝ] T_trace) (w : U₀) :
    ‖w‖ ≤ ‖augmentedEmbedding γ w‖ := by
  have hsq : ‖w‖ ^ 2 ≤ ‖augmentedEmbedding γ w‖ ^ 2 := by
    rw [norm_augmentedEmbedding_sq]
    linarith [sq_nonneg ‖γ w‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- Composite bilinear form `b_comp(w, (v, q)) = ⟪w, v⟫_ℝ + pairing (γ w) q` on
`U₀ × WithLp 2 (γ.ker × V_Γ)`. -/
def compositeBilinForm (γ : U₀ →L[ℝ] T_trace) (pairing : T_trace →L[ℝ] V_Γ →L[ℝ] ℝ) :
    U₀ →L[ℝ] WithLp 2 (γ.ker × V_Γ) →L[ℝ] ℝ :=
  let b_int : U₀ →L[ℝ] U₀ →L[ℝ] ℝ := innerSL ℝ
  b_int.bilinearComp (ContinuousLinearMap.id ℝ U₀)
      (γ.ker.subtypeL.comp (WithLp.fstL 2 ℝ γ.ker V_Γ)) +
    (pairing.comp γ).bilinearComp (ContinuousLinearMap.id ℝ U₀)
      (WithLp.sndL 2 ℝ γ.ker V_Γ)

/-- Definitional expansion of `compositeBilinForm`. -/
lemma compositeBilinForm_def (γ : U₀ →L[ℝ] T_trace) (pairing : T_trace →L[ℝ] V_Γ →L[ℝ] ℝ) :
    compositeBilinForm γ pairing =
      let b_int : U₀ →L[ℝ] U₀ →L[ℝ] ℝ := innerSL ℝ
      b_int.bilinearComp (ContinuousLinearMap.id ℝ U₀)
          (γ.ker.subtypeL.comp (WithLp.fstL 2 ℝ γ.ker V_Γ)) +
        (pairing.comp γ).bilinearComp (ContinuousLinearMap.id ℝ U₀)
          (WithLp.sndL 2 ℝ γ.ker V_Γ) := by rfl

/-- Pointwise evaluation of `compositeBilinForm`. -/
@[simp, grind =]
lemma compositeBilinForm_apply (γ : U₀ →L[ℝ] T_trace) (pairing : T_trace →L[ℝ] V_Γ →L[ℝ] ℝ)
    (w : U₀) (vq : WithLp 2 (γ.ker × V_Γ)) :
    compositeBilinForm γ pairing w vq = ⟪w, (vq.fst : U₀)⟫_ℝ + pairing (γ w) vq.snd := by rfl

/-- Boundedness of `compositeBilinForm` with constant `μ = 1` in the boundary-augmented trial
norm and product test norm: `b_comp w (v, q) ≤ ‖Φ w‖ * ‖(v, q)‖`. -/
theorem compositeBilinForm_le {γ : U₀ →L[ℝ] T_trace} {pairing : T_trace →L[ℝ] V_Γ →L[ℝ] ℝ}
    (hpairing_norm : ∀ wHat : T_trace, ‖pairing wHat‖ = ‖wHat‖)
    (w : U₀) (vq : WithLp 2 (γ.ker × V_Γ)) :
    compositeBilinForm γ pairing w vq ≤ ‖augmentedEmbedding γ w‖ * ‖vq‖ := by
  rw [compositeBilinForm_apply]
  have h1 : ⟪w, (vq.fst : U₀)⟫_ℝ ≤ ‖w‖ * ‖vq.fst‖ := by
    simpa using real_inner_le_norm w (vq.fst : U₀)
  have h2 : pairing (γ w) vq.snd ≤ ‖γ w‖ * ‖vq.snd‖ := by
    calc pairing (γ w) vq.snd ≤ |pairing (γ w) vq.snd| := le_abs_self _
      _ ≤ ‖pairing (γ w)‖ * ‖vq.snd‖ := (pairing (γ w)).le_opNorm vq.snd
      _ = ‖γ w‖ * ‖vq.snd‖ := by rw [hpairing_norm]
  have hcs : (‖w‖ * ‖vq.fst‖ + ‖γ w‖ * ‖vq.snd‖) ^ 2 ≤
      (‖augmentedEmbedding γ w‖ * ‖vq‖) ^ 2 := by
    rw [mul_pow, norm_augmentedEmbedding_sq, WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [sq_nonneg (‖w‖ * ‖vq.snd‖ - ‖γ w‖ * ‖vq.fst‖)]
  have hprod_nonneg : 0 ≤ ‖augmentedEmbedding γ w‖ * ‖vq‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcs_lin : ‖w‖ * ‖vq.fst‖ + ‖γ w‖ * ‖vq.snd‖ ≤ ‖augmentedEmbedding γ w‖ * ‖vq‖ :=
    (abs_le_of_sq_le_sq' hcs hprod_nonneg).2
  linarith

end CompositeBasic

section CompositeInfSup

variable {U₀ T_trace : Type*}
  [NormedAddCommGroup U₀] [InnerProductSpace ℝ U₀] [CompleteSpace U₀]
  [NormedAddCommGroup T_trace] [NormedSpace ℝ T_trace]

/-- Zero-trace component `w₀ := w - H_a(γ w) ∈ γ.ker` of `w : U₀` via `IsCoercive.zeroTraceProj`. -/
def zeroTracePart {γ : U₀ →L[ℝ] T_trace}
    (ha₀ : IsCoercive ((innerSL ℝ : U₀ →L[ℝ] U₀ →L[ℝ] ℝ).zeroTraceForm γ))
    (_hγ : Function.Surjective γ) (w : U₀) : γ.ker :=
  ha₀.zeroTraceProj w

/-- Definitional expansion of `zeroTracePart`. -/
lemma zeroTracePart_def {γ : U₀ →L[ℝ] T_trace}
    (ha₀ : IsCoercive ((innerSL ℝ : U₀ →L[ℝ] U₀ →L[ℝ] ℝ).zeroTraceForm γ))
    (hγ : Function.Surjective γ) (w : U₀) :
    zeroTracePart ha₀ hγ w = ha₀.zeroTraceProj w := by rfl

/-- Coercion formula `(zeroTracePart ha₀ hγ w : U₀) = w - ha₀.harmonicLift hγ (γ w)`. -/
theorem coe_zeroTracePart [CompleteSpace T_trace] {γ : U₀ →L[ℝ] T_trace}
    (ha₀ : IsCoercive ((innerSL ℝ : U₀ →L[ℝ] U₀ →L[ℝ] ℝ).zeroTraceForm γ))
    (hγ : Function.Surjective γ) (w : U₀) :
    (zeroTracePart ha₀ hγ w : U₀) = w - ha₀.harmonicLift hγ (γ w) := by
  rw [zeroTracePart_def, ha₀.harmonicLift_apply_trace hγ w, ha₀.harmonicProj_apply w,
    sub_sub_cancel]

/-- Orthogonality `⟪w₀, H_a(γ w)⟫_ℝ = 0` between the zero-trace component and the harmonic lift. -/
theorem inner_zeroTracePart_harmonicLift [CompleteSpace T_trace] {γ : U₀ →L[ℝ] T_trace}
    (ha₀ : IsCoercive ((innerSL ℝ : U₀ →L[ℝ] U₀ →L[ℝ] ℝ).zeroTraceForm γ))
    (hγ : Function.Surjective γ) (w : U₀) :
    ⟪(zeroTracePart ha₀ hγ w : U₀), ha₀.harmonicLift hγ (γ w)⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact ha₀.apply_harmonicLift_zeroTrace hγ (γ w) (zeroTracePart ha₀ hγ w)

/-- Pythagorean decomposition `‖w‖ ^ 2 = ‖w₀‖ ^ 2 + ‖H_a(γ w)‖ ^ 2` for `w₀ = w - H_a(γ w)`. -/
theorem norm_sq_eq_norm_zeroTracePart_sq_add_norm_harmonicLift_sq [CompleteSpace T_trace]
    {γ : U₀ →L[ℝ] T_trace}
    (ha₀ : IsCoercive ((innerSL ℝ : U₀ →L[ℝ] U₀ →L[ℝ] ℝ).zeroTraceForm γ))
    (hγ : Function.Surjective γ) (w : U₀) :
    ‖w‖ ^ 2 = ‖zeroTracePart ha₀ hγ w‖ ^ 2 + ‖ha₀.harmonicLift hγ (γ w)‖ ^ 2 := by
  have hw : w = (zeroTracePart ha₀ hγ w : U₀) + ha₀.harmonicLift hγ (γ w) := by
    rw [coe_zeroTracePart, sub_add_cancel]
  have horth := inner_zeroTracePart_harmonicLift ha₀ hγ w
  have hcoe : ‖(zeroTracePart ha₀ hγ w : U₀)‖ = ‖zeroTracePart ha₀ hγ w‖ := rfl
  calc ‖w‖ ^ 2 = ‖(zeroTracePart ha₀ hγ w : U₀) + ha₀.harmonicLift hγ (γ w)‖ ^ 2 := by
        nth_rw 1 [hw]
    _ = ‖(zeroTracePart ha₀ hγ w : U₀)‖ ^ 2 +
          2 * ⟪(zeroTracePart ha₀ hγ w : U₀), ha₀.harmonicLift hγ (γ w)⟫_ℝ +
          ‖ha₀.harmonicLift hγ (γ w)‖ ^ 2 := norm_add_sq_real _ _
    _ = ‖zeroTracePart ha₀ hγ w‖ ^ 2 + ‖ha₀.harmonicLift hγ (γ w)‖ ^ 2 := by
        rw [horth, mul_zero, add_zero, hcoe]

/-- Reduction of `compositeBilinForm` onto the zero-trace component `w₀`:
`b_comp(w, (v, q)) = ⟪w₀, v⟫_ℝ + pairing (γ w) q`. -/
theorem compositeBilinForm_eq_zeroTracePart [CompleteSpace T_trace]
    {V_Γ : Type*} [NormedAddCommGroup V_Γ] [InnerProductSpace ℝ V_Γ]
    {γ : U₀ →L[ℝ] T_trace}
    (ha₀ : IsCoercive ((innerSL ℝ : U₀ →L[ℝ] U₀ →L[ℝ] ℝ).zeroTraceForm γ))
    (hγ : Function.Surjective γ) (pairing : T_trace →L[ℝ] V_Γ →L[ℝ] ℝ)
    (w : U₀) (vq : WithLp 2 (γ.ker × V_Γ)) :
    compositeBilinForm γ pairing w vq =
      ⟪(zeroTracePart ha₀ hγ w : U₀), (vq.fst : U₀)⟫_ℝ + pairing (γ w) vq.snd := by
  have hw : w = (zeroTracePart ha₀ hγ w : U₀) + ha₀.harmonicLift hγ (γ w) := by
    rw [coe_zeroTracePart, sub_add_cancel]
  rw [compositeBilinForm_apply]
  nth_rw 1 [hw]
  rw [inner_add_left]
  have h0 : ⟪ha₀.harmonicLift hγ (γ w), (vq.fst : U₀)⟫_ℝ = 0 :=
    ha₀.apply_harmonicLift_zeroTrace hγ (γ w) vq.fst
  rw [h0, add_zero]

omit [CompleteSpace U₀] in
private lemma norm_pairing_apply_le_of_norm_eq
    {V_Γ : Type*} [NormedAddCommGroup V_Γ] [InnerProductSpace ℝ V_Γ]
    {γ : U₀ →L[ℝ] T_trace}
    {pairing : T_trace →L[ℝ] V_Γ →L[ℝ] ℝ}
    (hpairing_norm : ∀ wHat : T_trace, ‖pairing wHat‖ = ‖wHat‖)
    (w : U₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : V_Γ, ‖q‖ ≤ ‖γ w‖ ∧ ‖γ w‖ ^ 2 - ε * ‖γ w‖ ≤ pairing (γ w) q := by
  rcases eq_or_ne (γ w) 0 with h0 | hne
  · exact ⟨0, by simp [h0], by simp [h0]⟩
  · have hpos : 0 < ‖pairing (γ w)‖ := by rw [hpairing_norm]; exact norm_pos_iff.mpr hne
    have hlt : ‖pairing (γ w)‖ - ε <
        sSup ((fun q : V_Γ ↦ ‖pairing (γ w) q‖) '' Metric.closedBall 0 1) := by
      rw [(pairing (γ w)).sSup_unitClosedBall_eq_norm]
      exact sub_lt_self _ hε
    have himg_ne : ((fun q : V_Γ ↦ ‖pairing (γ w) q‖) '' Metric.closedBall 0 1).Nonempty :=
      ⟨0, 0, Metric.mem_closedBall_self zero_le_one, by simp⟩
    obtain ⟨_, ⟨q₁, hq₁_ball, rfl⟩, hq₁_val⟩ := exists_lt_of_lt_csSup himg_ne hlt
    have hq₁_norm : ‖q₁‖ ≤ 1 := by simpa using hq₁_ball
    have hq₁_ge : ‖γ w‖ - ε ≤ |pairing (γ w) q₁| := by
      rw [← hpairing_norm (γ w), ← Real.norm_eq_abs]
      exact hq₁_val.le
    rcases le_total 0 (pairing (γ w) q₁) with hnonneg | hneg
    · refine ⟨‖γ w‖ • q₁, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
        exact mul_le_of_le_one_right (norm_nonneg _) hq₁_norm
      · rw [map_smul, smul_eq_mul, abs_of_nonneg hnonneg] at *
        nlinarith [norm_nonneg (γ w)]
    · refine ⟨(-‖γ w‖) • q₁, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (norm_nonneg _)]
        exact mul_le_of_le_one_right (norm_nonneg _) hq₁_norm
      · rw [map_smul, smul_eq_mul, abs_of_nonpos hneg] at *
        nlinarith [norm_nonneg (γ w)]

/-- Intermediate dual-norm identity: `‖b_comp w‖ = Real.sqrt (‖w₀‖ ^ 2 + ‖γ w‖ ^ 2)`. -/
theorem norm_compositeBilinForm_apply [CompleteSpace T_trace]
    {V_Γ : Type*} [NormedAddCommGroup V_Γ] [InnerProductSpace ℝ V_Γ]
    {γ : U₀ →L[ℝ] T_trace}
    (ha₀ : IsCoercive ((innerSL ℝ : U₀ →L[ℝ] U₀ →L[ℝ] ℝ).zeroTraceForm γ))
    (hγ : Function.Surjective γ) {pairing : T_trace →L[ℝ] V_Γ →L[ℝ] ℝ}
    (hpairing_norm : ∀ wHat : T_trace, ‖pairing wHat‖ = ‖wHat‖) (w : U₀) :
    ‖compositeBilinForm γ pairing w‖ =
      Real.sqrt (‖zeroTracePart ha₀ hγ w‖ ^ 2 + ‖γ w‖ ^ 2) := by
  set w₀ := zeroTracePart ha₀ hγ w
  set R := Real.sqrt (‖w₀‖ ^ 2 + ‖γ w‖ ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = ‖w₀‖ ^ 2 + ‖γ w‖ ^ 2 := Real.sq_sqrt (by positivity)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hR_nonneg fun vq ↦ ?_
    rw [Real.norm_eq_abs, compositeBilinForm_eq_zeroTracePart ha₀ hγ]
    have h1 : |⟪(w₀ : U₀), (vq.fst : U₀)⟫_ℝ| ≤ ‖w₀‖ * ‖vq.fst‖ := by
      simpa using abs_real_inner_le_norm (w₀ : U₀) (vq.fst : U₀)
    have h2 : |pairing (γ w) vq.snd| ≤ ‖γ w‖ * ‖vq.snd‖ := by
      calc |pairing (γ w) vq.snd| ≤ ‖pairing (γ w)‖ * ‖vq.snd‖ := (pairing (γ w)).le_opNorm vq.snd
        _ = ‖γ w‖ * ‖vq.snd‖ := by rw [hpairing_norm]
    have habs : |⟪(w₀ : U₀), (vq.fst : U₀)⟫_ℝ + pairing (γ w) vq.snd| ≤
        ‖w₀‖ * ‖vq.fst‖ + ‖γ w‖ * ‖vq.snd‖ :=
      (abs_add_le _ _).trans (add_le_add h1 h2)
    have hcs : (‖w₀‖ * ‖vq.fst‖ + ‖γ w‖ * ‖vq.snd‖) ^ 2 ≤ (R * ‖vq‖) ^ 2 := by
      rw [mul_pow, hR_sq, WithLp.prod_norm_sq_eq_of_L2]
      nlinarith [sq_nonneg (‖w₀‖ * ‖vq.snd‖ - ‖γ w‖ * ‖vq.fst‖)]
    have hcs_lin : ‖w₀‖ * ‖vq.fst‖ + ‖γ w‖ * ‖vq.snd‖ ≤ R * ‖vq‖ :=
      (abs_le_of_sq_le_sq' hcs (mul_nonneg hR_nonneg (norm_nonneg _))).2
    exact habs.trans hcs_lin
  · rcases eq_or_ne R 0 with hR0 | hRne
    · rw [hR0]; exact norm_nonneg _
    · have hRpos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hRne)
      by_contra hlt
      push Not at hlt
      have hgap : 0 < R ^ 2 - ‖compositeBilinForm γ pairing w‖ * R := by nlinarith
      let ε : ℝ := (R ^ 2 - ‖compositeBilinForm γ pairing w‖ * R) / (2 * (‖γ w‖ + 1))
      have hε : 0 < ε := div_pos hgap (by positivity)
      obtain ⟨q, hq_norm, hq_val⟩ := norm_pairing_apply_le_of_norm_eq hpairing_norm w hε
      let vq : WithLp 2 (γ.ker × V_Γ) := WithLp.toLp 2 (w₀, q)
      have hvq_norm : ‖vq‖ ≤ R := by
        have hsq : ‖vq‖ ^ 2 ≤ R ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, hR_sq]
          change ‖w₀‖ ^ 2 + ‖q‖ ^ 2 ≤ ‖w₀‖ ^ 2 + ‖γ w‖ ^ 2
          nlinarith [norm_nonneg q, norm_nonneg (γ w)]
        exact (abs_le_of_sq_le_sq' hsq hR_nonneg).2
      have hval : R ^ 2 - ε * ‖γ w‖ ≤ compositeBilinForm γ pairing w vq := by
        rw [compositeBilinForm_eq_zeroTracePart ha₀ hγ]
        change ⟪(w₀ : U₀), (w₀ : U₀)⟫_ℝ + pairing (γ w) q ≥ R ^ 2 - ε * ‖γ w‖
        have hcoe : ‖(w₀ : U₀)‖ = ‖w₀‖ := rfl
        rw [real_inner_self_eq_norm_sq, hcoe, hR_sq]
        linarith
      have hupper : compositeBilinForm γ pairing w vq ≤ ‖compositeBilinForm γ pairing w‖ * R := by
        calc compositeBilinForm γ pairing w vq
            ≤ |compositeBilinForm γ pairing w vq| := le_abs_self _
          _ ≤ ‖compositeBilinForm γ pairing w‖ * ‖vq‖ :=
              (compositeBilinForm γ pairing w).le_opNorm vq
          _ ≤ ‖compositeBilinForm γ pairing w‖ * R :=
              mul_le_mul_of_nonneg_left hvq_norm (norm_nonneg _)
      have hε_mul : ε * ‖γ w‖ < R ^ 2 - ‖compositeBilinForm γ pairing w‖ * R := by
        have hmul_eq : ε * (2 * (‖γ w‖ + 1)) = R ^ 2 - ‖compositeBilinForm γ pairing w‖ * R :=
          div_mul_cancel₀ _ (by positivity)
        nlinarith [norm_nonneg (γ w)]
      linarith

/-- Trial norm comparison `‖Φ w‖ ≤ C * Real.sqrt (‖w₀‖ ^ 2 + ‖γ w‖ ^ 2)` with
`C = Real.sqrt (max 1 (1 + C_H ^ 2))`. -/
theorem norm_augmentedEmbedding_le [CompleteSpace T_trace] {γ : U₀ →L[ℝ] T_trace}
    (ha₀ : IsCoercive ((innerSL ℝ : U₀ →L[ℝ] U₀ →L[ℝ] ℝ).zeroTraceForm γ))
    (hγ : Function.Surjective γ) {C_H : ℝ} (hCH_pos : 0 < C_H)
    (hCH : ∀ wHat : T_trace, ‖ha₀.harmonicLift hγ wHat‖ ≤ C_H * ‖wHat‖) (w : U₀) :
    ‖augmentedEmbedding γ w‖ ≤
      Real.sqrt (max 1 (1 + C_H ^ 2)) *
        Real.sqrt (‖zeroTracePart ha₀ hγ w‖ ^ 2 + ‖γ w‖ ^ 2) := by
  set w₀ := zeroTracePart ha₀ hγ w
  set C := Real.sqrt (max 1 (1 + C_H ^ 2))
  set R := Real.sqrt (‖w₀‖ ^ 2 + ‖γ w‖ ^ 2)
  have hC_sq : C ^ 2 = max 1 (1 + C_H ^ 2) := Real.sq_sqrt (by positivity)
  have hR_sq : R ^ 2 = ‖w₀‖ ^ 2 + ‖γ w‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hlift_sq : ‖ha₀.harmonicLift hγ (γ w)‖ ^ 2 ≤ C_H ^ 2 * ‖γ w‖ ^ 2 := by
    have h1 := hCH (γ w)
    have h2 : 0 ≤ C_H * ‖γ w‖ := mul_nonneg hCH_pos.le (norm_nonneg _)
    nlinarith [norm_nonneg (ha₀.harmonicLift hγ (γ w))]
  have hsq : ‖augmentedEmbedding γ w‖ ^ 2 ≤ (C * R) ^ 2 := by
    rw [mul_pow, hC_sq, hR_sq, norm_augmentedEmbedding_sq,
      norm_sq_eq_norm_zeroTracePart_sq_add_norm_harmonicLift_sq ha₀ hγ w]
    have hm1 : 1 ≤ max 1 (1 + C_H ^ 2) := le_max_left _ _
    have hm2 : 1 + C_H ^ 2 ≤ max 1 (1 + C_H ^ 2) := le_max_right _ _
    nlinarith [sq_nonneg ‖w₀‖, sq_nonneg ‖γ w‖]
  have hCR_nonneg : 0 ≤ C * R := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact (abs_le_of_sq_le_sq' hsq hCR_nonneg).2

/-- Inf-sup lower bound `C⁻¹ * ‖Φ w‖ ≤ ‖b_comp w‖` with `C = Real.sqrt (max 1 (1 + C_H ^ 2))`. -/
theorem compositeBilinForm_infSup_bound [CompleteSpace T_trace]
    {V_Γ : Type*} [NormedAddCommGroup V_Γ] [InnerProductSpace ℝ V_Γ]
    {γ : U₀ →L[ℝ] T_trace}
    (ha₀ : IsCoercive ((innerSL ℝ : U₀ →L[ℝ] U₀ →L[ℝ] ℝ).zeroTraceForm γ))
    (hγ : Function.Surjective γ) {pairing : T_trace →L[ℝ] V_Γ →L[ℝ] ℝ}
    (hpairing_norm : ∀ wHat : T_trace, ‖pairing wHat‖ = ‖wHat‖)
    {C_H : ℝ} (hCH_pos : 0 < C_H)
    (hCH : ∀ wHat : T_trace, ‖ha₀.harmonicLift hγ wHat‖ ≤ C_H * ‖wHat‖) (w : U₀) :
    (Real.sqrt (max 1 (1 + C_H ^ 2)))⁻¹ * ‖augmentedEmbedding γ w‖ ≤
      ‖compositeBilinForm γ pairing w‖ := by
  have hC_pos : 0 < Real.sqrt (max 1 (1 + C_H ^ 2)) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  rw [inv_mul_le_iff₀ hC_pos, norm_compositeBilinForm_apply ha₀ hγ hpairing_norm w]
  exact norm_augmentedEmbedding_le ha₀ hγ hCH_pos hCH w

/-- Trial inf-sup condition `(compositeBilinForm γ pairing).SatisfiesInfSupWith C⁻¹` on `U₀`. -/
theorem compositeBilinForm_satisfiesInfSupWith [CompleteSpace T_trace]
    {V_Γ : Type*} [NormedAddCommGroup V_Γ] [InnerProductSpace ℝ V_Γ]
    {γ : U₀ →L[ℝ] T_trace}
    (ha₀ : IsCoercive ((innerSL ℝ : U₀ →L[ℝ] U₀ →L[ℝ] ℝ).zeroTraceForm γ))
    (hγ : Function.Surjective γ) {pairing : T_trace →L[ℝ] V_Γ →L[ℝ] ℝ}
    (hpairing_norm : ∀ wHat : T_trace, ‖pairing wHat‖ = ‖wHat‖)
    {C_H : ℝ} (hCH_pos : 0 < C_H)
    (hCH : ∀ wHat : T_trace, ‖ha₀.harmonicLift hγ wHat‖ ≤ C_H * ‖wHat‖) :
    (compositeBilinForm γ pairing).SatisfiesInfSupWith
      (Real.sqrt (max 1 (1 + C_H ^ 2)))⁻¹ := by
  have hC_pos : 0 < Real.sqrt (max 1 (1 + C_H ^ 2)) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ContinuousLinearMap.satisfiesInfSupWith_iff.mpr ⟨inv_pos.mpr hC_pos, fun w ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left (norm_le_norm_augmentedEmbedding γ w)
    (inv_nonneg.mpr hC_pos.le)).trans
    (compositeBilinForm_infSup_bound ha₀ hγ hpairing_norm hCH_pos hCH w)

/-- Adjoint injectivity of `compositeBilinForm γ pairing`: testing first with interior functions
`v ∈ γ.ker` gives `v = 0`, and testing next with harmonic lifts `H_a(wHat)` gives `q = 0`. -/
theorem compositeBilinForm_isAdjointNondegenerate [CompleteSpace T_trace]
    {V_Γ : Type*} [NormedAddCommGroup V_Γ] [InnerProductSpace ℝ V_Γ]
    {γ : U₀ →L[ℝ] T_trace}
    (ha₀ : IsCoercive ((innerSL ℝ : U₀ →L[ℝ] U₀ →L[ℝ] ℝ).zeroTraceForm γ))
    (hγ : Function.Surjective γ) {pairing : T_trace →L[ℝ] V_Γ →L[ℝ] ℝ}
    (hpairing_nd : ∀ q : V_Γ, (∀ wHat : T_trace, pairing wHat q = 0) → q = 0) :
    (compositeBilinForm γ pairing).IsAdjointNondegenerate :=
  ContinuousLinearMap.isAdjointNondegenerate_iff.mpr fun vq hvq ↦ by
    have hv_inner : ⟪(vq.fst : U₀), (vq.fst : U₀)⟫_ℝ = 0 := by
      have h1 := hvq (vq.fst : U₀)
      have hγv : γ (vq.fst : U₀) = 0 := vq.fst.2
      rw [compositeBilinForm_apply, hγv, map_zero, zero_apply, add_zero] at h1
      exact h1
    have hv_zero : vq.fst = 0 := Subtype.ext (inner_self_eq_zero.mp hv_inner)
    have hq_zero : vq.snd = 0 := by
      refine hpairing_nd vq.snd fun wHat ↦ ?_
      have h2 := hvq (ha₀.harmonicLift hγ wHat)
      rw [compositeBilinForm_apply, hv_zero, ZeroMemClass.coe_zero, inner_zero_right, zero_add,
        ha₀.trace_harmonicLift hγ wHat] at h2
      exact h2
    exact WithLp.ofLp_injective 2 (Prod.ext hv_zero hq_zero)

private lemma isCoercive_zeroTraceForm_innerSL_plane :
    IsCoercive ((innerSL ℝ : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ).zeroTraceForm
      ContinuousLinearMap.planeFstTrace) := by
  refine ⟨1, one_pos, fun u₀ ↦ ?_⟩
  have hcoe : ‖(u₀ : WithLp 2 (ℝ × ℝ))‖ = ‖u₀‖ := rfl
  rw [one_mul, ContinuousLinearMap.zeroTraceForm_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, hcoe, sq]

private lemma harmonicLift_innerSL_plane_apply (wHat : ℝ) :
    isCoercive_zeroTraceForm_innerSL_plane.harmonicLift
      ContinuousLinearMap.planeFstTrace_surjective wHat = WithLp.toLp 2 (wHat, 0) := by
  symm
  rw [isCoercive_zeroTraceForm_innerSL_plane.eq_harmonicLift_iff]
  refine ⟨rfl, ?_⟩
  rw [ContinuousLinearMap.mem_harmonicSubspace_iff]
  intro v₀ hv₀
  have hv0_fst : (v₀ : WithLp 2 (ℝ × ℝ)).fst = 0 := hv₀
  rw [innerSL_apply_apply, WithLp.prod_inner_apply]
  simp [hv0_fst]

/-- Concrete non-degenerate witness for the composite residual weak-BC formulation on
`U₀ = WithLp 2 (ℝ × ℝ)` with `γ = ContinuousLinearMap.planeFstTrace` and scalar boundary
pairing `ContinuousLinearMap.mul ℝ ℝ`. -/
theorem exists_compositeBilinForm_planeL2_witness :
    ∃ (pairing : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
      (ha₀ : IsCoercive
        ((innerSL ℝ : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ).zeroTraceForm
          ContinuousLinearMap.planeFstTrace)),
      (∀ wHat : ℝ, ‖pairing wHat‖ = ‖wHat‖) ∧
      (∀ q : ℝ, (∀ wHat : ℝ, pairing wHat q = 0) → q = 0) ∧
      (∀ wHat : ℝ,
        ‖ha₀.harmonicLift ContinuousLinearMap.planeFstTrace_surjective wHat‖ ≤ 1 * ‖wHat‖) ∧
      (compositeBilinForm ContinuousLinearMap.planeFstTrace pairing).IsAdjointNondegenerate ∧
      ∃ w : WithLp 2 (ℝ × ℝ),
        w ≠ 0 ∧
        ContinuousLinearMap.planeFstTrace w ≠ 0 ∧
        ‖compositeBilinForm ContinuousLinearMap.planeFstTrace pairing w‖ = 5 := by
  let pairing : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hpairing_norm : ∀ wHat : ℝ, ‖pairing wHat‖ = ‖wHat‖ := by
    intro wHat
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg wHat) fun q ↦ ?_
      simp [pairing]
    · have h1 := (pairing wHat).le_opNorm (1 : ℝ)
      simp only [pairing, ContinuousLinearMap.mul_apply', mul_one, norm_one] at h1
      exact h1
  have hpairing_nd : ∀ q : ℝ, (∀ wHat : ℝ, pairing wHat q = 0) → q = 0 := by
    intro q hq
    have h1 := hq 1
    simp only [pairing, ContinuousLinearMap.mul_apply', one_mul] at h1
    exact h1
  have hCH : ∀ wHat : ℝ,
      ‖isCoercive_zeroTraceForm_innerSL_plane.harmonicLift
        ContinuousLinearMap.planeFstTrace_surjective wHat‖ ≤ 1 * ‖wHat‖ := by
    intro wHat
    rw [harmonicLift_innerSL_plane_apply, one_mul]
    have hsq : ‖(WithLp.toLp 2 (wHat, (0 : ℝ)) : WithLp 2 (ℝ × ℝ))‖ ^ 2 ≤ ‖wHat‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg wHat)).2
  let w : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (3, 4)
  have hw_ne : w ≠ 0 := by
    intro h0
    have h3 : (3 : ℝ) = 0 := congrArg (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst) h0
    norm_num at h3
  have hw_γ : ContinuousLinearMap.planeFstTrace w = 3 := rfl
  have hw_w0 : (zeroTracePart isCoercive_zeroTraceForm_innerSL_plane
      ContinuousLinearMap.planeFstTrace_surjective w : WithLp 2 (ℝ × ℝ)) =
      WithLp.toLp 2 (0, 4) := by
    rw [coe_zeroTracePart, hw_γ, harmonicLift_innerSL_plane_apply]
    apply WithLp.ofLp_injective 2
    ext <;> simp [w]
  have hw_w0_norm_sq :
      ‖zeroTracePart isCoercive_zeroTraceForm_innerSL_plane
        ContinuousLinearMap.planeFstTrace_surjective w‖ ^ 2 = 16 := by
    have hcoe : ‖zeroTracePart isCoercive_zeroTraceForm_innerSL_plane
        ContinuousLinearMap.planeFstTrace_surjective w‖ =
      ‖(zeroTracePart isCoercive_zeroTraceForm_innerSL_plane
        ContinuousLinearMap.planeFstTrace_surjective w : WithLp 2 (ℝ × ℝ))‖ := rfl
    rw [hcoe, hw_w0, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(0 : ℝ)‖ ^ 2 + ‖(4 : ℝ)‖ ^ 2 = 16
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Real.norm_eq_abs, sq_abs, zero_add]
    norm_num
  refine ⟨pairing, isCoercive_zeroTraceForm_innerSL_plane, hpairing_norm, hpairing_nd, hCH,
    compositeBilinForm_isAdjointNondegenerate isCoercive_zeroTraceForm_innerSL_plane
      ContinuousLinearMap.planeFstTrace_surjective hpairing_nd,
    w, hw_ne, by rw [hw_γ]; norm_num, ?_⟩
  rw [norm_compositeBilinForm_apply isCoercive_zeroTraceForm_innerSL_plane
    ContinuousLinearMap.planeFstTrace_surjective hpairing_norm w,
    hw_w0_norm_sq, hw_γ]
  have h25 : (16 : ℝ) + ‖(3 : ℝ)‖ ^ 2 = 5 ^ 2 := by norm_num
  rw [h25, Real.sqrt_sq (by norm_num)]

end CompositeInfSup

/-! ### 3. Practical Adaptive Marking, Composite Estimators, and Benchmark Solutions -/

section AdaptiveAlgorithm

variable {α : Type*}

/-- Equivalence between Dörfler bulk marking on nonnegative squared indicators `ι_sq` and
`FiniteElement.IsDorflerMarked` applied to `fun K ↦ Real.sqrt (ι_sq K)`. -/
theorem isDorflerMarked_sqrt_iff {T_mesh M : Finset α} {ι_sq : α → ℝ}
    (hι : ∀ K ∈ T_mesh, 0 ≤ ι_sq K) (γ : ℝ) :
    FiniteElement.IsDorflerMarked T_mesh M (fun K ↦ Real.sqrt (ι_sq K)) γ ↔
      M ⊆ T_mesh ∧ γ * ∑ K ∈ T_mesh, ι_sq K ≤ ∑ K ∈ M, ι_sq K := by
  rw [FiniteElement.isDorflerMarked_iff]
  refine ⟨fun ⟨hsub, hsum⟩ ↦ ⟨hsub, ?_⟩, fun ⟨hsub, hsum⟩ ↦ ⟨hsub, ?_⟩⟩
  · have hT : ∑ K ∈ T_mesh, Real.sqrt (ι_sq K) ^ 2 = ∑ K ∈ T_mesh, ι_sq K :=
      Finset.sum_congr rfl fun K hK ↦ Real.sq_sqrt (hι K hK)
    have hM : ∑ K ∈ M, Real.sqrt (ι_sq K) ^ 2 = ∑ K ∈ M, ι_sq K :=
      Finset.sum_congr rfl fun K hK ↦ Real.sq_sqrt (hι K (hsub hK))
    rwa [hT, hM] at hsum
  · have hT : ∑ K ∈ T_mesh, Real.sqrt (ι_sq K) ^ 2 = ∑ K ∈ T_mesh, ι_sq K :=
      Finset.sum_congr rfl fun K hK ↦ Real.sq_sqrt (hι K hK)
    have hM : ∑ K ∈ M, Real.sqrt (ι_sq K) ^ 2 = ∑ K ∈ M, ι_sq K :=
      Finset.sum_congr rfl fun K hK ↦ Real.sq_sqrt (hι K (hsub hK))
    rwa [hT, hM]

/-- Existence of a minimum-cardinality Dörfler-marked subset for any nonnegative squared
indicator family `ι_sq` and bulk parameter `γ ≤ 1`. -/
theorem exists_minimal_dorfler_marking (T_mesh : Finset α) (ι_sq : α → ℝ)
    (hι : ∀ K ∈ T_mesh, 0 ≤ ι_sq K) {γ : ℝ} (hγ : γ ≤ 1) :
    ∃ M : Finset α,
      M ⊆ T_mesh ∧
      γ * ∑ K ∈ T_mesh, ι_sq K ≤ ∑ K ∈ M, ι_sq K ∧
      ∀ M' : Finset α, M' ⊆ T_mesh → γ * ∑ K ∈ T_mesh, ι_sq K ≤ ∑ K ∈ M', ι_sq K →
        M.card ≤ M'.card := by
  obtain ⟨M, hM, hmin⟩ :=
    FiniteElement.exists_minimal_card_isDorflerMarked (T := T_mesh)
      (η := fun K ↦ Real.sqrt (ι_sq K)) hγ
  rw [isDorflerMarked_sqrt_iff hι γ] at hM
  refine ⟨M, hM.1, hM.2, fun M' hM'_sub hM'_sum ↦ hmin M' ?_⟩
  exact (isDorflerMarked_sqrt_iff hι γ).mpr ⟨hM'_sub, hM'_sum⟩

/-- Elementwise composite squared two-grid indicator `ι_{k,Ω}^2(T) + ι_{k,Γ}^2(T)`. -/
def compositeLocalIndicatorSq (ι_Ω_sq ι_Γ_sq : α → ℝ) (T : α) : ℝ :=
  ι_Ω_sq T + ι_Γ_sq T

/-- Definitional expansion of `compositeLocalIndicatorSq`. -/
lemma compositeLocalIndicatorSq_def (ι_Ω_sq ι_Γ_sq : α → ℝ) (T : α) :
    compositeLocalIndicatorSq ι_Ω_sq ι_Γ_sq T = ι_Ω_sq T + ι_Γ_sq T := by rfl

/-- Pointwise evaluation of `compositeLocalIndicatorSq`. -/
@[simp, grind =]
lemma compositeLocalIndicatorSq_apply (ι_Ω_sq ι_Γ_sq : α → ℝ) (T : α) :
    compositeLocalIndicatorSq ι_Ω_sq ι_Γ_sq T = ι_Ω_sq T + ι_Γ_sq T := by rfl

/-- Global composite two-grid estimator `√(∑_{T ∈ 𝒯_k} (ι_{k,Ω}^2(T) + ι_{k,Γ}^2(T)))`. -/
def compositeGlobalEstimator (T_mesh : Finset α) (ι_Ω_sq ι_Γ_sq : α → ℝ) : ℝ :=
  Real.sqrt (∑ T ∈ T_mesh, compositeLocalIndicatorSq ι_Ω_sq ι_Γ_sq T)

/-- Definitional expansion of `compositeGlobalEstimator`. -/
lemma compositeGlobalEstimator_def (T_mesh : Finset α) (ι_Ω_sq ι_Γ_sq : α → ℝ) :
    compositeGlobalEstimator T_mesh ι_Ω_sq ι_Γ_sq =
      Real.sqrt (∑ T ∈ T_mesh, compositeLocalIndicatorSq ι_Ω_sq ι_Γ_sq T) := by rfl

/-- Nonnegativity of `compositeGlobalEstimator`. -/
theorem compositeGlobalEstimator_nonneg (T_mesh : Finset α) (ι_Ω_sq ι_Γ_sq : α → ℝ) :
    0 ≤ compositeGlobalEstimator T_mesh ι_Ω_sq ι_Γ_sq :=
  Real.sqrt_nonneg _

/-- Squared identity `(compositeGlobalEstimator T_mesh ι_Ω_sq ι_Γ_sq) ^ 2 =
∑ T ∈ T_mesh, ι_Ω_sq T + ∑ T ∈ T_mesh, ι_Γ_sq T` for nonnegative local indicators. -/
theorem compositeGlobalEstimator_sq {T_mesh : Finset α} {ι_Ω_sq ι_Γ_sq : α → ℝ}
    (hΩ : ∀ T ∈ T_mesh, 0 ≤ ι_Ω_sq T) (hΓ : ∀ T ∈ T_mesh, 0 ≤ ι_Γ_sq T) :
    compositeGlobalEstimator T_mesh ι_Ω_sq ι_Γ_sq ^ 2 =
      ∑ T ∈ T_mesh, ι_Ω_sq T + ∑ T ∈ T_mesh, ι_Γ_sq T := by
  have hnonneg : 0 ≤ ∑ T ∈ T_mesh, compositeLocalIndicatorSq ι_Ω_sq ι_Γ_sq T :=
    Finset.sum_nonneg fun T hT ↦ add_nonneg (hΩ T hT) (hΓ T hT)
  rw [compositeGlobalEstimator_def, Real.sq_sqrt hnonneg,
    Finset.sum_congr rfl fun T _ ↦ compositeLocalIndicatorSq_apply ι_Ω_sq ι_Γ_sq T,
    Finset.sum_add_distrib]

/-- Select up to `m` elements of `M` with largest values of `score : α → ℝ` via descending merge
sort. -/
def topKElements [DecidableEq α] (M : Finset α) (score : α → ℝ) (m : ℕ) : Finset α :=
  ((M.toList.mergeSort (fun a b ↦ decide (score b ≤ score a))).take m).toFinset

/-- Definitional expansion of `topKElements`. -/
lemma topKElements_def [DecidableEq α] (M : Finset α) (score : α → ℝ) (m : ℕ) :
    topKElements M score m =
      ((M.toList.mergeSort (fun a b ↦ decide (score b ≤ score a))).take m).toFinset := by rfl

/-- Every element selected by `topKElements` belongs to `M`. -/
theorem topKElements_subset [DecidableEq α] (M : Finset α) (score : α → ℝ) (m : ℕ) :
    topKElements M score m ⊆ M := by
  intro x hx
  rw [topKElements_def, List.mem_toFinset] at hx
  have hx' := List.mem_of_mem_take hx
  rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList] at hx'
  exact hx'

/-- Cardinality bound `(topKElements M score m).card ≤ m`. -/
theorem card_topKElements_le [DecidableEq α] (M : Finset α) (score : α → ℝ) (m : ℕ) :
    (topKElements M score m).card ≤ m := by
  rw [topKElements_def]
  exact (List.toFinset_card_le _).trans (List.length_take_le _ _)

/-- Exact cardinality `(topKElements M score m).card = m` whenever `m ≤ M.card`. -/
theorem card_topKElements_eq [DecidableEq α] {M : Finset α} (score : α → ℝ) {m : ℕ}
    (hm : m ≤ M.card) :
    (topKElements M score m).card = m := by
  have hnodup :
      ((M.toList.mergeSort (fun a b ↦ decide (score b ≤ score a))).take m).Nodup :=
    ((List.mergeSort_perm _ _).nodup_iff.mpr M.nodup_toList).take
  have hlen :
      (M.toList.mergeSort (fun a b ↦ decide (score b ≤ score a))).length = M.card := by
    rw [(List.mergeSort_perm _ _).length_eq, Finset.length_toList]
  rw [topKElements_def, List.toFinset_card_of_nodup hnodup, List.length_take, hlen, min_eq_left hm]

/-- Balanced separate domain/boundary marking combining the top `m = min M_Ω.card M_Γ.card`
elements from `M_Ω` and `M_Γ`. -/
def balancedSeparateMark [DecidableEq α] (M_Ω M_Γ : Finset α)
    (ι_Ω_sq ι_Γ_sq : α → ℝ) : Finset α :=
  topKElements M_Ω ι_Ω_sq (min M_Ω.card M_Γ.card) ∪
    topKElements M_Γ ι_Γ_sq (min M_Ω.card M_Γ.card)

/-- Definitional expansion of `balancedSeparateMark`. -/
lemma balancedSeparateMark_def [DecidableEq α] (M_Ω M_Γ : Finset α)
    (ι_Ω_sq ι_Γ_sq : α → ℝ) :
    balancedSeparateMark M_Ω M_Γ ι_Ω_sq ι_Γ_sq =
      topKElements M_Ω ι_Ω_sq (min M_Ω.card M_Γ.card) ∪
        topKElements M_Γ ι_Γ_sq (min M_Ω.card M_Γ.card) := by rfl

/-- Balanced separate marking is contained in `M_Ω ∪ M_Γ`. -/
theorem balancedSeparateMark_subset [DecidableEq α] (M_Ω M_Γ : Finset α)
    (ι_Ω_sq ι_Γ_sq : α → ℝ) :
    balancedSeparateMark M_Ω M_Γ ι_Ω_sq ι_Γ_sq ⊆ M_Ω ∪ M_Γ :=
  Finset.union_subset_union (topKElements_subset _ _ _) (topKElements_subset _ _ _)

/-- Cardinality bound `(balancedSeparateMark M_Ω M_Γ ι_Ω_sq ι_Γ_sq).card ≤
2 * min M_Ω.card M_Γ.card`. -/
theorem card_balancedSeparateMark_le [DecidableEq α] (M_Ω M_Γ : Finset α)
    (ι_Ω_sq ι_Γ_sq : α → ℝ) :
    (balancedSeparateMark M_Ω M_Γ ι_Ω_sq ι_Γ_sq).card ≤ 2 * min M_Ω.card M_Γ.card := by
  rw [balancedSeparateMark_def]
  calc (topKElements M_Ω ι_Ω_sq (min M_Ω.card M_Γ.card) ∪
          topKElements M_Γ ι_Γ_sq (min M_Ω.card M_Γ.card)).card
      ≤ (topKElements M_Ω ι_Ω_sq (min M_Ω.card M_Γ.card)).card +
          (topKElements M_Γ ι_Γ_sq (min M_Ω.card M_Γ.card)).card :=
        Finset.card_union_le _ _
    _ ≤ min M_Ω.card M_Γ.card + min M_Ω.card M_Γ.card :=
        Nat.add_le_add (card_topKElements_le _ _ _) (card_topKElements_le _ _ _)
    _ = 2 * min M_Ω.card M_Γ.card := (two_mul _).symm

end AdaptiveAlgorithm

/-! ### 4. Benchmark Exact Solutions -/

section SmoothPoissonBenchmark

/-- Exact smooth Poisson solution `u(x, y) = sin(π x) sin(π y)` on `(0, 1)^2`. -/
def smoothPoissonSol (x y : ℝ) : ℝ :=
  Real.sin (Real.pi * x) * Real.sin (Real.pi * y)

/-- Definitional expansion of `smoothPoissonSol`. -/
lemma smoothPoissonSol_def (x y : ℝ) :
    smoothPoissonSol x y = Real.sin (Real.pi * x) * Real.sin (Real.pi * y) := by rfl

/-- Pointwise evaluation of `smoothPoissonSol`. -/
@[simp, grind =]
lemma smoothPoissonSol_apply (x y : ℝ) :
    smoothPoissonSol x y = Real.sin (Real.pi * x) * Real.sin (Real.pi * y) := by rfl

/-- Homogeneous Dirichlet boundary vanishing along `x = 0` or `x = 1`. -/
theorem smoothPoissonSol_eq_zero_of_left_mem {x y : ℝ} (hx : x = 0 ∨ x = 1) :
    smoothPoissonSol x y = 0 := by
  rcases hx with rfl | rfl <;> simp

/-- Homogeneous Dirichlet boundary vanishing along `y = 0` or `y = 1`. -/
theorem smoothPoissonSol_eq_zero_of_right_mem {x y : ℝ} (hy : y = 0 ∨ y = 1) :
    smoothPoissonSol x y = 0 := by
  rcases hy with rfl | rfl <;> simp

private lemma hasDerivAt_smoothPoisson_fst (x y : ℝ) :
    HasDerivAt (fun s ↦ smoothPoissonSol s y)
      (Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * y)) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s))
      (Real.cos (Real.pi * x) * Real.pi) x :=
    HasDerivAt.comp x (Real.hasDerivAt_sin (Real.pi * x)) h1
  have hfn : (fun s ↦ smoothPoissonSol s y) =
      fun s ↦ Real.sin (Real.pi * s) * Real.sin (Real.pi * y) := by
    ext s; exact smoothPoissonSol_apply s y
  rw [hfn]
  convert h2.mul_const (Real.sin (Real.pi * y)) using 1
  ring

private lemma hasDerivAt_smoothPoisson_snd (x y : ℝ) :
    HasDerivAt (smoothPoissonSol x)
      (Real.sin (Real.pi * x) * (Real.pi * Real.cos (Real.pi * y))) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi y := by
    simpa using (hasDerivAt_id y).const_mul Real.pi
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
      (Real.cos (Real.pi * y) * Real.pi) y :=
    HasDerivAt.comp y (Real.hasDerivAt_sin (Real.pi * y)) h1
  have hfn : smoothPoissonSol x =
      fun t ↦ Real.sin (Real.pi * x) * Real.sin (Real.pi * t) := by
    ext t; exact smoothPoissonSol_apply x t
  rw [hfn]
  convert h2.const_mul (Real.sin (Real.pi * x)) using 1
  ring

/-- Exact 2D Poisson PDE identity `-Δu = 2 π^2 u` for `smoothPoissonSol`. -/
theorem smoothPoissonSol_pde (x y : ℝ) :
    -(deriv (fun t ↦ deriv (fun s ↦ smoothPoissonSol s y) t) x +
      deriv (fun t ↦ deriv (smoothPoissonSol x) t) y) =
      2 * Real.pi ^ 2 * smoothPoissonSol x y := by
  have hfst1 : (fun t ↦ deriv (fun s ↦ smoothPoissonSol s y) t) =
      fun t ↦ Real.pi * Real.cos (Real.pi * t) * Real.sin (Real.pi * y) := by
    ext t
    exact (hasDerivAt_smoothPoisson_fst t y).deriv
  have hsnd1 : (fun t ↦ deriv (smoothPoissonSol x) t) =
      fun t ↦ Real.sin (Real.pi * x) * (Real.pi * Real.cos (Real.pi * t)) := by
    ext t
    exact (hasDerivAt_smoothPoisson_snd x t).deriv
  have hcos_x : HasDerivAt (fun t : ℝ ↦ Real.pi * Real.cos (Real.pi * t) * Real.sin (Real.pi * y))
      (-Real.pi ^ 2 * (Real.sin (Real.pi * x) * Real.sin (Real.pi * y))) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t))
        (-Real.sin (Real.pi * x) * Real.pi) x :=
      HasDerivAt.comp x (Real.hasDerivAt_cos (Real.pi * x)) h1
    convert (h2.const_mul Real.pi).mul_const (Real.sin (Real.pi * y)) using 1
    ring
  have hcos_y : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * x) * (Real.pi * Real.cos (Real.pi * t)))
      (-Real.pi ^ 2 * (Real.sin (Real.pi * x) * Real.sin (Real.pi * y))) y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi y := by
      simpa using (hasDerivAt_id y).const_mul Real.pi
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t))
        (-Real.sin (Real.pi * y) * Real.pi) y :=
      HasDerivAt.comp y (Real.hasDerivAt_cos (Real.pi * y)) h1
    convert (h2.const_mul Real.pi).const_mul (Real.sin (Real.pi * x)) using 1
    ring
  rw [hfst1, hsnd1, hcos_x.deriv, hcos_y.deriv, smoothPoissonSol_apply]
  ring

end SmoothPoissonBenchmark

section KinkInterfaceBenchmark

/-- Piecewise-constant radial diffusion coefficient `a(ρ)` for the circular interface problem. -/
def interfaceCoeff (a₁ a₂ ρ₀ ρ : ℝ) : ℝ :=
  if ρ < ρ₀ then a₁ else a₂

/-- Definitional expansion of `interfaceCoeff`. -/
lemma interfaceCoeff_def (a₁ a₂ ρ₀ ρ : ℝ) :
    interfaceCoeff a₁ a₂ ρ₀ ρ = if ρ < ρ₀ then a₁ else a₂ := by rfl

/-- Pointwise evaluation of `interfaceCoeff`. -/
@[simp, grind =]
lemma interfaceCoeff_apply (a₁ a₂ ρ₀ ρ : ℝ) :
    interfaceCoeff a₁ a₂ ρ₀ ρ = if ρ < ρ₀ then a₁ else a₂ := by rfl

/-- Exact piecewise radial cubic solution `u(ρ)` for the circular interface benchmark. -/
def interfaceRadialSol (a₁ a₂ ρ₀ ρ : ℝ) : ℝ :=
  if ρ < ρ₀ then ρ ^ 3 / a₁ else ρ ^ 3 / a₂ + (1 / a₁ - 1 / a₂) * ρ₀ ^ 3

/-- Definitional expansion of `interfaceRadialSol`. -/
lemma interfaceRadialSol_def (a₁ a₂ ρ₀ ρ : ℝ) :
    interfaceRadialSol a₁ a₂ ρ₀ ρ =
      if ρ < ρ₀ then ρ ^ 3 / a₁ else ρ ^ 3 / a₂ + (1 / a₁ - 1 / a₂) * ρ₀ ^ 3 := by rfl

/-- Pointwise evaluation of `interfaceRadialSol`. -/
@[simp, grind =]
lemma interfaceRadialSol_apply (a₁ a₂ ρ₀ ρ : ℝ) :
    interfaceRadialSol a₁ a₂ ρ₀ ρ =
      if ρ < ρ₀ then ρ ^ 3 / a₁ else ρ ^ 3 / a₂ + (1 / a₁ - 1 / a₂) * ρ₀ ^ 3 := by rfl

/-- Continuity of `interfaceRadialSol a₁ a₂ ρ₀` across the circular interface `ρ = ρ₀`. -/
theorem interfaceRadialSol_continuousAt (a₁ a₂ ρ₀ : ℝ) :
    ContinuousAt (interfaceRadialSol a₁ a₂ ρ₀) ρ₀ := by
  let f₁ : ℝ → ℝ := fun ρ ↦ ρ ^ 3 / a₁
  let f₂ : ℝ → ℝ := fun ρ ↦ ρ ^ 3 / a₂ + (1 / a₁ - 1 / a₂) * ρ₀ ^ 3
  have hf₁ : Continuous f₁ := (continuous_pow 3).div_const a₁
  have hf₂ : Continuous f₂ := ((continuous_pow 3).div_const a₂).add continuous_const
  have heq : f₁ ρ₀ = f₂ ρ₀ := by
    dsimp only [f₁, f₂]
    ring
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuousAt_iff.mp hf₁.continuousAt ε hε
  obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.continuousAt_iff.mp hf₂.continuousAt ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ρ hρ ↦ ?_⟩
  by_cases hlt : ρ < ρ₀
  · have hval : interfaceRadialSol a₁ a₂ ρ₀ ρ = f₁ ρ := by simp [hlt, f₁]
    have hval0 : interfaceRadialSol a₁ a₂ ρ₀ ρ₀ = f₁ ρ₀ := by
      simp only [interfaceRadialSol_apply, lt_irrefl, ↓reduceIte]
      exact heq.symm
    rw [hval, hval0]
    exact hd₁ (lt_of_lt_of_le hρ (min_le_left _ _))
  · have hval : interfaceRadialSol a₁ a₂ ρ₀ ρ = f₂ ρ := by simp [hlt, f₂]
    have hval0 : interfaceRadialSol a₁ a₂ ρ₀ ρ₀ = f₂ ρ₀ := by simp [f₂]
    rw [hval, hval0]
    exact hd₂ (lt_of_lt_of_le hρ (min_le_right _ _))

/-- Radial derivative `3 * ρ ^ 2 / a₁` on the interior region `ρ < ρ₀`. -/
theorem interfaceRadialSol_deriv_left {a₁ a₂ ρ₀ ρ : ℝ} (hρ : ρ < ρ₀) :
    deriv (interfaceRadialSol a₁ a₂ ρ₀) ρ = 3 * ρ ^ 2 / a₁ := by
  have heq : interfaceRadialSol a₁ a₂ ρ₀ =ᶠ[nhds ρ] fun r ↦ r ^ 3 / a₁ := by
    filter_upwards [isOpen_Iio.mem_nhds hρ] with r hr
    simp only [interfaceRadialSol_apply, ite_eq_left_iff]
    intro hnot
    exact absurd hr hnot
  rw [heq.deriv_eq]
  exact ((hasDerivAt_pow 3 ρ).div_const a₁).deriv

/-- Radial derivative `3 * ρ ^ 2 / a₂` on the exterior region `ρ₀ < ρ`. -/
theorem interfaceRadialSol_deriv_right {a₁ a₂ ρ₀ ρ : ℝ} (hρ : ρ₀ < ρ) :
    deriv (interfaceRadialSol a₁ a₂ ρ₀) ρ = 3 * ρ ^ 2 / a₂ := by
  have heq : interfaceRadialSol a₁ a₂ ρ₀ =ᶠ[nhds ρ]
      fun r ↦ r ^ 3 / a₂ + (1 / a₁ - 1 / a₂) * ρ₀ ^ 3 := by
    filter_upwards [isOpen_Ioi.mem_nhds hρ] with r hr
    have hnot : ¬ r < ρ₀ := not_lt.mpr hr.le
    simp [hnot]
  rw [heq.deriv_eq]
  exact (((hasDerivAt_pow 3 ρ).div_const a₂).add_const ((1 / a₁ - 1 / a₂) * ρ₀ ^ 3)).deriv

/-- Continuity of the radial flux `a(ρ) * u'(ρ) = 3 * ρ ^ 2` for `ρ < ρ₀` (`a₁ ≠ 0`). -/
theorem interfaceRadialSol_flux_left {a₁ a₂ ρ₀ ρ : ℝ} (ha₁ : a₁ ≠ 0) (hρ : ρ < ρ₀) :
    interfaceCoeff a₁ a₂ ρ₀ ρ * deriv (interfaceRadialSol a₁ a₂ ρ₀) ρ = 3 * ρ ^ 2 := by
  rw [interfaceCoeff_apply, ite_eq_left_iff.mpr fun h ↦ absurd hρ h,
    interfaceRadialSol_deriv_left hρ, mul_div_cancel₀ _ ha₁]

/-- Continuity of the radial flux `a(ρ) * u'(ρ) = 3 * ρ ^ 2` for `ρ₀ < ρ` (`a₂ ≠ 0`). -/
theorem interfaceRadialSol_flux_right {a₁ a₂ ρ₀ ρ : ℝ} (ha₂ : a₂ ≠ 0) (hρ : ρ₀ < ρ) :
    interfaceCoeff a₁ a₂ ρ₀ ρ * deriv (interfaceRadialSol a₁ a₂ ρ₀) ρ = 3 * ρ ^ 2 := by
  rw [interfaceCoeff_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hρ.le),
    interfaceRadialSol_deriv_right hρ, mul_div_cancel₀ _ ha₂]

/-- Jump discontinuity of the limiting radial derivative across `ρ = ρ₀` whenever `a₁ ≠ a₂`
(`a₁, a₂ ≠ 0`) and `ρ₀ ≠ 0`. -/
theorem interfaceRadialSol_deriv_jump {a₁ a₂ ρ₀ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hne : a₁ ≠ a₂) (hρ₀ : ρ₀ ≠ 0) :
    3 * ρ₀ ^ 2 / a₁ ≠ 3 * ρ₀ ^ 2 / a₂ := by
  intro heq
  have hmul : (3 * ρ₀ ^ 2) * a₂ = (3 * ρ₀ ^ 2) * a₁ := (div_eq_div_iff ha₁ ha₂).mp heq
  have h3ρ : 3 * ρ₀ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hρ₀)
  exact hne (mul_left_cancel₀ h3ρ hmul).symm

/-- Radial divergence PDE identity `-(1 / ρ) * deriv (fun r ↦ r * (a_i * (3 * r ^ 2 / a_i))) ρ =
-9 * ρ` for `a_i ≠ 0` and `ρ ≠ 0`. -/
theorem interfaceRadialSol_radial_pde_branch {a_i ρ : ℝ} (ha : a_i ≠ 0) (hρ : ρ ≠ 0) :
    -(1 / ρ) * deriv (fun r ↦ r * (a_i * (3 * r ^ 2 / a_i))) ρ = -9 * ρ := by
  have hfn : (fun r : ℝ ↦ r * (a_i * (3 * r ^ 2 / a_i))) = fun r : ℝ ↦ 3 * r ^ 3 := by
    ext r
    rw [mul_div_cancel₀ _ ha]
    ring
  rw [hfn]
  have hd : HasDerivAt (fun r : ℝ ↦ 3 * r ^ 3) (9 * ρ ^ 2) ρ := by
    convert ((hasDerivAt_pow 3 ρ).const_mul (3 : ℝ)) using 1
    norm_num
    ring
  rw [hd.deriv]
  field_simp [hρ]

/-- Unit-coefficient radial flux divergence identity `-(1 / ρ) * deriv (fun r ↦ r * 1 * (3 * r ^ 2))
ρ = -9 * ρ` for `ρ ≠ 0`. -/
theorem interfaceRadialSol_radial_pde_unit {ρ : ℝ} (hρ : ρ ≠ 0) :
    -(1 / ρ) * deriv (fun r ↦ r * 1 * (3 * r ^ 2)) ρ = -9 * ρ := by
  have hfn : (fun r : ℝ ↦ r * 1 * (3 * r ^ 2)) = fun r : ℝ ↦ 3 * r ^ 3 := by
    ext r
    ring
  rw [hfn]
  have hd : HasDerivAt (fun r : ℝ ↦ 3 * r ^ 3) (9 * ρ ^ 2) ρ := by
    convert ((hasDerivAt_pow 3 ρ).const_mul (3 : ℝ)) using 1
    norm_num
    ring
  rw [hd.deriv]
  field_simp [hρ]

end KinkInterfaceBenchmark

section SingularLShapeBenchmark

/-- Exact L-shaped singular Poisson solution `u(ρ, ψ) = ρ ^ (2 / 3) * sin((2 / 3) * (π - ψ))` in
polar coordinates. -/
def singularPolarSol (ρ ψ : ℝ) : ℝ :=
  ρ ^ ((2 : ℝ) / 3) * Real.sin ((2 / 3) * (Real.pi - ψ))

/-- Definitional expansion of `singularPolarSol`. -/
lemma singularPolarSol_def (ρ ψ : ℝ) :
    singularPolarSol ρ ψ = ρ ^ ((2 : ℝ) / 3) * Real.sin ((2 / 3) * (Real.pi - ψ)) := by rfl

/-- Pointwise evaluation of `singularPolarSol`. -/
@[simp, grind =]
lemma singularPolarSol_apply (ρ ψ : ℝ) :
    singularPolarSol ρ ψ = ρ ^ ((2 : ℝ) / 3) * Real.sin ((2 / 3) * (Real.pi - ψ)) := by rfl

/-- Boundary vanishing of `singularPolarSol` along the two re-entrant corner rays `ψ = π` and
`ψ = -π / 2`. -/
theorem singularPolarSol_eq_zero_at_reentrant_rays (ρ : ℝ) {ψ : ℝ}
    (hψ : ψ = Real.pi ∨ ψ = -Real.pi / 2) :
    singularPolarSol ρ ψ = 0 := by
  rcases hψ with rfl | rfl
  · simp
  · rw [singularPolarSol_apply]
    have hang : (2 : ℝ) / 3 * (Real.pi - -Real.pi / 2) = Real.pi := by ring
    rw [hang, Real.sin_pi, mul_zero]

private lemma hasDerivAt_singularPolar_radial {r : ℝ} (hr : 0 < r) (ψ : ℝ) :
    HasDerivAt (fun s ↦ singularPolarSol s ψ)
      (((2 : ℝ) / 3) * r ^ ((2 : ℝ) / 3 - 1) * Real.sin ((2 / 3) * (Real.pi - ψ))) r := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hp : HasDerivAt (fun s : ℝ ↦ s ^ ((2 : ℝ) / 3))
      (((2 : ℝ) / 3) * r ^ ((2 : ℝ) / 3 - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr_ne)
  have hfn : (fun s ↦ singularPolarSol s ψ) =
      fun s ↦ s ^ ((2 : ℝ) / 3) * Real.sin ((2 / 3) * (Real.pi - ψ)) := by
    ext s; exact singularPolarSol_apply s ψ
  rw [hfn]
  exact hp.mul_const (Real.sin ((2 / 3) * (Real.pi - ψ)))

private lemma hasDerivAt_singularPolar_angular (ρ θ : ℝ) :
    HasDerivAt (singularPolarSol ρ)
      (ρ ^ ((2 : ℝ) / 3) * (-(2 / 3) * Real.cos ((2 / 3) * (Real.pi - θ)))) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 / 3 * (Real.pi - t)) (-(2 / 3)) θ := by
    have hsub : HasDerivAt (fun t : ℝ ↦ Real.pi - t) (-1) θ := by
      simpa using (hasDerivAt_id θ).const_sub Real.pi
    convert hsub.const_mul ((2 : ℝ) / 3) using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 / 3 * (Real.pi - t)))
      (Real.cos (2 / 3 * (Real.pi - θ)) * -(2 / 3)) θ := by
    change HasDerivAt (Real.sin ∘ fun t : ℝ ↦ 2 / 3 * (Real.pi - t))
      (Real.cos (2 / 3 * (Real.pi - θ)) * -(2 / 3)) θ
    exact (Real.hasDerivAt_sin (2 / 3 * (Real.pi - θ))).comp θ h1
  have hfn : singularPolarSol ρ =
      fun t ↦ ρ ^ ((2 : ℝ) / 3) * Real.sin (2 / 3 * (Real.pi - t)) := by
    ext t; exact singularPolarSol_apply ρ t
  rw [hfn]
  convert h2.const_mul (ρ ^ ((2 : ℝ) / 3)) using 1
  ring

/-- Exact 2D polar Laplace identity `∂_ρρ u + ρ⁻¹ ∂_ρ u + ρ⁻² ∂_ψψ u = 0` for `singularPolarSol`
on `0 < ρ`. -/
theorem singularPolarSol_polar_laplace {ρ : ℝ} (hρ : 0 < ρ) (ψ : ℝ) :
    deriv (fun r ↦ deriv (fun s ↦ singularPolarSol s ψ) r) ρ +
      ρ⁻¹ * deriv (fun s ↦ singularPolarSol s ψ) ρ +
      ρ⁻¹ ^ 2 * deriv (fun θ ↦ deriv (singularPolarSol ρ) θ) ψ = 0 := by
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  set S : ℝ := Real.sin ((2 / 3) * (Real.pi - ψ))
  have hrad1_eq : (fun r ↦ deriv (fun s ↦ singularPolarSol s ψ) r) =ᶠ[nhds ρ]
      fun r ↦ ((2 : ℝ) / 3) * r ^ ((2 : ℝ) / 3 - 1) * S := by
    filter_upwards [isOpen_Ioi.mem_nhds hρ] with r hr
    exact (hasDerivAt_singularPolar_radial hr ψ).deriv
  have hrad2 : HasDerivAt (fun r : ℝ ↦ ((2 : ℝ) / 3) * r ^ ((2 : ℝ) / 3 - 1) * S)
      (((2 : ℝ) / 3) * (((2 : ℝ) / 3 - 1) * ρ ^ (((2 : ℝ) / 3 - 1) - 1)) * S) ρ := by
    have hp2 : HasDerivAt (fun r : ℝ ↦ r ^ ((2 : ℝ) / 3 - 1))
        (((2 : ℝ) / 3 - 1) * ρ ^ (((2 : ℝ) / 3 - 1) - 1)) ρ :=
      Real.hasDerivAt_rpow_const (Or.inl hρ_ne)
    exact (hp2.const_mul ((2 : ℝ) / 3)).mul_const S
  have hrad2_val : deriv (fun r ↦ deriv (fun s ↦ singularPolarSol s ψ) r) ρ =
      (-2 / 9) * ρ ^ (-(4 : ℝ) / 3) * S := by
    rw [hrad1_eq.deriv_eq, hrad2.deriv]
    have hexp : ((2 : ℝ) / 3 - 1) - 1 = -(4 : ℝ) / 3 := by norm_num
    rw [hexp]
    ring
  have hrad1_val : ρ⁻¹ * deriv (fun s ↦ singularPolarSol s ψ) ρ =
      (2 / 3) * ρ ^ (-(4 : ℝ) / 3) * S := by
    rw [(hasDerivAt_singularPolar_radial hρ ψ).deriv]
    have hpow : ρ⁻¹ * ρ ^ ((2 : ℝ) / 3 - 1) = ρ ^ (-(4 : ℝ) / 3) := by
      rw [← Real.rpow_neg_one ρ, ← Real.rpow_add hρ]
      congr 1
      norm_num
    calc ρ⁻¹ * (((2 : ℝ) / 3) * ρ ^ ((2 : ℝ) / 3 - 1) * S)
        = ((2 : ℝ) / 3) * (ρ⁻¹ * ρ ^ ((2 : ℝ) / 3 - 1)) * S := by ring
      _ = (2 / 3) * ρ ^ (-(4 : ℝ) / 3) * S := by rw [hpow]
  have hang1_eq : (fun θ ↦ deriv (singularPolarSol ρ) θ) =
      fun θ ↦ ρ ^ ((2 : ℝ) / 3) * (-(2 / 3) * Real.cos ((2 / 3) * (Real.pi - θ))) := by
    ext θ
    exact (hasDerivAt_singularPolar_angular ρ θ).deriv
  have hang2 : HasDerivAt
      (fun θ ↦ ρ ^ ((2 : ℝ) / 3) * (-(2 / 3) * Real.cos (2 / 3 * (Real.pi - θ))))
      (ρ ^ ((2 : ℝ) / 3) * (-(4 / 9) * S)) ψ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 / 3 * (Real.pi - t)) (-(2 / 3)) ψ := by
      have hsub : HasDerivAt (fun t : ℝ ↦ Real.pi - t) (-1) ψ := by
        simpa using (hasDerivAt_id ψ).const_sub Real.pi
      convert hsub.const_mul ((2 : ℝ) / 3) using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (2 / 3 * (Real.pi - t)))
        (-Real.sin (2 / 3 * (Real.pi - ψ)) * -(2 / 3)) ψ := by
      change HasDerivAt (Real.cos ∘ fun t : ℝ ↦ 2 / 3 * (Real.pi - t))
        (-Real.sin (2 / 3 * (Real.pi - ψ)) * -(2 / 3)) ψ
      exact (Real.hasDerivAt_cos (2 / 3 * (Real.pi - ψ))).comp ψ h1
    convert (h2.const_mul (-(2 / 3))).const_mul (ρ ^ ((2 : ℝ) / 3)) using 1
    dsimp only [S]
    ring
  have hang2_val : ρ⁻¹ ^ 2 * deriv (fun θ ↦ deriv (singularPolarSol ρ) θ) ψ =
      -(4 / 9) * ρ ^ (-(4 : ℝ) / 3) * S := by
    rw [hang1_eq, hang2.deriv]
    have hpow : ρ⁻¹ ^ 2 * ρ ^ ((2 : ℝ) / 3) = ρ ^ (-(4 : ℝ) / 3) := by
      rw [← Real.rpow_neg_one ρ, ← Real.rpow_natCast (ρ ^ (-1 : ℝ)) 2,
        ← Real.rpow_mul hρ.le, ← Real.rpow_add hρ]
      congr 1
      norm_num
    calc ρ⁻¹ ^ 2 * (ρ ^ ((2 : ℝ) / 3) * (-(4 / 9) * S))
        = -(4 / 9) * (ρ⁻¹ ^ 2 * ρ ^ ((2 : ℝ) / 3)) * S := by ring
      _ = -(4 / 9) * ρ ^ (-(4 : ℝ) / 3) * S := by rw [hpow]
  rw [hrad2_val, hrad1_val, hang2_val]
  ring

end SingularLShapeBenchmark

end Papers.arxiv_2606_20972

end
