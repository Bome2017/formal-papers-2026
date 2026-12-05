module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchuan Yang, Selim Esedoglu, "A
   Phase-Field Method for Curvature Flow of Networks with Triple Junction Drag",
   arXiv:2608.00293, https://arxiv.org/abs/2608.00293. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00293.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp-Interface Network Flow and Exact Traveling-Wave Solutions

Formalization under standard Lean axioms of the sharp-interface planar network geometry,
equivalence of the parametrized PDE formulation `\eqref{eq:pde}` with geometric motion by
curvature and triple junction drag `\eqref{curvaturemotion}`--`\eqref{drag}`, symmetry and
nonnegativity of the network dissipation metric `\eqref{eq:metric}`, exact variational
gradient-flow characterization of `parametricLength` (`\eqref{eq:parametricenergy}`), regular
120-degree Steiner non-vacuity witness, and exact verification of the translating grim-reaper
traveling-wave benchmark `\eqref{translating_solution}`--`\eqref{exact_velocity}`.

## Main results

- `rot90_inner_self`, `rot90_norm`, `rot90_rot90`, `unitTangent_norm`, `unitNormal_norm`,
  `inner_unitTangent_unitNormal`, `curvatureFromJet_smul_tangent`: planar Frenet frame and
  curvature invariance under tangential acceleration.
- `isCurvatureDragEvolution_of_isParametricNetworkSolution`: every solution of the parametrized
  network PDE system `\eqref{eq:pde}` satisfies the geometric curvature motion and triple
  junction drag laws `\eqref{curvaturemotion}` and `\eqref{drag}`.
- `networkMetricInner_symm`, `networkMetricInner_add_left`, `networkMetricInner_smul_left`,
  `networkMetricInner_nonneg`, `networkMetricInner_eq_zero_iff`: bilinear, symmetric, positive
  semidefinite dissipation metric inner product `\eqref{eq:metric}` modulo tangential
  perturbations.
- `stationary_120deg_network_nonvacuity`: explicit non-vacuity witness inhabiting both
  `IsParametricNetworkSolution` and `IsCurvatureDragEvolution` on regular 120-degree Steiner rays.
- `hasDerivAt_parametricLength_variation`, `hasDerivAt_parametricLength_gradient_flow`:
  first-variation formula and gradient-flow dissipation $\frac{d}{dt}\mathcal{L} =
  -\langle \gamma_t, \gamma_t \rangle \le 0$ connecting `\eqref{eq:parametricenergy}` and
  `\eqref{eq:metric}`.
- `grimReaperProfile_zero`, `hasDerivAt_grimReaperProfile`, `hasDerivAt_deriv_grimReaperProfile`,
  `grimReaper_curvature_motion`, `grimReaper_reflected_unitTangent_at_x0`,
  `grimReaper_drag_balance`: exact verification of the translating grim-reaper profile with
  triple junction drag.

## Source correspondence

- `2-sharpinterface.tex` (`\eqref{curvaturemotion}`,
  `\eqref{drag}`, `\eqref{eq:parametricenergy}`, `\eqref{eq:metric}`, `\eqref{eq:pde}`, line 67).
- `8-numerics.tex` (`\eqref{translating_solution}`,
  `\eqref{angle}`, `\eqref{exact_velocity}`, lines 56--71).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_00293

open scoped BigOperators

/-! ### Planar Frenet Frame and Curvature Identities -/

private theorem euclid2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem euclid2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, euclid2_inner]
  ring

/-- Counterclockwise rotation by $\pi / 2$ is orthogonal to the input vector:
$\langle J v, v \rangle = 0$. -/
theorem rot90_inner_self (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (rot90 v) v = 0 := by
  rw [euclid2_inner, rot90_apply_zero, rot90_apply_one]
  ring

/-- Counterclockwise rotation by $\pi / 2$ preserves Euclidean norm: $\|J v\| = \|v\|$. -/
theorem rot90_norm (v : EuclideanSpace ℝ (Fin 2)) :
    ‖rot90 v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [euclid2_norm_sq, euclid2_norm_sq, rot90_apply_zero, rot90_apply_one]
  ring

/-- Applying `rot90` twice negates a planar vector: $J(J v) = -v$. -/
theorem rot90_rot90 (v : EuclideanSpace ℝ (Fin 2)) :
    rot90 (rot90 v) = -v := by
  ext i
  fin_cases i <;> simp [rot90_apply_zero, rot90_apply_one]

/-- Any nonzero tangent vector $v$ induces a unit tangent vector $\|v / \|v\|\| = 1$. -/
theorem unitTangent_norm {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ‖unitTangent v‖ = 1 := by
  rw [unitTangent_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Any nonzero tangent vector $v$ induces a unit normal vector $\|\nu\| = 1$. -/
theorem unitNormal_norm {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ‖unitNormal v‖ = 1 := by
  rw [unitNormal_def, rot90_norm, unitTangent_norm hv]

/-- The unit tangent and unit normal vectors are orthogonal:
$\langle \tau, \nu \rangle = 0$. -/
theorem inner_unitTangent_unitNormal (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (unitTangent v) (unitNormal v) = 0 := by
  rw [unitNormal_def, real_inner_comm, rot90_inner_self]

/-- Any planar tangent vector $v$ is orthogonal to its associated unit normal $\nu$. -/
theorem inner_self_unitNormal (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v (unitNormal v) = 0 := by
  rw [unitNormal_def, unitTangent_def, map_smul, inner_smul_right, real_inner_comm,
    rot90_inner_self, mul_zero]

/-- Adding a tangential component $c v$ to $\kappa \|v\|^2 \nu$ leaves the signed curvature
$\kappa(v, c v + \kappa \|v\|^2 \nu) = \kappa$ invariant for $v \ne 0$. -/
theorem curvatureFromJet_smul_tangent {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (c κ : ℝ) :
    curvatureFromJet v (c • v + (κ * ‖v‖ ^ 2) • unitNormal v) = κ := by
  rw [curvatureFromJet_def, inner_add_left, inner_smul_left, inner_smul_left,
    inner_self_unitNormal, real_inner_self_eq_norm_sq, unitNormal_norm hv]
  simp only [RCLike.conj_to_real, mul_zero, zero_add, one_pow, mul_one]
  exact mul_div_cancel_right₀ κ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))

/-! ### Parametric PDE Implies Geometric Curvature Motion with Triple Junction Drag -/

/-- Rescaling the second spatial derivative by $c / \|\gamma_x\|^2$ scales the signed curvature
by $c$ in the normal velocity formula. -/
theorem normalVelocityFromJet_smul_div_norm_sq (γ_x γ_xx : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    normalVelocityFromJet γ_x ((c / ‖γ_x‖ ^ 2) • γ_xx) = c * curvatureFromJet γ_x γ_xx := by
  rw [normalVelocityFromJet_def, curvatureFromJet_def, inner_smul_left]
  simp only [RCLike.conj_to_real]
  ring

/-- Any solution $\gamma$ of the parametrized initial-boundary value problem `\eqref{eq:pde}`
satisfies the geometric curvature flow law `\eqref{curvaturemotion}` along each branch and the
triple junction drag velocity law `\eqref{drag}` at $p(t) = \gamma_0(0, t)$. -/
theorem isCurvatureDragEvolution_of_isParametricNetworkSolution
    {σ mGB : Fin 3 → ℝ} {mTJ T : ℝ}
    {γ₀ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)}
    {γ : Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsol : IsParametricNetworkSolution σ mGB mTJ T γ₀ γ) :
    IsCurvatureDragEvolution σ mGB mTJ T (fun t ↦ γ 0 0 t) γ := by
  rw [isParametricNetworkSolution_iff] at hsol
  rw [isCurvatureDragEvolution_iff]
  rcases hsol with ⟨hPDE, hMeet, hDrag, -, -⟩
  refine ⟨?_, ?_, hDrag⟩
  · intro i x hx t ht
    rw [hPDE i x hx t ht, normalVelocityFromJet_smul_div_norm_sq]
  · intro i t ht
    exact hMeet i 0 t ht

/-! ### Network Dissipation Metric Inner Product -/

/-- Symmetry of the network dissipation inner product `\eqref{eq:metric}`:
$\langle \xi, \eta \rangle = \langle \eta, \xi \rangle$. -/
theorem networkMetricInner_symm (mGB : Fin 3 → ℝ) (mTJ : ℝ)
    (γ ξ η : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) :
    networkMetricInner mGB mTJ γ ξ η = networkMetricInner mGB mTJ γ η ξ := by
  rw [networkMetricInner_def, networkMetricInner_def, real_inner_comm (ξ 0 0) (η 0 0)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

/-- Left additivity of the network dissipation inner product `\eqref{eq:metric}` under
interval-integrable branch perturbations. -/
theorem networkMetricInner_add_left (mGB : Fin 3 → ℝ) (mTJ : ℝ)
    (γ ξ₁ ξ₂ η : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2))
    (hint₁ : ∀ i : Fin 3, IntervalIntegrable
      (fun x ↦ inner ℝ (ξ₁ i x) (unitNormal (deriv (γ i) x)) *
        inner ℝ (η i x) (unitNormal (deriv (γ i) x)) * ‖deriv (γ i) x‖)
      MeasureTheory.volume 0 1)
    (hint₂ : ∀ i : Fin 3, IntervalIntegrable
      (fun x ↦ inner ℝ (ξ₂ i x) (unitNormal (deriv (γ i) x)) *
        inner ℝ (η i x) (unitNormal (deriv (γ i) x)) * ‖deriv (γ i) x‖)
      MeasureTheory.volume 0 1) :
    networkMetricInner mGB mTJ γ (ξ₁ + ξ₂) η =
      networkMetricInner mGB mTJ γ ξ₁ η + networkMetricInner mGB mTJ γ ξ₂ η := by
  rw [networkMetricInner_def, networkMetricInner_def, networkMetricInner_def]
  have hsum :
      (∑ i : Fin 3, (1 / mGB i) *
        ∫ x in (0 : ℝ)..1,
          inner ℝ ((ξ₁ + ξ₂) i x) (unitNormal (deriv (γ i) x)) *
            inner ℝ (η i x) (unitNormal (deriv (γ i) x)) * ‖deriv (γ i) x‖) =
      (∑ i : Fin 3, (1 / mGB i) *
        ∫ x in (0 : ℝ)..1,
          inner ℝ (ξ₁ i x) (unitNormal (deriv (γ i) x)) *
            inner ℝ (η i x) (unitNormal (deriv (γ i) x)) * ‖deriv (γ i) x‖) +
      (∑ i : Fin 3, (1 / mGB i) *
        ∫ x in (0 : ℝ)..1,
          inner ℝ (ξ₂ i x) (unitNormal (deriv (γ i) x)) *
            inner ℝ (η i x) (unitNormal (deriv (γ i) x)) * ‖deriv (γ i) x‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcongr :
        (∫ x in (0 : ℝ)..1,
          inner ℝ ((ξ₁ + ξ₂) i x) (unitNormal (deriv (γ i) x)) *
            inner ℝ (η i x) (unitNormal (deriv (γ i) x)) * ‖deriv (γ i) x‖) =
        ∫ x in (0 : ℝ)..1,
          (inner ℝ (ξ₁ i x) (unitNormal (deriv (γ i) x)) *
              inner ℝ (η i x) (unitNormal (deriv (γ i) x)) * ‖deriv (γ i) x‖ +
            inner ℝ (ξ₂ i x) (unitNormal (deriv (γ i) x)) *
              inner ℝ (η i x) (unitNormal (deriv (γ i) x)) * ‖deriv (γ i) x‖) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [Pi.add_apply, inner_add_left]
      ring
    rw [hcongr, intervalIntegral.integral_add (hint₁ i) (hint₂ i), mul_add]
  rw [hsum]
  simp only [Pi.add_apply, inner_add_left]
  ring

/-- Left scalar homogeneity of the network dissipation inner product `\eqref{eq:metric}`. -/
theorem networkMetricInner_smul_left (mGB : Fin 3 → ℝ) (mTJ : ℝ) (c : ℝ)
    (γ ξ η : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) :
    networkMetricInner mGB mTJ γ (c • ξ) η = c * networkMetricInner mGB mTJ γ ξ η := by
  rw [networkMetricInner_def, networkMetricInner_def]
  have hsum :
      (∑ i : Fin 3, (1 / mGB i) *
        ∫ x in (0 : ℝ)..1,
          inner ℝ ((c • ξ) i x) (unitNormal (deriv (γ i) x)) *
            inner ℝ (η i x) (unitNormal (deriv (γ i) x)) * ‖deriv (γ i) x‖) =
      c * ∑ i : Fin 3, (1 / mGB i) *
        ∫ x in (0 : ℝ)..1,
          inner ℝ (ξ i x) (unitNormal (deriv (γ i) x)) *
            inner ℝ (η i x) (unitNormal (deriv (γ i) x)) * ‖deriv (γ i) x‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcongr :
        (∫ x in (0 : ℝ)..1,
          inner ℝ ((c • ξ) i x) (unitNormal (deriv (γ i) x)) *
            inner ℝ (η i x) (unitNormal (deriv (γ i) x)) * ‖deriv (γ i) x‖) =
        ∫ x in (0 : ℝ)..1,
          c * (inner ℝ (ξ i x) (unitNormal (deriv (γ i) x)) *
            inner ℝ (η i x) (unitNormal (deriv (γ i) x)) * ‖deriv (γ i) x‖) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [Pi.smul_apply, inner_smul_left, RCLike.conj_to_real]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    ring
  rw [hsum]
  simp only [Pi.smul_apply, inner_smul_left, RCLike.conj_to_real]
  ring

private theorem branch_self_integrand_nonneg
    (γ ξ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) (x : ℝ) :
    0 ≤ inner ℝ (ξ i x) (unitNormal (deriv (γ i) x)) *
      inner ℝ (ξ i x) (unitNormal (deriv (γ i) x)) * ‖deriv (γ i) x‖ :=
  mul_nonneg (mul_self_nonneg _) (norm_nonneg _)

/-- Positive semidefiniteness of the network dissipation inner product `\eqref{eq:metric}`
for positive grain-boundary and triple-junction mobilities. -/
theorem networkMetricInner_nonneg {mGB : Fin 3 → ℝ} {mTJ : ℝ}
    (hmGB : ∀ i : Fin 3, 0 < mGB i) (hmTJ : 0 < mTJ)
    (γ ξ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ networkMetricInner mGB mTJ γ ξ ξ := by
  rw [networkMetricInner_def]
  refine add_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun i _ ↦ ?_
    refine mul_nonneg (one_div_nonneg.mpr (le_of_lt (hmGB i))) ?_
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
      branch_self_integrand_nonneg γ ξ i x
  · exact mul_nonneg (one_div_nonneg.mpr (le_of_lt hmTJ)) real_inner_self_nonneg

/-- Kernel characterization of the network dissipation inner product `\eqref{eq:metric}`:
for positive mobilities and integrable perturbations, $\langle \xi, \xi \rangle = 0$ if and
only if $\xi^i \cdot \nu_i = 0$ almost everywhere on regular segments and $\xi^1(0) = 0$. -/
theorem networkMetricInner_eq_zero_iff {mGB : Fin 3 → ℝ} {mTJ : ℝ}
    (hmGB : ∀ i : Fin 3, 0 < mGB i) (hmTJ : 0 < mTJ)
    {γ ξ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hint : ∀ i : Fin 3, IntervalIntegrable
      (fun x ↦ inner ℝ (ξ i x) (unitNormal (deriv (γ i) x)) *
        inner ℝ (ξ i x) (unitNormal (deriv (γ i) x)) * ‖deriv (γ i) x‖)
      MeasureTheory.volume 0 1) :
    networkMetricInner mGB mTJ γ ξ ξ = 0 ↔
      (∀ i : Fin 3, ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1),
        deriv (γ i) x ≠ 0 → inner ℝ (ξ i x) (unitNormal (deriv (γ i) x)) = 0) ∧
      ξ 0 0 = 0 := by
  rw [networkMetricInner_def]
  have hsum_nonneg : 0 ≤ ∑ i : Fin 3, (1 / mGB i) *
      ∫ x in (0 : ℝ)..1,
        inner ℝ (ξ i x) (unitNormal (deriv (γ i) x)) *
          inner ℝ (ξ i x) (unitNormal (deriv (γ i) x)) * ‖deriv (γ i) x‖ := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    refine mul_nonneg (one_div_nonneg.mpr (le_of_lt (hmGB i))) ?_
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
      branch_self_integrand_nonneg γ ξ i x
  have htj_nonneg : 0 ≤ (1 / mTJ) * inner ℝ (ξ 0 0) (ξ 0 0) :=
    mul_nonneg (one_div_nonneg.mpr (le_of_lt hmTJ)) real_inner_self_nonneg
  rw [add_eq_zero_iff_of_nonneg hsum_nonneg htj_nonneg]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg
    (one_div_nonneg.mpr (le_of_lt (hmGB i)))
    (intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
      branch_self_integrand_nonneg γ ξ i x)]
  refine and_congr ?_ ?_
  · refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
    · have hi := h i (Finset.mem_univ i)
      rw [mul_eq_zero, one_div, inv_eq_zero, or_iff_right (ne_of_gt (hmGB i))] at hi
      have hae_nonneg :
          0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc 1 0)]
            fun x ↦ inner ℝ (ξ i x) (unitNormal (deriv (γ i) x)) *
              inner ℝ (ξ i x) (unitNormal (deriv (γ i) x)) * ‖deriv (γ i) x‖ :=
        Filter.Eventually.of_forall fun x ↦ branch_self_integrand_nonneg γ ξ i x
      rw [intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hae_nonneg (hint i)] at hi
      have hsub : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc 1 0 = Set.Ioc (0 : ℝ) 1 := by
        rw [Set.Ioc_eq_empty_of_le zero_le_one, Set.union_empty]
      rw [hsub] at hi
      filter_upwards [hi] with x hx hγx
      simp only [Pi.zero_apply, mul_eq_zero, norm_eq_zero, or_self] at hx
      exact hx.resolve_right hγx
    · rw [mul_eq_zero, one_div, inv_eq_zero, or_iff_right (ne_of_gt (hmGB i))]
      have hae_nonneg :
          0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc 1 0)]
            fun x ↦ inner ℝ (ξ i x) (unitNormal (deriv (γ i) x)) *
              inner ℝ (ξ i x) (unitNormal (deriv (γ i) x)) * ‖deriv (γ i) x‖ :=
        Filter.Eventually.of_forall fun x ↦ branch_self_integrand_nonneg γ ξ i x
      rw [intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hae_nonneg (hint i)] at *
      have hsub : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc 1 0 = Set.Ioc (0 : ℝ) 1 := by
        rw [Set.Ioc_eq_empty_of_le zero_le_one, Set.union_empty]
      rw [hsub]
      filter_upwards [h i] with x hx
      simp only [Pi.zero_apply, mul_eq_zero, norm_eq_zero, or_self]
      by_cases hγx : deriv (γ i) x = 0
      · exact Or.inr hγx
      · exact Or.inl (hx hγx)
  · rw [mul_eq_zero, one_div, inv_eq_zero, or_iff_right (ne_of_gt hmTJ), inner_self_eq_zero]

/-- Regular non-vacuity witness inhabiting both `IsParametricNetworkSolution` and
`IsCurvatureDragEvolution`: the stationary $120^\circ$ Steiner configuration
$\gamma_i(x, t) = x\,\alpha_i$ ($\|\partial_x \gamma_i\| = 1 > 0$) has zero curvature, zero
velocity, and balanced unit tangents $\sum_{i=1}^3 \alpha_i = 0$ at the triple junction. -/
theorem stationary_120deg_network_nonvacuity (mTJ T : ℝ) (hT : 0 ≤ T) :
    let σ : Fin 3 → ℝ := fun _ ↦ 1
    let mGB : Fin 3 → ℝ := fun _ ↦ 1
    let γ₀ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i x ↦ x • cubeRootWell i
    let γ : Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun i x _ ↦ x • cubeRootWell i
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) T ∧
      IsParametricNetworkSolution σ mGB mTJ T γ₀ γ ∧
        IsCurvatureDragEvolution σ mGB mTJ T (fun _ ↦ 0) γ ∧
          (∀ i : Fin 3, ∀ x : ℝ, deriv (fun y ↦ γ i y 0) x = cubeRootWell i ∧
            cubeRootWell i ≠ 0) := by
  intro σ mGB γ₀ γ
  have hdx : ∀ i : Fin 3, ∀ x t : ℝ, deriv (fun y ↦ γ i y t) x = cubeRootWell i := by
    intro i x t
    have hd : HasDerivAt (fun y : ℝ ↦ y • cubeRootWell i) (cubeRootWell i) x := by
      simpa using (hasDerivAt_id x).smul_const (cubeRootWell i)
    exact hd.deriv
  have hdxx : ∀ i : Fin 3, ∀ x t : ℝ, deriv (deriv (fun y ↦ γ i y t)) x = 0 := by
    intro i x t
    have hfun : deriv (fun y ↦ γ i y t) = fun _ ↦ cubeRootWell i := funext fun y ↦ hdx i y t
    rw [hfun]
    exact deriv_const x _
  have hwell_ne : ∀ i : Fin 3, cubeRootWell i ≠ 0 := by
    intro i h0
    fin_cases i
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp [cubeRootWell_zero] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp [cubeRootWell_one] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp [cubeRootWell_two] at this
  have hwell_norm : ∀ i : Fin 3, ‖cubeRootWell i‖ = 1 := by
    intro i
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, ← real_inner_self_eq_norm_sq, euclid2_inner]
    fin_cases i
    · simp [cubeRootWell_zero]
    · simp [cubeRootWell_one]
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linarith
    · simp [cubeRootWell_two]
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linarith
  have hsum : ∑ j : Fin 3, σ j • unitTangent (cubeRootWell j) = 0 := by
    ext k
    have hut : ∀ j : Fin 3, unitTangent (cubeRootWell j) = cubeRootWell j := fun j ↦ by
      rw [unitTangent_def, hwell_norm j, inv_one, one_smul]
    simp only [σ, hut, one_smul, Fin.sum_univ_three, PiLp.zero_apply]
    fin_cases k <;> simp [cubeRootWell_zero, cubeRootWell_one, cubeRootWell_two] <;> ring
  have hsol : IsParametricNetworkSolution σ mGB mTJ T γ₀ γ := by
    rw [isParametricNetworkSolution_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i x _ t _
      rw [hdxx i x t, smul_zero]
      exact (hasDerivAt_const t (x • cubeRootWell i)).deriv
    · intro i j t _
      simp [γ]
    · intro t _
      rw [deriv_const]
      have h0 : ∀ j : Fin 3, deriv (fun y ↦ γ j y t) 0 = cubeRootWell j := fun j ↦ hdx j 0 t
      simp_rw [h0]
      rw [hsum, smul_zero]
    · intro i t _
      rfl
    · intro i x _
      rfl
  refine ⟨Set.left_mem_Icc.mpr hT, hsol, ?_, ?_⟩
  · simpa [γ] using isCurvatureDragEvolution_of_isParametricNetworkSolution hsol
  · intro i x
    exact ⟨hdx i x 0, hwell_ne i⟩

private lemma euclid2_deriv_norm_comp {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' : EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} (hf : HasDerivAt f f' t₀) (hne : f t₀ ≠ 0) :
    HasDerivAt (fun t ↦ ‖f t‖) (inner ℝ (unitTangent (f t₀)) f') t₀ := by
  have hns : HasDerivAt (fun t ↦ ‖f t‖ ^ 2) (2 * inner ℝ (f t₀) f') t₀ :=
    hf.norm_sq
  have hpos : 0 < ‖f t₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (‖f t‖ ^ 2))
      ((2 * inner ℝ (f t₀) f') / (2 * Real.sqrt (‖f t₀‖ ^ 2))) t₀ :=
    hns.sqrt hpos.ne'
  have hcongr : (fun t ↦ Real.sqrt (‖f t‖ ^ 2)) = fun t ↦ ‖f t‖ := by
    ext t
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hcongr, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  convert hsqrt using 1
  rw [unitTangent_def, inner_smul_left, real_inner_comm]
  simp only [RCLike.conj_to_real]
  have hn : ‖f t₀‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  field_simp [hn]

private lemma intervalIntegral_hasDerivAt_of_continuousOn {F Ft : ℝ → ℝ → ℝ}
    {δ t₀ : ℝ} (hδ : 0 < δ)
    (hF : ContinuousOn (Function.uncurry F) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)))
    (hFt : ContinuousOn (Function.uncurry Ft) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)))
    (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun τ ↦ F x τ) (Ft x t) t) :
    HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..1, F x t) (∫ x in (0 : ℝ)..1, Ft x t₀) t₀ := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)) :=
    isCompact_Icc.prod isCompact_Icc
  have hFt_bound : ∃ C : ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (t₀ - δ) (t₀ + δ),
      ‖Function.uncurry Ft p‖ ≤ C := by
    have hcomp_abs : IsCompact ((fun p ↦ |Function.uncurry Ft p|) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (t₀ - δ) (t₀ + δ))) :=
      hcomp.image_of_continuousOn (continuous_abs.comp_continuousOn hFt)
    obtain ⟨C, hC⟩ := hcomp_abs.bddAbove
    refine ⟨max C 0, fun p hp ↦ le_trans (hC ⟨p, hp, rfl⟩) (le_max_left _ _)⟩
  obtain ⟨C, hC⟩ := hFt_bound
  have hs : Set.Ioo (t₀ - δ) (t₀ + δ) ∈ nhds t₀ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hμ : ∀ᶠ t in nhds t₀, MeasureTheory.AEStronglyMeasurable (fun x ↦ F x t)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    filter_upwards [hs] with t ht
    have hcont_t : ContinuousOn (fun x ↦ F x t) (Set.Icc (0 : ℝ) 1) :=
      hF.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
        fun x hx ↦ ⟨hx, ht.1.le, ht.2.le⟩
    exact (hcont_t.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF0_int : MeasureTheory.Integrable (fun x ↦ F x t₀)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have hcont0 : ContinuousOn (fun x ↦ F x t₀) (Set.Icc (0 : ℝ) 1) :=
      hF.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
        fun x hx ↦ ⟨hx, by linarith, by linarith⟩
    exact (hcont0.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hFt0_meas : MeasureTheory.AEStronglyMeasurable (fun x ↦ Ft x t₀)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have hcont0 : ContinuousOn (fun x ↦ Ft x t₀) (Set.Icc (0 : ℝ) 1) :=
      hFt.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
        fun x hx ↦ ⟨hx, by linarith, by linarith⟩
    exact (hcont0.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ‖Ft x t‖ ≤ C := by
    refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun x hx t ht ↦ ?_
    exact hC (x, t) ⟨Set.Ioc_subset_Icc_self hx, ht.1.le, ht.2.le⟩
  have h_bound_int : MeasureTheory.Integrable (fun _ : ℝ ↦ C)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    MeasureTheory.integrableOn_const (by simp)
  have h_diff : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), HasDerivAt (fun τ ↦ F x τ) (Ft x t) t := by
    refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun x hx t ht ↦ ?_
    exact hderiv x (Set.Ioc_subset_Icc_self hx) t ⟨ht.1.le, ht.2.le⟩
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hμ hF0_int hFt0_meas
    h_bound h_bound_int h_diff
  simpa only [intervalIntegral.integral_of_le zero_le_one] using hres.2

/-- Exact first variation of `parametricLength` (`\eqref{eq:parametricenergy}`,
`2-sharpinterface.tex:29--48`) along a family of $C^2$ networks $\gamma(\cdot, \tau)$ with
stationary outer endpoints $\gamma_i(1, \tau) = \text{const}$ and shared triple-junction
velocity $\eta_i(0) = \partial_\tau \gamma_i(0, t_0) = \eta_0(0)$:
$$\frac{d}{d\tau}\Big|_{\tau = t_0} \mathcal{L}(\gamma(\cdot, \tau))
  = -\sum_{i=1}^3 \sigma_i \int_0^1 \langle \eta_i(x), \nu_i(x) \rangle \kappa_i(x)
      \|\partial_x \gamma_i(x)\|\,dx
    - \left\langle \sum_{i=1}^3 \sigma_i \tau_i(0), \eta_0(0) \right\rangle.$$ -/
theorem hasDerivAt_parametricLength_variation
    (σ : Fin 3 → ℝ) (t₀ δ : ℝ) (hδ : 0 < δ)
    (γ : Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
    (hReg : ∀ i : Fin 3, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ),
      deriv (fun y ↦ γ i y t) x ≠ 0)
    (hSmooth : ∀ i : Fin 3, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ γ i p.1 p.2))
    (hMeet : ∀ i j : Fin 3, ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), γ i 0 t = γ j 0 t)
    (hEnd : ∀ i : Fin 3, ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), γ i 1 t = γ i 1 t₀) :
    let γx : Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun i x t ↦ deriv (fun y ↦ γ i y t) x
    let γxx : Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun i x t ↦ deriv (fun y ↦ γx i y t) x
    let η : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun i x ↦ deriv (fun τ ↦ γ i x τ) t₀
    HasDerivAt (fun t ↦ parametricLength σ (fun i x ↦ γ i x t))
      ((∑ i : Fin 3, (-σ i) * ∫ x in (0 : ℝ)..1,
          inner ℝ (η i x) (unitNormal (γx i x t₀)) *
            curvatureFromJet (γx i x t₀) (γxx i x t₀) * ‖γx i x t₀‖) -
        inner ℝ (∑ i : Fin 3, σ i • unitTangent (γx i 0 t₀)) (η 0 0)) t₀ := by
  intro γx γxx η
  have hDiff_f : ∀ i : Fin 3,
      Differentiable ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ γ i p.1 p.2)) := fun i ↦
    ((hSmooth i).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hCont_fderiv : ∀ i : Fin 3,
      Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ γ i q.1 q.2) p) := fun i ↦
    (hSmooth i).continuous_fderiv (by norm_num)
  have hCont_fderiv2 : ∀ i : Fin 3,
      Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ γ i q.1 q.2)) p) :=
    fun i ↦ ((hSmooth i).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hPartialX : ∀ i : Fin 3, ∀ x t : ℝ,
      HasDerivAt (fun y ↦ γ i y t) (fderiv ℝ (fun p : ℝ × ℝ ↦ γ i p.1 p.2) (x, t) (1, 0)) x :=
    fun i x t ↦ by
      have harg : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
      exact ((hSmooth i).differentiable (by norm_num) (x, t)).hasFDerivAt.comp_hasDerivAt x harg
  have hPartialT : ∀ i : Fin 3, ∀ x t : ℝ,
      HasDerivAt (fun τ ↦ γ i x τ) (fderiv ℝ (fun p : ℝ × ℝ ↦ γ i p.1 p.2) (x, t) (0, 1)) t :=
    fun i x t ↦ by
      have harg : HasDerivAt (fun τ : ℝ ↦ (x, τ)) (0, 1) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      exact ((hSmooth i).differentiable (by norm_num) (x, t)).hasFDerivAt.comp_hasDerivAt t harg
  have hγx_eq : ∀ i : Fin 3, ∀ x t : ℝ,
      γx i x t = fderiv ℝ (fun p : ℝ × ℝ ↦ γ i p.1 p.2) (x, t) (1, 0) :=
    fun i x t ↦ (hPartialX i x t).deriv
  have hγt_eq : ∀ i : Fin 3, ∀ x t : ℝ,
      deriv (fun τ ↦ γ i x τ) t = fderiv ℝ (fun p : ℝ × ℝ ↦ γ i p.1 p.2) (x, t) (0, 1) :=
    fun i x t ↦ (hPartialT i x t).deriv
  have hγx_cont : ∀ i : Fin 3, Continuous (fun p : ℝ × ℝ ↦ γx i p.1 p.2) := by
    intro i
    simp_rw [hγx_eq]
    exact (hCont_fderiv i).clm_apply continuous_const
  have hγxt_hasDeriv_t : ∀ i : Fin 3, ∀ x t : ℝ,
      HasDerivAt (fun τ ↦ γx i x τ)
        (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ γ i p.1 p.2)) (x, t) (0, 1) (1, 0)) t := by
    intro i x t
    have harg : HasDerivAt (fun τ : ℝ ↦ (x, τ)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hfd_t : HasDerivAt (fun τ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ γ i q.1 q.2) (x, τ))
        (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ γ i q.1 q.2)) (x, t) (0, 1)) t :=
      (hDiff_f i (x, t)).hasFDerivAt.comp_hasDerivAt t harg
    have hc := hfd_t.clm_apply (hasDerivAt_const t (1, 0))
    have hcongr : (fun τ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ γ i q.1 q.2) (x, τ) (1, 0)) =
        fun τ ↦ γx i x τ := funext fun τ ↦ (hγx_eq i x τ).symm
    rw [hcongr] at hc
    simpa using hc
  have hη_hasDeriv_x : ∀ i : Fin 3, ∀ x : ℝ,
      HasDerivAt (η i)
        (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ γ i p.1 p.2)) (x, t₀) (1, 0) (0, 1)) x := by
    intro i x
    have harg : HasDerivAt (fun y : ℝ ↦ (y, t₀)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t₀)
    have hfd_x : HasDerivAt (fun y ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ γ i q.1 q.2) (y, t₀))
        (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ γ i q.1 q.2)) (x, t₀) (1, 0)) x :=
      (hDiff_f i (x, t₀)).hasFDerivAt.comp_hasDerivAt x harg
    have hc := hfd_x.clm_apply (hasDerivAt_const x (0, 1))
    have hcongr : (fun y ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ γ i q.1 q.2) (y, t₀) (0, 1)) = η i :=
      funext fun y ↦ (hγt_eq i y t₀).symm
    rw [hcongr] at hc
    simpa using hc
  have hSymm : ∀ i : Fin 3, ∀ x : ℝ,
      fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ γ i p.1 p.2)) (x, t₀) (0, 1) (1, 0) =
        fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ γ i p.1 p.2)) (x, t₀) (1, 0) (0, 1) :=
    fun i x ↦ ((hSmooth i).contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (1, 0)
  have hγxx_hasDeriv : ∀ i : Fin 3, ∀ x : ℝ,
      HasDerivAt (fun y ↦ γx i y t₀) (γxx i x t₀) x := by
    intro i x
    have harg : HasDerivAt (fun y : ℝ ↦ (y, t₀)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t₀)
    have hfd_x : HasDerivAt (fun y ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ γ i q.1 q.2) (y, t₀))
        (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ γ i q.1 q.2)) (x, t₀) (1, 0)) x :=
      (hDiff_f i (x, t₀)).hasFDerivAt.comp_hasDerivAt x harg
    have hc := hfd_x.clm_apply (hasDerivAt_const x (1, 0))
    have hcongr : (fun y ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ γ i q.1 q.2) (y, t₀) (1, 0)) =
        fun y ↦ γx i y t₀ := funext fun y ↦ (hγx_eq i y t₀).symm
    rw [hcongr] at hc
    simpa [γxx, hc.deriv] using hc
  have hτ_hasDeriv_x : ∀ i : Fin 3, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ unitTangent (γx i y t₀))
        ((inner ℝ (γxx i x t₀) (unitNormal (γx i x t₀)) / ‖γx i x t₀‖) •
          unitNormal (γx i x t₀)) x := by
    intro i x hx
    have hne := hReg i x hx t₀ ⟨by linarith, by linarith⟩
    have hnorm_pos : 0 < ‖γx i x t₀‖ := norm_pos_iff.mpr hne
    have hnorm_d : HasDerivAt (fun y ↦ ‖γx i y t₀‖)
        (inner ℝ (unitTangent (γx i x t₀)) (γxx i x t₀)) x :=
      euclid2_deriv_norm_comp (hγxx_hasDeriv i x) hne
    have hdiv : HasDerivAt (fun y ↦ ‖γx i y t₀‖⁻¹ • γx i y t₀)
        ((-inner ℝ (unitTangent (γx i x t₀)) (γxx i x t₀) / ‖γx i x t₀‖ ^ 2) • γx i x t₀ +
          ‖γx i x t₀‖⁻¹ • γxx i x t₀) x := by
      have hsm := (hnorm_d.inv hnorm_pos.ne').smul (hγxx_hasDeriv i x)
      convert hsm using 1
      rw [add_comm]
      rfl
    have hcongr : (fun y ↦ ‖γx i y t₀‖⁻¹ • γx i y t₀) = fun y ↦ unitTangent (γx i y t₀) :=
      funext fun y ↦ (unitTangent_def _).symm
    rw [hcongr] at hdiv
    convert hdiv using 1
    have hdecomp : ∀ w : EuclideanSpace ℝ (Fin 2),
        w = (inner ℝ (unitTangent (γx i x t₀)) w) • unitTangent (γx i x t₀) +
          (inner ℝ (unitNormal (γx i x t₀)) w) • unitNormal (γx i x t₀) := by
      intro w
      set u := unitTangent (γx i x t₀)
      set n := unitNormal (γx i x t₀)
      have hu1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        rw [← euclid2_norm_sq, unitTangent_norm hne, one_pow]
      have hn0 : n 0 = -u 1 := rfl
      have hn1 : n 1 = u 0 := rfl
      ext k
      fin_cases k <;> simp only [euclid2_inner, hn0, hn1, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Fin.zero_eta, Fin.isValue, Fin.mk_one]
      · have : w 0 * (u 0 ^ 2 + u 1 ^ 2) = w 0 := by rw [hu1, mul_one]
        linarith
      · have : w 1 * (u 0 ^ 2 + u 1 ^ 2) = w 1 := by rw [hu1, mul_one]
        linarith
    have hw := hdecomp (γxx i x t₀)
    have hcoeff : (-inner ℝ (unitTangent (γx i x t₀)) (γxx i x t₀) / ‖γx i x t₀‖ ^ 2) •
        γx i x t₀ + ‖γx i x t₀‖⁻¹ • γxx i x t₀ =
        (inner ℝ (γxx i x t₀) (unitNormal (γx i x t₀)) / ‖γx i x t₀‖) •
          unitNormal (γx i x t₀) := by
      nth_rw 2 [hw]
      rw [smul_add, smul_smul, smul_smul, unitTangent_def, smul_smul,
        real_inner_comm (unitNormal (γx i x t₀)) (γxx i x t₀)]
      have hn : ‖γx i x t₀‖ ≠ 0 := hnorm_pos.ne'
      simp only [div_eq_mul_inv]
      have hz0 :
          (-inner ℝ (‖γx i x t₀‖⁻¹ • γx i x t₀) (γxx i x t₀) * (‖γx i x t₀‖ ^ 2)⁻¹) •
              γx i x t₀ +
            (‖γx i x t₀‖⁻¹ * inner ℝ (‖γx i x t₀‖⁻¹ • γx i x t₀) (γxx i x t₀) *
              ‖γx i x t₀‖⁻¹) • γx i x t₀ = 0 := by
        rw [← add_smul]
        convert zero_smul ℝ (γx i x t₀)
        field_simp [hn]
        ring
      rw [← add_assoc, hz0, zero_add]
      congr 1
      ring
    exact hcoeff.symm
  have hbranch : ∀ i : Fin 3,
      HasDerivAt (fun t ↦ σ i * ∫ x in (0 : ℝ)..1, ‖γx i x t‖)
        ((-σ i) * (∫ x in (0 : ℝ)..1,
            inner ℝ (η i x) (unitNormal (γx i x t₀)) *
              curvatureFromJet (γx i x t₀) (γxx i x t₀) * ‖γx i x t₀‖) -
          σ i * inner ℝ (unitTangent (γx i 0 t₀)) (η i 0)) t₀ := by
    intro i
    let F : ℝ → ℝ → ℝ := fun x t ↦ ‖γx i x t‖
    let Ft : ℝ → ℝ → ℝ := fun x t ↦
      inner ℝ (unitTangent (γx i x t))
        (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ γ i q.1 q.2)) (x, t) (0, 1) (1, 0))
    have hF_cont : ContinuousOn (Function.uncurry F)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)) :=
      (hγx_cont i).norm.continuousOn
    have hFt_cont : ContinuousOn (Function.uncurry Ft)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)) := by
      have hne_set : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (t₀ - δ) (t₀ + δ),
          γx i p.1 p.2 ≠ 0 := fun p hp ↦ hReg i p.1 hp.1 p.2 hp.2
      have hinv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ‖γx i p.1 p.2‖⁻¹)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)) :=
        ContinuousOn.inv₀ (hγx_cont i).norm.continuousOn fun p hp ↦
          norm_ne_zero_iff.mpr (hne_set p hp)
      have hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ unitTangent (γx i p.1 p.2))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)) :=
        hinv_cont.smul (hγx_cont i).continuousOn
      have hmix_cont : Continuous (fun p : ℝ × ℝ ↦
          fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ γ i q.1 q.2)) p (0, 1) (1, 0)) :=
        ((hCont_fderiv2 i).clm_apply continuous_const).clm_apply continuous_const
      exact hut_cont.inner hmix_cont.continuousOn
    have hFt_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ),
        HasDerivAt (fun τ ↦ F x τ) (Ft x t) t := fun x hx t ht ↦
      euclid2_deriv_norm_comp (hγxt_hasDeriv_t i x t) (hReg i x hx t ht)
    have hIntDeriv := intervalIntegral_hasDerivAt_of_continuousOn hδ hF_cont hFt_cont hFt_deriv
    have hIntEq : (∫ x in (0 : ℝ)..1, Ft x t₀) =
        (-∫ x in (0 : ℝ)..1,
            inner ℝ (η i x) (unitNormal (γx i x t₀)) *
              curvatureFromJet (γx i x t₀) (γxx i x t₀) * ‖γx i x t₀‖) -
          inner ℝ (unitTangent (γx i 0 t₀)) (η i 0) := by
      have hη1 : η i 1 = 0 := by
        have hconst : (fun τ ↦ γ i 1 τ) =ᶠ[nhds t₀] fun _ ↦ γ i 1 t₀ := by
          filter_upwards [Icc_mem_nhds (by linarith : t₀ - δ < t₀) (by linarith : t₀ < t₀ + δ)]
            with τ hτ
          exact hEnd i τ hτ
        simpa [η] using (hconst.deriv_eq).trans (deriv_const t₀ _)
      let uFun : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ unitTangent (γx i x t₀)
      let u'Fun : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦
        (inner ℝ (γxx i x t₀) (unitNormal (γx i x t₀)) / ‖γx i x t₀‖) •
          unitNormal (γx i x t₀)
      let vFun : ℝ → EuclideanSpace ℝ (Fin 2) := η i
      let v'Fun : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦
        fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ γ i q.1 q.2)) (x, t₀) (1, 0) (0, 1)
      have hcont_u : ContinuousOn uFun (Set.Icc (0 : ℝ) 1) := by
        have hinv_c : ContinuousOn (fun x ↦ ‖γx i x t₀‖⁻¹) (Set.Icc (0 : ℝ) 1) :=
          ContinuousOn.inv₀
            (((hγx_cont i).comp (continuous_id.prodMk continuous_const)).norm.continuousOn)
            fun x hx ↦ norm_ne_zero_iff.mpr (hReg i x hx t₀ ⟨by linarith, by linarith⟩)
        exact hinv_c.smul
          ((hγx_cont i).comp (continuous_id.prodMk continuous_const)).continuousOn
      have hun_cont : ContinuousOn (fun x ↦ unitNormal (γx i x t₀)) (Set.Icc (0 : ℝ) 1) :=
        (rot90.continuous_of_finiteDimensional).comp_continuousOn hcont_u
      have hcont_v : Continuous vFun := by
        have hev : vFun = fun x ↦
            fderiv ℝ (fun q : ℝ × ℝ ↦ γ i q.1 q.2) (x, t₀) (0, 1) :=
          funext fun x ↦ hγt_eq i x t₀
        rw [hev]
        exact ((hCont_fderiv i).comp (continuous_id.prodMk continuous_const)).clm_apply
          continuous_const
      have hγxx_cont : Continuous (fun x ↦ γxx i x t₀) := by
        have heq : (fun x ↦ γxx i x t₀) = fun x ↦ deriv (fun y ↦ γx i y t₀) x := rfl
        rw [heq]
        have hcongr : (fun x ↦ deriv (fun y ↦ γx i y t₀) x) = fun x ↦
            fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ γ i q.1 q.2)) (x, t₀) (1, 0) (1, 0) := by
          ext x a
          have harg : HasDerivAt (fun y : ℝ ↦ (y, t₀)) (1, 0) x :=
            (hasDerivAt_id x).prodMk (hasDerivAt_const x t₀)
          have hfd_x : HasDerivAt (fun y ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ γ i q.1 q.2) (y, t₀))
              (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ γ i q.1 q.2)) (x, t₀) (1, 0)) x :=
            (hDiff_f i (x, t₀)).hasFDerivAt.comp_hasDerivAt x harg
          have hc := hfd_x.clm_apply (hasDerivAt_const x (1, 0))
          have hcg : (fun y ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ γ i q.1 q.2) (y, t₀) (1, 0)) =
              fun y ↦ γx i y t₀ := funext fun y ↦ (hγx_eq i y t₀).symm
          rw [hcg] at hc
          simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v a) hc.deriv
        rw [hcongr]
        exact (((hCont_fderiv2 i).comp (continuous_id.prodMk continuous_const)).clm_apply
          continuous_const).clm_apply continuous_const
      have hcont_u' : ContinuousOn u'Fun (Set.Icc (0 : ℝ) 1) :=
        ((hγxx_cont.continuousOn.inner hun_cont).div
          (((hγx_cont i).comp (continuous_id.prodMk continuous_const)).norm.continuousOn)
          fun x hx ↦ norm_ne_zero_iff.mpr
            (hReg i x hx t₀ ⟨by linarith, by linarith⟩)).smul hun_cont
      have hcont_v' : Continuous v'Fun :=
        (((hCont_fderiv2 i).comp (continuous_id.prodMk continuous_const)).clm_apply
          continuous_const).clm_apply continuous_const
      have hibp :
          ∫ x in (0 : ℝ)..1, inner ℝ (uFun x) (v'Fun x) =
            inner ℝ (uFun 1) (vFun 1) - inner ℝ (uFun 0) (vFun 0) -
              ∫ x in (0 : ℝ)..1, inner ℝ (u'Fun x) (vFun x) := by
        have hint1 : IntervalIntegrable (fun x ↦ inner ℝ (u'Fun x) (vFun x))
            MeasureTheory.volume 0 1 :=
          (hcont_u'.inner hcont_v.continuousOn).intervalIntegrable_of_Icc zero_le_one
        have hint2 : IntervalIntegrable (fun x ↦ inner ℝ (uFun x) (v'Fun x))
            MeasureTheory.volume 0 1 :=
          (hcont_u.inner hcont_v'.continuousOn).intervalIntegrable_of_Icc zero_le_one
        have hint_sum :
            ∫ x in (0 : ℝ)..1, (inner ℝ (u'Fun x) (vFun x) + inner ℝ (uFun x) (v'Fun x)) =
              inner ℝ (uFun 1) (vFun 1) - inner ℝ (uFun 0) (vFun 0) := by
          have hinteq := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (a := (0 : ℝ)) (b := 1)
            (f := fun x ↦ inner ℝ (uFun x) (vFun x))
            (f' := fun x ↦ inner ℝ (u'Fun x) (vFun x) + inner ℝ (uFun x) (v'Fun x))
            (fun x hx ↦ by
              rw [Set.uIcc_of_le zero_le_one] at hx
              have hi := (hτ_hasDeriv_x i x hx).inner ℝ (hη_hasDeriv_x i x)
              simpa only [uFun, u'Fun, vFun, v'Fun, add_comm] using hi)
            (((hcont_u'.inner hcont_v.continuousOn).add
              (hcont_u.inner hcont_v'.continuousOn)).intervalIntegrable_of_Icc zero_le_one)
          exact hinteq
        rw [intervalIntegral.integral_add hint1 hint2] at hint_sum
        linarith
      have hlhs : (∫ x in (0 : ℝ)..1, Ft x t₀) =
          ∫ x in (0 : ℝ)..1, inner ℝ (uFun x) (v'Fun x) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        dsimp [Ft, uFun, v'Fun]
        rw [hSymm i x]
      rw [hlhs, hibp]
      dsimp [uFun, u'Fun, vFun]
      rw [hη1, inner_zero_right, zero_sub]
      have hnr :
          (∫ x in (0 : ℝ)..1,
              inner ℝ ((inner ℝ (γxx i x t₀) (unitNormal (γx i x t₀)) / ‖γx i x t₀‖) •
                  unitNormal (γx i x t₀)) (η i x)) =
            ∫ x in (0 : ℝ)..1,
              inner ℝ (η i x) (unitNormal (γx i x t₀)) *
                curvatureFromJet (γx i x t₀) (γxx i x t₀) * ‖γx i x t₀‖ := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hx
        have hne := hReg i x hx t₀ ⟨by linarith, by linarith⟩
        have hn : ‖γx i x t₀‖ ≠ 0 := norm_ne_zero_iff.mpr hne
        rw [real_inner_smul_left, real_inner_comm (unitNormal (γx i x t₀)) (η i x),
          curvatureFromJet_def]
        field_simp [hn]
      rw [hnr]
      ring
    have hmul := hIntDeriv.const_mul (σ i)
    rw [hIntEq] at hmul
    convert hmul using 1
    ring
  have hSumDeriv := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hbranch i
  have hη_meet : ∀ i : Fin 3, η i 0 = η 0 0 := by
    intro i
    have hev : (fun τ ↦ γ i 0 τ) =ᶠ[nhds t₀] fun τ ↦ γ 0 0 τ := by
      filter_upwards [Icc_mem_nhds (by linarith : t₀ - δ < t₀) (by linarith : t₀ < t₀ + δ)]
        with τ hτ
      exact hMeet i 0 τ hτ
    exact hev.deriv_eq
  convert hSumDeriv using 1
  · ext t
    rw [parametricLength_def]
  · simp_rw [hη_meet]
    rw [Finset.sum_sub_distrib, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left]

/-- Variational gradient-flow dissipation identity (`2-sharpinterface.tex:29--48`): along any
regular $C^2$ solution of `IsCurvatureDragEvolution` on $[0, T]$ with fixed outer endpoints
$\gamma_i(1, t) = \gamma_i(1, t_0)$, the weighted total length satisfies
$$\frac{d}{dt} \mathcal{L}(\gamma(\cdot, t)) = -\langle \gamma_t, \gamma_t \rangle \le 0$$
with respect to `networkMetricInner`. -/
theorem hasDerivAt_parametricLength_gradient_flow
    {σ mGB : Fin 3 → ℝ} {mTJ T t₀ δ : ℝ} (hδ : 0 < δ)
    (hmGB : ∀ i : Fin 3, 0 < mGB i) (hmTJ : 0 < mTJ)
    (hIcc : Set.Icc (t₀ - δ) (t₀ + δ) ⊆ Set.Icc (0 : ℝ) T)
    (p : ℝ → EuclideanSpace ℝ (Fin 2))
    (γ : Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
    (hEv : IsCurvatureDragEvolution σ mGB mTJ T p γ)
    (hReg : ∀ i : Fin 3, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ),
      deriv (fun y ↦ γ i y t) x ≠ 0)
    (hSmooth : ∀ i : Fin 3, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ γ i p.1 p.2))
    (hEnd : ∀ i : Fin 3, ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), γ i 1 t = γ i 1 t₀) :
    let γt : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun i x ↦ deriv (fun τ ↦ γ i x τ) t₀
    HasDerivAt (fun t ↦ parametricLength σ (fun i x ↦ γ i x t))
      (-networkMetricInner mGB mTJ (fun i x ↦ γ i x t₀) γt γt) t₀ ∧
      -networkMetricInner mGB mTJ (fun i x ↦ γ i x t₀) γt γt ≤ 0 := by
  intro γt
  rcases (isCurvatureDragEvolution_iff _ _ _ _ _ _).mp hEv with ⟨hCurv, hMeet, hDrag⟩
  have hMeet' : ∀ i j : Fin 3, ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), γ i 0 t = γ j 0 t := by
    intro i j t ht
    rw [hMeet i t (hIcc ht), hMeet j t (hIcc ht)]
  have hvar := hasDerivAt_parametricLength_variation σ t₀ δ hδ γ hReg hSmooth hMeet' hEnd
  have ht0_mem : t₀ ∈ Set.Icc (0 : ℝ) T := hIcc ⟨by linarith, by linarith⟩
  have hcurv_eq : ∀ i : Fin 3, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      σ i * curvatureFromJet (deriv (fun y ↦ γ i y t₀) x)
          (deriv (deriv (fun y ↦ γ i y t₀)) x) =
        (1 / mGB i) * inner ℝ (γt i x) (unitNormal (deriv (fun y ↦ γ i y t₀) x)) := by
    intro i x hx
    have hlaw := hCurv i x hx t₀ ht0_mem
    rw [normalVelocityFromJet_def] at hlaw
    have hm_ne : mGB i ≠ 0 := (hmGB i).ne'
    change σ i * curvatureFromJet (deriv (fun y ↦ γ i y t₀) x)
        (deriv (deriv (fun y ↦ γ i y t₀)) x) =
      (1 / mGB i) * inner ℝ (deriv (fun τ ↦ γ i x τ) t₀)
        (unitNormal (deriv (fun y ↦ γ i y t₀) x))
    rw [hlaw]
    field_simp [hm_ne]
  have hpt : deriv (fun τ ↦ γ 0 0 τ) t₀ =
      mTJ • ∑ i : Fin 3, σ i • unitTangent (deriv (fun y ↦ γ i y t₀) 0) := by
    have hev : (fun τ ↦ γ 0 0 τ) =ᶠ[nhds t₀] p := by
      filter_upwards [Icc_mem_nhds (by linarith : t₀ - δ < t₀) (by linarith : t₀ < t₀ + δ)]
        with τ hτ
      exact hMeet 0 τ (hIcc hτ)
    rw [hev.deriv_eq]
    exact hDrag t₀ ht0_mem
  have htj : inner ℝ (∑ i : Fin 3, σ i • unitTangent (deriv (fun y ↦ γ i y t₀) 0)) (γt 0 0) =
      (1 / mTJ) * inner ℝ (γt 0 0) (γt 0 0) := by
    have hsum_eq : ∑ i : Fin 3, σ i • unitTangent (deriv (fun y ↦ γ i y t₀) 0) =
        (1 / mTJ) • γt 0 0 := by
      change ∑ i : Fin 3, σ i • unitTangent (deriv (fun y ↦ γ i y t₀) 0) =
        (1 / mTJ) • deriv (fun τ ↦ γ 0 0 τ) t₀
      rw [hpt, smul_smul, one_div_mul_cancel hmTJ.ne', one_smul]
    rw [hsum_eq, real_inner_smul_left]
  refine ⟨?_, ?_⟩
  · convert hvar using 1
    rw [networkMetricInner_def, neg_add, htj]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcongr :
        (-σ i) * ∫ x in (0 : ℝ)..1,
            inner ℝ (γt i x) (unitNormal (deriv (fun y ↦ γ i y t₀) x)) *
              curvatureFromJet (deriv (fun y ↦ γ i y t₀) x)
                (deriv (deriv (fun y ↦ γ i y t₀)) x) *
              ‖deriv (fun y ↦ γ i y t₀) x‖ =
          -((1 / mGB i) * ∫ x in (0 : ℝ)..1,
            inner ℝ (γt i x) (unitNormal (deriv (fun y ↦ γ i y t₀) x)) *
              inner ℝ (γt i x) (unitNormal (deriv (fun y ↦ γ i y t₀) x)) *
              ‖deriv (fun y ↦ γ i y t₀) x‖) := by
      rw [← intervalIntegral.integral_const_mul, ← neg_mul,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hc := hcurv_eq i x hx
      calc
        (-σ i) * (inner ℝ (γt i x) (unitNormal (deriv (fun y ↦ γ i y t₀) x)) *
            curvatureFromJet (deriv (fun y ↦ γ i y t₀) x)
              (deriv (deriv (fun y ↦ γ i y t₀)) x) * ‖deriv (fun y ↦ γ i y t₀) x‖)
          = -((σ i * curvatureFromJet (deriv (fun y ↦ γ i y t₀) x)
                (deriv (deriv (fun y ↦ γ i y t₀)) x)) *
              inner ℝ (γt i x) (unitNormal (deriv (fun y ↦ γ i y t₀) x)) *
              ‖deriv (fun y ↦ γ i y t₀) x‖) := by ring
        _ = -((1 / mGB i) * (inner ℝ (γt i x) (unitNormal (deriv (fun y ↦ γ i y t₀) x)) *
              inner ℝ (γt i x) (unitNormal (deriv (fun y ↦ γ i y t₀) x)) *
              ‖deriv (fun y ↦ γ i y t₀) x‖)) := by rw [hc]; ring
        _ = (-(1 / mGB i)) * (inner ℝ (γt i x) (unitNormal (deriv (fun y ↦ γ i y t₀) x)) *
              inner ℝ (γt i x) (unitNormal (deriv (fun y ↦ γ i y t₀) x)) *
              ‖deriv (fun y ↦ γ i y t₀) x‖) := by ring
    exact hcongr.symm
  · exact neg_nonpos.mpr (networkMetricInner_nonneg hmGB hmTJ _ _)

/-! ### Exact Translating Grim-Reaper Solution with Triple Junction Drag -/

private theorem log_sin_neg {theta : ℝ} (htheta0 : 0 < theta) (htheta1 : theta < Real.pi / 2) :
    Real.log (Real.sin theta) < 0 := by
  have hsin_pos : 0 < Real.sin theta :=
    Real.sin_pos_of_pos_of_lt_pi htheta0 (lt_trans htheta1 (by linarith [Real.pi_pos]))
  have hsin_lt : Real.sin theta < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (le_refl _) htheta1
  exact Real.log_neg hsin_pos hsin_lt

private theorem exp_scaled_pos (x0 theta x : ℝ) :
    0 < Real.exp ((x / x0) * Real.log (Real.sin theta)) :=
  Real.exp_pos _

private theorem exp_scaled_lt_one {x0 theta x : ℝ}
    (hx0 : 0 < x0) (htheta0 : 0 < theta) (htheta1 : theta < Real.pi / 2) (hx : 0 < x) :
    Real.exp ((x / x0) * Real.log (Real.sin theta)) < 1 := by
  rw [Real.exp_lt_one_iff]
  exact mul_neg_of_pos_of_neg (div_pos hx hx0) (log_sin_neg htheta0 htheta1)

private theorem exp_scaled_sq (x0 theta x : ℝ) :
    Real.exp ((x / x0) * Real.log (Real.sin theta)) ^ 2 =
      Real.exp ((2 * x / x0) * Real.log (Real.sin theta)) := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem one_sub_exp_double_pos {x0 theta x : ℝ}
    (hx0 : 0 < x0) (htheta0 : 0 < theta) (htheta1 : theta < Real.pi / 2) (hx : 0 < x) :
    0 < 1 - Real.exp ((2 * x / x0) * Real.log (Real.sin theta)) := by
  rw [← exp_scaled_sq]
  have hpos := exp_scaled_pos x0 theta x
  have hlt := exp_scaled_lt_one hx0 htheta0 htheta1 hx
  nlinarith

/-- The translating grim-reaper profile passes through the origin at the triple junction:
$y(0) = 0$. -/
theorem grimReaperProfile_zero (x0 theta : ℝ) :
    grimReaperProfile x0 theta 0 = 0 := by
  simp [grimReaperProfile_def]

/-- First spatial derivative of the translating grim-reaper profile `\eqref{translating_solution}`
for $x > 0$:
$$y'(x) = \frac{\exp(\frac{x}{x_0} \ln\sin\theta)}
{\sqrt{1 - \exp(\frac{2x}{x_0}\ln\sin\theta)}}.$$ -/
theorem hasDerivAt_grimReaperProfile {x0 theta x : ℝ}
    (hx0 : 0 < x0) (htheta0 : 0 < theta) (htheta1 : theta < Real.pi / 2) (hx : 0 < x) :
    HasDerivAt (grimReaperProfile x0 theta)
      (Real.exp ((x / x0) * Real.log (Real.sin theta)) /
        Real.sqrt (1 - Real.exp ((2 * x / x0) * Real.log (Real.sin theta)))) x := by
  have hlog_ne : Real.log (Real.sin theta) ≠ 0 := ne_of_lt (log_sin_neg htheta0 htheta1)
  have hx0_ne : x0 ≠ 0 := ne_of_gt hx0
  have hu_pos := exp_scaled_pos x0 theta x
  have hu_lt := exp_scaled_lt_one hx0 htheta0 htheta1 hx
  have harg : HasDerivAt (fun s ↦ (s / x0) * Real.log (Real.sin theta))
      ((1 / x0) * Real.log (Real.sin theta)) x := by
    simpa using ((hasDerivAt_id x).div_const x0).mul_const (Real.log (Real.sin theta))
  have hexp : HasDerivAt (fun s ↦ Real.exp ((s / x0) * Real.log (Real.sin theta)))
      (Real.exp ((x / x0) * Real.log (Real.sin theta)) *
        ((1 / x0) * Real.log (Real.sin theta))) x :=
    harg.exp
  have harccosOuter :
      HasDerivAt Real.arccos
        (-(1 / Real.sqrt (1 - Real.exp ((x / x0) * Real.log (Real.sin theta)) ^ 2)))
        (Real.exp ((x / x0) * Real.log (Real.sin theta))) :=
    Real.hasDerivAt_arccos (by linarith) (ne_of_lt hu_lt)
  have harccos : HasDerivAt (Real.arccos ∘ fun s ↦ Real.exp ((s / x0) * Real.log (Real.sin theta)))
      (-(1 / Real.sqrt (1 - Real.exp ((x / x0) * Real.log (Real.sin theta)) ^ 2)) *
        (Real.exp ((x / x0) * Real.log (Real.sin theta)) *
          ((1 / x0) * Real.log (Real.sin theta)))) x :=
    HasDerivAt.comp x harccosOuter hexp
  have hconst : HasDerivAt (fun s ↦ -(x0 / Real.log (Real.sin theta)) *
      (Real.arccos (Real.exp ((s / x0) * Real.log (Real.sin theta)))))
      (-(x0 / Real.log (Real.sin theta)) *
        (-(1 / Real.sqrt (1 - Real.exp ((x / x0) * Real.log (Real.sin theta)) ^ 2)) *
          (Real.exp ((x / x0) * Real.log (Real.sin theta)) *
            ((1 / x0) * Real.log (Real.sin theta))))) x :=
    harccos.const_mul (-(x0 / Real.log (Real.sin theta)))
  have hfull : HasDerivAt (grimReaperProfile x0 theta)
      (-(x0 / Real.log (Real.sin theta)) *
        (-(1 / Real.sqrt (1 - Real.exp ((x / x0) * Real.log (Real.sin theta)) ^ 2)) *
          (Real.exp ((x / x0) * Real.log (Real.sin theta)) *
            ((1 / x0) * Real.log (Real.sin theta))))) x :=
    hconst.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [grimReaperProfile_def])
  convert hfull using 1
  rw [← exp_scaled_sq]
  field_simp [hlog_ne, hx0_ne]

/-- Second spatial derivative of the translating grim-reaper profile
`\eqref{translating_solution}` for $x > 0$:
$$y''(x) = \frac{\frac{\ln\sin\theta}{x_0} \exp(\frac{x}{x_0}\ln\sin\theta)}
{\big(1 - \exp(\frac{2x}{x_0}\ln\sin\theta)\big)\sqrt{1 - \exp(\frac{2x}{x_0}\ln\sin\theta)}}.$$ -/
theorem hasDerivAt_deriv_grimReaperProfile {x0 theta x : ℝ}
    (hx0 : 0 < x0) (htheta0 : 0 < theta) (htheta1 : theta < Real.pi / 2) (hx : 0 < x) :
    HasDerivAt (deriv (grimReaperProfile x0 theta))
      (((Real.log (Real.sin theta) / x0) * Real.exp ((x / x0) * Real.log (Real.sin theta))) /
        ((1 - Real.exp ((2 * x / x0) * Real.log (Real.sin theta))) *
          Real.sqrt (1 - Real.exp ((2 * x / x0) * Real.log (Real.sin theta))))) x := by
  let L := Real.log (Real.sin theta)
  let u : ℝ → ℝ := fun s ↦ Real.exp ((s / x0) * L)
  let g : ℝ → ℝ := fun s ↦ 1 - Real.exp ((2 * s / x0) * L)
  have hg_pos : 0 < g x := one_sub_exp_double_pos hx0 htheta0 htheta1 hx
  have hsqrt_ne : Real.sqrt (g x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg_pos)
  have hu_deriv : HasDerivAt u (u x * (L / x0)) x := by
    have h1 : HasDerivAt (fun s ↦ (s / x0) * L) (L / x0) x := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
        ((hasDerivAt_id x).div_const x0).mul_const L
    exact h1.exp
  have hg_deriv : HasDerivAt g (-Real.exp ((2 * x / x0) * L) * ((2 / x0) * L)) x := by
    have h1 : HasDerivAt (fun s ↦ (2 * s / x0) * L) ((2 / x0) * L) x := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
        (((hasDerivAt_id x).const_mul 2).div_const x0).mul_const L
    have h2 : HasDerivAt (fun s ↦ Real.exp ((2 * s / x0) * L))
        (Real.exp ((2 * x / x0) * L) * ((2 / x0) * L)) x := h1.exp
    have h3 : HasDerivAt (fun s ↦ 1 - Real.exp ((2 * s / x0) * L))
        (-(Real.exp ((2 * x / x0) * L) * ((2 / x0) * L))) x := h2.const_sub 1
    simpa [g, neg_mul] using h3
  have hsqrt_deriv : HasDerivAt (fun s ↦ Real.sqrt (g s))
      ((1 / (2 * Real.sqrt (g x))) * (-Real.exp ((2 * x / x0) * L) * ((2 / x0) * L))) x := by
    simpa [div_eq_mul_inv, mul_comm] using hg_deriv.sqrt (ne_of_gt hg_pos)
  have hquot : HasDerivAt (fun s ↦ u s / Real.sqrt (g s))
      (((u x * (L / x0)) * Real.sqrt (g x) -
          u x * ((1 / (2 * Real.sqrt (g x))) *
            (-Real.exp ((2 * x / x0) * L) * ((2 / x0) * L)))) /
        Real.sqrt (g x) ^ 2) x :=
    hu_deriv.div hsqrt_deriv hsqrt_ne
  have hev : deriv (grimReaperProfile x0 theta) =ᶠ[nhds x] fun s ↦ u s / Real.sqrt (g s) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with s hs
    exact (hasDerivAt_grimReaperProfile hx0 htheta0 htheta1 hs).deriv
  have hderiv : HasDerivAt (deriv (grimReaperProfile x0 theta))
      (((u x * (L / x0)) * Real.sqrt (g x) -
          u x * ((1 / (2 * Real.sqrt (g x))) *
            (-Real.exp ((2 * x / x0) * L) * ((2 / x0) * L)))) /
        Real.sqrt (g x) ^ 2) x :=
    hquot.congr_of_eventuallyEq hev
  convert hderiv using 1
  have hsq : Real.sqrt (g x) ^ 2 = g x := Real.sq_sqrt (le_of_lt hg_pos)
  have hdouble : Real.exp ((2 * x / x0) * L) = 1 - g x := by simp [g]
  rw [hsq, hdouble]
  dsimp [L, u]
  field_simp [hsqrt_ne, ne_of_gt hg_pos, ne_of_gt hx0]
  rw [hsq]
  ring_nf

private theorem hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (!₂[f s, g s] : EuclideanSpace ℝ (Fin 2))) !₂[f', g'] t := by
  have hpi : HasDerivAt (fun s ↦ (![f s, g s] : Fin 2 → ℝ)) ![f', g'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hf
    · simpa using hg
  let e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  exact (e.hasFDerivAt.comp_hasDerivAt t hpi)

/-- Exact curvature motion verification (`\eqref{curvaturemotion}` with $\sigma_i = m_{GB}^{(i)}
= 1$) for the translating grim-reaper wave $\gamma(x, t) = (x + V t, y(x))$ with
$V = -\frac{1}{x_0}\ln(\sin\theta)$ at every $x > 0$:
$$v = \langle \gamma_t, \nu \rangle = \kappa = \frac{\langle \gamma_{xx}, \nu \rangle}
{\|\gamma_x\|^2}.$$ -/
theorem grimReaper_curvature_motion {x0 theta x : ℝ} (t : ℝ)
    (hx0 : 0 < x0) (htheta0 : 0 < theta) (htheta1 : theta < Real.pi / 2) (hx : 0 < x) :
    let V := grimReaperVelocity x0 theta
    let γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun s τ ↦ !₂[s + V * τ, grimReaperProfile x0 theta s]
    normalVelocityFromJet (deriv (fun s ↦ γ s t) x) (deriv (fun τ ↦ γ x τ) t) =
      curvatureFromJet (deriv (fun s ↦ γ s t) x) (deriv (deriv (fun s ↦ γ s t)) x) := by
  intro V γ
  let L := Real.log (Real.sin theta)
  let u := Real.exp ((x / x0) * L)
  let d := 1 - Real.exp ((2 * x / x0) * L)
  let r := Real.sqrt d
  let y' := u / r
  let y'' := ((L / x0) * u) / (d * r)
  have hd_pos : 0 < d := one_sub_exp_double_pos hx0 htheta0 htheta1 hx
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hd_pos
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hr_sq : r ^ 2 = d := Real.sq_sqrt (le_of_lt hd_pos)
  have hu_sq : u ^ 2 = 1 - d := by
    dsimp [u, d]
    rw [exp_scaled_sq]
    ring
  have hγx : deriv (fun s ↦ γ s t) x = !₂[1, y'] := by
    have hx_id : HasDerivAt (fun s ↦ s + V * t) 1 x := by
      simpa using (hasDerivAt_id x).add_const (V * t)
    exact (hasDerivAt_vec2 hx_id (hasDerivAt_grimReaperProfile hx0 htheta0 htheta1 hx)).deriv
  have hγxx : deriv (deriv (fun s ↦ γ s t)) x = !₂[0, y''] := by
    have hev : deriv (fun s ↦ γ s t) =ᶠ[nhds x]
        fun s ↦ (!₂[1, deriv (grimReaperProfile x0 theta) s] : EuclideanSpace ℝ (Fin 2)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with s hs
      have hs_id : HasDerivAt (fun z ↦ z + V * t) 1 s := by
        simpa using (hasDerivAt_id s).add_const (V * t)
      rw [(hasDerivAt_vec2 hs_id (hasDerivAt_grimReaperProfile hx0 htheta0 htheta1 hs)).deriv,
        (hasDerivAt_grimReaperProfile hx0 htheta0 htheta1 hs).deriv]
    have h0 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 x := hasDerivAt_const x 1
    exact ((hasDerivAt_vec2 h0
      (hasDerivAt_deriv_grimReaperProfile hx0 htheta0 htheta1 hx)).congr_of_eventuallyEq hev).deriv
  have hγt : deriv (fun τ ↦ γ x τ) t = !₂[V, 0] := by
    have ht1 : HasDerivAt (fun τ ↦ x + V * τ) V t := by
      simpa using ((hasDerivAt_id t).const_mul V).const_add x
    have ht2 : HasDerivAt (fun _ : ℝ ↦ grimReaperProfile x0 theta x) 0 t :=
      hasDerivAt_const t _
    exact (hasDerivAt_vec2 ht1 ht2).deriv
  have hnorm_sq : ‖(!₂[1, y'] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 / d := by
    rw [euclid2_norm_sq]
    dsimp [y']
    rw [div_pow, hr_sq, hu_sq]
    field_simp [hd_ne]
    ring
  have hnorm : ‖(!₂[1, y'] : EuclideanSpace ℝ (Fin 2))‖ = 1 / r := by
    refine (sq_eq_sq₀ (norm_nonneg _) (one_div_nonneg.mpr (le_of_lt hr_pos))).mp ?_
    rw [hnorm_sq, one_div_pow, hr_sq]
  rw [hγx, hγxx, hγt, normalVelocityFromJet_def, curvatureFromJet_def, unitNormal_def,
    unitTangent_def, map_smul, inner_smul_right, inner_smul_right, euclid2_inner, euclid2_inner,
    rot90_apply_zero, rot90_apply_one, hnorm]
  dsimp [V, y', y'']
  rw [grimReaperVelocity_def]
  field_simp [hr_ne, hd_ne, ne_of_gt hx0]
  rw [hr_sq]
  ring

/-- Geometric tangent matching for reflected grim-reaper branches (`\eqref{translating_solution}`
and `\eqref{angle}`): if $y'(x_0) = \tan\theta$ with $0 < \theta < \pi/2$, the left-pointing inward
unit tangents along $(x, \pm(y(x_0) - y(x)))$ at $x = x_0$ equal $(-\cos\theta, \pm\sin\theta)$,
matching the junction tangents $\tau_2, \tau_3$ in `grimReaper_drag_balance`. -/
theorem grimReaper_reflected_unitTangent_at_x0 {x0 theta : ℝ}
    (hx0 : 0 < x0) (htheta0 : 0 < theta) (htheta1 : theta < Real.pi / 2) :
    let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ !₂[x0 - s, grimReaperProfile x0 theta x0 - grimReaperProfile x0 theta (x0 - s)]
    let γ₃ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ !₂[x0 - s, -(grimReaperProfile x0 theta x0 - grimReaperProfile x0 theta (x0 - s))]
    unitTangent (deriv γ₂ 0) = !₂[-Real.cos theta, Real.sin theta] ∧
      unitTangent (deriv γ₃ 0) = !₂[-Real.cos theta, -Real.sin theta] := by
  intro γ₂ γ₃
  have hsin_pos : 0 < Real.sin theta :=
    Real.sin_pos_of_pos_of_lt_pi htheta0 (lt_trans htheta1 (by linarith [Real.pi_pos]))
  have hcos_pos : 0 < Real.cos theta :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htheta1⟩
  have hangle : Real.exp (Real.log (Real.sin theta)) /
      Real.sqrt (1 - Real.exp (2 * Real.log (Real.sin theta))) =
      Real.sin theta / Real.cos theta := by
    have hexp2 : Real.exp (2 * Real.log (Real.sin theta)) = Real.sin theta ^ 2 := by
      rw [show (2 : ℝ) * Real.log (Real.sin theta) = ((2 : ℕ) : ℝ) * Real.log (Real.sin theta)
        by norm_num, Real.exp_nat_mul, Real.exp_log hsin_pos]
    have hcos_sq : 1 - Real.sin theta ^ 2 = Real.cos theta ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq theta]
    rw [Real.exp_log hsin_pos, hexp2, hcos_sq, Real.sqrt_sq hcos_pos.le]
  have hy' : HasDerivAt (grimReaperProfile x0 theta) (Real.sin theta / Real.cos theta) x0 := by
    have h := hasDerivAt_grimReaperProfile hx0 htheta0 htheta1 hx0
    have hexp1 : (x0 / x0) * Real.log (Real.sin theta) = Real.log (Real.sin theta) := by
      field_simp [hx0.ne']
    have hexp2 : (2 * x0 / x0) * Real.log (Real.sin theta) = 2 * Real.log (Real.sin theta) := by
      field_simp [hx0.ne']
    rwa [hexp1, hexp2, hangle] at h
  have hsub : HasDerivAt (fun s : ℝ ↦ x0 - s) (-1) 0 := by
    simpa [sub_eq_add_neg] using ((hasDerivAt_id (0 : ℝ)).neg.const_add x0)
  have hcomp : HasDerivAt (fun s ↦ grimReaperProfile x0 theta (x0 - s))
      (-(Real.sin theta / Real.cos theta)) 0 := by
    have h0 : x0 - 0 = x0 := sub_zero x0
    have hy0 :
        HasDerivAt (grimReaperProfile x0 theta) (Real.sin theta / Real.cos theta) (x0 - 0) :=
      h0.symm ▸ hy'
    simpa [Function.comp_def, mul_neg_one] using HasDerivAt.comp 0 hy0 hsub
  have hd2 : deriv γ₂ 0 = !₂[-1, Real.sin theta / Real.cos theta] := by
    have hd_y : HasDerivAt (fun s ↦ grimReaperProfile x0 theta x0 -
        grimReaperProfile x0 theta (x0 - s)) (Real.sin theta / Real.cos theta) 0 := by
      have hc := (hasDerivAt_const 0 (grimReaperProfile x0 theta x0)).sub hcomp
      change HasDerivAt (fun s ↦ grimReaperProfile x0 theta x0 -
        grimReaperProfile x0 theta (x0 - s)) (0 - -(Real.sin theta / Real.cos theta)) 0 at hc
      rwa [zero_sub, neg_neg] at hc
    exact (hasDerivAt_vec2 hsub hd_y).deriv
  have hd3 : deriv γ₃ 0 = !₂[-1, -(Real.sin theta / Real.cos theta)] := by
    have hd_y : HasDerivAt (fun s ↦ -(grimReaperProfile x0 theta x0 -
        grimReaperProfile x0 theta (x0 - s))) (-(Real.sin theta / Real.cos theta)) 0 := by
      have hc := ((hasDerivAt_const 0 (grimReaperProfile x0 theta x0)).sub hcomp).neg
      change HasDerivAt (fun s ↦ -(grimReaperProfile x0 theta x0 -
        grimReaperProfile x0 theta (x0 - s))) (-(0 - -(Real.sin theta / Real.cos theta))) 0 at hc
      rwa [zero_sub, neg_neg] at hc
    exact (hasDerivAt_vec2 hsub hd_y).deriv
  have hnorm_calc :
      (-1 : ℝ) ^ 2 + (Real.sin theta / Real.cos theta) ^ 2 = (1 / Real.cos theta) ^ 2 := by
    have hcs : Real.sin theta ^ 2 + Real.cos theta ^ 2 = 1 := Real.sin_sq_add_cos_sq theta
    field_simp [hcos_pos.ne']
    nlinarith
  have hnorm2 : ‖(!₂[-1, Real.sin theta / Real.cos theta] : EuclideanSpace ℝ (Fin 2))‖ =
      1 / Real.cos theta := by
    refine (sq_eq_sq₀ (norm_nonneg _) (one_div_nonneg.mpr hcos_pos.le)).mp ?_
    rw [euclid2_norm_sq]
    exact hnorm_calc
  have hnorm3 : ‖(!₂[-1, -(Real.sin theta / Real.cos theta)] : EuclideanSpace ℝ (Fin 2))‖ =
      1 / Real.cos theta := by
    refine (sq_eq_sq₀ (norm_nonneg _) (one_div_nonneg.mpr hcos_pos.le)).mp ?_
    rw [euclid2_norm_sq]
    simpa [neg_sq] using hnorm_calc
  rw [hd2, hd3]
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [unitTangent_def, hnorm2, hnorm3] <;> field_simp [hcos_pos.ne']

/-- Triple-junction angle and velocity balance (`\eqref{angle}` and `\eqref{exact_velocity}`):
when $-\frac{\ln(\sin\theta)}{1 - 2\cos\theta} = m_{TJ} x_0$, the traveling-wave speed equals
$V = m_{TJ}(1 - 2\cos\theta)$, matching the horizontal triple-junction drag velocity
$m_{TJ}(\tau_1 + \tau_2 + \tau_3)$ for the symmetric junction unit tangents
$\tau_1 = (1, 0)$, $\tau_2 = (-\cos\theta, \sin\theta)$, and
$\tau_3 = (-\cos\theta, -\sin\theta)$. -/
theorem grimReaper_drag_balance {x0 theta mTJ : ℝ}
    (hx0 : 0 < x0) (hcos : 1 - 2 * Real.cos theta ≠ 0)
    (hangle : -(Real.log (Real.sin theta) / (1 - 2 * Real.cos theta)) = mTJ * x0) :
    grimReaperVelocity x0 theta = mTJ * (1 - 2 * Real.cos theta) ∧
      mTJ • ((!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        !₂[-Real.cos theta, Real.sin theta] +
        !₂[-Real.cos theta, -Real.sin theta]) =
        !₂[grimReaperVelocity x0 theta, 0] := by
  have hlog : Real.log (Real.sin theta) = -(mTJ * x0 * (1 - 2 * Real.cos theta)) := by
    have h1 : Real.log (Real.sin theta) / (1 - 2 * Real.cos theta) = -(mTJ * x0) := by
      linarith
    rw [div_eq_iff hcos] at h1
    linarith
  have hvel : grimReaperVelocity x0 theta = mTJ * (1 - 2 * Real.cos theta) := by
    rw [grimReaperVelocity_def, hlog]
    field_simp [ne_of_gt hx0]
  refine ⟨hvel, ?_⟩
  ext i
  fin_cases i <;> simp [hvel]; ring

end Papers.arxiv_2608_00293
