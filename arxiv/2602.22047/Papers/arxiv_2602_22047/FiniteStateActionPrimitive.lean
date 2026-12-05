module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Milz, Alexander Shapiro, Enlu
   Zhou, "Stochastic Optimal Control with Side Information and Bayesian Learning",
   arXiv:2602.22047 (v2), https://arxiv.org/abs/2602.22047. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22047.SensitivityAndBvM

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite State-Action Bellman Coefficients and Posterior-Averaged Operator

Formalization of the primitive and posterior-averaged Bellman coefficients ($\ell_\theta$,
$\mathsf{G}_\theta$, $\ell_N$, $\mathsf{G}_N$) and fixed-policy contraction operator
$\overline{V}_N^\pi = r_N + \gamma \mathsf{M}_N \overline{V}_N^\pi$ from Section 4.3 and
Appendix C of Johannes Milz, Alexander Shapiro,
and Enlu Zhou, *Stochastic Optimal Control with Side Information and Bayesian Learning*
(`arXiv:2602.22047v2`) under standard Lean axioms.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_22047

/-! ### 1. Finite State-Action Bellman Coefficients and Posterior Averages -/

section FiniteBellmanDefs

variable {dX dU dXi dTheta : ℕ} {H : Type*}
  {X : Set (EuclideanSpace ℝ (Fin dX))} {U : Set (EuclideanSpace ℝ (Fin dU))}

/-- Stage-wise expected cost
$\ell_\theta(z, u) = \int_\Xi c(x, u, \xi) f(\xi \mid \eta, \theta)\,\mathrm{d}\xi$
for $z = (x, \eta) \in \mathcal{X} \times \mathcal{H}$ and $u \in \mathcal{U}$. -/
def finiteStageExpectedCost (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (θ : EuclideanSpace ℝ (Fin dTheta)) (z : X × H) (u : U) : ℝ :=
  ∫ ξ in Xi, c z.1.1 u.1 ξ * f z.2 θ ξ

/-- Definitional unfolding of `finiteStageExpectedCost`. -/
lemma finiteStageExpectedCost_def (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (θ : EuclideanSpace ℝ (Fin dTheta)) :
    finiteStageExpectedCost (X := X) (U := U) Xi c f θ =
      fun z u ↦ ∫ ξ in Xi, c z.1.1 u.1 ξ * f z.2 θ ξ := (rfl)

/-- Pointwise evaluation of `finiteStageExpectedCost`. -/
@[simp]
lemma finiteStageExpectedCost_apply (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (θ : EuclideanSpace ℝ (Fin dTheta)) (z : X × H) (u : U) :
    finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u =
      ∫ ξ in Xi, c z.1.1 u.1 ξ * f z.2 θ ξ := (rfl)

/-- State-context transition kernel
$\mathsf{G}_\theta(z' \mid z, u) = \varpi_{\eta, h'} \int_\Xi \mathbf{1}_{\{F(x, u, \xi) = x'\}}
f(\xi \mid \eta, \theta)\,\mathrm{d}\xi$ for $z = (x, \eta)$ and $z' = (x', h')$. -/
def finiteTransKernel (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (θ : EuclideanSpace ℝ (Fin dTheta)) (z' z : X × H) (u : U) : ℝ :=
  varpi z.2 z'.2 *
    ∫ ξ in Xi, {ξ' : EuclideanSpace ℝ (Fin dXi) | F z.1.1 u.1 ξ' = z'.1.1}.indicator
      (fun ξ' ↦ f z.2 θ ξ') ξ

/-- Definitional unfolding of `finiteTransKernel`. -/
lemma finiteTransKernel_def (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (θ : EuclideanSpace ℝ (Fin dTheta)) :
    finiteTransKernel (X := X) (U := U) Xi F f varpi θ =
      fun z' z u ↦ varpi z.2 z'.2 *
        ∫ ξ in Xi, {ξ' : EuclideanSpace ℝ (Fin dXi) | F z.1.1 u.1 ξ' = z'.1.1}.indicator
          (fun ξ' ↦ f z.2 θ ξ') ξ := (rfl)

/-- Pointwise evaluation of `finiteTransKernel`. -/
@[simp]
lemma finiteTransKernel_apply (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (θ : EuclideanSpace ℝ (Fin dTheta)) (z' z : X × H) (u : U) :
    finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u =
      varpi z.2 z'.2 *
        ∫ ξ in Xi, {ξ' : EuclideanSpace ℝ (Fin dXi) | F z.1.1 u.1 ξ' = z'.1.1}.indicator
          (fun ξ' ↦ f z.2 θ ξ') ξ := (rfl)

/-- Posterior-averaged stage expected cost
$\ell_N(z, u) = \mathbb{E}_{\theta \sim \mathsf{p}_N}[\ell_\theta(z, u)]$. -/
def finitePostExpectedCost (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ) (z : X × H) (u : U) : ℝ :=
  ∫ θ in Theta,
    finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u *
      postDensityN Theta f varpi p xi eta N θ

/-- Definitional unfolding of `finitePostExpectedCost`. -/
lemma finitePostExpectedCost_def (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ) :
    finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p xi eta N =
      fun z u ↦ ∫ θ in Theta,
        finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u *
          postDensityN Theta f varpi p xi eta N θ := (rfl)

/-- Pointwise evaluation of `finitePostExpectedCost`. -/
@[simp]
lemma finitePostExpectedCost_apply (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ) (z : X × H) (u : U) :
    finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p xi eta N z u =
      ∫ θ in Theta,
        finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u *
          postDensityN Theta f varpi p xi eta N θ := (rfl)

/-- Posterior-averaged state-context transition kernel
$\mathsf{G}_N(z' \mid z, u) = \mathbb{E}_{\theta \sim \mathsf{p}_N}[\mathsf{G}_\theta(z' \mid
z, u)]$. -/
def finitePostTransKernel (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ) (z' z : X × H) (u : U) : ℝ :=
  ∫ θ in Theta,
    finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u *
      postDensityN Theta f varpi p xi eta N θ

/-- Definitional unfolding of `finitePostTransKernel`. -/
lemma finitePostTransKernel_def (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ) :
    finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p xi eta N =
      fun z' z u ↦ ∫ θ in Theta,
        finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u *
          postDensityN Theta f varpi p xi eta N θ := (rfl)

/-- Pointwise evaluation of `finitePostTransKernel`. -/
@[simp]
lemma finitePostTransKernel_apply (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ) (z' z : X × H) (u : U) :
    finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p xi eta N z' z u =
      ∫ θ in Theta,
        finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u *
          postDensityN Theta f varpi p xi eta N θ := (rfl)

/-- Supremum norm $\|\ell\|_\infty = \max_{z \in \mathcal{Z}, u \in \mathcal{U}} |\ell(z, u)|$
on finite state-action cost tables. -/
def finiteActionValNorm [Fintype X] [Fintype H] [Fintype U] (ℓ : X × H → U → ℝ) : ℝ :=
  ‖fun p : (X × H) × U ↦ ℓ p.1 p.2‖

/-- Definitional unfolding of `finiteActionValNorm`. -/
lemma finiteActionValNorm_def [Fintype X] [Fintype H] [Fintype U] :
    finiteActionValNorm (X := X) (H := H) (U := U) =
      fun ℓ ↦ ‖fun p : (X × H) × U ↦ ℓ p.1 p.2‖ := (rfl)

/-- Operator supremum norm $\|\mathsf{G}\|_\infty = \max_{z \in \mathcal{Z}, u \in \mathcal{U}}
\sum_{z' \in \mathcal{Z}} |\mathsf{G}(z' \mid z, u)|$ on finite state-context kernels. -/
def finiteTransKernelNorm [Fintype X] [Fintype H] [Fintype U]
    (G : X × H → X × H → U → ℝ) : ℝ :=
  ‖fun p : (X × H) × U ↦ ∑ z' : X × H, |G z' p.1 p.2|‖

/-- Definitional unfolding of `finiteTransKernelNorm`. -/
lemma finiteTransKernelNorm_def [Fintype X] [Fintype H] [Fintype U] :
    finiteTransKernelNorm (X := X) (H := H) (U := U) =
      fun G ↦ ‖fun p : (X × H) × U ↦ ∑ z' : X × H, |G z' p.1 p.2|‖ := (rfl)

/-- Combined squared primitive deviation $\|\ell_\theta - \ell_{\theta^*}\|_\infty^2 +
\|\mathsf{G}_\theta - \mathsf{G}_{\theta^*}\|_\infty^2$. -/
def primitiveSupDiffSq [Fintype X] [Fintype H] [Fintype U]
    (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (thetaStar θ : EuclideanSpace ℝ (Fin dTheta)) : ℝ :=
  finiteActionValNorm (fun z u ↦ finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u -
    finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u) ^ 2 +
  finiteTransKernelNorm (fun z' z u ↦ finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
    finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u) ^ 2

/-- Definitional unfolding of `primitiveSupDiffSq`. -/
lemma primitiveSupDiffSq_def [Fintype X] [Fintype H] [Fintype U]
    (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (thetaStar : EuclideanSpace ℝ (Fin dTheta)) :
    primitiveSupDiffSq (X := X) (U := U) Xi c F f varpi thetaStar = fun θ ↦
      finiteActionValNorm (fun z u ↦ finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u -
        finiteStageExpectedCost (X := X) (U := U) Xi c f thetaStar z u) ^ 2 +
      finiteTransKernelNorm (fun z' z u ↦
        finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u -
        finiteTransKernel (X := X) (U := U) Xi F f varpi thetaStar z' z u) ^ 2 := (rfl)

lemma finiteActionValNorm_nonneg [Fintype X] [Fintype H] [Fintype U] (ℓ : X × H → U → ℝ) :
    0 ≤ finiteActionValNorm ℓ := norm_nonneg _

lemma abs_le_finiteActionValNorm [Fintype X] [Fintype H] [Fintype U] (ℓ : X × H → U → ℝ)
    (z : X × H) (u : U) : |ℓ z u| ≤ finiteActionValNorm ℓ := by
  simpa only [finiteActionValNorm, Real.norm_eq_abs] using
    norm_le_pi_norm (fun p : (X × H) × U ↦ ℓ p.1 p.2) (z, u)

lemma finiteActionValNorm_le [Fintype X] [Fintype H] [Fintype U] (ℓ : X × H → U → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ z u, |ℓ z u| ≤ M) : finiteActionValNorm ℓ ≤ M := by
  rw [finiteActionValNorm, pi_norm_le_iff_of_nonneg hM]
  intro ⟨z, u⟩; simpa only [Real.norm_eq_abs] using h z u

lemma finiteTransKernelNorm_nonneg [Fintype X] [Fintype H] [Fintype U]
    (G : X × H → X × H → U → ℝ) : 0 ≤ finiteTransKernelNorm G := norm_nonneg _

lemma sum_abs_le_finiteTransKernelNorm [Fintype X] [Fintype H] [Fintype U]
    (G : X × H → X × H → U → ℝ) (z : X × H) (u : U) :
    ∑ z' : X × H, |G z' z u| ≤ finiteTransKernelNorm G := by
  have h := norm_le_pi_norm (fun p : (X × H) × U ↦ ∑ z' : X × H, |G z' p.1 p.2|) (z, u)
  rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h

lemma finiteTransKernelNorm_le [Fintype X] [Fintype H] [Fintype U]
    (G : X × H → X × H → U → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z u, ∑ z' : X × H, |G z' z u| ≤ M) : finiteTransKernelNorm G ≤ M := by
  rw [finiteTransKernelNorm, pi_norm_le_iff_of_nonneg hM]
  intro ⟨z, u⟩; rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]; exact h z u

end FiniteBellmanDefs

/-! ### 2. Properties of Finite Coefficients and `finiteFixedPolicyAvgValue` -/

section FiniteBellmanProps

variable {dX dU dXi dTheta : ℕ} {H : Type*}
  {X : Set (EuclideanSpace ℝ (Fin dX))} {U : Set (EuclideanSpace ℝ (Fin dU))}

/-- Automatic measurability on a finite subset of Euclidean space. -/
lemma measurable_of_finite_domain {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S.Finite) {β : Type*} [MeasurableSpace β] (g : S → β) : Measurable g := by
  have : Finite S := hS.to_subtype
  have : MeasurableSingletonClass S := ⟨fun x ↦ by
    have hpre : ({x} : Set S) = Subtype.val ⁻¹' {(x : EuclideanSpace ℝ (Fin d))} := by
      ext y; simp [Subtype.ext_iff]
    rw [hpre]; exact (measurableSet_singleton _).preimage measurable_subtype_coe⟩
  exact fun s _ ↦ (Set.toFinite (g ⁻¹' s)).measurableSet

/-- Automatic measurability of `bellmanOp` infima for finite state spaces. -/
lemma measurable_bellmanInf_of_finite [Fintype H] (hX_fin : X.Finite)
    (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (varpi : Matrix H H ℝ) (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ) (γ : ℝ) :
    ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦ ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u :=
  fun _ _ ↦ measurable_of_finite_domain hX_fin _

/-- Automatic measurability of any policy on a finite state space. -/
lemma measurable_policy_of_finite (hX_fin : X.Finite) (pi : X → H → U) :
    ∀ h : H, Measurable fun x : X ↦ (pi x h).1 :=
  fun _ ↦ measurable_of_finite_domain hX_fin _

/-- Automatic `IsBayesBellmanMeasurable` for finite state spaces. -/
lemma isBayesBellmanMeasurable_of_finite [Fintype H] (hX_fin : X.Finite)
    (Xi : Set (EuclideanSpace ℝ (Fin dXi))) (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ) (γ : ℝ) :
    IsBayesBellmanMeasurable (X := X) (U := U) (Xi := Xi) c F hF Theta f varpi p xi eta N γ :=
  fun _ _ ↦ measurable_of_finite_domain hX_fin _

lemma integrableOn_postDensityN (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ) :
    IntegrableOn (postDensityN Theta f varpi p xi eta N) Theta volume := by
  by_cases hion : IntegrableOn (fun θ ↦ likN f varpi xi eta N θ * p θ) Theta volume
  · exact hion.div_const (postNormN Theta f varpi p xi eta N)
  · have hzero : postNormN Theta f varpi p xi eta N = 0 := integral_undef hion
    have hfun : postDensityN Theta f varpi p xi eta N = fun _ ↦ 0 := by
      ext θ; simp [postDensityN_def, hzero]
    rw [hfun]; exact integrableOn_zero

lemma integrableOn_paramDensity' {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f) {θ : EuclideanSpace ℝ (Fin dTheta)}
    (hθ : θ ∈ Theta) (h : H) : IntegrableOn (f h θ) Xi volume :=
  integrable_of_integral_eq_one (hf.2.2 h θ hθ)

lemma finiteTransKernel_nonneg [Fintype H] {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f) {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    (θ : EuclideanSpace ℝ (Fin dTheta)) (z' z : X × H) (u : U) :
    0 ≤ finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u := by
  rw [finiteTransKernel_apply]
  refine mul_nonneg (hw.1 z.2 z'.2) (setIntegral_nonneg_of_ae (ae_of_all _ fun ξ ↦ ?_))
  by_cases hξ : F z.1.1 u.1 ξ = z'.1.1
  · simp [Set.indicator_of_mem, hξ, hf.2.1 z.2 θ ξ]
  · simp [Set.indicator_of_notMem, hξ]

lemma abs_finiteStageExpectedCost_le {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f) {C : ℝ}
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta) (z : X × H) (u : U) :
    |finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u| ≤ max C 0 := by
  rw [finiteStageExpectedCost_apply]
  have hint_rhs : IntegrableOn (fun ξ ↦ max C 0 * f z.2 θ ξ) Xi volume :=
    (integrableOn_paramDensity' hf hθ z.2).const_mul (max C 0)
  calc
    |∫ ξ in Xi, c z.1.1 u.1 ξ * f z.2 θ ξ|
      ≤ ∫ ξ in Xi, |c z.1.1 u.1 ξ * f z.2 θ ξ| := abs_integral_le_integral_abs
    _ ≤ ∫ ξ in Xi, max C 0 * f z.2 θ ξ := by
        refine setIntegral_mono_of_nonneg (fun _ _ ↦ abs_nonneg _) (fun ξ hξ ↦ ?_) hint_rhs
        rw [abs_mul, abs_of_nonneg (hf.2.1 z.2 θ ξ)]
        exact mul_le_mul_of_nonneg_right
          ((hC z.1.1 z.1.2 u.1 u.2 ξ hξ).trans (le_max_left C 0)) (hf.2.1 z.2 θ ξ)
    _ = max C 0 * ∫ ξ in Xi, f z.2 θ ξ := integral_const_mul _ _
    _ = max C 0 := by rw [hf.2.2 z.2 θ hθ, mul_one]

lemma sum_finiteTransKernel_eq_one [Fintype X] [Fintype H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)}
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f) {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta) (z : X × H) (u : U) :
    ∑ z' : X × H, finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u = 1 := by
  classical
  have h_ind_int : ∀ x' : X, IntegrableOn
      ({ξ' : EuclideanSpace ℝ (Fin dXi) | F z.1.1 u.1 ξ' = x'.1}.indicator
        (fun ξ' ↦ f z.2 θ ξ')) Xi volume := fun x' ↦
    (integrableOn_paramDensity' hf hθ z.2).indicator
      ((measurableSet_singleton x'.1).preimage (hF_meas z.1.1 u.1))
  have h_sum_x : (∑ x' : X, ∫ ξ in Xi,
      {ξ' : EuclideanSpace ℝ (Fin dXi) | F z.1.1 u.1 ξ' = x'.1}.indicator
        (fun ξ' ↦ f z.2 θ ξ') ξ) = 1 := by
    rw [← integral_finset_sum Finset.univ (fun x' _ ↦ h_ind_int x')]
    have h_eq : ∫ ξ in Xi, (∑ x' : X,
        {ξ' : EuclideanSpace ℝ (Fin dXi) | F z.1.1 u.1 ξ' = x'.1}.indicator
          (fun ξ' ↦ f z.2 θ ξ') ξ) = ∫ ξ in Xi, f z.2 θ ξ := by
      refine setIntegral_congr_fun hXi fun ξ hξ ↦ ?_
      let nx : X := ⟨F z.1.1 u.1 ξ, hF z.1.1 z.1.2 u.1 u.2 ξ hξ⟩
      refine (Finset.sum_eq_single nx (fun x' _ hne ↦ ?_) (fun hnot ↦ ?_)).trans (by simp [nx])
      · have hne1 : F z.1.1 u.1 ξ ≠ x'.1 := fun heq ↦ hne (Subtype.ext heq.symm)
        simp [Set.indicator_of_notMem, hne1]
      · exact absurd (Finset.mem_univ nx) hnot
    rw [h_eq, hf.2.2 z.2 θ hθ]
  calc
    ∑ z' : X × H, finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u
      = ∑ x' : X, ∑ h' : H, varpi z.2 h' *
          ∫ ξ in Xi, {ξ' : EuclideanSpace ℝ (Fin dXi) | F z.1.1 u.1 ξ' = x'.1}.indicator
            (fun ξ' ↦ f z.2 θ ξ') ξ := by rw [Fintype.sum_prod_type]; rfl
    _ = ∑ x' : X, (∑ h' : H, varpi z.2 h') *
          ∫ ξ in Xi, {ξ' : EuclideanSpace ℝ (Fin dXi) | F z.1.1 u.1 ξ' = x'.1}.indicator
            (fun ξ' ↦ f z.2 θ ξ') ξ := Finset.sum_congr rfl fun x' _ ↦ by rw [Finset.sum_mul]
    _ = ∑ x' : X, ∫ ξ in Xi,
          {ξ' : EuclideanSpace ℝ (Fin dXi) | F z.1.1 u.1 ξ' = x'.1}.indicator
            (fun ξ' ↦ f z.2 θ ξ') ξ :=
          Finset.sum_congr rfl fun x' _ ↦ by rw [hw.2 z.2, one_mul]
    _ = 1 := h_sum_x

lemma finiteTransKernel_le_one [Finite X] [Fintype H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)}
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f) {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta) (z' z : X × H) (u : U) :
    finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u ≤ 1 := by
  let _ := Fintype.ofFinite X
  have hle := Finset.single_le_sum
    (fun z'' _ ↦ finiteTransKernel_nonneg (X := X) (U := U) F hf hw θ z'' z u)
    (Finset.mem_univ z')
  rwa [sum_finiteTransKernel_eq_one hXi hF hF_meas hf hw hθ z u] at hle

lemma measurable_finiteStageExpectedCost (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf_joint : ∀ h : H, Measurable (Function.uncurry (f h))) (z : X × H) (u : U) :
    Measurable (fun θ ↦ finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u) :=
  (StronglyMeasurable.integral_prod_right' (ν := volume.restrict Xi)
    (((hc_meas z.1.1 u.1).comp measurable_snd).mul (hf_joint z.2)).stronglyMeasurable).measurable

lemma measurable_finiteTransKernel (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf_joint : ∀ h : H, Measurable (Function.uncurry (f h)))
    (varpi : Matrix H H ℝ) (z' z : X × H) (u : U) :
    Measurable (fun θ ↦ finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u) := by
  have hs : MeasurableSet {ξ' : EuclideanSpace ℝ (Fin dXi) | F z.1.1 u.1 ξ' = z'.1.1} :=
    (measurableSet_singleton z'.1.1).preimage (hF_meas z.1.1 u.1)
  have hprod : Measurable (fun p : EuclideanSpace ℝ (Fin dTheta) × EuclideanSpace ℝ (Fin dXi) ↦
      {ξ' : EuclideanSpace ℝ (Fin dXi) | F z.1.1 u.1 ξ' = z'.1.1}.indicator
        (fun ξ' ↦ f z.2 p.1 ξ') p.2) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin dTheta) × EuclideanSpace ℝ (Fin dXi) ↦
        {ξ' : EuclideanSpace ℝ (Fin dXi) | F z.1.1 u.1 ξ' = z'.1.1}.indicator
          (fun ξ' ↦ f z.2 p.1 ξ') p.2) =
        {p : EuclideanSpace ℝ (Fin dTheta) × EuclideanSpace ℝ (Fin dXi) |
          p.2 ∈ {ξ' : EuclideanSpace ℝ (Fin dXi) | F z.1.1 u.1 ξ' = z'.1.1}}.indicator
          (Function.uncurry (f z.2)) := by
      ext ⟨θ, ξ⟩; simp [Set.indicator, Function.uncurry]
    rw [heq]; exact (hf_joint z.2).indicator (measurable_snd hs)
  exact measurable_const.mul (StronglyMeasurable.integral_prod_right' (ν := volume.restrict Xi)
    hprod.stronglyMeasurable).measurable

lemma integrableOn_stageCost_mul_postDensityN [Fintype H]
    (Xi : Set (EuclideanSpace ℝ (Fin dXi))) {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (hTheta : MeasurableSet Theta)
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h : H, Measurable (Function.uncurry (f h)))
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp : IsPriorDensity Theta p)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    {C : ℝ} (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ)) (z : X × H) (u : U) :
    IntegrableOn (fun θ ↦ finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u *
      postDensityN Theta f varpi p xi eta N θ) Theta volume := by
  have hp_ion := integrableOn_postDensityN Theta f varpi p xi eta N
  have hp_meas : Measurable (postDensityN Theta f varpi p xi eta N) :=
    measurable_postDensityN Theta
      (fun h' ξ' ↦ (hf_joint h').comp (measurable_id.prodMk measurable_const)) varpi hp.1 xi eta N
  refine (hp_ion.const_mul (max C 0)).mono'
    (((measurable_finiteStageExpectedCost Xi c hc_meas hf_joint z u).mul
      hp_meas).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hTheta] with θ hθ
  have hp_nn := postDensityN_nonneg Theta f varpi p xi eta N θ hf.2.1 hw.1 hp.2.1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp_nn]
  exact mul_le_mul_of_nonneg_right (abs_finiteStageExpectedCost_le hf hC hθ z u) hp_nn

lemma integrableOn_transKernel_mul_postDensityN [Finite X] [Fintype H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} (hTheta : MeasurableSet Theta)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h : H, Measurable (Function.uncurry (f h)))
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp : IsPriorDensity Theta p)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ)) (z' z : X × H) (u : U) :
    IntegrableOn (fun θ ↦ finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u *
      postDensityN Theta f varpi p xi eta N θ) Theta volume := by
  have hp_ion := integrableOn_postDensityN Theta f varpi p xi eta N
  have hp_meas : Measurable (postDensityN Theta f varpi p xi eta N) :=
    measurable_postDensityN Theta
      (fun h' ξ' ↦ (hf_joint h').comp (measurable_id.prodMk measurable_const)) varpi hp.1 xi eta N
  refine (hp_ion.const_mul 1).mono'
    (((measurable_finiteTransKernel Xi F hF_meas hf_joint varpi z' z u).mul
      hp_meas).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hTheta] with θ hθ
  have hp_nn := postDensityN_nonneg Theta f varpi p xi eta N θ hf.2.1 hw.1 hp.2.1
  have hG_nn := finiteTransKernel_nonneg (X := X) (U := U) F hf hw θ z' z u
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hG_nn, abs_of_nonneg hp_nn, one_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (finiteTransKernel_le_one hXi hF hF_meas hf hw hθ z' z u) hp_nn

lemma bellmanActionVal_eq_finite [Fintype X] [Fintype H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X) (varpi : Matrix H H ℝ)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f) (γ C : ℝ)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
    (V : BoundedContextFun X H) (z : X × H) (u : U) :
    bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ) γ V z.1 z.2 u =
      finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u +
        γ * ∑ z' : X × H,
          finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u *
            V.1 (DiscreteSpace.mk z') := by
  classical
  have hf_int := integrableOn_paramDensity' hf hθ z.2
  have hc_int : IntegrableOn (fun ξ ↦ c z.1.1 u.1 ξ * f z.2 θ ξ) Xi volume := by
    refine (hf_int.const_mul (max C 0)).mono'
      (((hc_meas z.1.1 u.1).mul (hf.1 z.2 θ)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hXi] with ξ hξ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.2.1 z.2 θ ξ)]
    exact mul_le_mul_of_nonneg_right
      ((hC z.1.1 z.1.2 u.1 u.2 ξ hξ).trans (le_max_left C 0)) (hf.2.1 z.2 θ ξ)
  have hterm_int : ∀ z' : X × H, IntegrableOn (fun ξ ↦
      γ * (varpi z.2 z'.2 * V.1 (DiscreteSpace.mk z')) *
        {ξ' : EuclideanSpace ℝ (Fin dXi) | F z.1.1 u.1 ξ' = z'.1.1}.indicator
          (fun ξ' ↦ f z.2 θ ξ') ξ) Xi volume := fun z' ↦
    (hf_int.indicator ((measurableSet_singleton z'.1.1).preimage (hF_meas z.1.1 u.1))).const_mul _
  have hsum_int : IntegrableOn (fun ξ ↦
      (γ * ∑ h' : H, varpi z.2 h' *
        V.1 (DiscreteSpace.mk (nextState (Xi := Xi) F hF z.1 u ξ, h'))) * f z.2 θ ξ) Xi volume := by
    have hsum_m : Measurable (fun ξ ↦ γ * ∑ h' : H, varpi z.2 h' *
        V.1 (DiscreteSpace.mk (nextState (Xi := Xi) F hF z.1 u ξ, h'))) := by
      have hsc := measurable_stageContinuation (X := X) (U := U) (Xi := Xi)
        hF hXi hc_meas hF_meas varpi γ V z.1 z.2 u
      have h_eq2 : (fun ξ ↦ γ * ∑ h' : H, varpi z.2 h' *
          V.1 (DiscreteSpace.mk (nextState (Xi := Xi) F hF z.1 u ξ, h'))) =
          fun ξ ↦ stageContinuation (Xi := Xi) c F hF varpi γ V z.1 z.2 u ξ -
            c z.1.1 u.1 ξ := by ext ξ; rw [stageContinuation_def]; ring
      rw [h_eq2]; exact hsc.sub (hc_meas z.1.1 u.1)
    refine (hf_int.const_mul (|γ| * (∑ h' : H, |varpi z.2 h'| * ‖V.1‖))).mono'
      ((hsum_m.mul (hf.1 z.2 θ)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hXi] with ξ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.2.1 z.2 θ ξ)]
    refine mul_le_mul_of_nonneg_right ?_ (hf.2.1 z.2 θ ξ)
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h' _ ↦ ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm V.1 _)
      (abs_nonneg _)
  rw [bellmanActionVal_def, finiteStageExpectedCost_apply]
  have h_split : (∫ ξ in Xi, stageContinuation (Xi := Xi) c F hF varpi γ V z.1 z.2 u ξ *
      f z.2 θ ξ) =
      (∫ ξ in Xi, c z.1.1 u.1 ξ * f z.2 θ ξ) +
      ∫ ξ in Xi, (γ * ∑ h' : H, varpi z.2 h' *
        V.1 (DiscreteSpace.mk (nextState (Xi := Xi) F hF z.1 u ξ, h'))) * f z.2 θ ξ := by
    have h_fn : (fun ξ ↦ stageContinuation (Xi := Xi) c F hF varpi γ V z.1 z.2 u ξ * f z.2 θ ξ) =
        fun ξ ↦ c z.1.1 u.1 ξ * f z.2 θ ξ +
          (γ * ∑ h' : H, varpi z.2 h' *
            V.1 (DiscreteSpace.mk (nextState (Xi := Xi) F hF z.1 u ξ, h'))) * f z.2 θ ξ := by
      ext ξ; rw [stageContinuation_def]; ring
    rw [h_fn, integral_add hc_int hsum_int]
  rw [h_split]; congr 1
  have h_sum_int_eq : (∑ z' : X × H,
      γ * (varpi z.2 z'.2 * V.1 (DiscreteSpace.mk z')) *
        ∫ ξ in Xi, {ξ' : EuclideanSpace ℝ (Fin dXi) | F z.1.1 u.1 ξ' = z'.1.1}.indicator
          (fun ξ' ↦ f z.2 θ ξ') ξ) =
      ∫ ξ in Xi, ∑ z' : X × H, γ * (varpi z.2 z'.2 * V.1 (DiscreteSpace.mk z')) *
          {ξ' : EuclideanSpace ℝ (Fin dXi) | F z.1.1 u.1 ξ' = z'.1.1}.indicator
            (fun ξ' ↦ f z.2 θ ξ') ξ := by
    simp_rw [← integral_const_mul]
    exact (integral_finset_sum Finset.univ fun z' _ ↦ hterm_int z').symm
  have h_lhs_eq : (γ * ∑ z' : X × H,
      finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u *
        V.1 (DiscreteSpace.mk z')) =
      ∑ z' : X × H, γ * (varpi z.2 z'.2 * V.1 (DiscreteSpace.mk z')) *
        ∫ ξ in Xi, {ξ' : EuclideanSpace ℝ (Fin dXi) | F z.1.1 u.1 ξ' = z'.1.1}.indicator
          (fun ξ' ↦ f z.2 θ ξ') ξ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z' _ ↦ by rw [finiteTransKernel_apply]; ring
  rw [h_lhs_eq, h_sum_int_eq]
  refine setIntegral_congr_fun hXi fun ξ hξ ↦ ?_
  let nx : X := ⟨F z.1.1 u.1 ξ, hF z.1.1 z.1.2 u.1 u.2 ξ hξ⟩
  rw [nextState_of_mem hF z.1 u hξ, Fintype.sum_prod_type]
  have h_inner : (∑ x' : X, ∑ h' : H,
      γ * (varpi z.2 h' * V.1 (DiscreteSpace.mk (x', h'))) *
        {ξ' : EuclideanSpace ℝ (Fin dXi) | F z.1.1 u.1 ξ' = x'.1}.indicator
          (fun ξ' ↦ f z.2 θ ξ') ξ) =
      ∑ h' : H, γ * (varpi z.2 h' * V.1 (DiscreteSpace.mk (nx, h'))) * f z.2 θ ξ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h' _ ↦
      (Finset.sum_eq_single nx (fun x' _ hne ↦ ?_) (fun hnot ↦
        absurd (Finset.mem_univ nx) hnot)).trans (by simp [nx])
    have hne1 : F z.1.1 u.1 ξ ≠ x'.1 := fun heq ↦ hne (Subtype.ext heq.symm)
    simp [Set.indicator_of_notMem, hne1]
  rw [h_inner, Finset.mul_sum, Finset.sum_mul]

lemma bayesBellmanActionVal_eq_finite [Fintype X] [Fintype H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} (hTheta : MeasurableSet Theta)
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)) (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h : H, Measurable (Function.uncurry (f h)))
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp : IsPriorDensity Theta p)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ) (γ C : ℝ)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (V : BoundedContextFun X H) (z : X × H) (u : U) :
    bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ V z.1 z.2 u =
      finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p xi eta N z u +
        γ * ∑ z' : X × H,
          finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p xi eta N z' z u *
            V.1 (DiscreteSpace.mk z') := by
  have hℓ_int := integrableOn_stageCost_mul_postDensityN Xi hTheta c hf hf_joint hw hp xi eta N
    hC hc_meas z u
  have hterm_int : ∀ z' : X × H, IntegrableOn (fun θ ↦
      (γ * V.1 (DiscreteSpace.mk z')) *
        (finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u *
          postDensityN Theta f varpi p xi eta N θ)) Theta volume := fun z' ↦
    (integrableOn_transKernel_mul_postDensityN hXi hTheta F hF hf hf_joint hw hp xi eta N
      hF_meas z' z u).const_mul _
  rw [bayesBellmanActionVal_def, postPredExp_def]
  have h_congr : (∫ θ in Theta,
      (∫ ξ in Xi, stageContinuation (Xi := Xi) c F hF varpi γ V z.1 z.2 u ξ * f z.2 θ ξ) *
        postDensityN Theta f varpi p xi eta N θ) =
      ∫ θ in Theta, (finiteStageExpectedCost (X := X) (U := U) Xi c f θ z u *
          postDensityN Theta f varpi p xi eta N θ +
        ∑ z' : X × H, (γ * V.1 (DiscreteSpace.mk z')) *
          (finiteTransKernel (X := X) (U := U) Xi F f varpi θ z' z u *
            postDensityN Theta f varpi p xi eta N θ)) := by
    refine setIntegral_congr_fun hTheta fun θ hθ ↦ ?_
    have hb := bellmanActionVal_eq_finite hXi c F hF varpi hf γ C hC hc_meas hF_meas hθ V z u
    rw [bellmanActionVal_def] at hb
    rw [hb, add_mul, Finset.mul_sum, Finset.sum_mul]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun z' _ ↦ by ring)
  rw [h_congr, integral_add hℓ_int (integrable_finset_sum Finset.univ fun z' _ ↦ hterm_int z'),
    integral_finset_sum Finset.univ fun z' _ ↦ hterm_int z', finitePostExpectedCost_apply]
  congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z' _ ↦ by
    rw [integral_const_mul, finitePostTransKernel_apply]; ring

lemma finitePostTransKernel_nonneg [Fintype H] {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} (hTheta : MeasurableSet Theta)
    {F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f) {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp : IsPriorDensity Theta p)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ) (z' z : X × H) (u : U) :
    0 ≤ finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p xi eta N z' z u := by
  rw [finitePostTransKernel_apply]
  exact setIntegral_nonneg hTheta fun θ _ ↦ mul_nonneg (finiteTransKernel_nonneg F hf hw θ z' z u)
    (postDensityN_nonneg Theta f varpi p xi eta N θ hf.2.1 hw.1 hp.2.1)

lemma sum_finitePostTransKernel_eq_integral [Fintype X] [Fintype H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} (hTheta : MeasurableSet Theta)
    {F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)} (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h : H, Measurable (Function.uncurry (f h)))
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp : IsPriorDensity Theta p)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ) (z : X × H) (u : U) :
    ∑ z' : X × H,
        finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p xi eta N z' z u =
      ∫ θ in Theta, postDensityN Theta f varpi p xi eta N θ := by
  simp_rw [finitePostTransKernel_apply]
  rw [← integral_finset_sum Finset.univ fun z' _ ↦
    integrableOn_transKernel_mul_postDensityN hXi hTheta F hF hf hf_joint hw hp xi eta N
      hF_meas z' z u]
  refine setIntegral_congr_fun hTheta fun θ hθ ↦ ?_
  rw [← Finset.sum_mul, sum_finiteTransKernel_eq_one hXi hF hF_meas hf hw hθ z u, one_mul]

/-- Posterior-averaged fixed-policy Bellman operator
$V \mapsto r_N + \gamma \mathsf{M}_N V$ on $\mathbb{R}^{\mathcal{X} \times \mathcal{H}}$. -/
def finiteFixedPolicyAvgOp [Fintype X] [Fintype H] (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (γ : ℝ) (pi : X → H → U) (V : X × H → ℝ) (z : X × H) : ℝ :=
  finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p xi eta N z (pi z.1 z.2) +
    γ * ∑ z' : X × H, finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p xi eta N z' z
      (pi z.1 z.2) * V z'

/-- Definitional unfolding of `finiteFixedPolicyAvgOp`. -/
lemma finiteFixedPolicyAvgOp_def [Fintype X] [Fintype H] (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ) (γ : ℝ) (pi : X → H → U) :
    finiteFixedPolicyAvgOp Xi Theta c F f varpi p xi eta N γ pi = fun V z ↦
      finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p xi eta N z (pi z.1 z.2) +
        γ * ∑ z' : X × H,
          finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p xi eta N z' z
            (pi z.1 z.2) * V z' := (rfl)

/-- Pointwise evaluation of `finiteFixedPolicyAvgOp`. -/
@[simp]
lemma finiteFixedPolicyAvgOp_apply [Fintype X] [Fintype H] (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (γ : ℝ) (pi : X → H → U) (V : X × H → ℝ) (z : X × H) :
    finiteFixedPolicyAvgOp Xi Theta c F f varpi p xi eta N γ pi V z =
      finitePostExpectedCost (X := X) (U := U) Xi Theta c f varpi p xi eta N z (pi z.1 z.2) +
        γ * ∑ z' : X × H,
          finitePostTransKernel (X := X) (U := U) Xi Theta F f varpi p xi eta N z' z
            (pi z.1 z.2) * V z' := (rfl)

/-- `finiteFixedPolicyAvgOp` is unconditionally a $\gamma$-contraction on
$\mathbb{R}^{\mathcal{X} \times \mathcal{H}}$ for every observation path and sample size $N$. -/
theorem contractingWith_finiteFixedPolicyAvgOp [Fintype X] [Fintype H]
    (Xi : Set (EuclideanSpace ℝ (Fin dXi))) (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)) (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi) (hTheta : MeasurableSet Theta)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h : H, Measurable (Function.uncurry (f h)))
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (p : EuclideanSpace ℝ (Fin dTheta) → ℝ) (hp : IsPriorDensity Theta p)
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (pi : X → H → U) :
    ContractingWith ⟨γ, hγ₀⟩
      (finiteFixedPolicyAvgOp Xi Theta c F f varpi p xi eta N γ pi) := by
  refine ⟨NNReal.coe_lt_one.mp hγ₁, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  change dist (finiteFixedPolicyAvgOp Xi Theta c F f varpi p xi eta N γ pi V)
      (finiteFixedPolicyAvgOp Xi Theta c F f varpi p xi eta N γ pi W) ≤ γ * dist V W
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))]
  intro z
  rw [Pi.sub_apply, Real.norm_eq_abs, finiteFixedPolicyAvgOp_apply, finiteFixedPolicyAvgOp_apply]
  have hsub :
      (finitePostExpectedCost Xi Theta c f varpi p xi eta N z (pi z.1 z.2) +
          γ * ∑ z' : X × H, finitePostTransKernel Xi Theta F f varpi p xi eta N z' z
            (pi z.1 z.2) * V z') -
        (finitePostExpectedCost Xi Theta c f varpi p xi eta N z (pi z.1 z.2) +
          γ * ∑ z' : X × H, finitePostTransKernel Xi Theta F f varpi p xi eta N z' z
            (pi z.1 z.2) * W z') =
      γ * ∑ z' : X × H, finitePostTransKernel Xi Theta F f varpi p xi eta N z' z
        (pi z.1 z.2) * (V z' - W z') := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (γ * ·) (Finset.sum_congr rfl fun z' _ ↦ by ring)
  rw [hsub, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  have hsum_le :
      |∑ z' : X × H, finitePostTransKernel Xi Theta F f varpi p xi eta N z' z
        (pi z.1 z.2) * (V z' - W z')| ≤
      (∑ z' : X × H, finitePostTransKernel Xi Theta F f varpi p xi eta N z' z
        (pi z.1 z.2)) * ‖V - W‖ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun z' _ ↦ ?_
    have hnn := finitePostTransKernel_nonneg (X := X) (U := U) (F := F) hTheta hf hw hp xi eta N
      z' z (pi z.1 z.2)
    rw [abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (V - W) z')
      hnn
  have hrow :
      ∑ z' : X × H, finitePostTransKernel Xi Theta F f varpi p xi eta N z' z (pi z.1 z.2) ≤ 1 := by
    rw [sum_finitePostTransKernel_eq_integral hXi hTheta hF hF_meas hf hf_joint hw hp xi eta N]
    exact integral_postDensityN_le_one Theta f varpi p xi eta N
  exact hsum_le.trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hrow (norm_nonneg (V - W)))

/-- Unique fixed point $\overline{V}_N^\pi \in \mathbb{R}^{\mathcal{X} \times \mathcal{H}}$ of
$V \mapsto r_N + \gamma \mathsf{M}_N V$. -/
def finiteFixedPolicyAvgValue [Fintype X] [Fintype H] (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)) (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi) (hTheta : MeasurableSet Theta)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h : H, Measurable (Function.uncurry (f h)))
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (p : EuclideanSpace ℝ (Fin dTheta) → ℝ) (hp : IsPriorDensity Theta p)
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (pi : X → H → U) : X × H → ℝ :=
  (contractingWith_finiteFixedPolicyAvgOp Xi Theta c F hF hXi hTheta f hf hf_joint
    varpi hw p hp hF_meas xi eta N γ hγ₀ hγ₁ pi).fixedPoint
    (finiteFixedPolicyAvgOp Xi Theta c F f varpi p xi eta N γ pi)

/-- Fixed-point property $\overline{V}_N^\pi = r_N + \gamma \mathsf{M}_N \overline{V}_N^\pi$.
-/
theorem finiteFixedPolicyAvgOp_fixedPoint [Fintype X] [Fintype H]
    (Xi : Set (EuclideanSpace ℝ (Fin dXi))) (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)) (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi) (hTheta : MeasurableSet Theta)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h : H, Measurable (Function.uncurry (f h)))
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (p : EuclideanSpace ℝ (Fin dTheta) → ℝ) (hp : IsPriorDensity Theta p)
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (pi : X → H → U) :
    finiteFixedPolicyAvgOp Xi Theta c F f varpi p xi eta N γ pi
      (finiteFixedPolicyAvgValue Xi Theta c F hF hXi hTheta f hf hf_joint varpi hw p hp hF_meas
        xi eta N γ hγ₀ hγ₁ pi) =
      finiteFixedPolicyAvgValue Xi Theta c F hF hXi hTheta f hf hf_joint varpi hw p hp hF_meas
        xi eta N γ hγ₀ hγ₁ pi :=
  (contractingWith_finiteFixedPolicyAvgOp Xi Theta c F hF hXi hTheta f hf hf_joint
    varpi hw p hp hF_meas xi eta N γ hγ₀ hγ₁ pi).fixedPoint_isFixedPt

end FiniteBellmanProps


end Papers.arxiv_2602_22047
