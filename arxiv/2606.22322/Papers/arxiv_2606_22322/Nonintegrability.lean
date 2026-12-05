/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian M. Escobar Ruiz, Miguel E. Gómez
   Quintanar, Lidia Jiménez-Lara, Jaume Llibre, "Singular barriers and quartic integrability
   breaking in the TTW system", arXiv:2606.22322 (v2), https://arxiv.org/abs/2606.22322v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22322.PhaseLockedOrbit
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Poincaré Nonintegrability Criterion and Quartic Integrability Breaking (Proposition 1)

This module formalizes the two-degree-of-freedom Poincaré nonintegrability criterion and
combines it with the perturbative averaging construction from `PhaseLockedOrbit` to prove the
headline analytic result of Escobar Ruiz, Gómez Quintanar, Jiménez-Lara, and Llibre
(`arXiv:2606.22322v2`, Section 4, Proposition 1):

1. **Poincaré's two-degree-of-freedom nonintegrability criterion**
   (`poincare_nonintegrability_criterion`):
   If a Hamiltonian system on 4-dimensional `PhaseSpace` admits a periodic orbit $\Gamma$ on an
   energy surface $\{H = h\}$ whose reduced fixed-energy Poincaré return map $P$ at a fixed point
   $p^*$ satisfies $\det(DP(p^*) - I) \neq 0$ (i.e., $P$ has no unit characteristic multiplier),
   then there is no $C^1$ first integral $C$ on any open neighborhood $V$ of $\Gamma$ whose
   differential $dC$ is linearly independent of $dH$ along $\Gamma$.
2. **Main Theorem (`proposition_1`)**:
   Fix $\gamma > 0$, $a \neq 0$, and an energy $h > 4\sqrt{\gamma}$. In any fixed invariant
   quadrant $(\sigma_1, \sigma_2) \in \{\pm 1\}^2$, there exists $\varepsilon_0 > 0$ such that
   for $0 < |\varepsilon| < \varepsilon_0$ and $\kappa = \varepsilon a$, the quartically deformed
   TTW Hamiltonian $\mathcal{H}_{\gamma, \kappa}$ admits a periodic orbit
   $\Gamma_\varepsilon(h) \subset \{\mathcal{H}_{\gamma, \kappa} = h\}$ near
   $(r, s, \alpha) = (h/2, h/2, 0)$ whose reduced Poincaré map on $\theta = 0$ restricted to
   $\{\mathcal{H}_{\gamma, \kappa} = h\}$ has no unit characteristic multiplier, and therefore
   admits no second $C^1$ first integral on any open neighborhood of $\Gamma_\varepsilon(h)$
   (and hence on any invariant open neighborhood) with differential independent of
   $d\mathcal{H}_{\gamma, \kappa}$ at any point of $\Gamma_\varepsilon(h)$.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_22322.IsC1FirstIntegralOn`: $C^1$ first integral of a vector field on a
  set $V \subseteq \mathrm{PhaseSpace}$.
* `Papers.arxiv_2606_22322.poincare_nonintegrability_criterion`: two-degree-of-freedom
  Poincaré nonintegrability obstruction from $\det(DP(p^*) - I) \neq 0$.
* `Papers.arxiv_2606_22322.proposition_1`: headline perturbative nonintegrability theorem
  (Proposition 1), including the full polar return-map characterization and linear dependence of
  $d\mathcal{H}_{\gamma,\varepsilon a}$ and $dC$ at every point along $\Gamma_\varepsilon(h)$.
* `Papers.arxiv_2606_22322.proposition_1_appendixB_benchmark`: joint non-vacuity instantiation
  of `proposition_1` at the benchmark parameters $(\gamma, a, h, \sigma_1, \sigma_2) =
  (1, 1, 6, 1, 1)$.

## Source correspondence

* Proposition 1 and Poincaré nonintegrability criterion:
  `main_JBC_.tex`, Section 4 (`Proposition 1`, lines 336–930).
* Benchmark parameters:
  `main_JBC_.tex`, Appendix B (`\label{app:phase-locked-check}`,
  lines 1592–1627).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_22322

open TauCeti ContinuousLinearMap Filter Topology
open scoped InnerProductSpace ContDiff NNReal

/-! ### 1. Poincaré's two-degree-of-freedom nonintegrability criterion -/

/-- A function $C : \mathrm{PhaseSpace} \to \mathbb{R}$ is a $C^1$ first integral of a vector field
$X : \mathrm{PhaseSpace} \to \mathrm{PhaseSpace}$ on a set $V \subseteq \mathrm{PhaseSpace}$
if $C$ is continuously differentiable ($C^1$) on $V$ and $dC(z)(X(z)) = 0$ for all $z \in V$. -/
def IsC1FirstIntegralOn (X : PhaseSpace → PhaseSpace) (C : PhaseSpace → ℝ)
    (V : Set PhaseSpace) : Prop :=
  ContDiffOn ℝ (1 : ℕ∞) C V ∧ ∀ z ∈ V, fderiv ℝ C z (X z) = 0

private lemma firstIntegral_const_along_curve {X : PhaseSpace → PhaseSpace} {C : PhaseSpace → ℝ}
    {V : Set PhaseSpace} (hV : IsOpen V) (hC : IsC1FirstIntegralOn X C V)
    {η : ℝ → PhaseSpace} {t : ℝ}
    (hmem : ∀ s ∈ Set.uIcc (0 : ℝ) t, η s ∈ V)
    (hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt η (X (η s)) s) :
    C (η t) = C (η 0) := by
  by_cases ht0 : t = 0
  · subst ht0; rfl
  · have hlt : min (0 : ℝ) t < max (0 : ℝ) t := min_lt_max.mpr (Ne.symm ht0)
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun s ↦ C (η s)) 0 s := by
      intro s hs
      have hCs : DifferentiableAt ℝ C (η s) :=
        (hC.1.differentiableOn (by simp) (η s) (hmem s hs)).differentiableAt
          (hV.mem_nhds (hmem s hs))
      have h1 := hCs.hasFDerivAt.comp_hasDerivAt s (hderiv s hs)
      rwa [hC.2 (η s) (hmem s hs)] at h1
    refine (convex_uIcc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt) ?_
      Set.right_mem_uIcc Set.left_mem_uIcc
    intro s hs
    have hu : UniqueDiffWithinAt ℝ (Set.uIcc (0 : ℝ) t) s :=
      uniqueDiffOn_Icc hlt s hs
    have hf0 : HasFDerivAt (fun s ↦ C (η s)) (0 : ℝ →L[ℝ] ℝ) s := by
      simpa using (hd s hs).hasFDerivAt
    exact hf0.hasFDerivWithinAt.fderivWithin hu

private lemma finrank_phaseSpace : Module.finrank ℝ PhaseSpace = 4 := by
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = 4
  simp [Module.finrank_prod]

/-- **Poincaré's two-degree-of-freedom nonintegrability criterion** (Section 4, lines 359–363, 930):
Let $H : \mathrm{PhaseSpace} \to \mathbb{R}$ have vector field $X_H$, let
$\psi(\theta, r, \alpha)$ be a regular local parameterization of the energy surface
$\{H = h\}$ near $z_0 = \psi(0, r^*, \alpha^*)$ with $\partial_\theta \psi(0, r^*, \alpha^*)$
proportional to $X_H(z_0)$, and let $P(r, \alpha)$ be the reduced Poincaré return map fixing
$p^* = (r^*, \alpha^*)$. If $\det(DP(p^*) - I) \neq 0$, then for every open set $V$ containing
$z_0$ and every $C^1$ first integral $C$ of $X_H$ on $V$, the differentials $dH(z_0)$ and
$dC(z_0)$ are linearly dependent. -/
theorem poincare_nonintegrability_criterion
    {H : PhaseSpace → ℝ} {X : PhaseSpace → PhaseSpace} {h : ℝ}
    {ψ : ℝ → ℝ → ℝ → PhaseSpace} {P : ℝ × ℝ → ℝ × ℝ} {r₀ α₀ : ℝ}
    {Uθ Ur Uα : Set ℝ} (hUθ : IsOpen Uθ) (hUr : IsOpen Ur) (hUα : IsOpen Uα)
    (h0θ : (0 : ℝ) ∈ Uθ) (hr₀ : r₀ ∈ Ur) (hα₀ : α₀ ∈ Uα)
    (hψ_diff : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ ψ q.1 q.2.1 q.2.2) (Uθ ×ˢ (Ur ×ˢ Uα)))
    (hψ_energy : ∀ θ ∈ Uθ, ∀ r ∈ Ur, ∀ α ∈ Uα, H (ψ θ r α) = h)
    {cθ : ℝ}
    (hψ_flow : fderiv ℝ (fun θ ↦ ψ θ r₀ α₀) 0 (1 : ℝ) = cθ • X (ψ 0 r₀ α₀))
    (hψ_indep : LinearIndependent ℝ
      ![fderiv ℝ (fun θ ↦ ψ θ r₀ α₀) 0 (1 : ℝ),
        fderiv ℝ (fun r ↦ ψ 0 r α₀) r₀ (1 : ℝ),
        fderiv ℝ (fun α ↦ ψ 0 r₀ α) α₀ (1 : ℝ)])
    {W₀ : Set (ℝ × ℝ)} (hW₀ : IsOpen W₀) (hp₀ : (r₀, α₀) ∈ W₀)
    (hP_diff : DifferentiableOn ℝ P W₀)
    (hP_fix : P (r₀, α₀) = (r₀, α₀))
    (hP_mult : (fderiv ℝ P (r₀, α₀) - ContinuousLinearMap.id ℝ (ℝ × ℝ)).det ≠ 0)
    {V : Set PhaseSpace} (hV : IsOpen V)
    (hH_diff : DifferentiableAt ℝ H (ψ 0 r₀ α₀))
    (hP_orbit : ∀ p ∈ W₀, ∃ (τ : ℝ) (η : ℝ → PhaseSpace),
      0 < τ ∧ η 0 = ψ 0 p.1 p.2 ∧ η τ = ψ 0 (P p).1 (P p).2 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) τ, η t ∈ V) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) τ, HasDerivAt η (X (η t)) t))
    {C : PhaseSpace → ℝ} (hC : IsC1FirstIntegralOn X C V) :
    ¬ LinearIndependent ℝ ![fderiv ℝ H (ψ 0 r₀ α₀), fderiv ℝ C (ψ 0 r₀ α₀)] := by
  intro hindep
  set z₀ := ψ 0 r₀ α₀
  have hz₀_V : z₀ ∈ V := by
    obtain ⟨τ, η, hτ, hη0, _, hmem, _⟩ := hP_orbit (r₀, α₀) hp₀
    simpa [z₀, hη0] using hmem 0 ⟨le_rfl, hτ.le⟩
  have hC_at : DifferentiableAt ℝ C z₀ :=
    (hC.1.differentiableOn (by simp) z₀ hz₀_V).differentiableAt (hV.mem_nhds hz₀_V)
  have hψ_at : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ ψ q.1 q.2.1 q.2.2) (0, r₀, α₀) :=
    (hψ_diff.differentiableOn (by simp) (0, r₀, α₀) ⟨h0θ, hr₀, hα₀⟩).differentiableAt
      ((hUθ.prod (hUr.prod hUα)).mem_nhds ⟨h0θ, hr₀, hα₀⟩)
  have hψ0_at : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ ψ 0 p.1 p.2) (r₀, α₀) := by
    have hmap : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ ((0 : ℝ), p.1, p.2)) (r₀, α₀) :=
      (differentiableAt_const (0 : ℝ)).prodMk (differentiableAt_fst.prodMk differentiableAt_snd)
    exact hψ_at.comp (r₀, α₀) hmap
  set g : ℝ × ℝ → ℝ := fun p ↦ C (ψ 0 p.1 p.2)
  have hg_inv : ∀ p ∈ W₀, g (P p) = g p := by
    intro p hp
    obtain ⟨τ, η, hτ, hη0, hητ, hmem, hderiv⟩ := hP_orbit p hp
    dsimp [g]
    rw [← hητ, ← hη0]
    exact firstIntegral_const_along_curve hV hC
      (fun s hs ↦ hmem s (by rwa [Set.uIcc_of_le hτ.le] at hs))
      (fun s hs ↦ hderiv s (by rwa [Set.uIcc_of_le hτ.le] at hs))
  have hg_at : DifferentiableAt ℝ g (r₀, α₀) :=
    hC_at.comp (r₀, α₀) hψ0_at
  have hP_at : DifferentiableAt ℝ P (r₀, α₀) :=
    (hP_diff (r₀, α₀) hp₀).differentiableAt (hW₀.mem_nhds hp₀)
  have hg_at' : HasFDerivAt g (fderiv ℝ g (r₀, α₀)) (P (r₀, α₀)) := by
    rw [hP_fix]
    exact hg_at.hasFDerivAt
  have hcomp_deriv : HasFDerivAt (g ∘ P)
      ((fderiv ℝ g (r₀, α₀)).comp (fderiv ℝ P (r₀, α₀))) (r₀, α₀) :=
    hg_at'.comp (r₀, α₀) hP_at.hasFDerivAt
  have hg_ev : g =ᶠ[nhds (r₀, α₀)] g ∘ P := by
    filter_upwards [hW₀.mem_nhds hp₀] with p hp
    exact (hg_inv p hp).symm
  have hderiv_eq : (fderiv ℝ g (r₀, α₀)).comp (fderiv ℝ P (r₀, α₀)) = fderiv ℝ g (r₀, α₀) :=
    (hcomp_deriv.congr_of_eventuallyEq hg_ev).unique hg_at.hasFDerivAt
  have hker_sub : ∀ u : ℝ × ℝ,
      fderiv ℝ g (r₀, α₀) ((fderiv ℝ P (r₀, α₀) - ContinuousLinearMap.id ℝ (ℝ × ℝ)) u) = 0 := by
    intro u
    have h1 := DFunLike.congr_fun hderiv_eq u
    simp only [comp_apply, sub_apply, ContinuousLinearMap.id_apply, map_sub] at h1 ⊢
    linarith
  have hsurj : Function.Surjective
      (fderiv ℝ P (r₀, α₀) - ContinuousLinearMap.id ℝ (ℝ × ℝ)).toLinearMap := by
    have hdet : (fderiv ℝ P (r₀, α₀) - ContinuousLinearMap.id ℝ (ℝ × ℝ)).toLinearMap.det ≠ 0 :=
      hP_mult
    exact (LinearMap.equivOfDetNeZero _ hdet).surjective
  have hg_zero : fderiv ℝ g (r₀, α₀) = 0 := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    obtain ⟨w, rfl⟩ := hsurj u
    exact hker_sub w
  have hdC_vr : fderiv ℝ C z₀ (fderiv ℝ (fun r ↦ ψ 0 r α₀) r₀ (1 : ℝ)) = 0 := by
    have h1 : HasDerivAt (fun r ↦ g (r, α₀)) (fderiv ℝ g (r₀, α₀) ((1 : ℝ), (0 : ℝ))) r₀ := by
      have hcurve : HasDerivAt (fun r : ℝ ↦ (r, α₀)) ((1 : ℝ), (0 : ℝ)) r₀ :=
        (hasDerivAt_id r₀).prodMk (hasDerivAt_const r₀ α₀)
      exact hg_at.hasFDerivAt.comp_hasDerivAt r₀ hcurve
    have h2 : HasDerivAt (fun r ↦ C (ψ 0 r α₀))
        (fderiv ℝ C z₀ (fderiv ℝ (fun r ↦ ψ 0 r α₀) r₀ (1 : ℝ))) r₀ := by
      have hcurve : DifferentiableAt ℝ (fun r : ℝ ↦ (r, α₀)) r₀ :=
        differentiableAt_id.prodMk (differentiableAt_const α₀)
      have hr_at : DifferentiableAt ℝ (fun r ↦ ψ 0 r α₀) r₀ := by
        change DifferentiableAt ℝ ((fun p : ℝ × ℝ ↦ ψ 0 p.1 p.2) ∘ fun r : ℝ ↦ (r, α₀)) r₀
        exact hψ0_at.comp r₀ hcurve
      exact hC_at.hasFDerivAt.comp_hasDerivAt r₀ hr_at.hasDerivAt
    have heq : fderiv ℝ C z₀ (fderiv ℝ (fun r ↦ ψ 0 r α₀) r₀ (1 : ℝ)) =
        fderiv ℝ g (r₀, α₀) ((1 : ℝ), (0 : ℝ)) :=
      h2.unique h1
    rw [heq, hg_zero, zero_apply]
  have hdC_vα : fderiv ℝ C z₀ (fderiv ℝ (fun α ↦ ψ 0 r₀ α) α₀ (1 : ℝ)) = 0 := by
    have h1 : HasDerivAt (fun α ↦ g (r₀, α)) (fderiv ℝ g (r₀, α₀) ((0 : ℝ), (1 : ℝ))) α₀ := by
      have hcurve : HasDerivAt (fun α : ℝ ↦ (r₀, α)) ((0 : ℝ), (1 : ℝ)) α₀ :=
        (hasDerivAt_const α₀ r₀).prodMk (hasDerivAt_id α₀)
      exact hg_at.hasFDerivAt.comp_hasDerivAt α₀ hcurve
    have h2 : HasDerivAt (fun α ↦ C (ψ 0 r₀ α))
        (fderiv ℝ C z₀ (fderiv ℝ (fun α ↦ ψ 0 r₀ α) α₀ (1 : ℝ))) α₀ := by
      have hα_at : DifferentiableAt ℝ (fun α ↦ ψ 0 r₀ α) α₀ :=
        hψ0_at.comp α₀ ((differentiableAt_const r₀).prodMk differentiableAt_id)
      exact hC_at.hasFDerivAt.comp_hasDerivAt α₀ hα_at.hasDerivAt
    have heq : fderiv ℝ C z₀ (fderiv ℝ (fun α ↦ ψ 0 r₀ α) α₀ (1 : ℝ)) =
        fderiv ℝ g (r₀, α₀) ((0 : ℝ), (1 : ℝ)) :=
      h2.unique h1
    rw [heq, hg_zero, zero_apply]
  have hdC_vθ : fderiv ℝ C z₀ (fderiv ℝ (fun θ ↦ ψ θ r₀ α₀) 0 (1 : ℝ)) = 0 := by
    rw [hψ_flow, map_smul, hC.2 z₀ hz₀_V, smul_zero]
  have hdH_vθ : fderiv ℝ H z₀ (fderiv ℝ (fun θ ↦ ψ θ r₀ α₀) 0 (1 : ℝ)) = 0 := by
    have hcurve : DifferentiableAt ℝ (fun θ : ℝ ↦ (θ, r₀, α₀)) 0 :=
      differentiableAt_id.prodMk ((differentiableAt_const r₀).prodMk (differentiableAt_const α₀))
    have hθ_at : DifferentiableAt ℝ (fun θ ↦ ψ θ r₀ α₀) 0 := by
      change DifferentiableAt ℝ
        ((fun q : ℝ × ℝ × ℝ ↦ ψ q.1 q.2.1 q.2.2) ∘ fun θ : ℝ ↦ (θ, r₀, α₀)) 0
      exact hψ_at.comp (0 : ℝ) hcurve
    have h1 : HasDerivAt (fun θ ↦ H (ψ θ r₀ α₀))
        (fderiv ℝ H z₀ (fderiv ℝ (fun θ ↦ ψ θ r₀ α₀) 0 (1 : ℝ))) 0 :=
      hH_diff.hasFDerivAt.comp_hasDerivAt 0 hθ_at.hasDerivAt
    have h2 : HasDerivAt (fun _ : ℝ ↦ h) 0 0 := hasDerivAt_const 0 h
    have hev : (fun θ ↦ H (ψ θ r₀ α₀)) =ᶠ[nhds 0] fun _ ↦ h := by
      filter_upwards [hUθ.mem_nhds h0θ] with θ hθ
      exact hψ_energy θ hθ r₀ hr₀ α₀ hα₀
    exact (h1.congr_of_eventuallyEq hev.symm).unique h2
  have hdH_vr : fderiv ℝ H z₀ (fderiv ℝ (fun r ↦ ψ 0 r α₀) r₀ (1 : ℝ)) = 0 := by
    have hcurve : DifferentiableAt ℝ (fun r : ℝ ↦ (r, α₀)) r₀ :=
      differentiableAt_id.prodMk (differentiableAt_const α₀)
    have hr_at : DifferentiableAt ℝ (fun r ↦ ψ 0 r α₀) r₀ := by
      change DifferentiableAt ℝ ((fun p : ℝ × ℝ ↦ ψ 0 p.1 p.2) ∘ fun r : ℝ ↦ (r, α₀)) r₀
      exact hψ0_at.comp r₀ hcurve
    have h1 : HasDerivAt (fun r ↦ H (ψ 0 r α₀))
        (fderiv ℝ H z₀ (fderiv ℝ (fun r ↦ ψ 0 r α₀) r₀ (1 : ℝ))) r₀ :=
      hH_diff.hasFDerivAt.comp_hasDerivAt r₀ hr_at.hasDerivAt
    have h2 : HasDerivAt (fun _ : ℝ ↦ h) 0 r₀ := hasDerivAt_const r₀ h
    have hev : (fun r ↦ H (ψ 0 r α₀)) =ᶠ[nhds r₀] fun _ ↦ h := by
      filter_upwards [hUr.mem_nhds hr₀] with r hr
      exact hψ_energy 0 h0θ r hr α₀ hα₀
    exact (h1.congr_of_eventuallyEq hev.symm).unique h2
  have hdH_vα : fderiv ℝ H z₀ (fderiv ℝ (fun α ↦ ψ 0 r₀ α) α₀ (1 : ℝ)) = 0 := by
    have hα_at : DifferentiableAt ℝ (fun α ↦ ψ 0 r₀ α) α₀ :=
      hψ0_at.comp α₀ ((differentiableAt_const r₀).prodMk differentiableAt_id)
    have h1 : HasDerivAt (fun α ↦ H (ψ 0 r₀ α))
        (fderiv ℝ H z₀ (fderiv ℝ (fun α ↦ ψ 0 r₀ α) α₀ (1 : ℝ))) α₀ :=
      hH_diff.hasFDerivAt.comp_hasDerivAt α₀ hα_at.hasDerivAt
    have h2 : HasDerivAt (fun _ : ℝ ↦ h) 0 α₀ := hasDerivAt_const α₀ h
    have hev : (fun α ↦ H (ψ 0 r₀ α)) =ᶠ[nhds α₀] fun _ ↦ h := by
      filter_upwards [hUα.mem_nhds hα₀] with α hα
      exact hψ_energy 0 h0θ r₀ hr₀ α hα
    exact (h1.congr_of_eventuallyEq hev.symm).unique h2
  set vecs : Fin 3 → PhaseSpace :=
    ![fderiv ℝ (fun θ ↦ ψ θ r₀ α₀) 0 (1 : ℝ),
      fderiv ℝ (fun r ↦ ψ 0 r α₀) r₀ (1 : ℝ),
      fderiv ℝ (fun α ↦ ψ 0 r₀ α) α₀ (1 : ℝ)]
  set K : Submodule ℝ PhaseSpace := Submodule.span ℝ (Set.range vecs)
  have hK_finrank : Module.finrank ℝ K = 3 := by
    rw [finrank_span_eq_card hψ_indep, Fintype.card_fin]
  have hQ_finrank : Module.finrank ℝ (PhaseSpace ⧸ K) = 1 := by
    have hsum := Submodule.finrank_quotient_add_finrank K
    rw [finrank_phaseSpace, hK_finrank] at hsum
    omega
  have hK_le_H : K ≤ LinearMap.ker (fderiv ℝ H z₀).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp [vecs]
    fin_cases i
    · exact hdH_vθ
    · exact hdH_vr
    · exact hdH_vα
  have hK_le_C : K ≤ LinearMap.ker (fderiv ℝ C z₀).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp [vecs]
    fin_cases i
    · exact hdC_vθ
    · exact hdC_vr
    · exact hdC_vα
  let φH : (PhaseSpace ⧸ K) →ₗ[ℝ] ℝ := K.liftQ (fderiv ℝ H z₀).toLinearMap hK_le_H
  let φC : (PhaseSpace ⧸ K) →ₗ[ℝ] ℝ := K.liftQ (fderiv ℝ C z₀).toLinearMap hK_le_C
  have hQ_nontriv : Nontrivial (PhaseSpace ⧸ K) :=
    Module.nontrivial_of_finrank_eq_succ hQ_finrank
  have : Module.Finite ℝ (PhaseSpace ⧸ K) :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ (PhaseSpace ⧸ K))
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : PhaseSpace ⧸ K)
  have hspan_top : Submodule.span ℝ ({q₀} : Set (PhaseSpace ⧸ K)) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_singleton hq₀, hQ_finrank]
  have hq_span : ∀ q : PhaseSpace ⧸ K, ∃ c : ℝ, c • q₀ = q := by
    intro q
    have hmem : q ∈ Submodule.span ℝ ({q₀} : Set (PhaseSpace ⧸ K)) := by
      rw [hspan_top]
      trivial
    exact Submodule.mem_span_singleton.mp hmem
  have hdep_Q : φC q₀ • φH - φH q₀ • φC = 0 := by
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨c, rfl⟩ := hq_span q
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply, map_smul,
      smul_eq_mul]
    ring
  rw [Fintype.linearIndependent_iff] at hindep
  have hcomb : ∀ w : PhaseSpace,
      (φC q₀ • fderiv ℝ H z₀ + (-φH q₀) • fderiv ℝ C z₀) w = 0 := by
    intro w
    have hqH : φH (K.mkQ w) = fderiv ℝ H z₀ w := by simp [φH, Submodule.mkQ_apply]
    have hqC : φC (K.mkQ w) = fderiv ℝ C z₀ w := by simp [φC, Submodule.mkQ_apply]
    have hq := LinearMap.congr_fun hdep_Q (K.mkQ w)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      hqH, hqC, smul_eq_mul] at hq
    simp only [add_apply, smul_apply, smul_eq_mul]
    linarith
  have hcoeff := hindep ![φC q₀, -φH q₀] (by
    rw [Fin.sum_univ_two]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hcomb w)
  have hc1 : φH q₀ = 0 := by
    have : -φH q₀ = 0 := by simpa using hcoeff 1
    linarith
  have hdH_zero : fderiv ℝ H z₀ = 0 := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    obtain ⟨c, hc⟩ := hq_span (K.mkQ w)
    have hqH : φH (K.mkQ w) = fderiv ℝ H z₀ w := by simp [φH, Submodule.mkQ_apply]
    have hq := congrArg φH hc
    simp only [map_smul, hc1, smul_eq_mul, mul_zero, hqH] at hq
    exact hq.symm
  have hdH_indep := hindep ![1, 0] (by
    rw [Fin.sum_univ_two]
    simp [hdH_zero])
  have : (1 : ℝ) = 0 := by simpa using hdH_indep 0
  norm_num at this

/-! ### 2. Smooth compact-support cutoff flow and flow-invariance of dependence -/

/-- Smoothly truncate a vector field `X` that is $C^\infty$ on an open set `U` to a globally
Lipschitz, globally $C^\infty$ vector field `XCut` agreeing with `X` on an open neighborhood
`U₀ ⊆ U` of a compact set `K ⊆ U`. -/
private lemma exists_compact_cutoff_flow
    {X : PhaseSpace → PhaseSpace} {U K : Set PhaseSpace}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U) :
    ∃ (XCut : PhaseSpace → PhaseSpace) (L : ℝ≥0) (hvL : LipschitzWith L XCut)
      (U₀ : Set PhaseSpace),
      IsOpen U₀ ∧ K ⊆ U₀ ∧ U₀ ⊆ U ∧
      (∀ z ∈ U₀, XCut z = X z) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : PhaseSpace × ℝ ↦ ODE.globalSolution XCut hvL p.1 p.2) := by
  have hr_ex : ∀ z : K, ∃ r > 0, Metric.closedBall (z : PhaseSpace) (2 * r) ⊆ U := by
    rintro ⟨z, hz⟩
    obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds (hKU hz))
    refine ⟨R / 2, half_pos hR, ?_⟩
    simpa [two_mul, add_halves] using hsub
  choose r hr hr_sub using hr_ex
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover
    (fun z : K ↦ Metric.ball (z : PhaseSpace) (r z))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩)
  let U₀ : Set PhaseSpace := ⋃ i ∈ s, Metric.ball (i : PhaseSpace) (r i)
  let C_supp : Set PhaseSpace := ⋃ i ∈ s, Metric.closedBall (i : PhaseSpace) (2 * r i)
  have hU₀_open : IsOpen U₀ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hC_comp : IsCompact C_supp := s.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _
  have hC_sub : C_supp ⊆ U := Set.iUnion₂_subset fun i _ ↦ hr_sub i
  have hU₀_sub : U₀ ⊆ U := by
    refine (Set.iUnion₂_mono fun i _ ↦ ?_).trans hC_sub
    exact Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [hr i]))
  let b : ∀ i : K, ContDiffBump (i : PhaseSpace) := fun i ↦
    ⟨r i, 2 * r i, hr i, by linarith [hr i]⟩
  let χ : PhaseSpace → ℝ := fun z ↦ 1 - ∏ i ∈ s, (1 - b i z)
  have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ :=
    contDiff_const.sub (contDiff_prod fun i _ ↦ contDiff_const.sub ((b i).contDiff (n := ⊤)))
  have hχ_one : ∀ z ∈ U₀, χ z = 1 := by
    intro z hz
    simp only [U₀, Set.mem_iUnion] at hz
    obtain ⟨i, hi, hzi⟩ := hz
    have hbi : b i z = 1 :=
      (b i).one_of_mem_closedBall (Metric.ball_subset_closedBall hzi)
    dsimp [χ]
    rw [Finset.prod_eq_zero hi (by simp [hbi]), sub_zero]
  have hχ_zero : ∀ z ∈ C_suppᶜ, χ z = 0 := by
    intro z hz
    simp only [C_supp, Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hz
    have hprod : ∏ i ∈ s, (1 - b i z) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hnot : z ∉ Metric.closedBall (i : PhaseSpace) (2 * r i) := hz i hi
      rw [Metric.mem_closedBall, not_le] at hnot
      simp [(b i).zero_of_le_dist hnot.le]
    dsimp [χ]
    rw [hprod, sub_self]
  let XCut : PhaseSpace → PhaseSpace := fun z ↦ χ z • X z
  have hCut_smooth : ContDiff ℝ (⊤ : ℕ∞) XCut := by
    rw [← contDiffOn_univ]
    have hcov : (Set.univ : Set PhaseSpace) ⊆ U ∪ C_suppᶜ := by
      intro z _
      by_cases hz : z ∈ C_supp
      · exact Or.inl (hC_sub hz)
      · exact Or.inr hz
    refine (ContDiffOn.union_of_isOpen (hχ_smooth.contDiffOn.smul hX) ?_ hU
      hC_comp.isClosed.isOpen_compl).mono hcov
    refine contDiffOn_const (c := (0 : PhaseSpace)).congr fun z hz ↦ ?_
    simp [hχ_zero z hz]
  have hfderiv_cont : Continuous fun z ↦ ‖fderiv ℝ XCut z‖ :=
    (hCut_smooth.continuous_fderiv (by simp)).norm
  obtain ⟨C, hC⟩ := hC_comp.exists_bound_of_continuousOn hfderiv_cont.continuousOn
  let L : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hbound : ∀ z : PhaseSpace, ‖fderiv ℝ XCut z‖₊ ≤ L := by
    intro z
    change ‖fderiv ℝ XCut z‖ ≤ max C 0
    by_cases hz : z ∈ C_supp
    · simpa using (hC z hz).trans (le_max_left C 0)
    · have hzero_on : XCut =ᶠ[nhds z] fun _ ↦ (0 : PhaseSpace) := by
        filter_upwards [hC_comp.isClosed.isOpen_compl.mem_nhds hz] with y hy
        simp [XCut, hχ_zero y hy]
      have hfd : fderiv ℝ XCut z = 0 := by
        rw [hzero_on.fderiv_eq, fderiv_const_apply]
      simp [hfd]
  have hvL : LipschitzWith L XCut :=
    lipschitzWith_of_nnNorm_fderiv_le (hCut_smooth.differentiable (by simp)) hbound
  have hCut_succ : ContDiff ℝ ((⊤ : ℕ∞) + 1) XCut := by simpa using hCut_smooth
  exact ⟨XCut, L, hvL, U₀, hU₀_open, hs_cov, hU₀_sub,
    fun z hz ↦ by simp [XCut, hχ_one z hz],
    ODE.contDiff_globalSolution (n := ⊤) XCut hvL hCut_succ⟩

/-- Linear dependence of the differentials of two $C^1$ first integrals propagates along an
orbit staying inside an open set where `XCut = X`. -/
private lemma not_linearIndependent_fderiv_along_flow
    {X XCut : PhaseSpace → PhaseSpace} {L : ℝ≥0} {hvL : LipschitzWith L XCut}
    {U₀ : Set PhaseSpace} (hU₀ : IsOpen U₀) (hCut_eq : ∀ z ∈ U₀, XCut z = X z)
    (hFlow_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : PhaseSpace × ℝ ↦ ODE.globalSolution XCut hvL p.1 p.2))
    {H C : PhaseSpace → ℝ}
    (hH : IsC1FirstIntegralOn X H U₀) (hC : IsC1FirstIntegralOn X C U₀)
    {Γ : ℝ → PhaseSpace} (hΓ_U₀ : ∀ s, Γ s ∈ U₀)
    (hΓ_deriv : ∀ s, HasDerivAt Γ (X (Γ s)) s)
    (hdep0 : ¬ LinearIndependent ℝ ![fderiv ℝ H (Γ 0), fderiv ℝ C (Γ 0)]) (t : ℝ) :
    ¬ LinearIndependent ℝ ![fderiv ℝ H (Γ t), fderiv ℝ C (Γ t)] := by
  intro hindep
  let Φ : PhaseSpace → ℝ → PhaseSpace := fun z s ↦ ODE.globalSolution XCut hvL z s
  have hΓ_eq : ∀ s, Φ (Γ 0) s = Γ s := by
    intro s
    have hIC : IsIntegralCurveOn Γ (fun _ y ↦ XCut y) (Set.uIcc (0 : ℝ) s) := by
      intro u _
      dsimp only
      rw [hCut_eq (Γ u) (hΓ_U₀ u)]
      exact (hΓ_deriv u).hasDerivWithinAt
    have hfl := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hvL hIC Set.Subset.rfl
    simpa [Φ, TauCeti.flowOfLipschitz_apply] using hfl.symm
  have hΦ_open : IsOpen {p : PhaseSpace × ℝ | Φ p.1 p.2 ∈ U₀} :=
    hU₀.preimage hFlow_smooth.continuous
  have htube_mem : ({Γ 0} : Set PhaseSpace) ×ˢ Set.uIcc (0 : ℝ) t ⊆
      {p : PhaseSpace × ℝ | Φ p.1 p.2 ∈ U₀} := by
    rintro ⟨z, s⟩ ⟨hz, _⟩
    dsimp only [Set.mem_singleton_iff] at hz
    subst hz
    simpa [hΓ_eq s] using hΓ_U₀ s
  obtain ⟨W, V_t, hW_open, _, hz0_W, hI_Vt, hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc hΦ_open htube_mem
  have hH_inv : (fun z ↦ H (Φ z t)) =ᶠ[nhds (Γ 0)] H := by
    filter_upwards [hW_open.mem_nhds (hz0_W rfl)] with z hz
    have hstay : ∀ s ∈ Set.uIcc (0 : ℝ) t, Φ z s ∈ U₀ :=
      fun s hs ↦ hsub (Set.mk_mem_prod hz (hI_Vt hs))
    have hder : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (Φ z) (X (Φ z s)) s := by
      intro s hs
      rw [← hCut_eq (Φ z s) (hstay s hs)]
      exact ODE.hasDerivAt_globalSolution XCut hvL z s
    simpa [Φ, ODE.globalSolution_zero] using firstIntegral_const_along_curve hU₀ hH hstay hder
  have hC_inv : (fun z ↦ C (Φ z t)) =ᶠ[nhds (Γ 0)] C := by
    filter_upwards [hW_open.mem_nhds (hz0_W rfl)] with z hz
    have hstay : ∀ s ∈ Set.uIcc (0 : ℝ) t, Φ z s ∈ U₀ :=
      fun s hs ↦ hsub (Set.mk_mem_prod hz (hI_Vt hs))
    have hder : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (Φ z) (X (Φ z s)) s := by
      intro s hs
      rw [← hCut_eq (Φ z s) (hstay s hs)]
      exact ODE.hasDerivAt_globalSolution XCut hvL z s
    simpa [Φ, ODE.globalSolution_zero] using firstIntegral_const_along_curve hU₀ hC hstay hder
  have hΦt_diff : ∀ s z, DifferentiableAt ℝ (fun w ↦ Φ w s) z := by
    intro s z
    have hcurve : DifferentiableAt ℝ (fun w : PhaseSpace ↦ (w, s)) z :=
      differentiableAt_id.prodMk (differentiableAt_const s)
    exact ((hFlow_smooth.differentiable (by simp)) (z, s)).comp z hcurve
  have hH_at_t : DifferentiableAt ℝ H (Γ t) :=
    (hH.1.differentiableOn (by simp) (Γ t) (hΓ_U₀ t)).differentiableAt (hU₀.mem_nhds (hΓ_U₀ t))
  have hC_at_t : DifferentiableAt ℝ C (Γ t) :=
    (hC.1.differentiableOn (by simp) (Γ t) (hΓ_U₀ t)).differentiableAt (hU₀.mem_nhds (hΓ_U₀ t))
  have hH_at_0 : DifferentiableAt ℝ H (Γ 0) :=
    (hH.1.differentiableOn (by simp) (Γ 0) (hΓ_U₀ 0)).differentiableAt (hU₀.mem_nhds (hΓ_U₀ 0))
  have hC_at_0 : DifferentiableAt ℝ C (Γ 0) :=
    (hC.1.differentiableOn (by simp) (Γ 0) (hΓ_U₀ 0)).differentiableAt (hU₀.mem_nhds (hΓ_U₀ 0))
  let A : PhaseSpace →L[ℝ] PhaseSpace := fderiv ℝ (fun w ↦ Φ w t) (Γ 0)
  let B : PhaseSpace →L[ℝ] PhaseSpace := fderiv ℝ (fun w ↦ Φ w (-t)) (Γ t)
  have hH_pull : (fderiv ℝ H (Γ t)).comp A = fderiv ℝ H (Γ 0) := by
    have h1 : HasFDerivAt (fun w ↦ H (Φ w t)) ((fderiv ℝ H (Γ t)).comp A) (Γ 0) := by
      have hHt : HasFDerivAt H (fderiv ℝ H (Γ t)) (Φ (Γ 0) t) := by
        rw [hΓ_eq t]; exact hH_at_t.hasFDerivAt
      exact hHt.comp (Γ 0) (hΦt_diff t (Γ 0)).hasFDerivAt
    exact (h1.congr_of_eventuallyEq hH_inv.symm).unique hH_at_0.hasFDerivAt
  have hC_pull : (fderiv ℝ C (Γ t)).comp A = fderiv ℝ C (Γ 0) := by
    have h1 : HasFDerivAt (fun w ↦ C (Φ w t)) ((fderiv ℝ C (Γ t)).comp A) (Γ 0) := by
      have hCt : HasFDerivAt C (fderiv ℝ C (Γ t)) (Φ (Γ 0) t) := by
        rw [hΓ_eq t]; exact hC_at_t.hasFDerivAt
      exact hCt.comp (Γ 0) (hΦt_diff t (Γ 0)).hasFDerivAt
    exact (h1.congr_of_eventuallyEq hC_inv.symm).unique hC_at_0.hasFDerivAt
  have hΦ_inv : ∀ w, Φ (Φ w (-t)) t = w := fun w ↦ by
    dsimp only [Φ]
    rw [← ODE.globalSolution_add, neg_add_cancel, ODE.globalSolution_zero]
  have hΦ_back : Φ (Γ t) (-t) = Γ 0 := by
    rw [← hΓ_eq t]
    dsimp only [Φ]
    rw [← ODE.globalSolution_add, add_neg_cancel, ODE.globalSolution_zero]
  have hAB : A.comp B = ContinuousLinearMap.id ℝ PhaseSpace := by
    have h1 : HasFDerivAt (fun w ↦ Φ (Φ w (-t)) t) (A.comp B) (Γ t) := by
      have hA : HasFDerivAt (fun w ↦ Φ w t) A (Φ (Γ t) (-t)) := by
        rw [hΦ_back]; exact (hΦt_diff t (Γ 0)).hasFDerivAt
      exact hA.comp (Γ t) (hΦt_diff (-t) (Γ t)).hasFDerivAt
    have h2 : HasFDerivAt (fun w ↦ Φ (Φ w (-t)) t) (ContinuousLinearMap.id ℝ PhaseSpace) (Γ t) := by
      have hid : HasFDerivAt (fun w : PhaseSpace ↦ w)
          (ContinuousLinearMap.id ℝ PhaseSpace) (Γ t) := hasFDerivAt_id (Γ t)
      simpa [hΦ_inv] using hid
    exact h1.unique h2
  apply hdep0
  rw [Fintype.linearIndependent_iff] at hindep ⊢
  intro g hg
  refine hindep g ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h0 := DFunLike.congr_fun hg (B v)
  rw [Fin.sum_univ_two] at h0 ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, smul_apply, zero_apply,
    smul_eq_mul] at h0 ⊢
  have hABv : A (B v) = v := by simpa [comp_apply] using DFunLike.congr_fun hAB v
  have hH_val : fderiv ℝ H (Γ 0) (B v) = fderiv ℝ H (Γ t) v := by
    rw [← hH_pull, comp_apply, hABv]
  have hC_val : fderiv ℝ C (Γ 0) (B v) = fderiv ℝ C (Γ t) v := by
    rw [← hC_pull, comp_apply, hABv]
  rw [hH_val, hC_val] at h0
  exact h0

/-! ### 3. Main Theorem (Proposition 1) and Appendix B benchmark -/

/-- **Proposition 1 (`arXiv:2606.22322v2`, Section 4)**:
Fix $\gamma > 0$, $a \neq 0$, and an energy $h > 4\sqrt{\gamma}$. In any fixed invariant
quadrant $(\sigma_1, \sigma_2) \in \{\pm 1\}^2$, there exists $\varepsilon_0 > 0$ such that
for $0 < |\varepsilon| < \varepsilon_0$ and $\kappa = \varepsilon a$, the quartically deformed
TTW Hamiltonian $\mathcal{H}_{\gamma, \kappa}$ admits a periodic orbit
$\Gamma_\varepsilon(h) \subset \{\mathcal{H}_{\gamma, \kappa} = h\}$ near the unperturbed
phase-locked orbit $r = s = h/2, \alpha = 0$ (converging as $\varepsilon \to 0$ to
$(\sigma_1\sqrt{h/4 + R^*}, \sigma_2\sqrt{h/4 + R^*}, 0, 0)$ with period
$T_\varepsilon \to \pi/\sqrt{2}$), together with the genuine fixed-energy reduced Poincaré
return map $P_\varepsilon(r, \alpha)$ on the polar section $\theta = 0 \pmod{2\pi}$
restricted to $\{\mathcal{H}_{\gamma, \kappa} = h\}$ satisfying
$\det(DP_\varepsilon(r_\varepsilon, \alpha_\varepsilon) - I) \neq 0$, and consequently for
every open neighborhood $V$ of $\Gamma_\varepsilon(h)$ (and hence every invariant open
neighborhood) and every $C^1$ first integral $C$ of $X_{\mathcal{H}_{\gamma, \kappa}}$ on
$V$, the differentials $d\mathcal{H}_{\gamma, \kappa}(\Gamma_\varepsilon(t))$ and
$dC(\Gamma_\varepsilon(t))$ are linearly dependent at every $t \in \mathbb{R}$. -/
theorem proposition_1 {γ a h σ₁ σ₂ : ℝ} (hγ : 0 < γ) (ha : a ≠ 0)
    (hh : 4 * Real.sqrt γ < h) (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) :
    ∃ (ε₀ : ℝ) (Tε : ℝ → ℝ) (Γε : ℝ → ℝ → PhaseSpace)
      (Sε : ℝ → ℝ → ℝ → ℝ → ℝ) (ψε : ℝ → ℝ → ℝ → ℝ → PhaseSpace)
      (Pε : ℝ → ℝ × ℝ → ℝ × ℝ) (rε αε : ℝ → ℝ),
      0 < ε₀ ∧
      (∀ ε, 0 < |ε| → |ε| < ε₀ →
        let κ := ε * a
        let H := ttwHamiltonian γ κ
        let X := symplecticForm.hamiltonianVectorField H
        0 < Tε ε ∧
        (∀ t, Γε ε t ∈ quadrant σ₁ σ₂) ∧
        (∀ t, H (Γε ε t) = h) ∧
        (∀ t, HasDerivAt (Γε ε) (X (Γε ε t)) t) ∧
        Function.Periodic (Γε ε) (Tε ε) ∧
        Γε ε 0 = ψε ε 0 (rε ε) (αε ε) ∧
        Pε ε (rε ε, αε ε) = (rε ε, αε ε) ∧
        (fderiv ℝ (Pε ε) (rε ε, αε ε) - ContinuousLinearMap.id ℝ (ℝ × ℝ)).det ≠ 0 ∧
        (∃ (Uθ Ur Uα : Set ℝ), IsOpen Uθ ∧ IsOpen Ur ∧ IsOpen Uα ∧
          (0 : ℝ) ∈ Uθ ∧ rε ε ∈ Ur ∧ αε ε ∈ Uα ∧
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun q : ℝ × ℝ × ℝ ↦ ψε ε q.1 q.2.1 q.2.2) (Uθ ×ˢ (Ur ×ˢ Uα)) ∧
          (∀ θ ∈ Uθ, ∀ r ∈ Ur, ∀ α ∈ Uα,
            ψε ε θ r α ∈ quadrant σ₁ σ₂ ∧ H (ψε ε θ r α) = h) ∧
          (∀ r ∈ Ur, ∀ α ∈ Uα,
            barrierScale γ < r ∧ barrierScale γ < Sε ε 0 r α ∧
            ψε ε 0 r α = polarCoord γ σ₁ σ₂ r 0 (Sε ε 0 r α) α) ∧
          (∃ cθ : ℝ, 0 < cθ ∧
            fderiv ℝ (fun θ ↦ ψε ε θ (rε ε) (αε ε)) 0 (1 : ℝ) = cθ • X (Γε ε 0)) ∧
          LinearIndependent ℝ
            ![fderiv ℝ (fun θ ↦ ψε ε θ (rε ε) (αε ε)) 0 (1 : ℝ),
              fderiv ℝ (fun r ↦ ψε ε 0 r (αε ε)) (rε ε) (1 : ℝ),
              fderiv ℝ (fun α ↦ ψε ε 0 (rε ε) α) (αε ε) (1 : ℝ)] ∧
          (∃ W₀ : Set (ℝ × ℝ), IsOpen W₀ ∧ (rε ε, αε ε) ∈ W₀ ∧
            W₀ ⊆ Ur ×ˢ Uα ∧
            DifferentiableOn ℝ (Pε ε) W₀ ∧
            ∀ p ∈ W₀, ∃ (τ : ℝ) (θ_p : ℝ → ℝ) (η : ℝ → PhaseSpace),
              0 < τ ∧ τ ≤ Tε ε + 1 ∧
              θ_p 0 = 0 ∧ θ_p τ = 2 * Real.pi ∧
              (∀ t ∈ Set.Ioo (0 : ℝ) τ, θ_p t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) ∧
              η 0 = ψε ε 0 p.1 p.2 ∧
              η τ = ψε ε 0 (Pε ε p).1 (Pε ε p).2 ∧
              (∀ t ∈ Set.Icc (0 : ℝ) τ,
                η t = ψε ε (θ_p t) p.1 p.2 ∧
                η t ∈ quadrant σ₁ σ₂ ∧
                HasDerivAt η (X (η t)) t))) ∧
        (∀ (V : Set PhaseSpace) (C : PhaseSpace → ℝ),
          IsOpen V → (∀ t, Γε ε t ∈ V) → IsC1FirstIntegralOn X C V →
          ∀ t, ¬ LinearIndependent ℝ ![fderiv ℝ H (Γε ε t), fderiv ℝ C (Γε ε t)])) ∧
      Tendsto rε (nhds 0) (nhds (h / 2)) ∧
      Tendsto αε (nhds 0) (nhds 0) ∧
      Tendsto Tε (nhds 0) (nhds (Real.pi / Real.sqrt 2)) ∧
      Tendsto (fun ε ↦ Γε ε 0) (nhds 0)
        (nhds (mkPhase (σ₁ * Real.sqrt (h / 4 + polarRadius γ (h / 2)))
          (σ₂ * Real.sqrt (h / 4 + polarRadius γ (h / 2))) 0 0)) := by
  obtain ⟨ε₀, rε, αε, Tε, Γε, Sε, ψε, Pε, hε₀, horb, hr_lim, hα_lim, hT_lim, hΓ_lim⟩ :=
    exists_phaseLocked_periodicOrbit hγ ha hh hσ₁ hσ₂
  refine ⟨ε₀, Tε, Γε, Sε, ψε, Pε, rε, αε, hε₀, fun ε hε_pos hε_lt ↦ ?_,
    hr_lim, hα_lim, hT_lim, hΓ_lim⟩
  obtain ⟨hT, hquad, hH_eq, hΓ_deriv, hper, hΓ0, hP_fix, hP_mult,
    Uθ, Ur, Uα, hUθ, hUr, hUα, h0θ, hr_mem, hα_mem, hψ_diff, hψ_quad_H, hψ_polar,
    ⟨cθ, hcθ, hψ_flow⟩, hψ_indep, ⟨W₀, hW₀, hp₀, hW₀_sub, hP_diff, hP_orbit⟩⟩ :=
    horb ε hε_pos hε_lt
  refine ⟨hT, hquad, hH_eq, hΓ_deriv, hper, hΓ0, hP_fix, hP_mult,
    ⟨Uθ, Ur, Uα, hUθ, hUr, hUα, h0θ, hr_mem, hα_mem, hψ_diff, hψ_quad_H, hψ_polar,
      ⟨cθ, hcθ, hψ_flow⟩, hψ_indep, ⟨W₀, hW₀, hp₀, hW₀_sub, hP_diff, hP_orbit⟩⟩, ?_⟩
  intro V C hV hΓ_V hC
  set H := ttwHamiltonian γ (ε * a)
  set X := symplecticForm.hamiltonianVectorField H
  have hH_diff : DifferentiableAt ℝ H (ψε ε 0 (rε ε) (αε ε)) := by
    rw [← hΓ0]
    exact differentiableAt_ttwHamiltonian γ (ε * a)
      (quadrant_subset_barrierFreeDomain (hquad 0))
  have hX_smooth : ContDiffOn ℝ (⊤ : ℕ∞) X barrierFreeDomain := by
    rw [IsOpen.contDiffOn_iff isOpen_barrierFreeDomain]
    intro z hz
    have hev : X =ᶠ[nhds z] fun w ↦ mkPhase (momX w) (momY w)
        (-2 * posX w + 2 * γ / posX w ^ 3 - 2 * (ε * a) * posX w * posY w ^ 2)
        (-2 * posY w + 2 * γ / posY w ^ 3 - 2 * (ε * a) * posX w ^ 2 * posY w) := by
      filter_upwards [isOpen_barrierFreeDomain.mem_nhds hz] with w hw
      exact symplecticForm_hamiltonianVectorField_ttwHamiltonian γ (ε * a) hw
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hpx : posX z ≠ 0 := hz.1
    have hpy : posY z ≠ 0 := hz.2
    have hpx_at : ContDiffAt ℝ (⊤ : ℕ∞) posX z :=
      ((EuclideanSpace.proj (0 : Fin 2)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)))).contDiff.contDiffAt
    have hpy_at : ContDiffAt ℝ (⊤ : ℕ∞) posY z :=
      ((EuclideanSpace.proj (1 : Fin 2)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)))).contDiff.contDiffAt
    have hmx_at : ContDiffAt ℝ (⊤ : ℕ∞) momX z :=
      ((EuclideanSpace.proj (0 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)))).contDiff.contDiffAt
    have hmy_at : ContDiffAt ℝ (⊤ : ℕ∞) momY z :=
      ((EuclideanSpace.proj (1 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)))).contDiff.contDiffAt
    have hfx : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦
        -2 * posX w + 2 * γ / posX w ^ 3 - 2 * (ε * a) * posX w * posY w ^ 2) z :=
      (((contDiffAt_const.mul hpx_at).add
        (contDiffAt_const.div (hpx_at.pow 3) (pow_ne_zero 3 hpx))).sub
        (((contDiffAt_const.mul hpx_at).mul (hpy_at.pow 2))))
    have hfy : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦
        -2 * posY w + 2 * γ / posY w ^ 3 - 2 * (ε * a) * posX w ^ 2 * posY w) z :=
      (((contDiffAt_const.mul hpy_at).add
        (contDiffAt_const.div (hpy_at.pow 3) (pow_ne_zero 3 hpy))).sub
        (((contDiffAt_const.mul (hpx_at.pow 2)).mul hpy_at)))
    have hlin : ∀ a b : ℝ, a • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        b • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = !₂[a, b] := fun a b ↦ by
      ext i; fin_cases i <;> simp
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ !₂[momX w, momY w]) z := by
      have heq : (fun w ↦ !₂[momX w, momY w]) =
          fun w ↦ momX w • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
            momY w • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) :=
        funext fun w ↦ (hlin (momX w) (momY w)).symm
      rw [heq]
      exact (hmx_at.smul contDiffAt_const).add (hmy_at.smul contDiffAt_const)
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ !₂[
        -2 * posX w + 2 * γ / posX w ^ 3 - 2 * (ε * a) * posX w * posY w ^ 2,
        -2 * posY w + 2 * γ / posY w ^ 3 - 2 * (ε * a) * posX w ^ 2 * posY w]) z := by
      have heq : (fun w ↦ !₂[
          -2 * posX w + 2 * γ / posX w ^ 3 - 2 * (ε * a) * posX w * posY w ^ 2,
          -2 * posY w + 2 * γ / posY w ^ 3 - 2 * (ε * a) * posX w ^ 2 * posY w]) =
          fun w ↦ (-2 * posX w + 2 * γ / posX w ^ 3 - 2 * (ε * a) * posX w * posY w ^ 2) •
              (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
            (-2 * posY w + 2 * γ / posY w ^ 3 - 2 * (ε * a) * posX w ^ 2 * posY w) •
              (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) :=
        funext fun w ↦ (hlin _ _).symm
      rw [heq]
      exact (hfx.smul contDiffAt_const).add (hfy.smul contDiffAt_const)
    exact h1.prodMk h2
  have hΓ_cont : Continuous (Γε ε) :=
    Differentiable.continuous fun t ↦ (hΓ_deriv t).differentiableAt
  let K_arc : Set PhaseSpace := (Γε ε) '' Set.Icc (0 : ℝ) (Tε ε + 1)
  have hK_arc : IsCompact K_arc := isCompact_Icc.image hΓ_cont
  have hU_open : IsOpen (quadrant σ₁ σ₂ ∩ V) := (isOpen_quadrant σ₁ σ₂).inter hV
  have hK_sub_U : K_arc ⊆ quadrant σ₁ σ₂ ∩ V := by
    rintro _ ⟨t, _, rfl⟩
    exact ⟨hquad t, hΓ_V t⟩
  obtain ⟨XCut, L, hvL, U₀, hU₀_open, hK_sub_U₀, hU₀_sub_U, hCut_eq, hFlow_smooth⟩ :=
    exists_compact_cutoff_flow hU_open hK_arc hK_sub_U
      (hX_smooth.mono (Set.inter_subset_left.trans quadrant_subset_barrierFreeDomain))
  have hΓ_in_K : ∀ s : ℝ, Γε ε s ∈ K_arc := by
    intro s
    let k : ℤ := ⌊s / Tε ε⌋
    let r : ℝ := s - (k : ℝ) * Tε ε
    have hr0 : 0 ≤ r := by
      have hk := Int.floor_le (s / Tε ε)
      have hmul : (k : ℝ) * Tε ε ≤ s := (le_div_iff₀ hT).mp hk
      dsimp [r]; linarith
    have hr1 : r ≤ Tε ε := by
      have hk := Int.lt_floor_add_one (s / Tε ε)
      have hmul : s < ((k : ℝ) + 1) * Tε ε := (div_lt_iff₀ hT).mp hk
      dsimp [r]; linarith
    have hper_eq : Γε ε r = Γε ε s := by
      have heq : s = r + (k : ℝ) * Tε ε := by dsimp [r]; ring
      rw [heq]
      simpa [add_comm] using (hper.int_mul k r).symm
    exact ⟨r, ⟨hr0, by linarith⟩, hper_eq⟩
  have hΓ_flow : ∀ t ∈ Set.Icc (0 : ℝ) (Tε ε + 1),
      ODE.globalSolution XCut hvL (Γε ε 0) t = Γε ε t := by
    intro t ht
    have hIC : IsIntegralCurveOn (Γε ε) (fun _ y ↦ XCut y) (Set.Icc (0 : ℝ) (Tε ε + 1)) := by
      intro s hs
      have hs_mem : Γε ε s ∈ U₀ := hK_sub_U₀ ⟨s, hs, rfl⟩
      dsimp only
      rw [hCut_eq (Γε ε s) hs_mem]
      exact (hΓ_deriv s).hasDerivWithinAt
    have hfl := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hvL hIC
      (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)
    simpa [TauCeti.flowOfLipschitz_apply] using hfl.symm
  have hψ0_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ψε ε 0 p.1 p.2) (Ur ×ˢ Uα) := by
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ ((0 : ℝ), p.1, p.2)) (Ur ×ˢ Uα) :=
      continuousOn_const.prodMk (continuousOn_fst.prodMk continuousOn_snd)
    refine (hψ_diff.continuousOn).comp hmap ?_
    rintro p ⟨hp1, hp2⟩
    exact ⟨h0θ, hp1, hp2⟩
  let S_dom : Set (ℝ × ℝ) := W₀ ∩ (Ur ×ˢ Uα)
  have hS_open : IsOpen S_dom := hW₀.inter (hUr.prod hUα)
  have hp₀_S : (rε ε, αε ε) ∈ S_dom := ⟨hp₀, hr_mem, hα_mem⟩
  have htube : ∀ t ∈ Set.Icc (0 : ℝ) (Tε ε + 1),
      ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ ODE.globalSolution XCut hvL (ψε ε 0 q.1.1 q.1.2) q.2)
        ((rε ε, αε ε), t) ∧
      ODE.globalSolution XCut hvL (ψε ε 0 (rε ε) (αε ε)) t ∈ U₀ := by
    intro t ht
    refine ⟨?_, ?_⟩
    · have h1 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ (ψε ε 0 q.1.1 q.1.2, q.2))
          ((rε ε, αε ε), t) :=
        ((hψ0_cont.continuousAt ((hUr.prod hUα).mem_nhds ⟨hr_mem, hα_mem⟩)).comp
          continuousAt_fst).prodMk continuousAt_snd
      exact (hFlow_smooth.continuous.continuousAt).comp h1
    · rw [← hΓ0, hΓ_flow t ht]
      exact hK_sub_U₀ ⟨t, ht, rfl⟩
  have htube_open : IsOpen {q : (ℝ × ℝ) × ℝ |
      q.1 ∈ S_dom ∧ ODE.globalSolution XCut hvL (ψε ε 0 q.1.1 q.1.2) q.2 ∈ U₀} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨p, t⟩ ⟨hpS, hflU⟩
    have hcont : ContinuousAt
        (fun q : (ℝ × ℝ) × ℝ ↦ ODE.globalSolution XCut hvL (ψε ε 0 q.1.1 q.1.2) q.2) (p, t) := by
      have h1 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ (ψε ε 0 q.1.1 q.1.2, q.2)) (p, t) :=
        ((hψ0_cont.continuousAt ((hUr.prod hUα).mem_nhds hpS.2)).comp continuousAt_fst).prodMk
          continuousAt_snd
      exact hFlow_smooth.continuous.continuousAt.comp h1
    exact Filter.inter_mem ((hS_open.preimage continuous_fst).mem_nhds hpS)
      (hcont.preimage_mem_nhds (hU₀_open.mem_nhds hflU))
  obtain ⟨W_tube, V_tube, hW_tube, _, hp₀_tube, hI_tube, hsub_tube⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc htube_open
      (by
        rintro ⟨p, t⟩ ⟨hp, ht⟩
        dsimp only [Set.mem_singleton_iff] at hp
        subst hp
        exact ⟨hp₀_S, (htube t ht).2⟩)
  let W₁ : Set (ℝ × ℝ) := S_dom ∩ W_tube
  have hW₁_open : IsOpen W₁ := hS_open.inter hW_tube
  have hp₀_W₁ : (rε ε, αε ε) ∈ W₁ := ⟨hp₀_S, hp₀_tube rfl⟩
  have hP_diff₁ : DifferentiableOn ℝ (Pε ε) W₁ :=
    hP_diff.mono (Set.inter_subset_left.trans Set.inter_subset_left)
  have hdep0 : ¬ LinearIndependent ℝ ![fderiv ℝ H (Γε ε 0), fderiv ℝ C (Γε ε 0)] := by
    rw [hΓ0]
    refine poincare_nonintegrability_criterion hUθ hUr hUα h0θ hr_mem hα_mem
      hψ_diff (fun θ hθ r hr α hα ↦ (hψ_quad_H θ hθ r hr α hα).2)
      (by rwa [← hΓ0]) hψ_indep hW₁_open hp₀_W₁ hP_diff₁ hP_fix hP_mult hV hH_diff
      (fun p hp ↦ ?_) hC
    obtain ⟨τ, _, η, hτ, hτ_le, _, _, _, hη0, hητ, hη_cc⟩ := hP_orbit p hp.1.1
    refine ⟨τ, η, hτ, hη0, hητ, ?_, fun t ht ↦ (hη_cc t ht).2.2⟩
    let γ_cut : ℝ → PhaseSpace := fun t ↦ ODE.globalSolution XCut hvL (ψε ε 0 p.1 p.2) t
    have hγ_cut_U₀ : ∀ t ∈ Set.Icc (0 : ℝ) τ, γ_cut t ∈ U₀ := fun t ht ↦
      (hsub_tube (Set.mk_mem_prod hp.2 (hI_tube ⟨ht.1, ht.2.trans hτ_le⟩))).2
    have hη_cont : ContinuousOn η (Set.Icc (0 : ℝ) τ) := fun t ht ↦
      (hη_cc t ht).2.2.continuousAt.continuousWithinAt
    have hγ_cont : Continuous γ_cut :=
      hFlow_smooth.continuous.comp (continuous_const.prodMk continuous_id)
    let K_pair : Set PhaseSpace := η '' Set.Icc (0 : ℝ) τ ∪ γ_cut '' Set.Icc (0 : ℝ) τ
    have hK_pair : IsCompact K_pair :=
      (isCompact_Icc.image_of_continuousOn hη_cont).union (isCompact_Icc.image hγ_cont)
    have hK_pair_sub : K_pair ⊆ quadrant σ₁ σ₂ := by
      rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact (hη_cc t ht).2.1
      · exact (hU₀_sub_U (hγ_cut_U₀ t ht)).1
    obtain ⟨XQuad, Lq, hvLq, Uq, _, hK_sub_Uq, _, hQuad_eq, _⟩ :=
      exists_compact_cutoff_flow (isOpen_quadrant σ₁ σ₂) hK_pair hK_pair_sub
        (hX_smooth.mono quadrant_subset_barrierFreeDomain)
    have hIC_η : IsIntegralCurveOn η (fun _ y ↦ XQuad y) (Set.Icc (0 : ℝ) τ) := by
      intro t ht
      dsimp only
      rw [hQuad_eq (η t) (hK_sub_Uq (Or.inl ⟨t, ht, rfl⟩))]
      exact (hη_cc t ht).2.2.hasDerivWithinAt
    have hIC_γ : IsIntegralCurveOn γ_cut (fun _ y ↦ XQuad y) (Set.Icc (0 : ℝ) τ) := by
      intro t ht
      dsimp only
      rw [hQuad_eq (γ_cut t) (hK_sub_Uq (Or.inr ⟨t, ht, rfl⟩)),
        ← hCut_eq (γ_cut t) (hγ_cut_U₀ t ht)]
      exact (ODE.hasDerivAt_globalSolution XCut hvL (ψε ε 0 p.1 p.2) t).hasDerivWithinAt
    intro t ht
    have heq1 := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hvLq hIC_η
      (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)
    have heq2 := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hvLq hIC_γ
      (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)
    have hγ0 : γ_cut 0 = ψε ε 0 p.1 p.2 := ODE.globalSolution_zero XCut hvL _
    have hη_eq_γ : η t = γ_cut t := by
      have h1 : η t = TauCeti.flowOfLipschitz XQuad hvLq t (ψε ε 0 p.1 p.2) := by
        simpa [hη0] using heq1
      have h2 : γ_cut t = TauCeti.flowOfLipschitz XQuad hvLq t (ψε ε 0 p.1 p.2) := by
        simpa [hγ0] using heq2
      exact h1.trans h2.symm
    rw [hη_eq_γ]
    exact (hU₀_sub_U (hγ_cut_U₀ t ht)).2
  have hH_int : IsC1FirstIntegralOn X H U₀ := by
    refine ⟨((contDiffOn_ttwHamiltonian γ (ε * a)).of_le (by simp)).mono
      (hU₀_sub_U.trans (Set.inter_subset_left.trans quadrant_subset_barrierFreeDomain)), ?_⟩
    intro z _
    exact symplecticForm.fderiv_apply_hamiltonianVectorField H z
  have hC_int : IsC1FirstIntegralOn X C U₀ :=
    ⟨hC.1.mono (hU₀_sub_U.trans Set.inter_subset_right),
      fun z hz ↦ hC.2 z (hU₀_sub_U hz).2⟩
  intro t
  exact not_linearIndependent_fderiv_along_flow hU₀_open hCut_eq hFlow_smooth hH_int hC_int
    (fun s ↦ hK_sub_U₀ (hΓ_in_K s)) hΓ_deriv hdep0 t

/-- Joint non-vacuity benchmark instantiation of `proposition_1` at the Appendix B parameters
$(\gamma, a, h, \sigma_1, \sigma_2) = (1, 1, 6, 1, 1)$: confirms that all standing hypotheses
of `proposition_1` hold simultaneously on the intended domain (with $4\sqrt{1} = 4 < 6$) and
yields the persistent phase-locked periodic orbit family with no unit characteristic multiplier
and no independent $C^1$ first integral on any neighborhood of $\Gamma_\varepsilon(6)$. -/
theorem proposition_1_appendixB_benchmark :
    ∃ (ε₀ : ℝ) (Tε : ℝ → ℝ) (Γε : ℝ → ℝ → PhaseSpace)
      (Pε : ℝ → ℝ × ℝ → ℝ × ℝ) (rε αε : ℝ → ℝ),
      0 < ε₀ ∧
      (∀ ε, 0 < |ε| → |ε| < ε₀ →
        let H := ttwHamiltonian 1 ε
        let X := symplecticForm.hamiltonianVectorField H
        0 < Tε ε ∧
        (∀ t, Γε ε t ∈ quadrant 1 1) ∧
        (∀ t, H (Γε ε t) = 6) ∧
        (∀ t, HasDerivAt (Γε ε) (X (Γε ε t)) t) ∧
        Function.Periodic (Γε ε) (Tε ε) ∧
        Pε ε (rε ε, αε ε) = (rε ε, αε ε) ∧
        (fderiv ℝ (Pε ε) (rε ε, αε ε) - ContinuousLinearMap.id ℝ (ℝ × ℝ)).det ≠ 0 ∧
        (∀ (V : Set PhaseSpace) (C : PhaseSpace → ℝ),
          IsOpen V → (∀ t, Γε ε t ∈ V) → IsC1FirstIntegralOn X C V →
          ∀ t, ¬ LinearIndependent ℝ ![fderiv ℝ H (Γε ε t), fderiv ℝ C (Γε ε t)])) ∧
      Tendsto rε (nhds 0) (nhds 3) ∧
      Tendsto αε (nhds 0) (nhds 0) ∧
      Tendsto Tε (nhds 0) (nhds (Real.pi / Real.sqrt 2)) := by
  have hh : 4 * Real.sqrt 1 < (6 : ℝ) := by norm_num
  obtain ⟨ε₀, Tε, Γε, _, _, Pε, rε, αε, hε₀, horb, hr_lim, hα_lim, hT_lim, _⟩ :=
    proposition_1 (γ := 1) (a := 1) (h := 6) (σ₁ := 1) (σ₂ := 1)
      zero_lt_one one_ne_zero hh (by norm_num) (by norm_num)
  refine ⟨ε₀, Tε, Γε, Pε, rε, αε, hε₀, fun ε hε_pos hε_lt ↦ ?_,
    by norm_num at hr_lim; exact hr_lim, hα_lim, hT_lim⟩
  obtain ⟨hT, hquad, hH_eq, hΓ_deriv, hper, _, hP_fix, hP_mult, _, hnonint⟩ :=
    horb ε hε_pos hε_lt
  rw [mul_one] at hH_eq hΓ_deriv hnonint
  exact ⟨hT, hquad, hH_eq, hΓ_deriv, hper, hP_fix, hP_mult, hnonint⟩

end Papers.arxiv_2606_22322
