module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "Formalization of the Galerkin
   Construction for the Two-Dimensional Navier--Stokes Equations in Lean", arXiv:2609.33033,
   https://arxiv.org/abs/2609.33033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.ODE.ExistUnique

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite-Dimensional Variational Galerkin ODE Theory

This module develops the abstract finite-dimensional variational ODE theory underlying the
spectral Galerkin construction for the two-dimensional Navier--Stokes equations on bounded domains.

Given a finite-dimensional real Hilbert space `W` equipped with bounded multilinear diffusion and
convection forms `a : W →L[ℝ] W →L[ℝ] ℝ` and `b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ`, together with a
time-dependent forcing functional `ℱ : ℝ → StrongDual ℝ W`, Fréchet--Riesz representation defines
the variational vector field `variationalRHS a b ℱ t u : W` characterized by
`⟪variationalRHS a b ℱ t u, v⟫_ℝ = - a u v - b u u v + ℱ t v`.

We establish in Lean with standard Lean axioms:
- Local Picard--Lindelöf existence on `[tmin, tmax]` for individual initial data and uniformly
  across closed balls of initial data;
- The exact energy identity when `b` is skew-symmetric in its last two arguments, in both set
  integral and interval integral formulations;
- The a priori work-absorption estimate absorbing half of the diffusion dissipation;
- Global continuation across any compact horizon `[tmin, tmax]` from nonnegativity of `a`,
  skew-symmetry of `b`, and an integrable work control `g`;
- Operator-norm and squared-norm bounds for the dual time-derivative functional composed with a
  continuous linear test map `Q : V →L[ℝ] W`, together with the test-pairing derivative identity;
- Uniqueness of variational solutions on compact intervals, restriction to subintervals, and
  scalar time-test integration by parts for `C¹` test functions vanishing at `tmax`.

## Main declarations

* `Papers.arxiv_2609_33033.variationalRHS`: Riesz representative of `-a(u, ·) - b(u, u, ·) + ℱ(t)`
  in `W`.
* `Papers.arxiv_2609_33033.IsVariationalSolution`: continuous trajectories satisfying the
  within-interval variational ODE on `[tmin, tmax]`.
* `Papers.arxiv_2609_33033.variationalDualDeriv`: dual derivative functional on a test space `V`
  induced by composing `-a(u(t), ·) - b(u(t), u(t), ·) + ℱ(t)` with `Q : V →L[ℝ] W`.
* `Papers.arxiv_2609_33033.exists_variationalSolution_local`: local Picard--Lindelöf existence
  around a single initial state `u₀`.
* `Papers.arxiv_2609_33033.exists_variationalSolution_local_ball`: uniform local Picard--Lindelöf
  existence across `{x : W | ‖x‖ ≤ R₀}`.
* `Papers.arxiv_2609_33033.variationalSolution_energy_identity`: exact energy balance on
  `Set.Icc t₀ T` under skew-symmetry of `b`.
* `Papers.arxiv_2609_33033.variationalSolution_energy_identity_intervalIntegral`: interval
  integral form of the exact energy balance on `t₀..T`.
* `Papers.arxiv_2609_33033.variationalSolution_apriori_estimate`: work-absorption energy bound.
* `Papers.arxiv_2609_33033.exists_variationalSolution_global`: full-interval continuation and
  uniform `R₀` norm bound on `[tmin, tmax]`.
* `Papers.arxiv_2609_33033.norm_variationalDualDeriv_le` and
  `Papers.arxiv_2609_33033.norm_variationalDualDeriv_sq_le`: dual norm and squared dual norm
  estimates for `variationalDualDeriv`.
* `Papers.arxiv_2609_33033.hasDerivWithinAt_inner_map_variationalSolution`: time derivative of
  test pairings `t ↦ ⟪u t, Q φ⟫_ℝ`.
* `Papers.arxiv_2609_33033.variationalSolution_unique_on_Icc` and
  `Papers.arxiv_2609_33033.IsVariationalSolution.mono_right`: uniqueness and horizon restriction.
* `Papers.arxiv_2609_33033.variationalSolution_time_test_ibp`: scalar time-test integration by
  parts for `C¹` temporal multipliers vanishing at `tmax`.

## Source correspondence

* `eq:variational-rhs` (`main.tex`, lines 1380--1386): `variationalRHS`, `inner_variationalRHS`,
  `inner_right_variationalRHS`, `IsVariationalSolution`.
* `thm:variational-finite-dimensional`, `eq:variational-energy`, `eq:variational-apriori`,
  `eq:variational-dual-derivative`, `eq:variational-dual-square` (`main.tex`, lines 1388--1510):
  `exists_variationalSolution_local`, `exists_variationalSolution_local_ball`,
  `variationalSolution_energy_identity`, `variationalSolution_energy_identity_intervalIntegral`,
  `variationalSolution_apriori_estimate`, `exists_variationalSolution_global`,
  `exists_variationalSolution_global_with_energy`, `variationalDualDeriv`,
  `norm_variationalDualDeriv_le`, `norm_variationalDualDeriv_sq_le`,
  `hasDerivWithinAt_inner_map_variationalSolution`.
* Horizon uniqueness and restriction (`main.tex`, lines 1501--1504 and 1908--1912):
  `variationalSolution_unique_on_Icc`, `IsVariationalSolution.mono`,
  `IsVariationalSolution.mono_right`, `variationalSolution_eq_on_subinterval`.
* Time-tested Galerkin identity (`main.tex`, lines 1790--1794 and 2030--2034):
  `variationalSolution_time_test_ibp`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Metric Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_33033

section VariationalDefs

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Riesz representative in a finite-dimensional real Hilbert space `W` of the variational
functional `v ↦ -a(u, v) - b(u, u, v) + ℱ(t)(v)` associated with bounded bilinear diffusion `a`,
bounded trilinear convection `b`, and forcing path `ℱ`. -/
noncomputable def variationalRHS
    (a : W →L[ℝ] W →L[ℝ] ℝ)
    (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (ℱ : ℝ → StrongDual ℝ W)
    (t : ℝ) (u : W) : W :=
  let _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  (InnerProductSpace.toDual ℝ W).symm (-a u - b u u + ℱ t)

/-- Definitional unfolding of `variationalRHS`. -/
theorem variationalRHS_def
    (a : W →L[ℝ] W →L[ℝ] ℝ)
    (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (ℱ : ℝ → StrongDual ℝ W)
    (t : ℝ) (u : W) :
    variationalRHS a b ℱ t u =
      (let _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
       (InnerProductSpace.toDual ℝ W).symm (-a u - b u u + ℱ t)) := by
  rfl

/-- Riesz representation identity pairing `variationalRHS a b ℱ t u` on the left with `v`. -/
@[simp, grind =]
theorem inner_variationalRHS
    (a : W →L[ℝ] W →L[ℝ] ℝ)
    (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (ℱ : ℝ → StrongDual ℝ W)
    (t : ℝ) (u v : W) :
    ⟪variationalRHS a b ℱ t u, v⟫_ℝ = -a u v - b u u v + ℱ t v := by
  let _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  rw [variationalRHS, InnerProductSpace.toDual_symm_apply]
  rfl

/-- Riesz representation identity pairing `variationalRHS a b ℱ t u` on the right with `v`. -/
theorem inner_right_variationalRHS
    (a : W →L[ℝ] W →L[ℝ] ℝ)
    (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (ℱ : ℝ → StrongDual ℝ W)
    (t : ℝ) (u v : W) :
    ⟪v, variationalRHS a b ℱ t u⟫_ℝ = -a u v - b u u v + ℱ t v := by
  rw [real_inner_comm, inner_variationalRHS]

/-- Norm identity identifying `‖variationalRHS a b ℱ t u‖` with the dual norm of
`-a u - b u u + ℱ t`. -/
theorem norm_variationalRHS
    (a : W →L[ℝ] W →L[ℝ] ℝ)
    (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (ℱ : ℝ → StrongDual ℝ W)
    (t : ℝ) (u : W) :
    ‖variationalRHS a b ℱ t u‖ = ‖-a u - b u u + ℱ t‖ := by
  let _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  exact LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ W).symm (-a u - b u u + ℱ t)

/-- Norm difference identity for `variationalRHS` at a fixed time `t`. -/
private lemma norm_variationalRHS_sub
    (a : W →L[ℝ] W →L[ℝ] ℝ)
    (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (ℱ : ℝ → StrongDual ℝ W)
    (t : ℝ) (u v : W) :
    ‖variationalRHS a b ℱ t u - variationalRHS a b ℱ t v‖ =
      ‖-(a (u - v)) - (b (u - v) u + b v (u - v))‖ := by
  let _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  rw [variationalRHS, variationalRHS, ← map_sub, LinearIsometryEquiv.norm_map]
  congr 1
  ext w
  simp only [add_apply, sub_apply, neg_apply, map_sub]
  ring

/-- Local Lipschitz bound for `variationalRHS a b ℱ t` on any closed ball `closedBall x₀ a_rad`
under a bilinear norm estimate `‖b u v‖ ≤ C_b * ‖u‖ * ‖v‖` with `0 ≤ C_b`. -/
private lemma lipschitzOnWith_variationalRHS_closedBall
    (a : W →L[ℝ] W →L[ℝ] ℝ)
    (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (ℱ : ℝ → StrongDual ℝ W)
    {C_b : ℝ} (hC_b : 0 ≤ C_b)
    (hb : ∀ u v : W, ‖b u v‖ ≤ C_b * ‖u‖ * ‖v‖)
    (x₀ : W) {a_rad : ℝ} (ha_rad : 0 ≤ a_rad) (t : ℝ) :
    LipschitzOnWith (NNReal.mk (‖a‖ + 2 * C_b * (‖x₀‖ + a_rad)) (by positivity))
      (variationalRHS a b ℱ t) (closedBall x₀ a_rad) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  rw [NNReal.coe_mk, dist_eq_norm, dist_eq_norm, norm_variationalRHS_sub]
  have hu_norm : ‖u‖ ≤ ‖x₀‖ + a_rad := by
    calc ‖u‖ ≤ ‖x₀‖ + ‖u - x₀‖ := norm_le_insert' u x₀
      _ ≤ ‖x₀‖ + a_rad := by gcongr; exact mem_closedBall_iff_norm.mp hu
  have hv_norm : ‖v‖ ≤ ‖x₀‖ + a_rad := by
    calc ‖v‖ ≤ ‖x₀‖ + ‖v - x₀‖ := norm_le_insert' v x₀
      _ ≤ ‖x₀‖ + a_rad := by gcongr; exact mem_closedBall_iff_norm.mp hv
  calc
    ‖-(a (u - v)) - (b (u - v) u + b v (u - v))‖
      ≤ ‖-(a (u - v))‖ + ‖b (u - v) u + b v (u - v)‖ := norm_sub_le _ _
    _ ≤ ‖a (u - v)‖ + (‖b (u - v) u‖ + ‖b v (u - v)‖) := by
      rw [norm_neg]
      gcongr
      exact norm_add_le _ _
    _ ≤ ‖a‖ * ‖u - v‖ + (C_b * ‖u - v‖ * ‖u‖ + C_b * ‖v‖ * ‖u - v‖) := by
      gcongr
      · exact a.le_opNorm (u - v)
      · exact hb (u - v) u
      · exact hb v (u - v)
    _ ≤ ‖a‖ * ‖u - v‖ +
        (C_b * ‖u - v‖ * (‖x₀‖ + a_rad) + C_b * (‖x₀‖ + a_rad) * ‖u - v‖) := by
      gcongr
    _ = (‖a‖ + 2 * C_b * (‖x₀‖ + a_rad)) * ‖u - v‖ := by ring

/-- Continuity in time of `t ↦ variationalRHS a b ℱ t x` on a set `s` whenever `ℱ` is continuous
on `s`. -/
private lemma continuousOn_variationalRHS_time
    (a : W →L[ℝ] W →L[ℝ] ℝ)
    (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    {ℱ : ℝ → StrongDual ℝ W} {s : Set ℝ}
    (hℱ : ContinuousOn ℱ s) (x : W) :
    ContinuousOn (fun t ↦ variationalRHS a b ℱ t x) s := by
  let _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have h1 : ContinuousOn (fun t ↦ -a x - b x x + ℱ t) s :=
    continuousOn_const.add hℱ
  exact (InnerProductSpace.toDual ℝ W).symm.continuous.comp_continuousOn h1

/-- A curve `u : ℝ → W` is a variational Galerkin solution on `[tmin, tmax]` if it is continuous
on `[tmin, tmax]` and satisfies `HasDerivWithinAt u (variationalRHS a b ℱ t (u t)) [tmin, tmax] t`
at every `t ∈ [tmin, tmax]`. -/
def IsVariationalSolution
    (a : W →L[ℝ] W →L[ℝ] ℝ)
    (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (ℱ : ℝ → StrongDual ℝ W)
    (tmin tmax : ℝ) (u : ℝ → W) : Prop :=
  ContinuousOn u (Icc tmin tmax) ∧
    ∀ t ∈ Icc tmin tmax, HasDerivWithinAt u (variationalRHS a b ℱ t (u t)) (Icc tmin tmax) t

/-- Definitional unfolding of `IsVariationalSolution`. -/
theorem isVariationalSolution_def
    (a : W →L[ℝ] W →L[ℝ] ℝ)
    (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (ℱ : ℝ → StrongDual ℝ W)
    (tmin tmax : ℝ) (u : ℝ → W) :
    IsVariationalSolution a b ℱ tmin tmax u =
      (ContinuousOn u (Icc tmin tmax) ∧
        ∀ t ∈ Icc tmin tmax,
          HasDerivWithinAt u (variationalRHS a b ℱ t (u t)) (Icc tmin tmax) t) := by
  rfl

@[simp, grind =]
theorem isVariationalSolution_iff
    (a : W →L[ℝ] W →L[ℝ] ℝ)
    (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (ℱ : ℝ → StrongDual ℝ W)
    (tmin tmax : ℝ) (u : ℝ → W) :
    IsVariationalSolution a b ℱ tmin tmax u ↔
      ContinuousOn u (Icc tmin tmax) ∧
        ∀ t ∈ Icc tmin tmax,
          HasDerivWithinAt u (variationalRHS a b ℱ t (u t)) (Icc tmin tmax) t := by
  rfl

/-- Restricting a variational solution from `[tmin, tmax]` to any subinterval `[t₁, t₂]` with
`tmin ≤ t₁` and `t₂ ≤ tmax` yields a variational solution on `[t₁, t₂]`. -/
theorem IsVariationalSolution.mono
    {a : W →L[ℝ] W →L[ℝ] ℝ}
    {b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ}
    {ℱ : ℝ → StrongDual ℝ W}
    {tmin tmax t₁ t₂ : ℝ} {u : ℝ → W}
    (hu : IsVariationalSolution a b ℱ tmin tmax u)
    (ht₁ : tmin ≤ t₁) (ht₂ : t₂ ≤ tmax) :
    IsVariationalSolution a b ℱ t₁ t₂ u := by
  have hsub : Icc t₁ t₂ ⊆ Icc tmin tmax := Icc_subset_Icc ht₁ ht₂
  exact ⟨hu.1.mono hsub, fun t ht ↦ (hu.2 t (hsub ht)).mono hsub⟩

/-- Restricting the right horizon of a variational solution from `[tmin, tmax]` to `[tmin, t₁]`
with `t₁ ≤ tmax` preserves `IsVariationalSolution`. -/
theorem IsVariationalSolution.mono_right
    {a : W →L[ℝ] W →L[ℝ] ℝ}
    {b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ}
    {ℱ : ℝ → StrongDual ℝ W}
    {tmin tmax t₁ : ℝ} {u : ℝ → W}
    (hu : IsVariationalSolution a b ℱ tmin tmax u)
    (ht₁ : t₁ ≤ tmax) :
    IsVariationalSolution a b ℱ tmin t₁ u :=
  hu.mono le_rfl ht₁

end VariationalDefs

section LocalExistence

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Every constant map is a variational solution on a degenerate singleton interval `[t₀, t₀]`. -/
private lemma isVariationalSolution_const_self
    (a : W →L[ℝ] W →L[ℝ] ℝ)
    (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (ℱ : ℝ → StrongDual ℝ W)
    (t₀ : ℝ) (x : W) :
    IsVariationalSolution a b ℱ t₀ t₀ (fun _ ↦ x) := by
  refine ⟨continuousOn_const, fun t ht ↦ ?_⟩
  have ht_eq : t = t₀ := le_antisymm ht.2 ht.1
  subst ht_eq
  rw [Icc_self, ← hasDerivWithinAt_sdiff_singleton, sdiff_self, hasDerivWithinAt_iff_tendsto]
  simp

/-- Uniform-ball local Picard--Lindelöf existence for the finite-dimensional variational ODE:
if `‖b u v‖ ≤ C_b * ‖u‖ * ‖v‖`, `ℱ` is continuous and bounded by `M` on `[tmin, tmax]`, `‖x‖ ≤ R₀`,
`0 ≤ ρ`, and `(‖a‖ * (R₀ + ρ) + C_b * (R₀ + ρ) ^ 2 + M) * max (tmax - t₀) (t₀ - tmin) ≤ ρ`, then
there exists a variational solution `u` on `[tmin, tmax]` with `u t₀ = x` remaining within distance
`ρ` of `x` throughout `[tmin, tmax]`. -/
theorem exists_variationalSolution_local_ball
    (a : W →L[ℝ] W →L[ℝ] ℝ)
    (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (ℱ : ℝ → StrongDual ℝ W)
    {C_b M R₀ ρ tmin tmax t₀ : ℝ} {x : W}
    (hb : ∀ u v : W, ‖b u v‖ ≤ C_b * ‖u‖ * ‖v‖)
    (hℱ_cont : ContinuousOn ℱ (Icc tmin tmax))
    (hℱ_bound : ∀ t ∈ Icc tmin tmax, ‖ℱ t‖ ≤ M)
    (ht₀ : t₀ ∈ Icc tmin tmax)
    (hρ : 0 ≤ ρ)
    (hx : ‖x‖ ≤ R₀)
    (htime : (‖a‖ * (R₀ + ρ) + C_b * (R₀ + ρ) ^ 2 + M) * max (tmax - t₀) (t₀ - tmin) ≤ ρ) :
    ∃ u : ℝ → W, u t₀ = x ∧ IsVariationalSolution a b ℱ tmin tmax u ∧
      ∀ t ∈ Icc tmin tmax, ‖u t - x‖ ≤ ρ := by
  let _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have hR₀ : 0 ≤ R₀ := (norm_nonneg x).trans hx
  have hM : 0 ≤ M := (norm_nonneg (ℱ t₀)).trans (hℱ_bound t₀ ht₀)
  rcases subsingleton_or_nontrivial W with hsub | hnon
  · refine ⟨fun _ ↦ 0, Subsingleton.elim _ _, ⟨continuousOn_const, fun t _ ↦ ?_⟩, fun t _ ↦ ?_⟩
    · have hzero : variationalRHS a b ℱ t (0 : W) = 0 := Subsingleton.elim _ _
      rw [hzero]
      exact hasDerivWithinAt_const t (Icc tmin tmax) 0
    · simpa [Subsingleton.elim x 0] using hρ
  · have hC_b : 0 ≤ C_b := by
      obtain ⟨w, hw⟩ := exists_ne (0 : W)
      have hw_pos : 0 < ‖w‖ * ‖w‖ := mul_pos (norm_pos_iff.mpr hw) (norm_pos_iff.mpr hw)
      have hbw : 0 ≤ C_b * (‖w‖ * ‖w‖) := by
        calc 0 ≤ ‖b w w‖ := norm_nonneg _
          _ ≤ C_b * ‖w‖ * ‖w‖ := hb w w
          _ = C_b * (‖w‖ * ‖w‖) := mul_assoc _ _ _
      exact nonneg_of_mul_nonneg_left hbw hw_pos
    by_cases heq : tmin = tmax
    · subst heq
      have ht₀_eq : t₀ = tmin := le_antisymm ht₀.2 ht₀.1
      subst ht₀_eq
      exact ⟨fun _ ↦ x, rfl, isVariationalSolution_const_self a b ℱ t₀ x, fun _ _ ↦ by simp [hρ]⟩
    · let L_val : ℝ := ‖a‖ * (R₀ + ρ) + C_b * (R₀ + ρ) ^ 2 + M
      have hL_nonneg : 0 ≤ L_val := by positivity
      let a_nn : ℝ≥0 := NNReal.mk (R₀ + ρ) (by positivity)
      let r_nn : ℝ≥0 := NNReal.mk R₀ hR₀
      let L_nn : ℝ≥0 := NNReal.mk L_val hL_nonneg
      let K_nn : ℝ≥0 := NNReal.mk (‖a‖ + 2 * C_b * (‖(0 : W)‖ + (R₀ + ρ))) (by positivity)
      have hpl : IsPicardLindelof (variationalRHS a b ℱ) ⟨t₀, ht₀⟩ (0 : W)
          a_nn r_nn L_nn K_nn := by
        refine
          { lipschitzOnWith := fun t _ ↦
              lipschitzOnWith_variationalRHS_closedBall a b ℱ hC_b hb 0 (by positivity) t
            continuousOn := fun y _ ↦ continuousOn_variationalRHS_time a b hℱ_cont y
            norm_le := fun t ht y hy ↦ ?_
            mul_max_le := ?_ }
        · have hy_norm : ‖y‖ ≤ R₀ + ρ := by
            rw [mem_closedBall_zero_iff] at hy
            exact hy
          rw [norm_variationalRHS]
          calc
            ‖-a y - b y y + ℱ t‖
              ≤ ‖-a y - b y y‖ + ‖ℱ t‖ := norm_add_le _ _
            _ ≤ ‖a y‖ + ‖b y y‖ + ‖ℱ t‖ := by
              gcongr
              calc ‖-a y - b y y‖ ≤ ‖-a y‖ + ‖b y y‖ := norm_sub_le _ _
                _ = ‖a y‖ + ‖b y y‖ := by rw [norm_neg]
            _ ≤ ‖a‖ * ‖y‖ + C_b * ‖y‖ * ‖y‖ + M := by
              gcongr
              · exact a.le_opNorm y
              · exact hb y y
              · exact hℱ_bound t ht
            _ ≤ ‖a‖ * (R₀ + ρ) + C_b * (R₀ + ρ) * (R₀ + ρ) + M := by gcongr
            _ = (L_nn : ℝ) := by
              change _ = L_val
              dsimp [L_val]
              ring
        · change L_val * max (tmax - t₀) (t₀ - tmin) ≤ (R₀ + ρ) - R₀
          linarith
      have hx_ball : x ∈ closedBall (0 : W) r_nn := by
        rw [mem_closedBall_zero_iff]
        exact hx
      obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl hx_ball
      refine ⟨α.compProj, ?_, ⟨α.continuous_compProj.continuousOn, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
      · rw [ODE.FunSpace.compProj_of_mem ht₀, ← hα, ODE.FunSpace.next_apply₀]
      · apply ODE.hasDerivWithinAt_picard_Icc ht₀ hpl.continuousOn_uncurry
          α.continuous_compProj.continuousOn
          (fun _ _ ↦ α.compProj_mem_closedBall hpl.mul_max_le) x ht |>.congr_of_mem _ ht
        intro t' ht'
        nth_rw 1 [← hα]
        rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
      · have hpic_t : α.compProj t = ODE.picard (variationalRHS a b ℱ) t₀ x α.compProj t := by
          nth_rw 1 [← hα]
          rw [ODE.FunSpace.compProj_of_mem ht, ODE.FunSpace.next_apply]
        rw [hpic_t, ODE.picard_apply, add_sub_cancel_left]
        calc
          ‖∫ τ in t₀..t, variationalRHS a b ℱ τ (α.compProj τ)‖
            ≤ L_val * |t - t₀| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
              have hτ_mem : τ ∈ Icc tmin tmax :=
                uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ ht) hτ
              exact hpl.norm_le τ hτ_mem (α.compProj τ)
                (α.compProj_mem_closedBall hpl.mul_max_le)
          _ ≤ L_val * max (tmax - t₀) (t₀ - tmin) := by
              gcongr
              exact abs_sub_le_max_sub ht.1 ht.2 t₀
          _ ≤ ρ := htime

/-- Pointwise local Picard--Lindelöf existence for the finite-dimensional variational ODE:
given `u₀ : W`, `R_ρ = ‖u₀‖ + ρ`, and `L_ρ = ‖a‖ * R_ρ + C_b * R_ρ ^ 2 + M`, if
`L_ρ * max (tmax - t₀) (t₀ - tmin) ≤ ρ`, then the initial-value problem `u(t₀) = u₀` has a
variational solution on `[tmin, tmax]` satisfying `‖u t - u₀‖ ≤ ρ` on `[tmin, tmax]`. -/
theorem exists_variationalSolution_local
    (a : W →L[ℝ] W →L[ℝ] ℝ)
    (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (ℱ : ℝ → StrongDual ℝ W)
    {C_b M ρ tmin tmax t₀ : ℝ} (u₀ : W)
    (hb : ∀ u v : W, ‖b u v‖ ≤ C_b * ‖u‖ * ‖v‖)
    (hℱ_cont : ContinuousOn ℱ (Icc tmin tmax))
    (hℱ_bound : ∀ t ∈ Icc tmin tmax, ‖ℱ t‖ ≤ M)
    (ht₀ : t₀ ∈ Icc tmin tmax)
    (hρ : 0 ≤ ρ)
    (htime :
      (‖a‖ * (‖u₀‖ + ρ) + C_b * (‖u₀‖ + ρ) ^ 2 + M) * max (tmax - t₀) (t₀ - tmin) ≤ ρ) :
    ∃ u : ℝ → W, u t₀ = u₀ ∧ IsVariationalSolution a b ℱ tmin tmax u ∧
      ∀ t ∈ Icc tmin tmax, ‖u t - u₀‖ ≤ ρ :=
  exists_variationalSolution_local_ball a b ℱ hb hℱ_cont hℱ_bound ht₀ hρ le_rfl htime

end LocalExistence

section SkewHelper

/-- Skew-symmetry of `b` in its last two arguments annihilates `b u w w`. -/
private lemma trilinear_diag_zero_of_skew
    {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    {b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ}
    (hb_skew : ∀ u v w : W, b u v w = -b u w v) (u w : W) :
    b u w w = 0 := by
  linarith [hb_skew u w w]

end SkewHelper

section EnergyAndContinuation

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Exact energy identity (interval-integral formulation) for a finite-dimensional variational
solution on `[t₀, T] ⊆ [tmin, tmax]` when `b` is skew-symmetric in its last two slots. -/
theorem variationalSolution_energy_identity_intervalIntegral
    {a : W →L[ℝ] W →L[ℝ] ℝ}
    {b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ}
    {ℱ : ℝ → StrongDual ℝ W}
    {tmin tmax t₀ T : ℝ} {u : ℝ → W}
    (hb_skew : ∀ u v w : W, b u v w = -b u w v)
    (hℱ_cont : ContinuousOn ℱ (Icc tmin tmax))
    (hu : IsVariationalSolution a b ℱ tmin tmax u)
    (ht₀ : t₀ ∈ Icc tmin tmax)
    (hT : T ∈ Icc t₀ tmax) :
    ‖u T‖ ^ 2 + 2 * (∫ t in t₀..T, a (u t) (u t)) =
      ‖u t₀‖ ^ 2 + 2 * (∫ t in t₀..T, ℱ t (u t)) := by
  have hsub : Icc t₀ T ⊆ Icc tmin tmax := Icc_subset_Icc ht₀.1 hT.2
  have hu_cont : ContinuousOn u (Icc t₀ T) := hu.1.mono hsub
  have hℱ_sub : ContinuousOn ℱ (Icc t₀ T) := hℱ_cont.mono hsub
  have ha_cont : ContinuousOn (fun t ↦ a (u t) (u t)) (Icc t₀ T) :=
    (a.continuous.comp_continuousOn hu_cont).clm_apply hu_cont
  have hF_cont : ContinuousOn (fun t ↦ ℱ t (u t)) (Icc t₀ T) :=
    hℱ_sub.clm_apply hu_cont
  have ha_int : IntervalIntegrable (fun t ↦ a (u t) (u t)) volume t₀ T :=
    ha_cont.intervalIntegrable_of_Icc hT.1
  have hF_int : IntervalIntegrable (fun t ↦ ℱ t (u t)) volume t₀ T :=
    hF_cont.intervalIntegrable_of_Icc hT.1
  have hderiv_sq : ∀ t ∈ Ioo t₀ T,
      HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (2 * (ℱ t (u t) - a (u t) (u t))) t := by
    intro t ht
    have ht_mem : t ∈ Icc tmin tmax := hsub (Ioo_subset_Icc_self ht)
    have hnhds : Icc tmin tmax ∈ 𝓝 t :=
      Icc_mem_nhds (lt_of_le_of_lt ht₀.1 ht.1) (lt_of_lt_of_le ht.2 hT.2)
    have hu_at : HasDerivAt u (variationalRHS a b ℱ t (u t)) t :=
      (hu.2 t ht_mem).hasDerivAt hnhds
    have hnsq := hu_at.norm_sq
    rw [inner_right_variationalRHS, trilinear_diag_zero_of_skew hb_skew (u t) (u t)] at hnsq
    convert hnsq using 1
    ring
  have h_rhs_int : IntervalIntegrable (fun t ↦ 2 * (ℱ t (u t) - a (u t) (u t))) volume t₀ T :=
    (hF_int.sub ha_int).const_mul 2
  have hftc :
      (∫ t in t₀..T, 2 * (ℱ t (u t) - a (u t) (u t))) = ‖u T‖ ^ 2 - ‖u t₀‖ ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.1
      (continuous_norm.pow 2 |>.comp_continuousOn hu_cont) hderiv_sq h_rhs_int
  have hsplit :
      (∫ t in t₀..T, 2 * (ℱ t (u t) - a (u t) (u t))) =
        2 * ((∫ t in t₀..T, ℱ t (u t)) - ∫ t in t₀..T, a (u t) (u t)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hF_int ha_int]
  linarith

/-- Exact energy identity (set-integral formulation on `Set.Icc t₀ T`) for a finite-dimensional
variational solution when `b` is skew-symmetric in its last two slots. -/
theorem variationalSolution_energy_identity
    {a : W →L[ℝ] W →L[ℝ] ℝ}
    {b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ}
    {ℱ : ℝ → StrongDual ℝ W}
    {tmin tmax t₀ T : ℝ} {u : ℝ → W}
    (hb_skew : ∀ u v w : W, b u v w = -b u w v)
    (hℱ_cont : ContinuousOn ℱ (Icc tmin tmax))
    (hu : IsVariationalSolution a b ℱ tmin tmax u)
    (ht₀ : t₀ ∈ Icc tmin tmax)
    (hT : T ∈ Icc t₀ tmax) :
    ‖u T‖ ^ 2 + 2 * (∫ t in Icc t₀ T, a (u t) (u t)) =
      ‖u t₀‖ ^ 2 + 2 * (∫ t in Icc t₀ T, ℱ t (u t)) := by
  have h := variationalSolution_energy_identity_intervalIntegral hb_skew hℱ_cont hu ht₀ hT
  rwa [intervalIntegral.integral_of_le hT.1, intervalIntegral.integral_of_le hT.1,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at h

/-- A priori work-absorption estimate for a finite-dimensional variational solution: if `b` is
skew-symmetric in its last two slots, `g` is integrable on `[t₀, T]`, and
`2 * ℱ t (u t) ≤ g t + a (u t) (u t)` on `[t₀, T]`, then
`‖u T‖ ^ 2 + ∫ t in Icc t₀ T, a (u t) (u t) ≤ ‖u t₀‖ ^ 2 + ∫ t in Icc t₀ T, g t`. -/
theorem variationalSolution_apriori_estimate
    {a : W →L[ℝ] W →L[ℝ] ℝ}
    {b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ}
    {ℱ : ℝ → StrongDual ℝ W}
    {g : ℝ → ℝ} {tmin tmax t₀ T : ℝ} {u : ℝ → W}
    (hb_skew : ∀ u v w : W, b u v w = -b u w v)
    (hℱ_cont : ContinuousOn ℱ (Icc tmin tmax))
    (hu : IsVariationalSolution a b ℱ tmin tmax u)
    (ht₀ : t₀ ∈ Icc tmin tmax)
    (hT : T ∈ Icc t₀ tmax)
    (hg_int : IntegrableOn g (Icc t₀ T))
    (hwork : ∀ t ∈ Icc t₀ T, 2 * ℱ t (u t) ≤ g t + a (u t) (u t)) :
    ‖u T‖ ^ 2 + (∫ t in Icc t₀ T, a (u t) (u t)) ≤
      ‖u t₀‖ ^ 2 + ∫ t in Icc t₀ T, g t := by
  have henergy := variationalSolution_energy_identity hb_skew hℱ_cont hu ht₀ hT
  have hsub : Icc t₀ T ⊆ Icc tmin tmax := Icc_subset_Icc ht₀.1 hT.2
  have hu_cont : ContinuousOn u (Icc t₀ T) := hu.1.mono hsub
  have hℱ_sub : ContinuousOn ℱ (Icc t₀ T) := hℱ_cont.mono hsub
  have ha_int : IntegrableOn (fun t ↦ a (u t) (u t)) (Icc t₀ T) :=
    ((a.continuous.comp_continuousOn hu_cont).clm_apply hu_cont).integrableOn_Icc
  have hF_int : IntegrableOn (fun t ↦ ℱ t (u t)) (Icc t₀ T) :=
    (hℱ_sub.clm_apply hu_cont).integrableOn_Icc
  have h2F_int : IntegrableOn (fun t ↦ 2 * ℱ t (u t)) (Icc t₀ T) := hF_int.const_mul 2
  have hga_int : IntegrableOn (fun t ↦ g t + a (u t) (u t)) (Icc t₀ T) := hg_int.add ha_int
  have hint_le :
      (∫ t in Icc t₀ T, 2 * ℱ t (u t)) ≤ ∫ t in Icc t₀ T, (g t + a (u t) (u t)) :=
    setIntegral_mono_on h2F_int hga_int measurableSet_Icc hwork
  rw [integral_const_mul, integral_add hg_int ha_int] at hint_le
  linarith

/-- Pasting two variational solutions at an intermediate knot `t₁ ∈ [t₀, t₂]`. -/
private lemma isVariationalSolution_paste
    {a : W →L[ℝ] W →L[ℝ] ℝ}
    {b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ}
    {ℱ : ℝ → StrongDual ℝ W}
    {t₀ t₁ t₂ : ℝ} {u₁ u₂ : ℝ → W}
    (ht₀₁ : t₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hu₁ : IsVariationalSolution a b ℱ t₀ t₁ u₁)
    (hu₂ : IsVariationalSolution a b ℱ t₁ t₂ u₂)
    (hmatch : u₂ t₁ = u₁ t₁) :
    let u : ℝ → W := fun t ↦ if t ≤ t₁ then u₁ t else u₂ t
    IsVariationalSolution a b ℱ t₀ t₂ u ∧
      (∀ t ≤ t₁, u t = u₁ t) ∧
      (∀ t ∈ Icc t₁ t₂, u t = u₂ t) := by
  intro u
  have hu_left : ∀ t ≤ t₁, u t = u₁ t := fun t ht ↦ by simp [u, ht]
  have hu_right : ∀ t ∈ Icc t₁ t₂, u t = u₂ t := by
    intro t ht
    by_cases hle : t ≤ t₁
    · have heq : t = t₁ := le_antisymm hle ht.1
      subst heq
      simp [u, hmatch]
    · simp [u, hle]
  have hunion : Icc t₀ t₁ ∪ Icc t₁ t₂ = Icc t₀ t₂ := Icc_union_Icc_eq_Icc ht₀₁ ht₁₂
  have hu_cont₁ : ContinuousOn u (Icc t₀ t₁) :=
    hu₁.1.congr fun t ht ↦ hu_left t ht.2
  have hu_cont₂ : ContinuousOn u (Icc t₁ t₂) :=
    hu₂.1.congr fun t ht ↦ hu_right t ht
  have hu_cont : ContinuousOn u (Icc t₀ t₂) := by
    rw [← hunion]
    exact hu_cont₁.union_of_isClosed hu_cont₂ isClosed_Icc isClosed_Icc
  refine ⟨⟨hu_cont, fun t ht ↦ ?_⟩, hu_left, hu_right⟩
  rw [← hunion]
  rcases lt_trichotomy t t₁ with hlt | rfl | hgt
  · have ht₁_mem : t ∈ Icc t₀ t₁ := ⟨ht.1, hlt.le⟩
    have hd₁ : HasDerivWithinAt u (variationalRHS a b ℱ t (u t)) (Icc t₀ t₁) t := by
      rw [hu_left t hlt.le]
      exact (hu₁.2 t ht₁_mem).congr_of_mem (fun s hs ↦ hu_left s hs.2) ht₁_mem
    exact hd₁.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Iio t₁, isOpen_Iio, hlt, fun s ⟨hs_lt, hs_u⟩ ↦
        hs_u.elim id fun hs₂ ↦ absurd hs₂.1 (not_le_of_gt hs_lt)⟩)
  · have hd₁ : HasDerivWithinAt u (variationalRHS a b ℱ t (u t)) (Icc t₀ t) t := by
      have ht_mem₁ : t ∈ Icc t₀ t := ⟨ht₀₁, le_rfl⟩
      rw [hu_left t le_rfl]
      exact (hu₁.2 t ht_mem₁).congr_of_mem (fun s hs ↦ hu_left s hs.2) ht_mem₁
    have hd₂ : HasDerivWithinAt u (variationalRHS a b ℱ t (u t)) (Icc t t₂) t := by
      have ht_mem₂ : t ∈ Icc t t₂ := ⟨le_rfl, ht₁₂⟩
      rw [hu_right t ht_mem₂]
      exact (hu₂.2 t ht_mem₂).congr_of_mem (fun s hs ↦ hu_right s hs) ht_mem₂
    exact hd₁.union hd₂
  · have ht₂_mem : t ∈ Icc t₁ t₂ := ⟨hgt.le, ht.2⟩
    have hd₂ : HasDerivWithinAt u (variationalRHS a b ℱ t (u t)) (Icc t₁ t₂) t := by
      rw [hu_right t ht₂_mem]
      exact (hu₂.2 t ht₂_mem).congr_of_mem (fun s hs ↦ hu_right s hs) ht₂_mem
    exact hd₂.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Ioi t₁, isOpen_Ioi, hgt, fun s ⟨hs_gt, hs_u⟩ ↦
        hs_u.elim (fun hs₁ ↦ absurd hs₁.2 (not_le_of_gt hs_gt)) id⟩)

/-- Full-interval continuation for the finite-dimensional variational ODE: if `a(w, w) ≥ 0`,
`b` is skew-symmetric in its last two slots, `ℱ` is continuous on `[tmin, tmax]`, `g ≥ 0` is
integrable on `[tmin, tmax]` with `2 * ℱ t x ≤ g t + a x x` for all `t ∈ [tmin, tmax]` and
`x : W`, and `‖u₀‖ ^ 2 + ∫ t in Icc tmin tmax, g t ≤ R₀ ^ 2` with `R₀ ≥ 0`, then the initial-value
problem `u(tmin) = u₀` admits a variational solution on the entire interval `[tmin, tmax]`
satisfying `‖u t‖ ≤ R₀` throughout `[tmin, tmax]`. -/
theorem exists_variationalSolution_global
    (a : W →L[ℝ] W →L[ℝ] ℝ)
    (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (ℱ : ℝ → StrongDual ℝ W)
    {g : ℝ → ℝ} {tmin tmax R₀ : ℝ} (u₀ : W)
    (ht : tmin ≤ tmax)
    (ha_nonneg : ∀ w : W, 0 ≤ a w w)
    (hb_skew : ∀ u v w : W, b u v w = -b u w v)
    (hℱ_cont : ContinuousOn ℱ (Icc tmin tmax))
    (hg_int : IntegrableOn g (Icc tmin tmax))
    (hg_nonneg : ∀ t ∈ Icc tmin tmax, 0 ≤ g t)
    (hwork : ∀ t ∈ Icc tmin tmax, ∀ x : W, 2 * ℱ t x ≤ g t + a x x)
    (hR₀ : 0 ≤ R₀)
    (hinit : ‖u₀‖ ^ 2 + (∫ t in Icc tmin tmax, g t) ≤ R₀ ^ 2) :
    ∃ u : ℝ → W, u tmin = u₀ ∧ IsVariationalSolution a b ℱ tmin tmax u ∧
      ∀ t ∈ Icc tmin tmax, ‖u t‖ ≤ R₀ := by
  have hne : (Icc tmin tmax).Nonempty := nonempty_Icc.mpr ht
  obtain ⟨t_max_F, _, hM_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuous_norm.comp_continuousOn hℱ_cont)
  let M : ℝ := ‖ℱ t_max_F‖
  have hℱ_bound : ∀ t ∈ Icc tmin tmax, ‖ℱ t‖ ≤ M := fun t ht_mem ↦ hM_max ht_mem
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hb_bound : ∀ u v : W, ‖b u v‖ ≤ ‖b‖ * ‖u‖ * ‖v‖ := fun u v ↦ by
    calc ‖b u v‖ ≤ ‖b u‖ * ‖v‖ := (b u).le_opNorm v
      _ ≤ ‖b‖ * ‖u‖ * ‖v‖ := by gcongr; exact b.le_opNorm u
  let denom : ℝ := ‖a‖ * (R₀ + 1) + ‖b‖ * (R₀ + 1) ^ 2 + M + 1
  have hdenom_pos : 0 < denom := by positivity
  let δ : ℝ := 1 / denom
  have hδ_pos : 0 < δ := div_pos zero_lt_one hdenom_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((tmax - tmin) / δ)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  let h : ℝ := (tmax - tmin) / N
  have hh_nonneg : 0 ≤ h := div_nonneg (sub_nonneg.mpr ht) hN_pos.le
  have hh_le_δ : h ≤ δ := by
    have hlt_N : (tmax - tmin) / δ < N :=
      hN₀.trans (by exact_mod_cast Nat.lt_succ_self N₀)
    rw [div_lt_iff₀ hδ_pos] at hlt_N
    exact (div_le_iff₀ hN_pos).mpr (by linarith)
  let knot : ℕ → ℝ := fun k ↦ tmin + k * h
  have hknot_mono : ∀ {j k : ℕ}, j ≤ k → knot j ≤ knot k := fun {j k} hjk ↦ by
    dsimp [knot]
    gcongr
  have hknot_zero : knot 0 = tmin := by simp [knot]
  have hknot_N : knot N = tmax := by
    dsimp [knot, h]
    rw [mul_div_cancel₀ _ hN_pos.ne']
    ring
  have hknot_succ : ∀ k : ℕ, knot (k + 1) - knot k = h := fun k ↦ by
    dsimp [knot]
    push_cast
    ring
  have hapriori_norm :
      ∀ {T : ℝ} (hT_le : T ≤ tmax) {u : ℝ → W},
        u tmin = u₀ → IsVariationalSolution a b ℱ tmin T u →
        ∀ t ∈ Icc tmin T, ‖u t‖ ≤ R₀ := by
    intro T hT_le u hu0 hu_sol t ht_mem
    have htmin_mem : tmin ∈ Icc tmin T := ⟨le_rfl, ht_mem.1.trans ht_mem.2⟩
    have hsub_t : Icc tmin t ⊆ Icc tmin tmax := Icc_subset_Icc le_rfl (ht_mem.2.trans hT_le)
    have hg_int_t : IntegrableOn g (Icc tmin t) := hg_int.mono_set hsub_t
    have hap := variationalSolution_apriori_estimate hb_skew
      (hℱ_cont.mono (Icc_subset_Icc le_rfl hT_le)) hu_sol htmin_mem ⟨ht_mem.1, ht_mem.2⟩ hg_int_t
      (fun s hs ↦ hwork s (hsub_t hs) (u s))
    have ha_int_nonneg : 0 ≤ ∫ s in Icc tmin t, a (u s) (u s) :=
      setIntegral_nonneg measurableSet_Icc fun s _ ↦ ha_nonneg (u s)
    have hg_mono : (∫ s in Icc tmin t, g s) ≤ ∫ s in Icc tmin tmax, g s := by
      refine setIntegral_mono_set hg_int ?_ hsub_t.eventuallySubset
      exact (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hg_nonneg s hs
    have hsq : ‖u t‖ ^ 2 ≤ R₀ ^ 2 := by
      rw [hu0] at hap
      linarith
    exact nonneg_le_nonneg_of_sq_le_sq hR₀ (by linarith)
  have hstep : ∀ k : ℕ, k ≤ N →
      ∃ u : ℝ → W, u tmin = u₀ ∧ IsVariationalSolution a b ℱ tmin (knot k) u := by
    intro k hk
    induction k with
    | zero =>
      rw [hknot_zero]
      exact ⟨fun _ ↦ u₀, rfl, isVariationalSolution_const_self a b ℱ tmin u₀⟩
    | succ k ih =>
      obtain ⟨u₁, hu₁_init, hu₁_sol⟩ := ih (Nat.le_of_succ_le hk)
      have hk_le : knot k ≤ knot (k + 1) := hknot_mono (Nat.le_succ k)
      have hk1_le_tmax : knot (k + 1) ≤ tmax := by
        rw [← hknot_N]
        exact hknot_mono hk
      have hk_ge_tmin : tmin ≤ knot k := by
        rw [← hknot_zero]
        exact hknot_mono (Nat.zero_le k)
      have hx_norm : ‖u₁ (knot k)‖ ≤ R₀ :=
        hapriori_norm (hk_le.trans hk1_le_tmax) hu₁_init hu₁_sol (knot k) ⟨hk_ge_tmin, le_rfl⟩
      have hsub_step : Icc (knot k) (knot (k + 1)) ⊆ Icc tmin tmax :=
        Icc_subset_Icc hk_ge_tmin hk1_le_tmax
      have htime_step :
          (‖a‖ * (R₀ + 1) + ‖b‖ * (R₀ + 1) ^ 2 + M) *
            max (knot (k + 1) - knot k) (knot k - knot k) ≤ 1 := by
        rw [sub_self, max_eq_left (by rw [hknot_succ]; exact hh_nonneg), hknot_succ]
        calc
          (‖a‖ * (R₀ + 1) + ‖b‖ * (R₀ + 1) ^ 2 + M) * h
            ≤ (‖a‖ * (R₀ + 1) + ‖b‖ * (R₀ + 1) ^ 2 + M) * δ := by gcongr
          _ ≤ denom * δ := by
            gcongr
            dsimp [denom]
            linarith
          _ = 1 := mul_one_div_cancel hdenom_pos.ne'
      obtain ⟨u₂, hu₂_init, hu₂_sol, _⟩ :=
        exists_variationalSolution_local_ball a b ℱ hb_bound
          (hℱ_cont.mono hsub_step) (fun t ht_s ↦ hℱ_bound t (hsub_step ht_s))
          ⟨le_rfl, hk_le⟩ zero_le_one hx_norm htime_step
      obtain ⟨hpaste, hleft, _⟩ :=
        isVariationalSolution_paste hk_ge_tmin hk_le hu₁_sol hu₂_sol hu₂_init
      refine ⟨fun t ↦ if t ≤ knot k then u₁ t else u₂ t, ?_, hpaste⟩
      rw [hleft tmin hk_ge_tmin, hu₁_init]
  obtain ⟨u, hu_init, hu_sol⟩ := hstep N le_rfl
  rw [hknot_N] at hu_sol
  exact ⟨u, hu_init, hu_sol, hapriori_norm le_rfl hu_init hu_sol⟩

/-- Full-interval continuation packaged with the dissipation bound
`∫ t in Icc tmin tmax, a (u t) (u t) ≤ R₀ ^ 2` and exact energy identity on `[tmin, t]`. -/
theorem exists_variationalSolution_global_with_energy
    (a : W →L[ℝ] W →L[ℝ] ℝ)
    (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (ℱ : ℝ → StrongDual ℝ W)
    {g : ℝ → ℝ} {tmin tmax R₀ : ℝ} (u₀ : W)
    (ht : tmin ≤ tmax)
    (ha_nonneg : ∀ w : W, 0 ≤ a w w)
    (hb_skew : ∀ u v w : W, b u v w = -b u w v)
    (hℱ_cont : ContinuousOn ℱ (Icc tmin tmax))
    (hg_int : IntegrableOn g (Icc tmin tmax))
    (hg_nonneg : ∀ t ∈ Icc tmin tmax, 0 ≤ g t)
    (hwork : ∀ t ∈ Icc tmin tmax, ∀ x : W, 2 * ℱ t x ≤ g t + a x x)
    (hR₀ : 0 ≤ R₀)
    (hinit : ‖u₀‖ ^ 2 + (∫ t in Icc tmin tmax, g t) ≤ R₀ ^ 2) :
    ∃ u : ℝ → W, u tmin = u₀ ∧ IsVariationalSolution a b ℱ tmin tmax u ∧
      (∀ t ∈ Icc tmin tmax, ‖u t‖ ≤ R₀) ∧
      (∫ t in Icc tmin tmax, a (u t) (u t)) ≤ R₀ ^ 2 ∧
      ∀ t ∈ Icc tmin tmax,
        ‖u t‖ ^ 2 + 2 * (∫ s in Icc tmin t, a (u s) (u s)) =
          ‖u₀‖ ^ 2 + 2 * (∫ s in Icc tmin t, ℱ s (u s)) := by
  obtain ⟨u, hu0, hu_sol, hu_norm⟩ :=
    exists_variationalSolution_global a b ℱ u₀ ht ha_nonneg hb_skew hℱ_cont hg_int hg_nonneg
      hwork hR₀ hinit
  refine ⟨u, hu0, hu_sol, hu_norm, ?_, fun t ht_mem ↦ ?_⟩
  · have hap := variationalSolution_apriori_estimate hb_skew hℱ_cont hu_sol ⟨le_rfl, ht⟩
      ⟨ht, le_rfl⟩ hg_int (fun t ht_mem ↦ hwork t ht_mem (u t))
    have hnsq : 0 ≤ ‖u tmax‖ ^ 2 := sq_nonneg _
    rw [hu0] at hap
    linarith
  · simpa [hu0] using
      variationalSolution_energy_identity hb_skew hℱ_cont hu_sol ⟨le_rfl, ht⟩ ht_mem

end EnergyAndContinuation

section DualDerivative

variable {W V : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Dual time-derivative functional `𝒟(t) ∈ StrongDual ℝ V` obtained by composing the variational
right-hand side functional `-a(u(t), ·) - b(u(t), u(t), ·) + ℱ(t)` with a continuous linear test
map `Q : V →L[ℝ] W`. -/
def variationalDualDeriv
    (a : W →L[ℝ] W →L[ℝ] ℝ)
    (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (ℱ : ℝ → StrongDual ℝ W)
    (Q : V →L[ℝ] W)
    (u : ℝ → W) (t : ℝ) : StrongDual ℝ V :=
  (-a (u t) - b (u t) (u t) + ℱ t).comp Q

/-- Definitional unfolding of `variationalDualDeriv`. -/
theorem variationalDualDeriv_def
    (a : W →L[ℝ] W →L[ℝ] ℝ)
    (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (ℱ : ℝ → StrongDual ℝ W)
    (Q : V →L[ℝ] W)
    (u : ℝ → W) (t : ℝ) :
    variationalDualDeriv a b ℱ Q u t = (-a (u t) - b (u t) (u t) + ℱ t).comp Q := by
  rfl

@[simp, grind =]
theorem variationalDualDeriv_apply
    (a : W →L[ℝ] W →L[ℝ] ℝ)
    (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (ℱ : ℝ → StrongDual ℝ W)
    (Q : V →L[ℝ] W)
    (u : ℝ → W) (t : ℝ) (φ : V) :
    variationalDualDeriv a b ℱ Q u t φ =
      -a (u t) (Q φ) - b (u t) (u t) (Q φ) + ℱ t (Q φ) := by
  rfl

/-- Dual operator-norm estimate for `variationalDualDeriv`: under pointwise bounds on the diffusion,
convection, and forcing pairings against `Q φ`, the dual norm `‖𝒟(t)‖` is bounded by
`c_A * d_t + c_B * h_t * d_t + f_t`. -/
theorem norm_variationalDualDeriv_le
    {a : W →L[ℝ] W →L[ℝ] ℝ}
    {b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ}
    {ℱ : ℝ → StrongDual ℝ W}
    {Q : V →L[ℝ] W}
    {u : ℝ → W} {t c_A c_B h_t d_t f_t : ℝ}
    (hc_A : 0 ≤ c_A) (hc_B : 0 ≤ c_B) (hh_t : 0 ≤ h_t) (hd_t : 0 ≤ d_t) (hf_t : 0 ≤ f_t)
    (ha : ∀ φ : V, |a (u t) (Q φ)| ≤ c_A * d_t * ‖φ‖)
    (hb : ∀ φ : V, |b (u t) (u t) (Q φ)| ≤ c_B * h_t * d_t * ‖φ‖)
    (hℱ : ∀ φ : V, |ℱ t (Q φ)| ≤ f_t * ‖φ‖) :
    ‖variationalDualDeriv a b ℱ Q u t‖ ≤ c_A * d_t + c_B * h_t * d_t + f_t := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
  rw [Real.norm_eq_abs, variationalDualDeriv_apply]
  have htri :
      |-a (u t) (Q φ) - b (u t) (u t) (Q φ) + ℱ t (Q φ)| ≤
        |a (u t) (Q φ)| + |b (u t) (u t) (Q φ)| + |ℱ t (Q φ)| := by
    calc
      |-a (u t) (Q φ) - b (u t) (u t) (Q φ) + ℱ t (Q φ)|
        = |-(a (u t) (Q φ) + b (u t) (u t) (Q φ)) + ℱ t (Q φ)| := by ring_nf
      _ ≤ |-(a (u t) (Q φ) + b (u t) (u t) (Q φ))| + |ℱ t (Q φ)| := abs_add_le _ _
      _ = |a (u t) (Q φ) + b (u t) (u t) (Q φ)| + |ℱ t (Q φ)| := by rw [abs_neg]
      _ ≤ |a (u t) (Q φ)| + |b (u t) (u t) (Q φ)| + |ℱ t (Q φ)| := by
        gcongr
        exact abs_add_le _ _
  calc
    |-a (u t) (Q φ) - b (u t) (u t) (Q φ) + ℱ t (Q φ)|
      ≤ c_A * d_t * ‖φ‖ + c_B * h_t * d_t * ‖φ‖ + f_t * ‖φ‖ :=
        htri.trans (add_le_add (add_le_add (ha φ) (hb φ)) (hℱ φ))
    _ = (c_A * d_t + c_B * h_t * d_t + f_t) * ‖φ‖ := by ring

/-- Squared dual operator-norm estimate for `variationalDualDeriv`: when in addition `h_t ≤ Hstar`,
`‖𝒟(t)‖ ^ 2 ≤ 2 * (c_A + c_B * Hstar) ^ 2 * d_t ^ 2 + 2 * f_t ^ 2`. -/
theorem norm_variationalDualDeriv_sq_le
    {a : W →L[ℝ] W →L[ℝ] ℝ}
    {b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ}
    {ℱ : ℝ → StrongDual ℝ W}
    {Q : V →L[ℝ] W}
    {u : ℝ → W} {t c_A c_B h_t Hstar d_t f_t : ℝ}
    (hc_A : 0 ≤ c_A) (hc_B : 0 ≤ c_B) (hh_t : 0 ≤ h_t) (hd_t : 0 ≤ d_t) (hf_t : 0 ≤ f_t)
    (ha : ∀ φ : V, |a (u t) (Q φ)| ≤ c_A * d_t * ‖φ‖)
    (hb : ∀ φ : V, |b (u t) (u t) (Q φ)| ≤ c_B * h_t * d_t * ‖φ‖)
    (hℱ : ∀ φ : V, |ℱ t (Q φ)| ≤ f_t * ‖φ‖)
    (hh_le : h_t ≤ Hstar) :
    ‖variationalDualDeriv a b ℱ Q u t‖ ^ 2 ≤
      2 * (c_A + c_B * Hstar) ^ 2 * d_t ^ 2 + 2 * f_t ^ 2 := by
  have hH : 0 ≤ Hstar := hh_t.trans hh_le
  have hnorm := norm_variationalDualDeriv_le hc_A hc_B hh_t hd_t hf_t ha hb hℱ
  have hle_H : c_A * d_t + c_B * h_t * d_t + f_t ≤ (c_A + c_B * Hstar) * d_t + f_t := by
    have hmul : c_B * h_t * d_t ≤ c_B * Hstar * d_t := by gcongr
    linarith
  have hnorm' : ‖variationalDualDeriv a b ℱ Q u t‖ ≤ (c_A + c_B * Hstar) * d_t + f_t :=
    hnorm.trans hle_H
  have hsq :
      ‖variationalDualDeriv a b ℱ Q u t‖ ^ 2 ≤ ((c_A + c_B * Hstar) * d_t + f_t) ^ 2 := by
    gcongr
  have helem :
      ((c_A + c_B * Hstar) * d_t + f_t) ^ 2 ≤
        2 * (c_A + c_B * Hstar) ^ 2 * d_t ^ 2 + 2 * f_t ^ 2 := by
    nlinarith [sq_nonneg ((c_A + c_B * Hstar) * d_t - f_t)]
  exact hsq.trans helem

end DualDerivative

section UniquenessAndIBP

variable {W V : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Test-pairing time-derivative identity: along any variational solution `u` on `[tmin, tmax]`,
the scalar pairing `s ↦ ⟪u s, Q φ⟫_ℝ` has derivative `variationalDualDeriv a b ℱ Q u t φ` within
`[tmin, tmax]` at every `t ∈ [tmin, tmax]`. -/
theorem hasDerivWithinAt_inner_map_variationalSolution
    {a : W →L[ℝ] W →L[ℝ] ℝ}
    {b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ}
    {ℱ : ℝ → StrongDual ℝ W}
    {tmin tmax : ℝ} {u : ℝ → W}
    (hu : IsVariationalSolution a b ℱ tmin tmax u)
    (Q : V →L[ℝ] W) (φ : V) {t : ℝ} (ht : t ∈ Icc tmin tmax) :
    HasDerivWithinAt (fun s ↦ ⟪u s, Q φ⟫_ℝ)
      (variationalDualDeriv a b ℱ Q u t φ) (Icc tmin tmax) t := by
  have hd := (hu.2 t ht).inner ℝ (hasDerivWithinAt_const t (Icc tmin tmax) (Q φ))
  simpa [inner_zero_right, zero_add, inner_variationalRHS, variationalDualDeriv_apply] using hd

/-- Uniqueness of finite-dimensional variational solutions on `[tmin, tmax]`: any two variational
solutions on `[tmin, tmax]` with `tmin ≤ tmax` and the same initial value at `tmin` agree
throughout `[tmin, tmax]`. -/
theorem variationalSolution_unique_on_Icc
    {a : W →L[ℝ] W →L[ℝ] ℝ}
    {b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ}
    {ℱ : ℝ → StrongDual ℝ W}
    {tmin tmax : ℝ} {u₁ u₂ : ℝ → W}
    (ht : tmin ≤ tmax)
    (hu₁ : IsVariationalSolution a b ℱ tmin tmax u₁)
    (hu₂ : IsVariationalSolution a b ℱ tmin tmax u₂)
    (hinit : u₁ tmin = u₂ tmin) :
    ∀ t ∈ Icc tmin tmax, u₁ t = u₂ t := by
  have hne : (Icc tmin tmax).Nonempty := nonempty_Icc.mpr ht
  obtain ⟨t₁, _, hmax₁⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuous_norm.comp_continuousOn hu₁.1)
  obtain ⟨t₂, _, hmax₂⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuous_norm.comp_continuousOn hu₂.1)
  let B : ℝ := max ‖u₁ t₁‖ ‖u₂ t₂‖
  have hB : 0 ≤ B := (norm_nonneg _).trans (le_max_left _ _)
  have hb_bound : ∀ u v : W, ‖b u v‖ ≤ ‖b‖ * ‖u‖ * ‖v‖ := fun u v ↦ by
    calc ‖b u v‖ ≤ ‖b u‖ * ‖v‖ := (b u).le_opNorm v
      _ ≤ ‖b‖ * ‖u‖ * ‖v‖ := by gcongr; exact b.le_opNorm u
  let K : ℝ≥0 := NNReal.mk (‖a‖ + 2 * ‖b‖ * (‖(0 : W)‖ + B)) (by positivity)
  have hlip : ∀ t ∈ Ico tmin tmax,
      LipschitzOnWith K (variationalRHS a b ℱ t) (closedBall (0 : W) B) :=
    fun t _ ↦ lipschitzOnWith_variationalRHS_closedBall a b ℱ (norm_nonneg b) hb_bound 0 hB t
  have hmem₁ : ∀ t ∈ Ico tmin tmax, u₁ t ∈ closedBall (0 : W) B := fun t ht_mem ↦ by
    rw [mem_closedBall_zero_iff]
    exact (hmax₁ ⟨ht_mem.1, ht_mem.2.le⟩).trans (le_max_left _ _)
  have hmem₂ : ∀ t ∈ Ico tmin tmax, u₂ t ∈ closedBall (0 : W) B := fun t ht_mem ↦ by
    rw [mem_closedBall_zero_iff]
    exact (hmax₂ ⟨ht_mem.1, ht_mem.2.le⟩).trans (le_max_right _ _)
  have hderiv₁ : ∀ t ∈ Ico tmin tmax,
      HasDerivWithinAt u₁ (variationalRHS a b ℱ t (u₁ t)) (Ici t) t := by
    intro t ht_mem
    have hnhds : Icc tmin tmax ∈ 𝓝[Ici t] t :=
      mem_nhdsWithin.mpr ⟨Iio tmax, isOpen_Iio, ht_mem.2,
        fun s ⟨hs_lt, hs_ge⟩ ↦ ⟨ht_mem.1.trans hs_ge, hs_lt.le⟩⟩
    exact (hu₁.2 t ⟨ht_mem.1, ht_mem.2.le⟩).mono_of_mem_nhdsWithin hnhds
  have hderiv₂ : ∀ t ∈ Ico tmin tmax,
      HasDerivWithinAt u₂ (variationalRHS a b ℱ t (u₂ t)) (Ici t) t := by
    intro t ht_mem
    have hnhds : Icc tmin tmax ∈ 𝓝[Ici t] t :=
      mem_nhdsWithin.mpr ⟨Iio tmax, isOpen_Iio, ht_mem.2,
        fun s ⟨hs_lt, hs_ge⟩ ↦ ⟨ht_mem.1.trans hs_ge, hs_lt.le⟩⟩
    exact (hu₂.2 t ⟨ht_mem.1, ht_mem.2.le⟩).mono_of_mem_nhdsWithin hnhds
  exact ODE_solution_unique_of_mem_Icc_right hlip hu₁.1 hderiv₁ hmem₁ hu₂.1 hderiv₂ hmem₂ hinit

/-- Horizon compatibility for variational solutions: if `u₁` solves the variational ODE on
`[tmin, t₁]` and `u₂` solves the same variational ODE on a longer interval `[tmin, t₂]` with
`tmin ≤ t₁ ≤ t₂` and `u₁ tmin = u₂ tmin`, then `u₁` and `u₂` agree on `[tmin, t₁]`. -/
theorem variationalSolution_eq_on_subinterval
    {a : W →L[ℝ] W →L[ℝ] ℝ}
    {b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ}
    {ℱ : ℝ → StrongDual ℝ W}
    {tmin t₁ t₂ : ℝ} {u₁ u₂ : ℝ → W}
    (ht₁ : tmin ≤ t₁) (ht₂ : t₁ ≤ t₂)
    (hu₁ : IsVariationalSolution a b ℱ tmin t₁ u₁)
    (hu₂ : IsVariationalSolution a b ℱ tmin t₂ u₂)
    (hinit : u₁ tmin = u₂ tmin) :
    ∀ t ∈ Icc tmin t₁, u₁ t = u₂ t :=
  variationalSolution_unique_on_Icc ht₁ hu₁ (hu₂.mono_right ht₂) hinit

/-- Scalar time-test integration by parts for a finite-dimensional variational solution:
for any continuous forcing `ℱ` on `[tmin, tmax]`, variational solution `u`, continuous linear test
map `Q : V →L[ℝ] W`, spatial test `φ : V`, and scalar temporal test `η : ℝ → ℝ` that is `C¹` on
`[tmin, tmax]` with `η tmax = 0`,
`- (∫ t in Icc tmin tmax, ⟪u t, Q φ⟫_ℝ * derivWithin η (Icc tmin tmax) t)
  + (∫ t in Icc tmin tmax, a (u t) (Q φ) * η t)
  + (∫ t in Icc tmin tmax, b (u t) (u t) (Q φ) * η t)
  = ⟪u tmin, Q φ⟫_ℝ * η tmin + ∫ t in Icc tmin tmax, ℱ t (Q φ) * η t`. -/
theorem variationalSolution_time_test_ibp
    {a : W →L[ℝ] W →L[ℝ] ℝ}
    {b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ}
    {ℱ : ℝ → StrongDual ℝ W}
    {tmin tmax : ℝ} {u : ℝ → W}
    (ht : tmin ≤ tmax)
    (hℱ_cont : ContinuousOn ℱ (Icc tmin tmax))
    (hu : IsVariationalSolution a b ℱ tmin tmax u)
    (Q : V →L[ℝ] W) (φ : V) {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Icc tmin tmax))
    (hη_top : η tmax = 0) :
    -(∫ t in Icc tmin tmax, ⟪u t, Q φ⟫_ℝ * derivWithin η (Icc tmin tmax) t) +
      (∫ t in Icc tmin tmax, a (u t) (Q φ) * η t) +
      (∫ t in Icc tmin tmax, b (u t) (u t) (Q φ) * η t) =
      ⟪u tmin, Q φ⟫_ℝ * η tmin + ∫ t in Icc tmin tmax, ℱ t (Q φ) * η t := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp [Icc_self, hη_top]
  · have huniq : UniqueDiffOn ℝ (Icc tmin tmax) := uniqueDiffOn_Icc hlt
    obtain ⟨hη_diff, hη'_cont⟩ := (contDiffOn_one_iff_derivWithin huniq).mp hη
    have hη_cont : ContinuousOn η (Icc tmin tmax) := hη.continuousOn
    let g : ℝ → ℝ := fun t ↦ ⟪u t, Q φ⟫_ℝ
    let d : ℝ → ℝ := fun t ↦ variationalDualDeriv a b ℱ Q u t φ
    let η' : ℝ → ℝ := derivWithin η (Icc tmin tmax)
    have hg_cont : ContinuousOn g (Icc tmin tmax) :=
      hu.1.inner continuousOn_const
    have ha_cont : ContinuousOn (fun t ↦ a (u t) (Q φ)) (Icc tmin tmax) :=
      (a.continuous.comp_continuousOn hu.1).clm_apply continuousOn_const
    have hb_cont : ContinuousOn (fun t ↦ b (u t) (u t) (Q φ)) (Icc tmin tmax) :=
      ((b.continuous.comp_continuousOn hu.1).clm_apply hu.1).clm_apply continuousOn_const
    have hF_cont : ContinuousOn (fun t ↦ ℱ t (Q φ)) (Icc tmin tmax) :=
      hℱ_cont.clm_apply continuousOn_const
    have hd_cont : ContinuousOn d (Icc tmin tmax) :=
      (ha_cont.neg.sub hb_cont).add hF_cont
    have hprod_cont : ContinuousOn (fun t ↦ g t * η t) (Icc tmin tmax) :=
      hg_cont.mul hη_cont
    have hprod_deriv : ∀ t ∈ Ioo tmin tmax,
        HasDerivAt (fun s ↦ g s * η s) (d t * η t + g t * η' t) t := by
      intro t ht_ioo
      have ht_icc : t ∈ Icc tmin tmax := Ioo_subset_Icc_self ht_ioo
      have hnhds : Icc tmin tmax ∈ 𝓝 t := Icc_mem_nhds ht_ioo.1 ht_ioo.2
      have hg_at : HasDerivAt g (d t) t :=
        (hasDerivWithinAt_inner_map_variationalSolution hu Q φ ht_icc).hasDerivAt hnhds
      have hη_at : HasDerivAt η (η' t) t :=
        ((hη_diff t ht_icc).hasDerivWithinAt).hasDerivAt hnhds
      exact hg_at.mul hη_at
    have hdη_int : IntegrableOn (fun t ↦ d t * η t) (Icc tmin tmax) :=
      (hd_cont.mul hη_cont).integrableOn_Icc
    have hgη'_int : IntegrableOn (fun t ↦ g t * η' t) (Icc tmin tmax) :=
      (hg_cont.mul hη'_cont).integrableOn_Icc
    have haη_int : IntegrableOn (fun t ↦ a (u t) (Q φ) * η t) (Icc tmin tmax) :=
      (ha_cont.mul hη_cont).integrableOn_Icc
    have hbη_int : IntegrableOn (fun t ↦ b (u t) (u t) (Q φ) * η t) (Icc tmin tmax) :=
      (hb_cont.mul hη_cont).integrableOn_Icc
    have hFη_int : IntegrableOn (fun t ↦ ℱ t (Q φ) * η t) (Icc tmin tmax) :=
      (hF_cont.mul hη_cont).integrableOn_Icc
    have hsum_i : IntervalIntegrable (fun t ↦ d t * η t + g t * η' t) volume tmin tmax :=
      (hd_cont.mul hη_cont |>.add (hg_cont.mul hη'_cont)).intervalIntegrable_of_Icc hlt.le
    have hftc :
        (∫ t in tmin..tmax, (d t * η t + g t * η' t)) = g tmax * η tmax - g tmin * η tmin :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hprod_cont hprod_deriv hsum_i
    rw [intervalIntegral.integral_of_le hlt.le, ← integral_Icc_eq_integral_Ioc,
      integral_add hdη_int hgη'_int, hη_top, mul_zero, zero_sub] at hftc
    have hdη_eq :
        (∫ t in Icc tmin tmax, d t * η t) =
          -(∫ t in Icc tmin tmax, a (u t) (Q φ) * η t) -
            (∫ t in Icc tmin tmax, b (u t) (u t) (Q φ) * η t) +
            (∫ t in Icc tmin tmax, ℱ t (Q φ) * η t) := by
      have hfun : (fun t ↦ d t * η t) =
          fun t ↦ ℱ t (Q φ) * η t - (a (u t) (Q φ) * η t + b (u t) (u t) (Q φ) * η t) := by
        ext t
        dsimp [d]
        rw [variationalDualDeriv_apply]
        ring
      have hab_int :
          IntegrableOn (fun t ↦ a (u t) (Q φ) * η t + b (u t) (u t) (Q φ) * η t)
            (Icc tmin tmax) :=
        haη_int.add hbη_int
      calc
        (∫ t in Icc tmin tmax, d t * η t)
          = ∫ t in Icc tmin tmax,
              (ℱ t (Q φ) * η t - (a (u t) (Q φ) * η t + b (u t) (u t) (Q φ) * η t)) := by
              rw [hfun]
        _ = (∫ t in Icc tmin tmax, ℱ t (Q φ) * η t) -
              ∫ t in Icc tmin tmax, (a (u t) (Q φ) * η t + b (u t) (u t) (Q φ) * η t) :=
              integral_sub hFη_int hab_int
        _ = (∫ t in Icc tmin tmax, ℱ t (Q φ) * η t) -
              ((∫ t in Icc tmin tmax, a (u t) (Q φ) * η t) +
                ∫ t in Icc tmin tmax, b (u t) (u t) (Q φ) * η t) := by
              rw [integral_add haη_int hbη_int]
        _ = -(∫ t in Icc tmin tmax, a (u t) (Q φ) * η t) -
              (∫ t in Icc tmin tmax, b (u t) (u t) (Q φ) * η t) +
              (∫ t in Icc tmin tmax, ℱ t (Q φ) * η t) := by ring
    linarith

end UniquenessAndIBP

end Papers.arxiv_2609_33033
