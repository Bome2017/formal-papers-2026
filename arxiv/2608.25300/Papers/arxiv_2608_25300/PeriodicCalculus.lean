module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingcheng Hu, Zhaoxiang Li,
   "CARE-SAV: A Conditioning-Aware Random-Feature Framework for Energy-Stable Simulation of
   Gradient Flows", arXiv:2608.25300 (v1), https://arxiv.org/abs/2608.25300v1. Original paper
   Copyright © 2026 Bingcheng Hu, Zhaoxiang Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2608_25300.CAREBasis

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Space-Time Evaluation Metrics and Periodic 1D/2D Differential and Integral Calculus

Formalization of the discrete and uniform space-time evaluation metrics (relative $L^2$ and maximum
$L^\infty$ errors) and the one- and two-dimensional periodic differential and integral calculus
identities (periodic integration by parts, Green's first identity and Laplacian symmetry on
bi-periodic cells, parametric Leibniz differentiation of iterated interval integrals, and first
variation of the 2D Dirichlet energy) used across the periodic phase-field benchmark PDEs.

## Main declarations

- **Space-time evaluation metrics**: `spaceTimeWeightedProfile`, `spaceTimeRelL2Error`,
  `spaceTimeRelL2Error_eq_relativeL2Error`, `spaceTimeRelL2Error_eq_zero_iff`,
  `spaceTimeRelL2Error_pos_iff`, `spaceTimeRelL2Error_smul`, `nodalLInfError`,
  `spaceTimeMaxLInfError`, `spaceTimeMaxUniformError`, `spaceTimeMaxLInfError_triangle`,
  `spaceTimeMaxUniformError_triangle`, `spaceTimeMaxLInfError_le_uniform`,
  `spaceTimeRelL2Error_le_spaceTimeMaxLInfError`.
- **Periodic 1D and 2D calculus**: `periodic_integral_mul_deriv_deriv`,
  `periodic_integral_deriv_deriv_eq_zero`, `periodic_integral_mul_deriv_deriv_symm`, `partialX`,
  `partialY`, `laplacian2D`, `biharmonic2D`, `IsPeriodic2D`, `periodic2D_integral_mul_laplacian`,
  `periodic2D_integral_laplacian_eq_zero`, `periodic2D_integral_mul_laplacian_symm`,
  `hasDerivAt_dirichletEnergy2D`.

## Source correspondence

- `CARE-SAV0824.tex` (`arXiv:2608.25300v1`):
  - Section 6, Evaluation Metrics (lines 884--891, Eq. (6.1)): `spaceTimeRelL2Error`,
    `spaceTimeRelL2Error_eq_relativeL2Error`, `spaceTimeMaxLInfError`, `spaceTimeMaxUniformError`,
    `spaceTimeRelL2Error_le_spaceTimeMaxLInfError`.
  - Section 6.1--6.5 periodic boundary conditions and variational calculus (lines 895--1185):
    `periodic_integral_mul_deriv_deriv`, `partialX`, `partialY`, `laplacian2D`, `biharmonic2D`,
    `IsPeriodic2D`, `periodic2D_integral_mul_laplacian`, `periodic2D_integral_mul_laplacian_symm`,
    `hasDerivAt_dirichletEnergy2D`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped InnerProductSpace Matrix Topology BoundedContinuousFunction

namespace Papers.arxiv_2608_25300

open NumericalAnalysis

/-! ### 1. Space-Time Evaluation Metrics and Norm Comparison Bounds -/

section EvaluationMetrics

variable {X : Type*} {N : ℕ}

/-- Quadrature-weighted space-time nodal profile `(n, q) ↦ √(w_q) u^n(x_q)` on `↥S × Fin N`. -/
noncomputable def spaceTimeWeightedProfile (S : Finset ℕ) (Q : QuadratureRule X N)
    (u : ℕ → X → ℝ) (p : ↥S × Fin N) : ℝ :=
  Real.sqrt (Q.weights p.2) * u p.1.1 (Q.nodes p.2)

theorem spaceTimeWeightedProfile_def (S : Finset ℕ) (Q : QuadratureRule X N) (u : ℕ → X → ℝ)
    (p : ↥S × Fin N) :
    spaceTimeWeightedProfile S Q u p = Real.sqrt (Q.weights p.2) * u p.1.1 (Q.nodes p.2) := rfl

@[simp, grind =]
theorem spaceTimeWeightedProfile_apply (S : Finset ℕ) (Q : QuadratureRule X N) (u : ℕ → X → ℝ)
    (n : ↥S) (q : Fin N) :
    spaceTimeWeightedProfile S Q u (n, q) = Real.sqrt (Q.weights q) * u n.1 (Q.nodes q) := rfl

/-- Squared discrete `l2GridNorm` of `spaceTimeWeightedProfile S Q u` equals
`∑ n ∈ S, quadNorm Q (u n) ^ 2`. -/
theorem l2GridNorm_spaceTimeWeightedProfile_sq (S : Finset ℕ) (Q : QuadratureRule X N)
    (u : ℕ → X → ℝ) :
    l2GridNorm (spaceTimeWeightedProfile S Q u) ^ 2 = ∑ n ∈ S, quadNorm Q (u n) ^ 2 := by
  rw [l2GridNorm_sq, Fintype.sum_prod_type, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [quadNorm_sq, quadInner_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [spaceTimeWeightedProfile_apply, mul_pow, Real.sq_sqrt (Q.weights_nonneg q)]; ring

/-- Space-time relative discrete $L^2$ error over recorded time indices `S : Finset ℕ`:
`√((∑ n ∈ S, ‖u_Q n - u_ref n‖_{2,Q}^2) / (∑ n ∈ S, ‖u_ref n‖_{2,Q}^2))`. When the denominator
vanishes, real division totalizes to `0`. -/
noncomputable def spaceTimeRelL2Error (S : Finset ℕ) (Q : QuadratureRule X N)
    (u_Q u_ref : ℕ → X → ℝ) : ℝ :=
  Real.sqrt ((∑ n ∈ S, quadNorm Q (u_Q n - u_ref n) ^ 2) /
    (∑ n ∈ S, quadNorm Q (u_ref n) ^ 2))

theorem spaceTimeRelL2Error_def (S : Finset ℕ) (Q : QuadratureRule X N)
    (u_Q u_ref : ℕ → X → ℝ) :
    spaceTimeRelL2Error S Q u_Q u_ref =
      Real.sqrt ((∑ n ∈ S, quadNorm Q (u_Q n - u_ref n) ^ 2) /
        (∑ n ∈ S, quadNorm Q (u_ref n) ^ 2)) := rfl

/-- Exact bridge from `spaceTimeRelL2Error` to `NumericalAnalysis.relativeL2Error` on the
quadrature-weighted space-time grid `↥S × Fin N`. -/
theorem spaceTimeRelL2Error_eq_relativeL2Error (S : Finset ℕ) (Q : QuadratureRule X N)
    (u_Q u_ref : ℕ → X → ℝ) :
    spaceTimeRelL2Error S Q u_Q u_ref =
      relativeL2Error (spaceTimeWeightedProfile S Q u_ref)
        (spaceTimeWeightedProfile S Q u_Q) := by
  have hsub : spaceTimeWeightedProfile S Q u_ref - spaceTimeWeightedProfile S Q u_Q =
      -(spaceTimeWeightedProfile S Q (fun n ↦ u_Q n - u_ref n)) := by
    ext ⟨n, q⟩; simp only [Pi.sub_apply, Pi.neg_apply, spaceTimeWeightedProfile_apply]; ring
  have hnorm : ∀ v : ℕ → X → ℝ, l2GridNorm (spaceTimeWeightedProfile S Q v) =
      Real.sqrt (∑ n ∈ S, quadNorm Q (v n) ^ 2) := fun v ↦ by
    rw [← Real.sqrt_sq (l2GridNorm_nonneg _), l2GridNorm_spaceTimeWeightedProfile_sq]
  rw [spaceTimeRelL2Error_def, relativeL2Error_def, hsub, l2GridNorm_neg, hnorm, hnorm,
    Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

theorem spaceTimeRelL2Error_nonneg (S : Finset ℕ) (Q : QuadratureRule X N)
    (u_Q u_ref : ℕ → X → ℝ) : 0 ≤ spaceTimeRelL2Error S Q u_Q u_ref := by
  rw [spaceTimeRelL2Error_eq_relativeL2Error]; exact relativeL2Error_nonneg _ _

@[simp, grind =]
theorem spaceTimeRelL2Error_self (S : Finset ℕ) (Q : QuadratureRule X N) (u : ℕ → X → ℝ) :
    spaceTimeRelL2Error S Q u u = 0 := by
  rw [spaceTimeRelL2Error_eq_relativeL2Error, relativeL2Error_self]

/-- Nodal definiteness of `spaceTimeRelL2Error` when the reference norm sum is nonzero. -/
theorem spaceTimeRelL2Error_eq_zero_iff {S : Finset ℕ} {Q : QuadratureRule X N}
    {u_Q u_ref : ℕ → X → ℝ} (href : (∑ n ∈ S, quadNorm Q (u_ref n) ^ 2) ≠ 0) :
    spaceTimeRelL2Error S Q u_Q u_ref = 0 ↔
      ∀ n ∈ S, ∀ q : Fin N, u_Q n (Q.nodes q) = u_ref n (Q.nodes q) := by
  have hne : spaceTimeWeightedProfile S Q u_ref ≠ 0 := fun h0 ↦
    href (by rw [← l2GridNorm_spaceTimeWeightedProfile_sq, h0, l2GridNorm_zero,
      zero_pow two_ne_zero])
  rw [spaceTimeRelL2Error_eq_relativeL2Error, relativeL2Error_eq_zero_iff hne]
  refine ⟨fun h n hn q ↦ ?_, fun h ↦ ?_⟩
  · have hq := congrFun h (⟨n, hn⟩, q)
    simp only [spaceTimeWeightedProfile_apply] at hq
    exact mul_left_cancel₀ (Real.sqrt_ne_zero'.mpr (Q.weights_pos q)) hq
  · ext ⟨⟨n, hn⟩, q⟩; simp [spaceTimeWeightedProfile_apply, h n hn q]

/-- Strict positivity of `spaceTimeRelL2Error` when the reference norm sum is nonzero. -/
theorem spaceTimeRelL2Error_pos_iff {S : Finset ℕ} {Q : QuadratureRule X N}
    {u_Q u_ref : ℕ → X → ℝ} (href : (∑ n ∈ S, quadNorm Q (u_ref n) ^ 2) ≠ 0) :
    0 < spaceTimeRelL2Error S Q u_Q u_ref ↔
      ∃ n ∈ S, ∃ q : Fin N, u_Q n (Q.nodes q) ≠ u_ref n (Q.nodes q) := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ ↦ ?_, fun ⟨n, hn, q, hneq⟩ ↦
    ⟨spaceTimeRelL2Error_nonneg S Q u_Q u_ref,
      fun h0 ↦ hneq ((spaceTimeRelL2Error_eq_zero_iff href).mp h0.symm n hn q)⟩⟩
  by_contra hall; push Not at hall
  exact hne ((spaceTimeRelL2Error_eq_zero_iff href).mpr hall).symm

/-- Scale invariance of `spaceTimeRelL2Error` under nonzero simultaneous scaling `c ≠ 0`. -/
theorem spaceTimeRelL2Error_smul {c : ℝ} (hc : c ≠ 0) (S : Finset ℕ) (Q : QuadratureRule X N)
    (u_Q u_ref : ℕ → X → ℝ) :
    spaceTimeRelL2Error S Q (fun n x ↦ c * u_Q n x) (fun n x ↦ c * u_ref n x) =
      spaceTimeRelL2Error S Q u_Q u_ref := by
  have hsc : ∀ u : ℕ → X → ℝ, spaceTimeWeightedProfile S Q (fun n x ↦ c * u n x) =
      c • spaceTimeWeightedProfile S Q u := fun u ↦ by
    ext ⟨n, q⟩; simp only [Pi.smul_apply, smul_eq_mul, spaceTimeWeightedProfile_apply]; ring
  rw [spaceTimeRelL2Error_eq_relativeL2Error, spaceTimeRelL2Error_eq_relativeL2Error,
    hsc, hsc, relativeL2Error_smul hc]

/-- Nodal discrete $L^\infty$ error `max_{q} |u(x_q) - v(x_q)|` at the quadrature nodes of `Q`. -/
noncomputable def nodalLInfError [NeZero N] (Q : QuadratureRule X N) (u v : X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun q : Fin N ↦ |u (Q.nodes q) - v (Q.nodes q)|

theorem nodalLInfError_def [NeZero N] (Q : QuadratureRule X N) (u v : X → ℝ) :
    nodalLInfError Q u v =
      Finset.univ.sup' Finset.univ_nonempty fun q : Fin N ↦ |u (Q.nodes q) - v (Q.nodes q)| := rfl

@[simp, grind =]
theorem nodalLInfError_self [NeZero N] (Q : QuadratureRule X N) (u : X → ℝ) :
    nodalLInfError Q u u = 0 := by simp [nodalLInfError_def]

theorem nodalLInfError_nonneg [NeZero N] (Q : QuadratureRule X N) (u v : X → ℝ) :
    0 ≤ nodalLInfError Q u v :=
  (abs_nonneg _).trans (Finset.le_sup' (fun q : Fin N ↦ |u (Q.nodes q) - v (Q.nodes q)|)
    (Finset.mem_univ (0 : Fin N)))

theorem abs_sub_le_nodalLInfError [NeZero N] (Q : QuadratureRule X N) (u v : X → ℝ) (q : Fin N) :
    |u (Q.nodes q) - v (Q.nodes q)| ≤ nodalLInfError Q u v :=
  Finset.le_sup' (fun r : Fin N ↦ |u (Q.nodes r) - v (Q.nodes r)|) (Finset.mem_univ q)

theorem nodalLInfError_triangle [NeZero N] (Q : QuadratureRule X N) (u v w : X → ℝ) :
    nodalLInfError Q u w ≤ nodalLInfError Q u v + nodalLInfError Q v w := by
  rw [nodalLInfError_def, Finset.sup'_le_iff]; intro q _
  calc |u (Q.nodes q) - w (Q.nodes q)|
      = |(u (Q.nodes q) - v (Q.nodes q)) + (v (Q.nodes q) - w (Q.nodes q))| := by ring_nf
    _ ≤ |u (Q.nodes q) - v (Q.nodes q)| + |v (Q.nodes q) - w (Q.nodes q)| := abs_add_le _ _
    _ ≤ nodalLInfError Q u v + nodalLInfError Q v w :=
        add_le_add (abs_sub_le_nodalLInfError Q u v q) (abs_sub_le_nodalLInfError Q v w q)

/-- Space-time maximum nodal $L^\infty$ error over recorded time indices `S` (`0` when `S = ∅`). -/
noncomputable def spaceTimeMaxLInfError [NeZero N] (S : Finset ℕ) (Q : QuadratureRule X N)
    (u_Q u_ref : ℕ → X → ℝ) : ℝ :=
  if hS : S.Nonempty then S.sup' hS fun n ↦ nodalLInfError Q (u_Q n) (u_ref n) else 0

theorem spaceTimeMaxLInfError_def [NeZero N] (S : Finset ℕ) (Q : QuadratureRule X N)
    (u_Q u_ref : ℕ → X → ℝ) :
    spaceTimeMaxLInfError S Q u_Q u_ref =
      if hS : S.Nonempty then S.sup' hS fun n ↦ nodalLInfError Q (u_Q n) (u_ref n) else 0 := rfl

@[simp]
theorem spaceTimeMaxLInfError_of_nonempty [NeZero N] {S : Finset ℕ} (hS : S.Nonempty)
    (Q : QuadratureRule X N) (u_Q u_ref : ℕ → X → ℝ) :
    spaceTimeMaxLInfError S Q u_Q u_ref =
      S.sup' hS fun n ↦ nodalLInfError Q (u_Q n) (u_ref n) :=
  dite_eq_left hS

theorem spaceTimeMaxLInfError_nonneg [NeZero N] (S : Finset ℕ) (Q : QuadratureRule X N)
    (u_Q u_ref : ℕ → X → ℝ) : 0 ≤ spaceTimeMaxLInfError S Q u_Q u_ref := by
  rw [spaceTimeMaxLInfError_def]; split_ifs with hS
  · obtain ⟨n, hn⟩ := hS
    exact (nodalLInfError_nonneg Q (u_Q n) (u_ref n)).trans
      (Finset.le_sup' (fun m ↦ nodalLInfError Q (u_Q m) (u_ref m)) hn)
  · exact le_rfl

@[simp, grind =]
theorem spaceTimeMaxLInfError_self [NeZero N] (S : Finset ℕ) (Q : QuadratureRule X N)
    (u : ℕ → X → ℝ) : spaceTimeMaxLInfError S Q u u = 0 := by
  rw [spaceTimeMaxLInfError_def]; split_ifs with hS <;> simp

/-- Triangle inequality for `spaceTimeMaxLInfError`. -/
theorem spaceTimeMaxLInfError_triangle [NeZero N] (S : Finset ℕ) (Q : QuadratureRule X N)
    (u v w : ℕ → X → ℝ) :
    spaceTimeMaxLInfError S Q u w ≤
      spaceTimeMaxLInfError S Q u v + spaceTimeMaxLInfError S Q v w := by
  rw [spaceTimeMaxLInfError_def]; split_ifs with hS
  · rw [spaceTimeMaxLInfError_of_nonempty hS, spaceTimeMaxLInfError_of_nonempty hS,
      Finset.sup'_le_iff]
    intro n hn
    exact (nodalLInfError_triangle Q (u n) (v n) (w n)).trans
      (add_le_add (Finset.le_sup' (fun m ↦ nodalLInfError Q (u m) (v m)) hn)
        (Finset.le_sup' (fun m ↦ nodalLInfError Q (v m) (w m)) hn))
  · simp [spaceTimeMaxLInfError_def, hS]

/-- Continuous uniform space-time $L^\infty$ error `max_{n ∈ S} ‖u_Q n - u_ref n‖` on bounded
continuous snapshots `ℕ → (X →ᵇ ℝ)`. -/
noncomputable def spaceTimeMaxUniformError [TopologicalSpace X] (S : Finset ℕ)
    (u_Q u_ref : ℕ → (X →ᵇ ℝ)) : ℝ :=
  if hS : S.Nonempty then S.sup' hS fun n ↦ ‖u_Q n - u_ref n‖ else 0

theorem spaceTimeMaxUniformError_def [TopologicalSpace X] (S : Finset ℕ)
    (u_Q u_ref : ℕ → (X →ᵇ ℝ)) :
    spaceTimeMaxUniformError S u_Q u_ref =
      if hS : S.Nonempty then S.sup' hS fun n ↦ ‖u_Q n - u_ref n‖ else 0 := rfl

theorem spaceTimeMaxUniformError_nonneg [TopologicalSpace X] (S : Finset ℕ)
    (u_Q u_ref : ℕ → (X →ᵇ ℝ)) : 0 ≤ spaceTimeMaxUniformError S u_Q u_ref := by
  rw [spaceTimeMaxUniformError_def]; split_ifs with hS
  · obtain ⟨n, hn⟩ := hS
    exact (norm_nonneg _).trans (Finset.le_sup' (fun m ↦ ‖u_Q m - u_ref m‖) hn)
  · exact le_rfl

@[simp, grind =]
theorem spaceTimeMaxUniformError_self [TopologicalSpace X] (S : Finset ℕ)
    (u : ℕ → (X →ᵇ ℝ)) : spaceTimeMaxUniformError S u u = 0 := by
  rw [spaceTimeMaxUniformError_def]; split_ifs with hS <;> simp

/-- Triangle inequality for `spaceTimeMaxUniformError`. -/
theorem spaceTimeMaxUniformError_triangle [TopologicalSpace X] (S : Finset ℕ)
    (u v w : ℕ → (X →ᵇ ℝ)) :
    spaceTimeMaxUniformError S u w ≤
      spaceTimeMaxUniformError S u v + spaceTimeMaxUniformError S v w := by
  rw [spaceTimeMaxUniformError_def, spaceTimeMaxUniformError_def, spaceTimeMaxUniformError_def]
  split_ifs with hS
  · rw [Finset.sup'_le_iff]; intro n hn
    calc ‖u n - w n‖ = ‖(u n - v n) + (v n - w n)‖ := by abel_nf
      _ ≤ ‖u n - v n‖ + ‖v n - w n‖ := norm_add_le _ _
      _ ≤ (S.sup' hS fun m ↦ ‖u m - v m‖) + (S.sup' hS fun m ↦ ‖v m - w m‖) :=
          add_le_add (Finset.le_sup' (fun m ↦ ‖u m - v m‖) hn)
            (Finset.le_sup' (fun m ↦ ‖v m - w m‖) hn)
  · simp

/-- Nodal `spaceTimeMaxLInfError` is bounded above by `spaceTimeMaxUniformError`. -/
theorem spaceTimeMaxLInfError_le_uniform [TopologicalSpace X] [NeZero N] (S : Finset ℕ)
    (Q : QuadratureRule X N) (u_Q u_ref : ℕ → (X →ᵇ ℝ)) :
    spaceTimeMaxLInfError S Q (fun n x ↦ u_Q n x) (fun n x ↦ u_ref n x) ≤
      spaceTimeMaxUniformError S u_Q u_ref := by
  rw [spaceTimeMaxLInfError_def, spaceTimeMaxUniformError_def]; split_ifs with hS
  · rw [Finset.sup'_le_iff]; intro n hn
    refine le_trans ?_ (Finset.le_sup' (fun m ↦ ‖u_Q m - u_ref m‖) hn)
    rw [nodalLInfError_def, Finset.sup'_le_iff]; intro q _
    simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (u_Q n - u_ref n)
      (Q.nodes q)
  · exact le_rfl

/-- Quantitative comparison bound bounding `spaceTimeRelL2Error` by `spaceTimeMaxLInfError`
scaled by `√(|S| * (∑ q, w_q) / ∑_{n ∈ S} ‖u_ref^n‖_{2,Q}^2)`. -/
theorem spaceTimeRelL2Error_le_spaceTimeMaxLInfError [NeZero N] (S : Finset ℕ)
    (Q : QuadratureRule X N) (u_Q u_ref : ℕ → X → ℝ) :
    spaceTimeRelL2Error S Q u_Q u_ref ≤
      Real.sqrt (((S.card : ℝ) * ∑ q : Fin N, Q.weights q) /
        (∑ n ∈ S, quadNorm Q (u_ref n) ^ 2)) * spaceTimeMaxLInfError S Q u_Q u_ref := by
  set M := spaceTimeMaxLInfError S Q u_Q u_ref
  have hM : 0 ≤ M := spaceTimeMaxLInfError_nonneg S Q u_Q u_ref
  have hnum : (∑ n ∈ S, quadNorm Q (u_Q n - u_ref n) ^ 2) ≤
      ((S.card : ℝ) * ∑ q : Fin N, Q.weights q) * M ^ 2 := by
    calc (∑ n ∈ S, quadNorm Q (u_Q n - u_ref n) ^ 2)
        ≤ ∑ _n ∈ S, (∑ q : Fin N, Q.weights q) * M ^ 2 := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [quadNorm_sq, quadInner_def, Finset.sum_mul]
          refine Finset.sum_le_sum fun q _ ↦ ?_
          have habs : |u_Q n (Q.nodes q) - u_ref n (Q.nodes q)| ≤ M := by
            have h1 := abs_sub_le_nodalLInfError Q (u_Q n) (u_ref n) q
            have h2 : nodalLInfError Q (u_Q n) (u_ref n) ≤ M := by
              rw [show M = S.sup' ⟨n, hn⟩ fun m ↦ nodalLInfError Q (u_Q m) (u_ref m) from
                spaceTimeMaxLInfError_of_nonempty ⟨n, hn⟩ Q u_Q u_ref]
              exact Finset.le_sup' (fun m ↦ nodalLInfError Q (u_Q m) (u_ref m)) hn
            exact h1.trans h2
          have hsq : (u_Q n (Q.nodes q) - u_ref n (Q.nodes q)) ^ 2 ≤ M ^ 2 :=
            sq_le_sq.mpr (by rwa [abs_of_nonneg hM])
          have hmul := mul_le_mul_of_nonneg_left hsq (Q.weights_nonneg q)
          simpa only [Pi.sub_apply, sq, mul_assoc] using hmul
      _ = ((S.card : ℝ) * ∑ q : Fin N, Q.weights q) * M ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hden : 0 ≤ ∑ n ∈ S, quadNorm Q (u_ref n) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdiv : (∑ n ∈ S, quadNorm Q (u_Q n - u_ref n) ^ 2) /
      (∑ n ∈ S, quadNorm Q (u_ref n) ^ 2) ≤
      (((S.card : ℝ) * ∑ q : Fin N, Q.weights q) /
        (∑ n ∈ S, quadNorm Q (u_ref n) ^ 2)) * M ^ 2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hnum hden
  rw [spaceTimeRelL2Error_def, ← Real.sqrt_sq hM,
    ← Real.sqrt_mul (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun q _ ↦ Q.weights_nonneg q)) hden) (M ^ 2)]
  exact Real.sqrt_le_sqrt hdiv

end EvaluationMetrics

/-! ### 2. Periodic 1D and 2D Differential and Integral Calculus Infrastructure -/

section PeriodicCalculus

/-- Periodicity of `deriv f` when `f : ℝ → ℝ` is `L`-periodic. -/
theorem periodic_deriv {f : ℝ → ℝ} {L : ℝ} (hf : Function.Periodic f L) :
    Function.Periodic (deriv f) L := fun x ↦ by
  have hfun : (fun y ↦ f (y + L)) = f := funext fun y ↦ hf y
  calc deriv f (x + L) = deriv (fun y ↦ f (y + L)) x := (deriv_comp_add_const f L x).symm
    _ = deriv f x := congrFun (congrArg deriv hfun) x

/-- Periodic one-dimensional integration by parts on `[a, a + L]`: for `u ∈ C^1(ℝ)` and
`v ∈ C^2(ℝ)` both `L`-periodic, `∫_a^{a+L} u v'' = - ∫_a^{a+L} u' v'`. -/
theorem periodic_integral_mul_deriv_deriv {u v : ℝ → ℝ} {a L : ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hu_per : Function.Periodic u L) (hv_per : Function.Periodic v L) :
    (∫ x in a..(a + L), u x * deriv (deriv v) x) =
      -(∫ x in a..(a + L), deriv u x * deriv v x) := by
  have hv1 : ContDiff ℝ 1 (deriv v) := by simpa using hv.iterate_deriv' 1 1
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ (hu.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ (hv1.differentiable one_ne_zero x).hasDerivAt)
    ((hu.continuous_deriv le_rfl).intervalIntegrable a (a + L))
    ((hv1.continuous_deriv le_rfl).intervalIntegrable a (a + L)),
    hu_per a, periodic_deriv hv_per a, sub_self, zero_sub]

/-- Over a full period `[a, a + L]`, the second derivative of any `L`-periodic `C^2` function
integrates to zero. -/
theorem periodic_integral_deriv_deriv_eq_zero {v : ℝ → ℝ} {a L : ℝ}
    (hv : ContDiff ℝ 2 v) (hv_per : Function.Periodic v L) :
    (∫ x in a..(a + L), deriv (deriv v) x) = 0 := by
  simpa using periodic_integral_mul_deriv_deriv (a := a) (u := fun _ ↦ 1) contDiff_const hv
    (fun _ ↦ rfl) hv_per

/-- Symmetry of the second-derivative operator on `L`-periodic `C^2` functions over `[a, a + L]`. -/
theorem periodic_integral_mul_deriv_deriv_symm {u v : ℝ → ℝ} {a L : ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu_per : Function.Periodic u L) (hv_per : Function.Periodic v L) :
    (∫ x in a..(a + L), u x * deriv (deriv v) x) =
      ∫ x in a..(a + L), deriv (deriv u) x * v x := by
  rw [periodic_integral_mul_deriv_deriv (hu.of_le one_le_two) hv hu_per hv_per]
  have hsym := periodic_integral_mul_deriv_deriv (hv.of_le one_le_two) hu hv_per hu_per (a := a)
  have h1 : (∫ x in a..(a + L), deriv v x * deriv u x) =
      ∫ x in a..(a + L), deriv u x * deriv v x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have h2 : (∫ x in a..(a + L), v x * deriv (deriv u) x) =
      ∫ x in a..(a + L), deriv (deriv u) x * v x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  linarith

/-- Spatial partial derivative `∂_x u` of `u : ℝ × ℝ → ℝ` at `p = (x, y)`. -/
noncomputable def partialX (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ u (x, p.2)) p.1

theorem partialX_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX u p = deriv (fun x ↦ u (x, p.2)) p.1 := rfl

/-- Spatial partial derivative `∂_y u` of `u : ℝ × ℝ → ℝ` at `p = (x, y)`. -/
noncomputable def partialY (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ u (p.1, y)) p.2

theorem partialY_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY u p = deriv (fun y ↦ u (p.1, y)) p.2 := rfl

/-- Two-dimensional Laplacian `Δu = ∂_{xx} u + ∂_{yy} u` on `ℝ × ℝ`. -/
noncomputable def laplacian2D (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX (partialX u) p + partialY (partialY u) p

theorem laplacian2D_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    laplacian2D u p = partialX (partialX u) p + partialY (partialY u) p := rfl

/-- Two-dimensional biharmonic operator `Δ^2 u = Δ(Δu)` on `ℝ × ℝ`. -/
noncomputable def biharmonic2D (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  laplacian2D (laplacian2D u) p

theorem biharmonic2D_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    biharmonic2D u p = laplacian2D (laplacian2D u) p := rfl

/-- Bi-periodicity with period `L` in both coordinates on `ℝ × ℝ`. -/
def IsPeriodic2D (L : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, u (x + L, y) = u (x, y)) ∧ (∀ x y : ℝ, u (x, y + L) = u (x, y))

theorem isPeriodic2D_def (L : ℝ) (u : ℝ × ℝ → ℝ) :
    IsPeriodic2D L u =
      ((∀ x y : ℝ, u (x + L, y) = u (x, y)) ∧ (∀ x y : ℝ, u (x, y + L) = u (x, y))) := rfl

@[simp, grind =]
theorem isPeriodic2D_iff (L : ℝ) (u : ℝ × ℝ → ℝ) :
    IsPeriodic2D L u ↔
      (∀ x y : ℝ, u (x + L, y) = u (x, y)) ∧ (∀ x y : ℝ, u (x, y + L) = u (x, y)) := Iff.rfl

theorem IsPeriodic2D.partialX {L : ℝ} {u : ℝ × ℝ → ℝ} (hu : IsPeriodic2D L u) :
    IsPeriodic2D L (Papers.arxiv_2608_25300.partialX u) :=
  ⟨fun x y ↦ periodic_deriv (fun ξ ↦ hu.1 ξ y) x, fun x y ↦ by simp [partialX_def, hu.2 _ y]⟩

theorem IsPeriodic2D.partialY {L : ℝ} {u : ℝ × ℝ → ℝ} (hu : IsPeriodic2D L u) :
    IsPeriodic2D L (Papers.arxiv_2608_25300.partialY u) :=
  ⟨fun x y ↦ by simp [partialY_def, hu.1 x _], fun x y ↦ periodic_deriv (fun η ↦ hu.2 x η) y⟩

theorem IsPeriodic2D.laplacian2D {L : ℝ} {u : ℝ × ℝ → ℝ} (hu : IsPeriodic2D L u) :
    IsPeriodic2D L (Papers.arxiv_2608_25300.laplacian2D u) :=
  ⟨fun x y ↦ by simp [laplacian2D_def, hu.partialX.partialX.1 x y, hu.partialY.partialY.1 x y],
    fun x y ↦ by simp [laplacian2D_def, hu.partialX.partialX.2 x y, hu.partialY.partialY.2 x y]⟩

/-- Partial derivative with respect to the first coordinate expressed via `fderiv`. -/
theorem deriv_fst_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → ℝ} {a : ℝ} {b : E} (hf : DifferentiableAt ℝ f (a, b)) :
    deriv (fun x ↦ f (x, b)) a = fderiv ℝ f (a, b) (1, 0) := by
  have hd : HasDerivAt (fun x ↦ f (x, b)) (fderiv ℝ f (a, b) (1, 0)) a :=
    hf.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))
  exact hd.deriv

/-- Partial derivative with respect to the second coordinate expressed via `fderiv`. -/
theorem deriv_snd_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} {a : E} {b : ℝ} (hf : DifferentiableAt ℝ f (a, b)) :
    deriv (fun y ↦ f (a, y)) b = fderiv ℝ f (a, b) (0, 1) := by
  have hd : HasDerivAt (fun y ↦ f (a, y)) (fderiv ℝ f (a, b) (0, 1)) b :=
    hf.hasFDerivAt.comp_hasDerivAt b ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))
  exact hd.deriv

private lemma add_one_ne_zero (n : WithTop ℕ∞) : n + 1 ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le zero_lt_one le_add_self)

/-- Smoothness decrease `C^{n+1} → C^n` under `partialX`. -/
theorem contDiff_partialX {n : WithTop ℕ∞} {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (n + 1) u) :
    ContDiff ℝ n (partialX u) := by
  have heq : partialX u = fun p ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)))
      (fderiv ℝ u p) :=
    funext fun p ↦ deriv_fst_eq_fderiv ((hu.differentiable (add_one_ne_zero n)) p)
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hu.fderiv_right le_rfl)

/-- Smoothness decrease `C^{n+1} → C^n` under `partialY`. -/
theorem contDiff_partialY {n : WithTop ℕ∞} {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (n + 1) u) :
    ContDiff ℝ n (partialY u) := by
  have heq : partialY u = fun p ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)))
      (fderiv ℝ u p) :=
    funext fun p ↦ deriv_snd_eq_fderiv ((hu.differentiable (add_one_ne_zero n)) p)
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hu.fderiv_right le_rfl)

/-- Smoothness decrease `C^{n+2} → C^n` under `laplacian2D`. -/
theorem contDiff_laplacian2D {n : WithTop ℕ∞} {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (n + 2) u) :
    ContDiff ℝ n (laplacian2D u) := by
  have h1 : ContDiff ℝ ((n + 1) + 1) u := by rwa [add_assoc, one_add_one_eq_two]
  exact (contDiff_partialX (contDiff_partialX h1)).add (contDiff_partialY (contDiff_partialY h1))

/-- Fubini swap of iterated `intervalIntegral`s for continuous integrands on `ℝ × ℝ`. -/
theorem double_integral_swap {f : ℝ → ℝ → ℝ}
    (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2) {a b c d : ℝ} :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y :=
  intervalIntegral_intervalIntegral_swap <|
    (hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- Continuity of a parameter-dependent inner `intervalIntegral` for continuous `ℝ × ℝ → ℝ`. -/
theorem continuous_inner_intervalIntegral {f : ℝ → ℝ → ℝ}
    (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2) (c d : ℝ) :
    Continuous fun x : ℝ ↦ ∫ y in c..d, f x y :=
  (ContDiff.parametric_intervalIntegral (n := 0) (f := fun p : ℝ × ℝ ↦ f p.1 p.2)
    (contDiff_zero.mpr hf)).continuous

/-- Linearity (addition) of iterated 2D `intervalIntegral`s for continuous integrands. -/
theorem double_integral_add {f g : ℝ → ℝ → ℝ}
    (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2) (hg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2)
    {a b c d : ℝ} :
    (∫ x in a..b, ∫ y in c..d, (f x y + g x y)) =
      (∫ x in a..b, ∫ y in c..d, f x y) + ∫ x in a..b, ∫ y in c..d, g x y := by
  have hin : ∀ x, (∫ y in c..d, (f x y + g x y)) =
      (∫ y in c..d, f x y) + ∫ y in c..d, g x y := fun x ↦
    intervalIntegral.integral_add
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp_rw [hin]
  exact intervalIntegral.integral_add
    ((continuous_inner_intervalIntegral hf c d).intervalIntegrable _ _)
    ((continuous_inner_intervalIntegral hg c d).intervalIntegrable _ _)

/-- Scalar factor pull-out for iterated 2D `intervalIntegral`s. -/
theorem double_integral_const_mul (k : ℝ) (f : ℝ → ℝ → ℝ) {a b c d : ℝ} :
    (∫ x in a..b, ∫ y in c..d, k * f x y) = k * ∫ x in a..b, ∫ y in c..d, f x y := by
  simp_rw [intervalIntegral.integral_const_mul]

/-- Nonnegativity of an iterated 2D `intervalIntegral` of a pointwise nonnegative integrand. -/
theorem double_integral_nonneg (f : ℝ → ℝ → ℝ) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ∀ x y, 0 ≤ f x y) : 0 ≤ ∫ x in a..b, ∫ y in c..d, f x y :=
  intervalIntegral.integral_nonneg hab fun x _ ↦
    intervalIntegral.integral_nonneg hcd fun y _ ↦ hf x y

/-- Two-dimensional periodic Green's first identity on `[a, a + L] × [b, b + L]`:
`∬ v Δw = - ∬ (∂_x v ∂_x w + ∂_y v ∂_y w)`. -/
theorem periodic2D_integral_mul_laplacian {v w : ℝ × ℝ → ℝ} {a b L : ℝ}
    (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 2 w)
    (hv_per : IsPeriodic2D L v) (hw_per : IsPeriodic2D L w) :
    (∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * laplacian2D w (x, y)) =
      -(∫ x in a..(a + L), ∫ y in b..(b + L),
          (partialX v (x, y) * partialX w (x, y) + partialY v (x, y) * partialY w (x, y))) := by
  have hv_c := hv.continuous
  have hw1 : ContDiff ℝ (1 + 1) w := by simpa [one_add_one_eq_two] using hw
  have hv0 : ContDiff ℝ (0 + 1) v := by simpa using hv
  have hwx := (contDiff_partialX hw1).continuous
  have hwy := (contDiff_partialY hw1).continuous
  have hwxx :=
    (contDiff_partialX (by simpa using contDiff_partialX hw1 : ContDiff ℝ (0 + 1) _)).continuous
  have hwyy :=
    (contDiff_partialY (by simpa using contDiff_partialY hw1 : ContDiff ℝ (0 + 1) _)).continuous
  have hvx := (contDiff_partialX hv0).continuous
  have hvy := (contDiff_partialY hv0).continuous
  have hsplit : (∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * laplacian2D w (x, y)) =
      (∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * partialX (partialX w) (x, y)) +
        ∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * partialY (partialY w) (x, y) := by
    simp_rw [laplacian2D_def, mul_add]
    exact double_integral_add (by fun_prop) (by fun_prop)
  have hy_part : (∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * partialY (partialY w) (x, y)) =
      -(∫ x in a..(a + L), ∫ y in b..(b + L), partialY v (x, y) * partialY w (x, y)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦
      periodic_integral_mul_deriv_deriv (a := b) (u := fun y ↦ v (x, y)) (v := fun y ↦ w (x, y))
        (hv.comp (contDiff_const.prodMk contDiff_id))
        (hw.comp (contDiff_const.prodMk contDiff_id)) (fun y ↦ hv_per.2 x y) (fun y ↦ hw_per.2 x y)
  have hx_part : (∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * partialX (partialX w) (x, y)) =
      -(∫ x in a..(a + L), ∫ y in b..(b + L), partialX v (x, y) * partialX w (x, y)) := by
    rw [double_integral_swap (f := fun x y ↦ v (x, y) * partialX (partialX w) (x, y)) (by fun_prop),
      double_integral_swap (f := fun x y ↦ partialX v (x, y) * partialX w (x, y)) (by fun_prop),
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ ↦
      periodic_integral_mul_deriv_deriv (a := a) (u := fun x ↦ v (x, y)) (v := fun x ↦ w (x, y))
        (hv.comp (contDiff_id.prodMk contDiff_const))
        (hw.comp (contDiff_id.prodMk contDiff_const)) (fun x ↦ hv_per.1 x y) (fun x ↦ hw_per.1 x y)
  rw [hsplit, hx_part, hy_part, double_integral_add (by fun_prop) (by fun_prop)]
  ring

/-- Over a bi-periodic cell `[a, a + L] × [b, b + L]`, the 2D Laplacian of any `L`-periodic `C^2`
field integrates to zero. -/
theorem periodic2D_integral_laplacian_eq_zero {w : ℝ × ℝ → ℝ} {a b L : ℝ}
    (hw : ContDiff ℝ 2 w) (hw_per : IsPeriodic2D L w) :
    (∫ x in a..(a + L), ∫ y in b..(b + L), laplacian2D w (x, y)) = 0 := by
  have h := periodic2D_integral_mul_laplacian (a := a) (b := b) (v := fun _ ↦ 1) contDiff_const hw
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ hw_per
  have h0 : ∀ p : ℝ × ℝ, partialX (fun _ : ℝ × ℝ ↦ (1 : ℝ)) p = 0 ∧
      partialY (fun _ : ℝ × ℝ ↦ (1 : ℝ)) p = 0 := fun _ ↦ by simp [partialX_def, partialY_def]
  simpa [fun p ↦ (h0 p).1, fun p ↦ (h0 p).2] using h

/-- Symmetry of the 2D Laplacian on bi-periodic `C^2` fields over `[a, a + L] × [b, b + L]`. -/
theorem periodic2D_integral_mul_laplacian_symm {v w : ℝ × ℝ → ℝ} {a b L : ℝ}
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hv_per : IsPeriodic2D L v) (hw_per : IsPeriodic2D L w) :
    (∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * laplacian2D w (x, y)) =
      ∫ x in a..(a + L), ∫ y in b..(b + L), laplacian2D v (x, y) * w (x, y) := by
  rw [periodic2D_integral_mul_laplacian (hv.of_le one_le_two) hw hv_per hw_per]
  have hsym := periodic2D_integral_mul_laplacian (a := a) (b := b) (hw.of_le one_le_two) hv
    hw_per hv_per
  have h1 : (∫ x in a..(a + L), ∫ y in b..(b + L),
        (partialX w (x, y) * partialX v (x, y) + partialY w (x, y) * partialY v (x, y))) =
      ∫ x in a..(a + L), ∫ y in b..(b + L),
        (partialX v (x, y) * partialX w (x, y) + partialY v (x, y) * partialY w (x, y)) :=
    intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by ring
  have h2 : (∫ x in a..(a + L), ∫ y in b..(b + L), w (x, y) * laplacian2D v (x, y)) =
      ∫ x in a..(a + L), ∫ y in b..(b + L), laplacian2D v (x, y) * w (x, y) :=
    intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  linarith

/-- Fixed-time spatial `C^n` smoothness of `u t` from joint `C^n` smoothness of `uncurry u`. -/
theorem contDiff_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {u : ℝ → E → ℝ} (hu : ContDiff ℝ n (Function.uncurry u)) (t : ℝ) :
    ContDiff ℝ n (u t) := by
  have h := hu.comp (contDiff_const (c := t).prodMk contDiff_id)
  exact (show (Function.uncurry u ∘ fun p : E ↦ (t, p)) = u t from
    funext fun p ↦ Function.uncurry_apply_pair u t p) ▸ h

/-- Time differentiability `HasDerivAt (fun τ ↦ u τ p)` from joint `C^1` smoothness. -/
theorem hasDerivAt_fst_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E → ℝ} (hu : ContDiff ℝ 1 (fun q : ℝ × E ↦ u q.1 q.2)) (t : ℝ) (p : E) :
    HasDerivAt (fun τ ↦ u τ p) (deriv (fun τ ↦ u τ p) t) t := by
  have hd : DifferentiableAt ℝ ((fun q : ℝ × E ↦ u q.1 q.2) ∘ fun τ : ℝ ↦ (τ, p)) t :=
    DifferentiableAt.comp (g := fun q : ℝ × E ↦ u q.1 q.2) (f := fun τ : ℝ ↦ (τ, p)) t
      (hu.differentiable one_ne_zero (t, p))
      (differentiableAt_id.prodMk (differentiableAt_const p))
  exact hd.hasDerivAt

/-- Leibniz rule `HasDerivAt` for a 1D `intervalIntegral` with jointly `C^1` integrand. -/
theorem hasDerivAt_intervalIntegral_of_contDiff {f : ℝ → ℝ → ℝ} (a b t₀ : ℝ)
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    HasDerivAt (fun t ↦ ∫ x in a..b, f t x)
      (∫ x in a..b, deriv (fun t ↦ f t x) t₀) t₀ := by
  have hf_unc : ContDiff ℝ 1 (Function.uncurry f) :=
    (show (fun p : ℝ × ℝ ↦ f p.1 p.2) = Function.uncurry f from
      funext fun ⟨t, x⟩ ↦ (Function.uncurry_apply_pair f t x).symm) ▸ hf
  have hfd := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := t₀)
    Filter.univ_mem (a := a) (b := b) hf_unc.contDiffOn).hasDerivAt
  have hint : IntervalIntegrable (fun x ↦ fderiv ℝ (fun t ↦ f t x) t₀) volume a b := by
    have heq : (fun x ↦ fderiv ℝ (fun t ↦ f t x) t₀) =
        fun x ↦ (fderiv ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (t₀, x)).comp
          (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
      funext fun x ↦ by
        have hd := HasFDerivAt.comp (g := fun p : ℝ × ℝ ↦ f p.1 p.2) (f := fun e : ℝ ↦ (e, x)) t₀
          (hf.differentiable one_ne_zero (t₀, x)).hasFDerivAt
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) t₀ x)
        exact hd.fderiv
    rw [heq]
    exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ ℝ ℝ)
      |>.continuous.comp ((hf.continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable a b
  refine hfd.congr_deriv ?_
  calc (∫ x in a..b, fderiv ℝ (fun t ↦ f t x) t₀) 1
      = ∫ x in a..b, (fderiv ℝ (fun t ↦ f t x) t₀) 1 :=
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hint).symm
    _ = ∫ x in a..b, deriv (fun t ↦ f t x) t₀ := by simp only [fderiv_apply_one_eq_deriv]

/-- Leibniz rule `HasDerivAt` for an iterated 2D `intervalIntegral` with `C^1` integrand. -/
theorem hasDerivAt_double_intervalIntegral_of_contDiff {g : ℝ → ℝ → ℝ → ℝ}
    (a b c d t₀ : ℝ)
    (hg : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)) :
    HasDerivAt (fun t ↦ ∫ x in a..b, ∫ y in c..d, g t x y)
      (∫ x in a..b, ∫ y in c..d, deriv (fun t ↦ g t x y) t₀) t₀ := by
  have houter := hasDerivAt_intervalIntegral_of_contDiff (f := fun t x ↦ ∫ y in c..d, g t x y)
    a b t₀ hg.parametric_intervalIntegral
  have hinner : ∀ x : ℝ,
      deriv (fun t ↦ ∫ y in c..d, g t x y) t₀ = ∫ y in c..d, deriv (fun t ↦ g t x y) t₀ :=
    fun x ↦ (hasDerivAt_intervalIntegral_of_contDiff (f := fun t y ↦ g t x y) c d t₀
      (hg.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))).deriv
  simpa only [hinner] using houter

/-- Commutation of time and 1D space derivatives for jointly `C^2` fields. -/
theorem deriv_time_space_comm_1D {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t x : ℝ) :
    deriv (fun τ ↦ deriv (u τ) x) t = deriv (fun ξ ↦ deriv (fun τ ↦ u τ ξ) t) x := by
  set F := Function.uncurry u
  have hF1 : Differentiable ℝ F := hu.differentiable (by norm_num)
  have hF2d : Differentiable ℝ (fderiv ℝ F) :=
    (hu.fderiv_right (by norm_num)).differentiable one_ne_zero
  have hl : (fun τ ↦ deriv (u τ) x) = fun τ ↦ fderiv ℝ F (τ, x) (0, 1) := funext fun τ ↦ by
    rw [show u τ = fun y ↦ F (τ, y) from
      funext fun y ↦ (Function.uncurry_apply_pair u τ y).symm]
    exact deriv_snd_eq_fderiv (hF1 (τ, x))
  have hr : (fun ξ ↦ deriv (fun τ ↦ u τ ξ) t) = fun ξ ↦ fderiv ℝ F (t, ξ) (1, 0) :=
    funext fun ξ ↦ by
      rw [show (fun τ ↦ u τ ξ) = fun τ ↦ F (τ, ξ) from
        funext fun τ ↦ (Function.uncurry_apply_pair u τ ξ).symm]
      exact deriv_fst_eq_fderiv (hF1 (t, ξ))
  rw [hl, hr]
  have h1 : deriv (fun τ ↦ fderiv ℝ F (τ, x) (0, 1)) t =
      fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, 1) := by
    have hd := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (t, x)
      (hF2d (t, x)).hasFDerivAt).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    exact (show (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) ∘ fderiv ℝ F) ∘
      fun τ ↦ (id τ, x)) = fun τ ↦ fderiv ℝ F (τ, x) (0, 1) from funext fun _ ↦ rfl) ▸ hd |>.deriv
  have h2 : deriv (fun ξ ↦ fderiv ℝ F (t, ξ) (1, 0)) x =
      fderiv ℝ (fderiv ℝ F) (t, x) (0, 1) (1, 0) := by
    have hd := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (t, x)
      (hF2d (t, x)).hasFDerivAt).comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
    exact (show (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) ∘ fderiv ℝ F) ∘
      fun ξ ↦ (t, id ξ)) = fun ξ ↦ fderiv ℝ F (t, ξ) (1, 0) from funext fun _ ↦ rfl) ▸ hd |>.deriv
  rw [h1, h2, (hu.contDiffAt.isSymmSndFDerivAt (x := (t, x)) (by simp)) (1, 0) (0, 1)]

/-- Commutation of time derivative and `partialX` for jointly `C^2` 2D fields. -/
theorem deriv_time_partialX_comm {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) (p : ℝ × ℝ) :
    deriv (fun τ ↦ partialX (u τ) p) t = partialX (fun q ↦ deriv (fun τ ↦ u τ q) t) p := by
  have hcomp : ContDiff ℝ 2 (Function.uncurry fun τ x ↦ u τ (x, p.2)) :=
    (show (Function.uncurry u ∘ fun q : ℝ × ℝ ↦ (q.1, (q.2, p.2))) =
        Function.uncurry fun τ x ↦ u τ (x, p.2) from
      funext fun ⟨τ, x⟩ ↦ by simp [Function.uncurry_apply_pair]) ▸
      hu.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  simpa [partialX_def] using deriv_time_space_comm_1D hcomp t p.1

/-- Commutation of time derivative and `partialY` for jointly `C^2` 2D fields. -/
theorem deriv_time_partialY_comm {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) (p : ℝ × ℝ) :
    deriv (fun τ ↦ partialY (u τ) p) t = partialY (fun q ↦ deriv (fun τ ↦ u τ q) t) p := by
  have hcomp : ContDiff ℝ 2 (Function.uncurry fun τ y ↦ u τ (p.1, y)) :=
    (show (Function.uncurry u ∘ fun q : ℝ × ℝ ↦ (q.1, (p.1, q.2))) =
        Function.uncurry fun τ y ↦ u τ (p.1, y) from
      funext fun ⟨τ, y⟩ ↦ by simp [Function.uncurry_apply_pair]) ▸
      hu.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  simpa [partialY_def] using deriv_time_space_comm_1D hcomp t p.2

/-- Rewriting `ContDiff ℝ n (Function.uncurry u)` as `ContDiff ℝ n (fun q ↦ u q.1 q.2)`. -/
theorem contDiff_of_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {u : ℝ → E → ℝ} (hu : ContDiff ℝ n (Function.uncurry u)) :
    ContDiff ℝ n (fun q : ℝ × E ↦ u q.1 q.2) :=
  (show Function.uncurry u = fun q : ℝ × E ↦ u q.1 q.2 from
    funext fun ⟨τ, p⟩ ↦ Function.uncurry_apply_pair u τ p) ▸ hu

/-- Rewriting `ContDiff ℝ n (fun q ↦ u q.1 q.2)` as `ContDiff ℝ n (Function.uncurry u)`. -/
theorem contDiff_uncurry_of_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {u : ℝ → E → ℝ} (hu : ContDiff ℝ n (fun q : ℝ × E ↦ u q.1 q.2)) :
    ContDiff ℝ n (Function.uncurry u) :=
  (show (fun q : ℝ × E ↦ u q.1 q.2) = Function.uncurry u from
    funext fun ⟨τ, p⟩ ↦ (Function.uncurry_apply_pair u τ p).symm) ▸ hu

/-- Joint `C^n` smoothness of `(τ, p) ↦ partialX (u τ) p` from `C^{n+1}` smoothness of `u`. -/
theorem contDiff_time_partialX {n : WithTop ℕ∞} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (n + 1) (Function.uncurry u)) :
    ContDiff ℝ n (fun q : ℝ × (ℝ × ℝ) ↦ partialX (u q.1) q.2) := by
  have heq : (fun q : ℝ × (ℝ × ℝ) ↦ partialX (u q.1) q.2) =
      fun q ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), ((1 : ℝ), (0 : ℝ))))
        (fderiv ℝ (Function.uncurry u) q) := funext fun q ↦ by
    have hd := ((hu.differentiable (add_one_ne_zero n) q).hasFDerivAt).comp_hasDerivAt q.2.1
      ((hasDerivAt_const q.2.1 q.1).prodMk
        ((hasDerivAt_id q.2.1).prodMk (hasDerivAt_const q.2.1 q.2.2)))
    have hfun : (Function.uncurry u ∘ fun x ↦ (q.1, (id x, q.2.2))) = fun x ↦ u q.1 (x, q.2.2) :=
      funext fun x ↦ Function.uncurry_apply_pair u q.1 (x, q.2.2)
    simpa [partialX_def] using (hfun ▸ hd).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))).contDiff.comp
    (hu.fderiv_right le_rfl)

/-- Joint `C^n` smoothness of `(τ, p) ↦ partialY (u τ) p` from `C^{n+1}` smoothness of `u`. -/
theorem contDiff_time_partialY {n : WithTop ℕ∞} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (n + 1) (Function.uncurry u)) :
    ContDiff ℝ n (fun q : ℝ × (ℝ × ℝ) ↦ partialY (u q.1) q.2) := by
  have heq : (fun q : ℝ × (ℝ × ℝ) ↦ partialY (u q.1) q.2) =
      fun q ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), ((0 : ℝ), (1 : ℝ))))
        (fderiv ℝ (Function.uncurry u) q) := funext fun q ↦ by
    have hd := ((hu.differentiable (add_one_ne_zero n) q).hasFDerivAt).comp_hasDerivAt q.2.2
      ((hasDerivAt_const q.2.2 q.1).prodMk
        ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2)))
    have hfun : (Function.uncurry u ∘ fun y ↦ (q.1, (q.2.1, id y))) = fun y ↦ u q.1 (q.2.1, y) :=
      funext fun y ↦ Function.uncurry_apply_pair u q.1 (q.2.1, y)
    simpa [partialY_def] using (hfun ▸ hd).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))).contDiff.comp
    (hu.fderiv_right le_rfl)

/-- Spatial `C^n` smoothness of `p ↦ deriv (fun τ ↦ u τ p) t` from joint `C^{n+1}` smoothness. -/
theorem contDiff_time_deriv_2D {n : WithTop ℕ∞} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (n + 1) (Function.uncurry u)) (t : ℝ) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ u τ p) t) := by
  have hu' := contDiff_of_uncurry hu
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ u τ p) t) =
      fun p ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), ((0 : ℝ), (0 : ℝ))))
        (fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ u q.1 q.2) (t, p)) := funext fun p ↦
    deriv_fst_eq_fderiv (hu'.differentiable (add_one_ne_zero n) (t, p))
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), ((0 : ℝ), (0 : ℝ)))).contDiff.comp
    (hu'.fderiv_right le_rfl)).comp (contDiff_const.prodMk contDiff_id)

/-- Smoothness of the product reassociation `((t, x), y) ↦ (t, (x, y))`. -/
theorem contDiff_reassoc {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, (q.1.2, q.2))) :=
  (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)

/-- First variation of the periodic 2D Dirichlet energy on `[a, a + L] × [b, b + L]`: for any
`u : ℝ → ℝ × ℝ → ℝ` with `ContDiff ℝ 3 (Function.uncurry u)` and `∀ t, IsPeriodic2D L (u t)`,
`(d/dt) ∬ (1 / 2)(|∇u|^2) = - ∬ (∂_t u) Δu`. -/
theorem hasDerivAt_dirichletEnergy2D {u : ℝ → ℝ × ℝ → ℝ} {a b L : ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (hper : ∀ t, IsPeriodic2D L (u t)) (t : ℝ) :
    HasDerivAt
      (fun τ ↦ ∫ x in a..(a + L), ∫ y in b..(b + L),
        (1 / 2 : ℝ) * (partialX (u τ) (x, y) ^ 2 + partialY (u τ) (x, y) ^ 2))
      (-(∫ x in a..(a + L), ∫ y in b..(b + L),
          deriv (fun τ ↦ u τ (x, y)) t * laplacian2D (u t) (x, y))) t := by
  have hu21 : ContDiff ℝ (2 + 1) (Function.uncurry u) := by
    simpa [show (2 : WithTop ℕ∞) + 1 = 3 by norm_num] using hu
  have hux_cd := contDiff_time_partialX hu21
  have huy_cd := contDiff_time_partialY hu21
  have hInt_cd : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦
      (1 / 2 : ℝ) * (partialX (u q.1.1) (q.1.2, q.2) ^ 2 +
        partialY (u q.1.1) (q.1.2, q.2) ^ 2)) :=
    ((contDiff_const (c := (1 / 2 : ℝ))).mul (((hux_cd.comp contDiff_reassoc).pow 2).add
      ((huy_cd.comp contDiff_reassoc).pow 2))).of_le one_le_two
  have hleib := hasDerivAt_double_intervalIntegral_of_contDiff
    (g := fun τ x y ↦ (1 / 2 : ℝ) * (partialX (u τ) (x, y) ^ 2 + partialY (u τ) (x, y) ^ 2))
    a (a + L) b (b + L) t hInt_cd
  set ut : ℝ × ℝ → ℝ := fun p ↦ deriv (fun τ ↦ u τ p) t
  have hpt : ∀ x y : ℝ, deriv (fun τ ↦
        (1 / 2 : ℝ) * (partialX (u τ) (x, y) ^ 2 + partialY (u τ) (x, y) ^ 2)) t =
      partialX ut (x, y) * partialX (u t) (x, y) +
        partialY ut (x, y) * partialY (u t) (x, y) := fun x y ↦ by
    have h2 : HasDerivAt (fun τ ↦ partialX (u τ) (x, y)) (partialX ut (x, y)) t := by
      rw [← deriv_time_partialX_comm (hu.of_le (by norm_num)) t (x, y)]
      exact hasDerivAt_fst_of_contDiff (hux_cd.of_le one_le_two) t (x, y)
    have h3 : HasDerivAt (fun τ ↦ partialY (u τ) (x, y)) (partialY ut (x, y)) t := by
      rw [← deriv_time_partialY_comm (hu.of_le (by norm_num)) t (x, y)]
      exact hasDerivAt_fst_of_contDiff (huy_cd.of_le one_le_two) t (x, y)
    have hcomb := ((h2.pow 2).add (h3.pow 2)).const_mul (1 / 2 : ℝ)
    have hcomb' : HasDerivAt
        (fun τ ↦ (1 / 2 : ℝ) * (partialX (u τ) (x, y) ^ 2 + partialY (u τ) (x, y) ^ 2)) _ t := hcomb
    rw [hcomb'.deriv]; ring
  simp_rw [hpt] at hleib
  have hut_cd : ContDiff ℝ 1 ut := (contDiff_time_deriv_2D hu21 t).of_le one_le_two
  have hut_per : IsPeriodic2D L ut :=
    ⟨fun x y ↦ by dsimp [ut]; simp only [funext (fun τ ↦ (hper τ).1 x y)],
      fun x y ↦ by dsimp [ut]; simp only [funext (fun τ ↦ (hper τ).2 x y)]⟩
  have hgreen := periodic2D_integral_mul_laplacian (a := a) (b := b) (L := L) hut_cd
    ((contDiff_slice hu t).of_le (by norm_num)) hut_per (hper t)
  exact hleib.congr_deriv (by linarith)

/-- Lower bound `(b - a) * c ≤ ∫ x in a..b, f x` for any `c ≤ 0` with `∀ x, c ≤ f x`. -/
theorem intervalIntegral_const_le_of_nonpos {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hc : c ≤ 0) (hf : ∀ x, c ≤ f x) :
    (b - a) * c ≤ ∫ x in a..b, f x := by
  by_cases hint : IntervalIntegrable f volume a b
  · simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun x _ ↦ hf x
  · rw [intervalIntegral.integral_undef hint]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) hc

/-- Joint `C^n` smoothness of `(τ, p) ↦ laplacian2D (u τ) p` from `C^{n+2}` smoothness of `u`. -/
theorem contDiff_time_laplacian2D {n : WithTop ℕ∞} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (n + 2) (Function.uncurry u)) :
    ContDiff ℝ n (Function.uncurry fun τ p ↦ laplacian2D (u τ) p) := by
  have hu11 : ContDiff ℝ ((n + 1) + 1) (Function.uncurry u) := by
    rwa [add_assoc, one_add_one_eq_two]
  have hxx := contDiff_time_partialX
    (contDiff_uncurry_of_pair (u := fun τ p ↦ partialX (u τ) p) (contDiff_time_partialX hu11))
  have hyy := contDiff_time_partialY
    (contDiff_uncurry_of_pair (u := fun τ p ↦ partialY (u τ) p) (contDiff_time_partialY hu11))
  exact contDiff_uncurry_of_pair (u := fun τ p ↦ laplacian2D (u τ) p) (hxx.add hyy)

/-- Commutation of time derivative and `laplacian2D` for jointly `C^4` 2D fields. -/
theorem deriv_time_laplacian2D_comm {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 4 (Function.uncurry u)) (t : ℝ) (p : ℝ × ℝ) :
    deriv (fun τ ↦ laplacian2D (u τ) p) t =
      laplacian2D (fun q ↦ deriv (fun τ ↦ u τ q) t) p := by
  have hu21 : ContDiff ℝ (2 + 1) (Function.uncurry u) := hu.of_le (by norm_num)
  have hux2 := contDiff_uncurry_of_pair (u := fun τ q ↦ partialX (u τ) q)
    (contDiff_time_partialX hu21)
  have huy2 := contDiff_uncurry_of_pair (u := fun τ q ↦ partialY (u τ) q)
    (contDiff_time_partialY hu21)
  have hxx_d : HasDerivAt (fun τ ↦ partialX (partialX (u τ)) p)
      (partialX (partialX (fun q ↦ deriv (fun τ ↦ u τ q) t)) p) t := by
    have hcomm : deriv (fun τ ↦ partialX (partialX (u τ)) p) t =
        partialX (partialX (fun q ↦ deriv (fun τ ↦ u τ q) t)) p := by
      rw [deriv_time_partialX_comm hux2 t p]
      congr 1; ext q; exact deriv_time_partialX_comm (hu.of_le (by norm_num)) t q
    rw [← hcomm]
    exact hasDerivAt_fst_of_contDiff
      (contDiff_time_partialX (n := 1)
        (by simpa [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num] using hux2)) t p
  have hyy_d : HasDerivAt (fun τ ↦ partialY (partialY (u τ)) p)
      (partialY (partialY (fun q ↦ deriv (fun τ ↦ u τ q) t)) p) t := by
    have hcomm : deriv (fun τ ↦ partialY (partialY (u τ)) p) t =
        partialY (partialY (fun q ↦ deriv (fun τ ↦ u τ q) t)) p := by
      rw [deriv_time_partialY_comm huy2 t p]
      congr 1; ext q; exact deriv_time_partialY_comm (hu.of_le (by norm_num)) t q
    rw [← hcomm]
    exact hasDerivAt_fst_of_contDiff
      (contDiff_time_partialY (n := 1)
        (by simpa [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num] using huy2)) t p
  exact (hxx_d.add hyy_d : HasDerivAt (fun τ ↦ laplacian2D (u τ) p) _ t).deriv

end PeriodicCalculus

end Papers.arxiv_2608_25300
