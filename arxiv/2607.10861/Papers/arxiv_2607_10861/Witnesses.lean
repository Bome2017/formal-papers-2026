module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Luhao Xue, Xiaoming Yuan, and
   Hangrui Yue, "Optimization on Affine-Transversal Hilbert Submanifolds: Part I -- Theoretical
   Foundations", arXiv:2607.10861, https://arxiv.org/abs/2607.10861. Original paper copyright
   (c) 2026 Yongcun Song, Luhao Xue, Xiaoming Yuan, and Hangrui Yue, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2607_10861.LineSearch
public import Papers.arxiv_2607_10861.SphereWitnessBase
public import Papers.arxiv_2607_10861.TrustRegionConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Concrete Non-Degenerate Curved Hilbert-Submanifold Witnesses

Joint non-vacuity witnesses for `Papers.arxiv_2607_10861` on both a finite-dimensional sphere
`S² ⊂ EuclideanSpace ℝ (Fin 3)` and an infinite-dimensional sphere `S^∞ ⊂ ℓ²(ℕ, ℝ)`, using
strictly non-orthogonal tangent projections `P_x` and `P_x^B`, linear hyperplane constraints,
normalized radial retractions, and quadratic distance objectives to verify joint satisfiability of
all standing assumptions and instantiate the main theorems of Sections 3--8.

## Main declarations

- Finite-dimensional `S²` witness (`EuclideanSpace ℝ (Fin 3)`):
  - `Papers.arxiv_2607_10861.SphereR3Space`
  - `Papers.arxiv_2607_10861.sphereR3Manifold`
  - `Papers.arxiv_2607_10861.sphereR3Proj`
  - `Papers.arxiv_2607_10861.sphereR3Retract`
  - `Papers.arxiv_2607_10861.sphereR3Constraint`
  - `Papers.arxiv_2607_10861.sphereR3Objective`
  - `Papers.arxiv_2607_10861.sphereR3Base`
  - `Papers.arxiv_2607_10861.sphereR3_standing_assumptions`
  - `Papers.arxiv_2607_10861.sphereR3_geometry_and_taylor`
  - `Papers.arxiv_2607_10861.sphereR3_uniform_analysis`
  - `Papers.arxiv_2607_10861.sphereR3_metric_and_equivalences`
  - `Papers.arxiv_2607_10861.sphereR3_lineSearch_convergence`
  - `Papers.arxiv_2607_10861.sphereR3_trustRegion_convergence`
- Infinite-dimensional `S^∞` witness (`lp (fun _ : ℕ ↦ ℝ) 2`):
  - `Papers.arxiv_2607_10861.Ell2Space`
  - `Papers.arxiv_2607_10861.not_finiteDimensional_ell2Space`
  - `Papers.arxiv_2607_10861.sphereL2Manifold`
  - `Papers.arxiv_2607_10861.sphereL2Proj`
  - `Papers.arxiv_2607_10861.sphereL2Retract`
  - `Papers.arxiv_2607_10861.sphereL2Constraint`
  - `Papers.arxiv_2607_10861.sphereL2Objective`
  - `Papers.arxiv_2607_10861.sphereL2Base`
  - `Papers.arxiv_2607_10861.sphereL2_standing_assumptions`
  - `Papers.arxiv_2607_10861.sphereL2_lineSearch_convergence`
  - `Papers.arxiv_2607_10861.sphereL2_trustRegion_convergence`

## Source correspondence

- Instantiates Corollary 3.1, Theorems 3.1, 4.1, 5.1--5.5, Proposition 6.1, Corollary 6.1,
  Theorem 7.1, and Theorem 8.1 on curved finite- and infinite-dimensional Hilbert submanifolds.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10861

open Filter Topology
open scoped InnerProductSpace ContDiff

section FiniteDimWitness

/-- Ambient 3-dimensional real Euclidean space for the unit-sphere witness `S²`. -/
abbrev SphereR3Space : Type := EuclideanSpace ℝ (Fin 3)

private lemma norm_euclideanSingle_r3 (i : Fin 3) :
    ‖(EuclideanSpace.single i (1 : ℝ) : SphereR3Space)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 i

private lemma inner_euclideanSingle_r3 {i j : Fin 3} (hij : i ≠ j) :
    ⟪(EuclideanSpace.single i (1 : ℝ) : SphereR3Space),
      EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).2 hij

/-- Unit 2-sphere `S²` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def sphereR3Manifold : EmbeddedHilbertSubmanifold SphereR3Space :=
  sphereSubmanifold SphereR3Space

/-- Non-orthogonal tangent projection `P_x` on `S²` with tilt `w = e₂`. -/
noncomputable def sphereR3Proj : SubmanifoldProjection sphereR3Manifold :=
  sphereObliqueProj SphereR3Space (EuclideanSpace.single 2 1)

/-- Normalized retraction `R_x` on `S²` induced by `sphereR3Proj`. -/
noncomputable def sphereR3Retract : GlobalRetraction sphereR3Manifold :=
  sphereRetract sphereR3Proj

/-- Equator hyperplane constraint `⟪e₀, x⟫ = 0` on `S²`. -/
noncomputable def sphereR3Constraint : AffineConstraint SphereR3Space ℝ :=
  sphereHyperplaneConstraint (EuclideanSpace.single 0 1)
    ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0)

/-- Coercive quadratic distance objective `J(x) = (1/2) ‖x - (e₁ + e₂)‖^2`. -/
noncomputable def sphereR3Objective : CoerciveObjective SphereR3Space :=
  quadTargetObjective (EuclideanSpace.single 1 1 + EuclideanSpace.single 2 1)

/-- Non-stationary feasible starting point `x₀ = e₁ ∈ S² ∩ ker ⟨e₀, ·⟩`. -/
noncomputable def sphereR3Base : SphereR3Space :=
  EuclideanSpace.single 1 1

/-- Joint verification of feasibility, all standing assumptions, non-self-adjointness of both `P`
and `P^B`, non-stationarity, and nonzero second-order retraction curvature on `S²`. -/
theorem sphereR3_standing_assumptions :
    sphereR3Base ∈ feasibleSet sphereR3Manifold sphereR3Constraint ∧
    IsUniformlyCoercive sphereR3Proj sphereR3Constraint ∧
    IsProjBoundedContinuous sphereR3Proj ∧
    IsRetractionUniformlyBounded sphereR3Retract ∧
    IsRetractionSecondOrderBounded sphereR3Retract ∧
    ¬ IsSelfAdjoint (sphereR3Proj.proj sphereR3Base) ∧
    ¬ IsSelfAdjoint (feasibleProj sphereR3Proj sphereR3Constraint sphereR3Base) ∧
    riemannianGrad sphereR3Objective sphereR3Manifold sphereR3Constraint sphereR3Base ≠ 0 ∧
    sphereR3Retract.tangentSecondOrderOp sphereR3Base (EuclideanSpace.single 2 1)
      (EuclideanSpace.single 2 1) ≠ 0 := by
  have hw := orthonormal_triple_witness
    (EuclideanSpace.single (0 : Fin 3) 1 : SphereR3Space)
    (EuclideanSpace.single (1 : Fin 3) 1 : SphereR3Space)
    (EuclideanSpace.single (2 : Fin 3) 1 : SphereR3Space)
    (norm_euclideanSingle_r3 0) (norm_euclideanSingle_r3 1) (norm_euclideanSingle_r3 2)
    (inner_euclideanSingle_r3 (by decide)) (inner_euclideanSingle_r3 (by decide))
    (inner_euclideanSingle_r3 (by decide))
  have hP := isProjBoundedContinuous_sphereOblique
    (EuclideanSpace.single (2 : Fin 3) 1 : SphereR3Space)
  have hCoer := isUniformlyCoercive_sphereOblique
    (EuclideanSpace.single (2 : Fin 3) 1 : SphereR3Space)
    (EuclideanSpace.single (0 : Fin 3) 1 : SphereR3Space)
    ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0)
    (inner_euclideanSingle_r3 (by decide))
  have hR := isRetractionUniformlyBounded_sphereRetract hP
  have hR2 := isRetractionSecondOrderBounded_sphereRetract hP
  have hcurv : sphereR3Retract.tangentSecondOrderOp sphereR3Base (EuclideanSpace.single 2 1)
      (EuclideanSpace.single 2 1) ≠ 0 := by
    change (sphereRetract (sphereObliqueProj SphereR3Space
        (EuclideanSpace.single 2 1))).tangentSecondOrderOp
      (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) ≠ 0
    rw [hw.2.2.2.2.2]
    intro h0
    have hnorm : ‖-(EuclideanSpace.single (1 : Fin 3) 1 : SphereR3Space)‖ = 1 := by
      rw [norm_neg, norm_euclideanSingle_r3]
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  exact ⟨hw.1, hCoer, hP, hR, hR2, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hcurv⟩

/-- Instantiation of Corollary 3.1 (`feasibleSet_exists_sliceChart`), Theorem 3.1
(`feasibleRetract_second_deriv`), and Theorem 4.1 (`pullbackSub_taylor_isLittleO`) on `S²`. -/
theorem sphereR3_geometry_and_taylor :
    (∃ e : OpenPartialHomeomorph SphereR3Space SphereR3Space,
      sphereR3Base ∈ e.source ∧
      (∀ z ∈ e.source, ContDiffAt ℝ 2 (e : SphereR3Space → SphereR3Space) z) ∧
      (∀ z ∈ e.target, ContDiffAt ℝ 2 (e.symm : SphereR3Space → SphereR3Space) z) ∧
      TauCeti.IsSliceChart e
        ((feasibleTangent sphereR3Manifold sphereR3Constraint sphereR3Base :
          Submodule ℝ SphereR3Space) : Set SphereR3Space)
        (feasibleSet sphereR3Manifold sphereR3Constraint)) ∧
    (let v : SphereR3Space := EuclideanSpace.single 2 1
     let cB : ℝ → SphereR3Space := fun α ↦
       feasibleRetract sphereR3Retract sphereR3Proj sphereR3Constraint sphereR3Base (α • v)
     cB 0 = sphereR3Base ∧
     deriv cB 0 = v ∧
     iteratedDeriv 2 cB 0 = ambientCorrectionOp sphereR3Proj sphereR3Constraint sphereR3Base
       (sphereR3Retract.tangentSecondOrderOp sphereR3Base v v)) ∧
    ((fun v : feasibleTangent sphereR3Manifold sphereR3Constraint sphereR3Base ↦
      pullbackObj sphereR3Objective sphereR3Retract sphereR3Proj sphereR3Constraint
        sphereR3Base (v : SphereR3Space) -
        (sphereR3Objective.val sphereR3Base +
          ⟪riemannianGrad sphereR3Objective sphereR3Manifold sphereR3Constraint sphereR3Base,
            (v : SphereR3Space)⟫_ℝ +
          (1 / 2 : ℝ) * ⟪pullbackHessOp sphereR3Objective sphereR3Retract sphereR3Proj
            sphereR3Constraint sphereR3Base v, v⟫_ℝ)) =o[𝓝 0] fun v ↦ ‖v‖ ^ 2) := by
  have hs := sphereR3_standing_assumptions
  have hInv := hs.2.1.isCouplingInvertible sphereR3Base hs.1
  have hvM : (EuclideanSpace.single (2 : Fin 3) 1 : SphereR3Space) ∈
      (sphereSubmanifold SphereR3Space).tangentSpace sphereR3Base :=
    (mem_sphereSubmanifold_tangentSpace_iff hs.1.1).mpr (inner_euclideanSingle_r3 (by decide))
  have hv : (EuclideanSpace.single (2 : Fin 3) 1 : SphereR3Space) ∈
      feasibleTangent sphereR3Manifold sphereR3Constraint sphereR3Base :=
    mem_feasibleTangent_iff.mpr ⟨hvM, by
      simp [sphereR3Constraint, inner_euclideanSingle_r3 (by decide : (0 : Fin 3) ≠ 2)]⟩
  have hret := feasibleRetract_second_deriv sphereR3Retract sphereR3Proj sphereR3Constraint hs.1
    hInv hv
  exact ⟨feasibleSet_exists_sliceChart sphereR3Proj sphereR3Constraint hs.1 hInv,
    ⟨hret.2.1, hret.2.2.1, hret.2.2.2.1⟩,
    pullbackSub_taylor_isLittleO sphereR3Objective sphereR3Retract sphereR3Proj sphereR3Constraint
      hs.1 hInv⟩

/-- Instantiation of Theorems 5.1--5.5 on the bounded feasible sublevel set of `S²`. -/
theorem sphereR3_uniform_analysis :
    let S := feasibleSublevel sphereR3Objective sphereR3Manifold sphereR3Constraint sphereR3Base
    (∃ Δ_s > 0, ∃ r > 0, ∀ x ∈ S, ∃ δ : SphereR3Space → ℝ,
      ContinuousOn (fun v : feasibleTangent sphereR3Manifold sphereR3Constraint x ↦
        δ (v : SphereR3Space)) (Metric.ball 0 Δ_s) ∧ δ 0 = 0 ∧
      (∀ v ∈ feasibleTangent sphereR3Manifold sphereR3Constraint x, ‖v‖ < Δ_s → ‖δ v‖ ≤ r ∧
        sphereR3Retract.retract x
          (v - sphereR3Proj.proj x (sphereR3Constraint.op.adjoint (δ v))) ∈
            feasibleSet sphereR3Manifold sphereR3Constraint)) ∧
    (∃ Δ_s > 0, ∃ r > 0, ∃ δ : SphereR3Space → SphereR3Space → ℝ, ∀ x ∈ S,
      ContDiffOn ℝ 2 (fun v : feasibleTangent sphereR3Manifold sphereR3Constraint x ↦
        δ x (v : SphereR3Space)) (Metric.ball 0 Δ_s) ∧ δ x 0 = 0 ∧
      (∀ v ∈ feasibleTangent sphereR3Manifold sphereR3Constraint x, ‖v‖ < Δ_s →
        ‖δ x v‖ < r ∧
        sphereR3Retract.retract x
          (v - sphereR3Proj.proj x (sphereR3Constraint.op.adjoint (δ x v))) ∈
            feasibleSet sphereR3Manifold sphereR3Constraint ∧
        (constraintPartialDeriv sphereR3Retract sphereR3Proj sphereR3Constraint x v
          (δ x v)).IsInvertible)) ∧
    (∃ β_D > 0, ∃ Δ_D > 0, Δ_D < uniformRetractRadius sphereR3Retract sphereR3Proj
        sphereR3Constraint S ∧
      ∀ x ∈ S, ∀ v ∈ feasibleTangent sphereR3Manifold sphereR3Constraint x, ‖v‖ = 1 →
        ∀ t ∈ Set.Icc (0 : ℝ) Δ_D, ‖iteratedDeriv 2 (fun s : ℝ ↦
          uniformRetract sphereR3Retract sphereR3Proj sphereR3Constraint S x (s • v)) t‖ ≤ β_D) ∧
    (∃ β_RL > 0, IsRadiallyLipschitzC1 sphereR3Objective sphereR3Retract sphereR3Proj
      sphereR3Constraint S β_RL (uniformRetractRadius sphereR3Retract sphereR3Proj
        sphereR3Constraint S / 2)) ∧
    (∃ β_g > 0, ∃ β_H > 0, ∀ x ∈ S,
      ‖riemannianGrad sphereR3Objective sphereR3Manifold sphereR3Constraint x‖ ≤ β_g ∧
      ‖pullbackHessOp sphereR3Objective sphereR3Retract sphereR3Proj
        sphereR3Constraint x‖ ≤ β_H) := by
  have hs := sphereR3_standing_assumptions
  let S := feasibleSublevel sphereR3Objective sphereR3Manifold sphereR3Constraint sphereR3Base
  have hSf := feasibleSublevel_subset_feasibleSet sphereR3Objective sphereR3Manifold
    sphereR3Constraint sphereR3Base
  have hSb := isBounded_feasibleSublevel sphereR3Objective sphereR3Manifold sphereR3Constraint
    sphereR3Base
  obtain ⟨Δ_s, hΔ, r, hr, h51⟩ := exists_uniformCorrection sphereR3Retract sphereR3Proj
    sphereR3Constraint hSf hSb hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨Δ_c, hΔc, r_c, hrc, δc, _, _, _, _, _, _, _, _, _, _, _, _, _, h52⟩ :=
    exists_uniformCorrection_contDiff sphereR3Retract sphereR3Proj sphereR3Constraint hSf hSb
      hs.2.1 hs.2.2.1 hs.2.2.2.1
  have h53 := exists_uniform_retract_second_deriv_bound sphereR3Retract sphereR3Proj
    sphereR3Constraint hSf hSb hs.2.1 hs.2.2.1 hs.2.2.2.1
  have h54 := exists_isRadiallyLipschitzC1 sphereR3Objective sphereR3Retract sphereR3Proj
    sphereR3Constraint hSf hSb hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨β_g, hβg, β_H, hβH, h55⟩ := exists_uniform_grad_hess_bounds sphereR3Objective
    sphereR3Retract sphereR3Proj sphereR3Constraint hSf hSb hs.2.1 hs.2.2.1 hs.2.2.2.2.1
  refine ⟨⟨Δ_s, hΔ, r, hr, fun x hx ↦ ?_⟩, ⟨Δ_c, hΔc, r_c, hrc, δc, fun x hx ↦ ?_⟩,
    h53, h54, ⟨β_g, hβg, β_H, hβH, fun x hx ↦ ⟨(h55 x hx).1, (h55 x hx).2.1⟩⟩⟩
  · obtain ⟨δ, hcont, h0, hmain, _⟩ := h51 x hx
    exact ⟨δ, hcont, h0, fun v hv hvΔ ↦ ⟨(hmain v hv hvΔ).1, (hmain v hv hvΔ).2.2⟩⟩
  · obtain ⟨_, _, _, _, hcd, h0, hmain, _⟩ := h52 x hx
    exact ⟨hcd, h0, fun v hv hvΔ ↦
      ⟨(hmain v hv hvΔ).1, (hmain v hv hvΔ).2.2.2.1, (hmain v hv hvΔ).2.2.2.2.1⟩⟩

/-- Instantiation of Proposition 6.1 (`projInducedNorm_complete`) and Corollary 6.1
(`uniform_norm_equivalences`) on `S²`. -/
theorem sphereR3_metric_and_equivalences :
    (∀ u : ℕ → feasibleTangent sphereR3Manifold sphereR3Constraint sphereR3Base,
      (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        projInducedNorm sphereR3Proj sphereR3Constraint sphereR3Base (u m - u n) < ε) →
      ∃ l : feasibleTangent sphereR3Manifold sphereR3Constraint sphereR3Base,
        (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
          projInducedNorm sphereR3Proj sphereR3Constraint sphereR3Base (u n - l) < ε) ∧
        Tendsto u atTop (𝓝 l)) ∧
    (∃ K_B > 0, 1 ≤ K_B ∧
      ∀ x (hxS : x ∈ feasibleSublevel sphereR3Objective sphereR3Manifold sphereR3Constraint
          sphereR3Base),
        let G : feasibleTangent sphereR3Manifold sphereR3Constraint x :=
          ⟨projGrad sphereR3Objective sphereR3Proj sphereR3Constraint x,
            projGrad_mem sphereR3Objective sphereR3Proj sphereR3Constraint
              (feasibleSublevel_subset_feasibleSet sphereR3Objective sphereR3Manifold
                sphereR3Constraint sphereR3Base hxS).1
              (sphereR3_standing_assumptions.2.1.isCouplingInvertible x
                (feasibleSublevel_subset_feasibleSet sphereR3Objective sphereR3Manifold
                  sphereR3Constraint sphereR3Base hxS))⟩
        (‖riemannianGrad sphereR3Objective sphereR3Manifold sphereR3Constraint x‖ ≤
          projInducedNorm sphereR3Proj sphereR3Constraint x G ∧
          projInducedNorm sphereR3Proj sphereR3Constraint x G =
            ‖(feasibleProj sphereR3Proj sphereR3Constraint x).adjoint
              (sphereR3Objective.ambGrad x)‖ ∧
          projInducedNorm sphereR3Proj sphereR3Constraint x G ≤
            K_B * ‖riemannianGrad sphereR3Objective sphereR3Manifold sphereR3Constraint x‖) ∧
        (‖riemannianGrad sphereR3Objective sphereR3Manifold sphereR3Constraint x‖ ≤
          ‖projGrad sphereR3Objective sphereR3Proj sphereR3Constraint x‖ ∧
          ‖projGrad sphereR3Objective sphereR3Proj sphereR3Constraint x‖ ≤
            K_B ^ 2 * ‖riemannianGrad sphereR3Objective sphereR3Manifold sphereR3Constraint x‖) ∧
        (1 / K_B ^ 2) * ‖projGrad sphereR3Objective sphereR3Proj sphereR3Constraint x‖ *
          ‖riemannianGrad sphereR3Objective sphereR3Manifold sphereR3Constraint x‖ ≤
          ⟪projGrad sphereR3Objective sphereR3Proj sphereR3Constraint x,
            riemannianGrad sphereR3Objective sphereR3Manifold sphereR3Constraint x⟫_ℝ) := by
  have hs := sphereR3_standing_assumptions
  have hInv := hs.2.1.isCouplingInvertible sphereR3Base hs.1
  have hSf := feasibleSublevel_subset_feasibleSet sphereR3Objective sphereR3Manifold
    sphereR3Constraint sphereR3Base
  have hSb := isBounded_feasibleSublevel sphereR3Objective sphereR3Manifold sphereR3Constraint
    sphereR3Base
  refine ⟨fun u hu ↦ projInducedNorm_complete sphereR3Proj sphereR3Constraint hs.1.1 hInv u hu, ?_⟩
  exact uniform_norm_equivalences sphereR3Objective hs.2.1 hs.2.2.1 hSf hSb

/-- Instantiation of Theorem 7.1 (`exists_projGrad_lineSearch_sequence`) on `S²` from a
non-stationary feasible start with non-self-adjoint projection `P_x`. -/
theorem sphereR3_lineSearch_convergence :
    riemannianGrad sphereR3Objective sphereR3Manifold sphereR3Constraint sphereR3Base ≠ 0 ∧
    ∃ Δ_RL > 0, ∃ β_RL > 0, ∃ K_B : ℝ, K_B ≥ 1 ∧ ∃ x d : ℕ → SphereR3Space, ∃ α : ℕ → ℝ,
      IsRadiallyLipschitzC1 sphereR3Objective sphereR3Retract sphereR3Proj sphereR3Constraint
        (feasibleSublevel sphereR3Objective sphereR3Manifold sphereR3Constraint sphereR3Base)
        β_RL Δ_RL ∧
      IsLineSearchSequence sphereR3Objective sphereR3Retract sphereR3Proj sphereR3Constraint
        sphereR3Base 1 (1 / 2) (1 / 4) Δ_RL x d α ∧
      (∀ k : ℕ, IsDescentDirectionAt sphereR3Objective sphereR3Manifold sphereR3Constraint
        (1 / K_B ^ 2) (x k) (d k)) ∧
      (∀ k : ℕ, x k ∈ feasibleSublevel sphereR3Objective sphereR3Manifold sphereR3Constraint
        sphereR3Base) ∧
      Tendsto (fun k : ℕ ↦
        ‖riemannianGrad sphereR3Objective sphereR3Manifold sphereR3Constraint (x k)‖)
        atTop (𝓝 0) := by
  have hs := sphereR3_standing_assumptions
  obtain ⟨Δ_RL, hΔ, β_RL, hβ, K_B, hKB, x, d, α, hRL, hLS, hdir, _, hxmem, _, htend⟩ :=
    exists_projGrad_lineSearch_sequence (J := sphereR3Objective) sphereR3Retract sphereR3Proj
      sphereR3Constraint hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.1 (αbar := 1) (ρ := 1 / 2) (c := 1 / 4)
      zero_lt_one ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  exact ⟨hs.2.2.2.2.2.2.2.1, Δ_RL, hΔ, β_RL, hβ, K_B, hKB, x, d, α, hRL, hLS, hdir, hxmem,
    htend⟩

/-- Instantiation of Theorem 8.1 (`exists_projCG_trustRegion_sequence`) on `S²` from a
non-stationary feasible start with non-self-adjoint projection `P_x`. -/
theorem sphereR3_trustRegion_convergence :
    riemannianGrad sphereR3Objective sphereR3Manifold sphereR3Constraint sphereR3Base ≠ 0 ∧
    ∃ Δ_RL > 0, ∃ Δbar ∈ Set.Ioc 0 Δ_RL, ∃ Δ₀ ∈ Set.Ioc 0 Δbar, ∃ K_B : ℝ, K_B ≥ 1 ∧
      ∃ x : ℕ → SphereR3Space, ∃ Δ : ℕ → ℝ,
      ∃ p : ∀ k : ℕ, feasibleTangent sphereR3Manifold sphereR3Constraint (x k),
      IsTrustRegionSequence sphereR3Objective sphereR3Retract sphereR3Proj sphereR3Constraint
        sphereR3Base Δ_RL Δbar Δ₀ (1 / 8) (1 / (2 * K_B ^ 2)) x Δ p ∧
      (∀ k : ℕ, 0 < Δ k ∧ Δ k ≤ Δbar ∧
        x k ∈ feasibleSublevel sphereR3Objective sphereR3Manifold sphereR3Constraint
          sphereR3Base) ∧
      Filter.liminf (fun k : ℕ ↦
        ‖riemannianGrad sphereR3Objective sphereR3Manifold sphereR3Constraint (x k)‖)
        Filter.atTop = 0 := by
  have hs := sphereR3_standing_assumptions
  let S := feasibleSublevel sphereR3Objective sphereR3Manifold sphereR3Constraint sphereR3Base
  have hSf := feasibleSublevel_subset_feasibleSet sphereR3Objective sphereR3Manifold
    sphereR3Constraint sphereR3Base
  have hSb := isBounded_feasibleSublevel sphereR3Objective sphereR3Manifold sphereR3Constraint
    sphereR3Base
  obtain ⟨β_RL, _, hRL⟩ := exists_isRadiallyLipschitzC1 sphereR3Objective sphereR3Retract
    sphereR3Proj sphereR3Constraint hSf hSb hs.2.1 hs.2.2.1 hs.2.2.2.1
  let Δ_RL := uniformRetractRadius sphereR3Retract sphereR3Proj sphereR3Constraint S / 2
  have hΔRL : 0 < Δ_RL := hRL.2.1
  have hΔbar : Δ_RL ∈ Set.Ioc 0 Δ_RL := ⟨hΔRL, le_rfl⟩
  have hΔ₀ : (Δ_RL / 2) ∈ Set.Ioc 0 Δ_RL := ⟨half_pos hΔRL, half_le_self hΔRL.le⟩
  obtain ⟨K_B, hKB, x, Δ, p, hTR, hiter, _, hlim⟩ := exists_projCG_trustRegion_sequence
    (J := sphereR3Objective) sphereR3Retract sphereR3Proj sphereR3Constraint hs.2.1 hs.2.2.1
    hs.2.2.2.1 hs.1 hRL hΔbar hΔ₀ (rTilde := (1 / 8 : ℝ)) ⟨by norm_num, by norm_num⟩ (1 / 2)
    (N_max := 5) (by decide)
  exact ⟨hs.2.2.2.2.2.2.2.1, Δ_RL, hΔRL, Δ_RL, hΔbar, Δ_RL / 2, hΔ₀, K_B, hKB, x, Δ, p, hTR,
    hiter, hlim⟩

end FiniteDimWitness

section InfiniteDimWitness

/-- The separable sequence Hilbert space `ℓ²(ℕ, ℝ)` for the infinite-dimensional sphere witness. -/
abbrev Ell2Space : Type := lp (fun _ : ℕ ↦ ℝ) 2

private lemma norm_lpSingle_ell2 (n : ℕ) :
    ‖(lp.single 2 n (1 : ℝ) : Ell2Space)‖ = 1 := by
  simp

private lemma inner_lpSingle_ell2 {m n : ℕ} (hmn : m ≠ n) :
    ⟪(lp.single 2 m (1 : ℝ) : Ell2Space), lp.single 2 n (1 : ℝ)⟫_ℝ = 0 := by
  rw [lp.inner_single_left, lp.coeFn_single]
  simp [Pi.single_eq_of_ne hmn]

/-- `ℓ²(ℕ, ℝ)` is infinite-dimensional: an orthonormal sequence `(lp.single 2 n 1)_{n : ℕ}`
precludes any finite upper bound on linearly independent families. -/
theorem not_finiteDimensional_ell2Space : ¬ FiniteDimensional ℝ Ell2Space := by
  intro hfd
  let u : ℕ → Ell2Space := fun n ↦ lp.single 2 n (1 : ℝ)
  have horth : Orthonormal ℝ u :=
    ⟨norm_lpSingle_ell2, fun {m n} hmn ↦ inner_lpSingle_ell2 hmn⟩
  let N := Module.finrank ℝ Ell2Space + 1
  let v : Fin N → Ell2Space := fun k ↦ u k.1
  have hv_orth : Orthonormal ℝ v :=
    ⟨fun k ↦ horth.1 k.1, fun {i j} hij ↦ horth.2 (Fin.val_ne_of_ne hij)⟩
  have hcard := hv_orth.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- Unit sphere `S^∞` in `ℓ²(ℕ, ℝ)`. -/
noncomputable def sphereL2Manifold : EmbeddedHilbertSubmanifold Ell2Space :=
  sphereSubmanifold Ell2Space

/-- Non-orthogonal tangent projection `P_x` on `S^∞ ⊂ ℓ²` with tilt `w = e₂`. -/
noncomputable def sphereL2Proj : SubmanifoldProjection sphereL2Manifold :=
  sphereObliqueProj Ell2Space (lp.single 2 2 (1 : ℝ))

/-- Normalized retraction `R_x` on `S^∞` induced by `sphereL2Proj`. -/
noncomputable def sphereL2Retract : GlobalRetraction sphereL2Manifold :=
  sphereRetract sphereL2Proj

/-- Hyperplane constraint `⟪e₀, x⟫ = 0` on `S^∞ ⊂ ℓ²`. -/
noncomputable def sphereL2Constraint : AffineConstraint Ell2Space ℝ :=
  sphereHyperplaneConstraint (lp.single 2 0 (1 : ℝ))
    ((lp.norm_single (E := fun _ : ℕ ↦ ℝ) (zero_lt_two : (0 : ENNReal) < 2) 0
      (1 : ℝ)).trans norm_one)

/-- Coercive quadratic distance objective `J(x) = (1/2) ‖x - (e₁ + e₂)‖^2` on `ℓ²`. -/
noncomputable def sphereL2Objective : CoerciveObjective Ell2Space :=
  quadTargetObjective (lp.single 2 1 (1 : ℝ) + lp.single 2 2 (1 : ℝ))

/-- Non-stationary feasible starting point `x₀ = e₁ ∈ S^∞ ∩ ker ⟨e₀, ·⟩`. -/
noncomputable def sphereL2Base : Ell2Space :=
  lp.single 2 1 (1 : ℝ)

/-- Joint verification of infinite-dimensionality, feasibility, all standing assumptions,
non-self-adjointness of `P` and `P^B`, and non-stationarity on `S^∞ ⊂ ℓ²`. -/
theorem sphereL2_standing_assumptions :
    ¬ FiniteDimensional ℝ Ell2Space ∧
    sphereL2Base ∈ feasibleSet sphereL2Manifold sphereL2Constraint ∧
    IsUniformlyCoercive sphereL2Proj sphereL2Constraint ∧
    IsProjBoundedContinuous sphereL2Proj ∧
    IsRetractionUniformlyBounded sphereL2Retract ∧
    IsRetractionSecondOrderBounded sphereL2Retract ∧
    ¬ IsSelfAdjoint (sphereL2Proj.proj sphereL2Base) ∧
    ¬ IsSelfAdjoint (feasibleProj sphereL2Proj sphereL2Constraint sphereL2Base) ∧
    riemannianGrad sphereL2Objective sphereL2Manifold sphereL2Constraint sphereL2Base ≠ 0 := by
  have hw := orthonormal_triple_witness
    (lp.single 2 0 (1 : ℝ) : Ell2Space)
    (lp.single 2 1 (1 : ℝ) : Ell2Space)
    (lp.single 2 2 (1 : ℝ) : Ell2Space)
    (norm_lpSingle_ell2 0) (norm_lpSingle_ell2 1) (norm_lpSingle_ell2 2)
    (inner_lpSingle_ell2 (by decide)) (inner_lpSingle_ell2 (by decide))
    (inner_lpSingle_ell2 (by decide))
  have hP := isProjBoundedContinuous_sphereOblique (lp.single 2 2 (1 : ℝ) : Ell2Space)
  have hCoer := isUniformlyCoercive_sphereOblique
    (lp.single 2 2 (1 : ℝ) : Ell2Space)
    (lp.single 2 0 (1 : ℝ) : Ell2Space)
    (norm_lpSingle_ell2 0)
    (inner_lpSingle_ell2 (by decide))
  have hR := isRetractionUniformlyBounded_sphereRetract hP
  have hR2 := isRetractionSecondOrderBounded_sphereRetract hP
  exact ⟨not_finiteDimensional_ell2Space, hw.1, hCoer, hP, hR, hR2, hw.2.2.1, hw.2.2.2.1,
    hw.2.2.2.2.1⟩

/-- Instantiation of Theorem 7.1 (`exists_projGrad_lineSearch_sequence`) on the
infinite-dimensional unit sphere `S^∞ ⊂ ℓ²`. -/
theorem sphereL2_lineSearch_convergence :
    riemannianGrad sphereL2Objective sphereL2Manifold sphereL2Constraint sphereL2Base ≠ 0 ∧
    ∃ Δ_RL > 0, ∃ β_RL > 0, ∃ K_B : ℝ, K_B ≥ 1 ∧ ∃ x d : ℕ → Ell2Space, ∃ α : ℕ → ℝ,
      IsRadiallyLipschitzC1 sphereL2Objective sphereL2Retract sphereL2Proj sphereL2Constraint
        (feasibleSublevel sphereL2Objective sphereL2Manifold sphereL2Constraint sphereL2Base)
        β_RL Δ_RL ∧
      IsLineSearchSequence sphereL2Objective sphereL2Retract sphereL2Proj sphereL2Constraint
        sphereL2Base 1 (1 / 2) (1 / 4) Δ_RL x d α ∧
      (∀ k : ℕ, IsDescentDirectionAt sphereL2Objective sphereL2Manifold sphereL2Constraint
        (1 / K_B ^ 2) (x k) (d k)) ∧
      (∀ k : ℕ, x k ∈ feasibleSublevel sphereL2Objective sphereL2Manifold sphereL2Constraint
        sphereL2Base) ∧
      Tendsto (fun k : ℕ ↦
        ‖riemannianGrad sphereL2Objective sphereL2Manifold sphereL2Constraint (x k)‖)
        atTop (𝓝 0) := by
  have hs := sphereL2_standing_assumptions
  obtain ⟨Δ_RL, hΔ, β_RL, hβ, K_B, hKB, x, d, α, hRL, hLS, hdir, _, hxmem, _, htend⟩ :=
    exists_projGrad_lineSearch_sequence (J := sphereL2Objective) sphereL2Retract sphereL2Proj
      sphereL2Constraint hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.1 (αbar := 1) (ρ := 1 / 2)
      (c := 1 / 4) zero_lt_one ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  exact ⟨hs.2.2.2.2.2.2.2.2, Δ_RL, hΔ, β_RL, hβ, K_B, hKB, x, d, α, hRL, hLS, hdir, hxmem,
    htend⟩

/-- Instantiation of Theorem 8.1 (`exists_projCG_trustRegion_sequence`) on the
infinite-dimensional unit sphere `S^∞ ⊂ ℓ²`. -/
theorem sphereL2_trustRegion_convergence :
    riemannianGrad sphereL2Objective sphereL2Manifold sphereL2Constraint sphereL2Base ≠ 0 ∧
    ∃ Δ_RL > 0, ∃ Δbar ∈ Set.Ioc 0 Δ_RL, ∃ Δ₀ ∈ Set.Ioc 0 Δbar, ∃ K_B : ℝ, K_B ≥ 1 ∧
      ∃ x : ℕ → Ell2Space, ∃ Δ : ℕ → ℝ,
      ∃ p : ∀ k : ℕ, feasibleTangent sphereL2Manifold sphereL2Constraint (x k),
      IsTrustRegionSequence sphereL2Objective sphereL2Retract sphereL2Proj sphereL2Constraint
        sphereL2Base Δ_RL Δbar Δ₀ (1 / 8) (1 / (2 * K_B ^ 2)) x Δ p ∧
      (∀ k : ℕ, 0 < Δ k ∧ Δ k ≤ Δbar ∧
        x k ∈ feasibleSublevel sphereL2Objective sphereL2Manifold sphereL2Constraint
          sphereL2Base) ∧
      Filter.liminf (fun k : ℕ ↦
        ‖riemannianGrad sphereL2Objective sphereL2Manifold sphereL2Constraint (x k)‖)
        Filter.atTop = 0 := by
  have hs := sphereL2_standing_assumptions
  let S := feasibleSublevel sphereL2Objective sphereL2Manifold sphereL2Constraint sphereL2Base
  have hSf := feasibleSublevel_subset_feasibleSet sphereL2Objective sphereL2Manifold
    sphereL2Constraint sphereL2Base
  have hSb := isBounded_feasibleSublevel sphereL2Objective sphereL2Manifold sphereL2Constraint
    sphereL2Base
  obtain ⟨β_RL, _, hRL⟩ := exists_isRadiallyLipschitzC1 sphereL2Objective sphereL2Retract
    sphereL2Proj sphereL2Constraint hSf hSb hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1
  let Δ_RL := uniformRetractRadius sphereL2Retract sphereL2Proj sphereL2Constraint S / 2
  have hΔRL : 0 < Δ_RL := hRL.2.1
  have hΔbar : Δ_RL ∈ Set.Ioc 0 Δ_RL := ⟨hΔRL, le_rfl⟩
  have hΔ₀ : (Δ_RL / 2) ∈ Set.Ioc 0 Δ_RL := ⟨half_pos hΔRL, half_le_self hΔRL.le⟩
  obtain ⟨K_B, hKB, x, Δ, p, hTR, hiter, _, hlim⟩ := exists_projCG_trustRegion_sequence
    (J := sphereL2Objective) sphereL2Retract sphereL2Proj sphereL2Constraint hs.2.2.1
    hs.2.2.2.1 hs.2.2.2.2.1 hs.2.1 hRL hΔbar hΔ₀ (rTilde := (1 / 8 : ℝ))
    ⟨by norm_num, by norm_num⟩ (1 / 2) (N_max := 5) (by decide)
  exact ⟨hs.2.2.2.2.2.2.2.2, Δ_RL, hΔRL, Δ_RL, hΔbar, Δ_RL / 2, hΔ₀, K_B, hKB, x, Δ, p, hTR,
    hiter, hlim⟩

end InfiniteDimWitness

end Papers.arxiv_2607_10861
