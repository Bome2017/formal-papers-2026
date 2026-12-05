module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natsuki Kurita, Hiroshi Kori, "Diagnosing
   parameter unidentifiability in stochastic dynamics with an application to flocking models",
   arXiv:2610.38615 (v1), https://arxiv.org/abs/2610.38615. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38615.AsymptoticDiagnostic
public import Papers.arxiv_2610_38615.FlockingModels

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Structural and Dynamical Parameter Unidentifiability in Flocking Models

This module formalizes the physical mechanism and asymptotic eigenvalue analysis of parameter
unidentifiability in the TK2020 and KR2021 flocking models from Section 4.4
(`\label{sec:physical_origin}`) and Supplementary Information Sections S3.3 and S5.3 of
`main_arxiv.tex` (arXiv:2610.38615v1):

1. **Two-agent TK2020 structural degeneracy ($N = 2$)**:
   Exact reduction of `socTK2020` for both agents $i \in \{0, 1\}$ to a function of
   $k^{\mathrm{coh}} - k^{\mathrm{sep}}$, invariance of the overdamped and inertial TK2020
   dynamics and QMLE contrast loss along $k^{\mathrm{coh}} - k^{\mathrm{sep}} = \mathrm{const}$,
   proof of `IsCompletelyDegenerate`, and direct instantiation of the $o(\sqrt{t}\log t)$
   eigenvalue envelope theorem.
2. **Resolution of TK2020 degeneracy for $N \ge 3$**:
   Explicit non-collinear three-agent configuration demonstrating that shifting
   $(k^{\mathrm{sep}}, k^{\mathrm{coh}}) \mapsto (k^{\mathrm{sep}} + s, k^{\mathrm{coh}} + s)$
   strictly alters `socTK2020` when $N = 3$.
3. **KR2021 linearization around $d^{\mathrm{eq}}$ and cubic remainder**:
   Definition of the linearized KR2021 interaction `socKR2021Linearized`, proof of the
   third-order remainder bound $|\tanh u - u| \le |u|^3 / 3$ and the resulting cubic deviation
   bound proportional to $\hat{k}^{\mathrm{pos}} m^3 (\|\boldsymbol{x}_j - \boldsymbol{x}_i\|
   - d^{\mathrm{eq}})^3$, complete degeneracy of the linearized KR2021 models along the
   hyperbolic manifold $\hat{k}^{\mathrm{pos}} m = \mathrm{const}$ with $o(\sqrt{t}\log t)$
   eigenvalue scaling, and non-invariance of the full nonlinear KR2021 interaction along
   $\hat{k}^{\mathrm{pos}} m = \mathrm{const}$.

## Main declarations

* `socTK2020_two_one`, `socTK2020_two_shift_invariant`: two-agent TK2020 collapse and invariance
  under equal shifts of $k^{\mathrm{sep}}$ and $k^{\mathrm{coh}}$.
* `overdampedTK2020_two_shift_invariant`, `contrastLoss_overdampedTK2020_two_shift_invariant`,
  `overdampedTK2020_two_isCompletelyDegenerate`, `overdampedTK2020_two_eigenvalue_envelope`:
  complete degeneracy, contrast-loss invariance, and $o(\sqrt{t}\log t)$ eigenvalue scaling for
  Overdamped-TK2020 with $N = 2$.
* `inertialTK2020_two_shift_invariant`, `inertialTK2020_two_isCompletelyDegenerate`,
  `inertialTK2020_two_eigenvalue_envelope`: complete degeneracy and $o(\sqrt{t}\log t)$
  eigenvalue scaling for Inertial-TK2020 with $N = 2$.
* `not_shift_invariant_socTK2020_three`: non-degeneracy of TK2020 on a non-collinear three-agent
  configuration.
* `socKR2021Linearized`, `socKR2021Linearized_def`, `abs_tanh_sub_self_le_cube_div_three`,
  `abs_socKR2021_sub_linearized_le`: linearized KR2021 interaction and cubic Taylor error bound.
* `overdampedKR2021LinearizedDrift`, `inertialKR2021LinearizedDrift`,
  `overdampedKR2021Linearized_hyperbolic_invariant`,
  `overdampedKR2021Linearized_isCompletelyDegenerate`,
  `overdampedKR2021Linearized_eigenvalue_envelope`, `not_hyperbolic_invariant_socKR2021`:
  complete degeneracy of linearized KR2021 along $\hat{k}^{\mathrm{pos}} m = \mathrm{const}$ and
  breaking of exact degeneracy by the nonlinear $\tanh$ term.

## Source correspondence

From `main_arxiv.tex` (arXiv:2610.38615v1):
* Section 4.4 (`\label{sec:physical_origin}`, Eq. (14)): `socTK2020_two_one`,
  `socTK2020_two_shift_invariant`, `overdampedTK2020_two_isCompletelyDegenerate`,
  `overdampedTK2020_two_eigenvalue_envelope`, `inertialTK2020_two_isCompletelyDegenerate`,
  `inertialTK2020_two_eigenvalue_envelope`, `not_shift_invariant_socTK2020_three`.
* Section 4.4 (`\label{eq:linearization_kr2021}`, cubic expansion): `socKR2021Linearized`,
  `abs_tanh_sub_self_le_cube_div_three`, `abs_socKR2021_sub_linearized_le`,
  `overdampedKR2021Linearized_hyperbolic_invariant`,
  `overdampedKR2021Linearized_isCompletelyDegenerate`,
  `overdampedKR2021Linearized_eigenvalue_envelope`, `not_hyperbolic_invariant_socKR2021`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_38615

noncomputable section

/-! ### 1. Two-Agent TK2020 Complete Degeneracy ($N = 2$) -/

private lemma neighborMeanPos_two_one {x : Fin 2 → EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≠ x 1) :
    neighborMeanPos x 1 = x 0 := by
  rw [neighborMeanPos_def, (voronoiNeighbors_two hx).2]; simp

private lemma neighborMeanVel_two_one (v₀ : ℝ) {x : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ≠ x 1) (θ : Fin 2 → ℝ) :
    neighborMeanVel v₀ x θ 1 = velocityVec v₀ (θ 0) := by
  rw [neighborMeanVel_def, (voronoiNeighbors_two hx).2]; simp

/-- Two-agent reduction of `socTK2020` for the second agent $i = 1$: for distinct positions
$\boldsymbol{x}_0 \neq \boldsymbol{x}_1$, $k^{\mathrm{sep}} = p_0$ and $k^{\mathrm{coh}} = p_1$
enter solely through their difference $p_1 - p_0$. -/
theorem socTK2020_two_one (v₀ : ℝ) {x : Fin 2 → EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≠ x 1)
    (θ : Fin 2 → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    socTK2020 v₀ x θ p 1 =
      inner ℝ
        ((p 1 - p 0) • unitVec (x 0 - x 1) +
          p 2 • unitVec (velocityVec v₀ (θ 0) - velocityVec v₀ (θ 1)))
        (perpUnitVec (θ 1)) := by
  rw [socTK2020_def, neighborMeanPos_two_one hx, neighborMeanVel_two_one v₀ hx θ,
    (voronoiNeighbors_two hx).2]
  simp only [Finset.card_singleton, Nat.cast_one, inv_one, one_smul, Finset.sum_singleton]
  congr 1; module

/-- Shift invariance of `socTK2020` for $N = 2$ distinct agents: shifting
$(k^{\mathrm{sep}}, k^{\mathrm{coh}}) \mapsto (k^{\mathrm{sep}} + s, k^{\mathrm{coh}} + s)$
leaves $\omega_i^{\mathrm{soc}}$ unchanged for every $i \in \mathrm{Fin}\,2$. -/
theorem socTK2020_two_shift_invariant (v₀ : ℝ) {x : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ≠ x 1) (θ : Fin 2 → ℝ) (p : EuclideanSpace ℝ (Fin 3)) (s : ℝ) (i : Fin 2) :
    socTK2020 v₀ x θ
        (p + s • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))) i =
      socTK2020 v₀ x θ p i := by
  fin_cases i
  · change socTK2020 v₀ x θ
        (p + s • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))) 0 =
      socTK2020 v₀ x θ p 0
    rw [socTK2020_two v₀ hx, socTK2020_two v₀ hx]; simp
  · change socTK2020 v₀ x θ
        (p + s • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))) 1 =
      socTK2020 v₀ x θ p 1
    rw [socTK2020_two_one v₀ hx, socTK2020_two_one v₀ hx]; simp

/-- Direction vector $(0, 1, 1, 0) \in \mathbb{R}^4$ tangent to $k^{\mathrm{coh}} -
k^{\mathrm{sep}} = \mathrm{const}$ in Overdamped-TK2020. -/
def overdampedTK2020DegenerateDir : EuclideanSpace ℝ (Fin 4) :=
  EuclideanSpace.single 1 (1 : ℝ) + EuclideanSpace.single 2 (1 : ℝ)

/-- Shift invariance of Overdamped-TK2020 drift and diffusion ($N = 2$) along
$k^{\mathrm{coh}} - k^{\mathrm{sep}} = \mathrm{const}$ whenever the two agents have distinct
positions. -/
theorem overdampedTK2020_two_shift_invariant (v₀ : ℝ)
    (X : EuclideanSpace ℝ (Fin 2)) {Y : EuclideanSpace ℝ (Fin (2 * 2))}
    (hY : unpackPos Y 0 ≠ unpackPos Y 1) (p : EuclideanSpace ℝ (Fin 4)) (s : ℝ) (i : Fin 2) :
    overdampedTK2020Drift v₀ X Y (p + s • overdampedTK2020DegenerateDir) i =
      overdampedTK2020Drift v₀ X Y p i ∧
    overdampedTK2020Diffusion X Y (p + s • overdampedTK2020DegenerateDir) i =
      overdampedTK2020Diffusion X Y p i := by
  refine ⟨?_, ?_⟩
  · have hp1 : (p + s • overdampedTK2020DegenerateDir) 1 = p 1 + s := by
      simp [overdampedTK2020DegenerateDir]
    have hp2 : (p + s • overdampedTK2020DegenerateDir) 2 = p 2 + s := by
      simp [overdampedTK2020DegenerateDir]
    have hp3 : (p + s • overdampedTK2020DegenerateDir) 3 = p 3 := by
      simp [overdampedTK2020DegenerateDir]
    fin_cases i
    · change overdampedTK2020Drift v₀ X Y (p + s • overdampedTK2020DegenerateDir) 0 =
        overdampedTK2020Drift v₀ X Y p 0
      simp only [overdampedTK2020Drift_apply, (voronoiNeighbors_two hY).1,
        neighborMeanPos_def, Finset.card_singleton, Nat.cast_one, inv_one, one_smul,
        Finset.sum_singleton, hp1, hp2, hp3]
      congr 1; module
    · change overdampedTK2020Drift v₀ X Y (p + s • overdampedTK2020DegenerateDir) 1 =
        overdampedTK2020Drift v₀ X Y p 1
      simp only [overdampedTK2020Drift_apply, (voronoiNeighbors_two hY).2,
        neighborMeanPos_def, Finset.card_singleton, Nat.cast_one, inv_one, one_smul,
        Finset.sum_singleton, hp1, hp2, hp3]
      congr 1; module
  · simp [overdampedTK2020Diffusion_apply, overdampedTK2020DegenerateDir]

/-- Exact invariance of the QMLE contrast loss $\mathcal{L}_t(\boldsymbol{p})$ for $N = 2$
Overdamped-TK2020 along the degenerate line $k^{\mathrm{coh}} - k^{\mathrm{sep}} =
\mathrm{const}$. -/
theorem contrastLoss_overdampedTK2020_two_shift_invariant (v₀ Δt : ℝ)
    (X : ℕ → EuclideanSpace ℝ (Fin 2)) (Y : ℕ → EuclideanSpace ℝ (Fin (2 * 2)))
    (hY : ∀ n, unpackPos (Y n) 0 ≠ unpackPos (Y n) 1)
    (t : ℕ) (p : EuclideanSpace ℝ (Fin 4)) (s : ℝ) :
    contrastLoss (overdampedTK2020Drift v₀) overdampedTK2020Diffusion Δt X Y t
        (p + s • overdampedTK2020DegenerateDir) =
      contrastLoss (overdampedTK2020Drift v₀) overdampedTK2020Diffusion Δt X Y t p := by
  simp only [contrastLoss_def, contrastTerm_def, qmleResidual_def]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨ha, hσ⟩ := overdampedTK2020_two_shift_invariant v₀ (X n) (hY n) p s i
  rw [ha, hσ]

/-- Two-agent Overdamped-TK2020 is completely degenerate at every parameter vector $p^*$ whenever
the two agents have distinct positions almost surely at each time step. -/
theorem overdampedTK2020_two_isCompletelyDegenerate (v₀ : ℝ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin (2 * 2)))
    (P : Measure Ω)
    (hY : ∀ n, ∀ᵐ ω ∂P, unpackPos (Y n ω) 0 ≠ unpackPos (Y n ω) 1)
    (p_star : EuclideanSpace ℝ (Fin 4)) :
    IsCompletelyDegenerate (overdampedTK2020Drift v₀) overdampedTK2020Diffusion X Y P p_star := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun s ↦ p_star + s • overdampedTK2020DegenerateDir
  have hγ_deriv : HasDerivAt γ overdampedTK2020DegenerateDir 0 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).smul_const overdampedTK2020DegenerateDir).const_add p_star
    simpa only [id_eq, one_smul] using hd
  refine ⟨γ, by simp [γ], hγ_deriv.differentiableAt, fun h0 ↦ ?_, fun n ↦ ?_⟩
  · have h1 := congrFun (congrArg WithLp.ofLp h0) 1
    rw [hγ_deriv.deriv] at h1
    simp [overdampedTK2020DegenerateDir] at h1
  · filter_upwards [hY n] with ω hω i
    exact ⟨Eventually.of_forall fun s ↦
        (overdampedTK2020_two_shift_invariant v₀ (X n ω) hω p_star s i).1,
      Eventually.of_forall fun s ↦
        (overdampedTK2020_two_shift_invariant v₀ (X n ω) hω p_star s i).2⟩

/-- **Sublinear $o(\sqrt{t}\log t)$ eigenvalue envelope for two-agent Overdamped-TK2020**:
instantiation of the general complete-degeneracy scaling theorem to $N = 2$ Overdamped-TK2020. -/
theorem overdampedTK2020_two_eigenvalue_envelope (v₀ : ℝ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Pset : Set (EuclideanSpace ℝ (Fin 4))} {Δt : ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin (2 * 2))}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {p_star : EuclideanSpace ℝ (Fin 4)}
    (hreg : IsSdeRegular (overdampedTK2020Drift (N := 2) v₀)
      (overdampedTK2020Diffusion (N := 2)) Pset)
    (hmeas : IsSdeMeasurable (overdampedTK2020Drift (N := 2) v₀)
      (overdampedTK2020Diffusion (N := 2)))
    (hΔt : 0 < Δt) (hp_star : p_star ∈ Pset)
    (hEM : IsEulerMaruyamaTrajectory (overdampedTK2020Drift (N := 2) v₀)
      (overdampedTK2020Diffusion (N := 2)) Δt hΔt X Y ℱ P p_star)
    (hint : IsQmleIntegrable (overdampedTK2020Drift (N := 2) v₀)
      (overdampedTK2020Diffusion (N := 2)) X Y P p_star)
    (hY : ∀ n, ∀ᵐ ω ∂P, unpackPos (Y n ω) 0 ≠ unpackPos (Y n ω) 1)
    (hM_sq_int : ∀ k, Integrable (fun ω ↦
      ‖logHessianMartingale (overdampedTK2020Drift (N := 2) v₀)
          (overdampedTK2020Diffusion (N := 2)) Δt X Y ℱ P p_star (k + 1) ω -
        logHessianMartingale (overdampedTK2020Drift (N := 2) v₀)
          (overdampedTK2020Diffusion (N := 2)) Δt X Y ℱ P p_star k ω‖ ^ 2) P)
    (hM_cond_bdd : ∃ C : ℝ, 0 < C ∧ ∀ k, ∀ᵐ ω ∂P,
      P[fun ω' ↦ ‖logHessianMartingale (overdampedTK2020Drift (N := 2) v₀)
          (overdampedTK2020Diffusion (N := 2)) Δt X Y ℱ P p_star (k + 1) ω' -
        logHessianMartingale (overdampedTK2020Drift (N := 2) v₀)
          (overdampedTK2020Diffusion (N := 2)) Δt X Y ℱ P p_star k ω'‖ ^ 2 | ℱ k] ω ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦
      (logHessian (overdampedTK2020Drift (N := 2) v₀)
        (overdampedTK2020Diffusion (N := 2))
        Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t (paramLog p_star)).lambdaMin /
        (Real.sqrt (t : ℝ) * Real.log (t : ℝ))) atTop (𝓝 0) :=
  eigenvalue_envelope_completely_degenerate hreg hmeas hΔt hp_star hEM hint
    (overdampedTK2020_two_isCompletelyDegenerate v₀ X Y P hY p_star) hM_sq_int hM_cond_bdd

/-- Direction vector $(0, 0, 1, 1, 0) \in \mathbb{R}^5$ tangent to $k^{\mathrm{coh}} -
k^{\mathrm{sep}} = \mathrm{const}$ in Inertial-TK2020. -/
def inertialTK2020DegenerateDir : EuclideanSpace ℝ (Fin 5) :=
  EuclideanSpace.single 2 (1 : ℝ) + EuclideanSpace.single 3 (1 : ℝ)

/-- Shift invariance of Inertial-TK2020 drift and diffusion ($N = 2$) along
$k^{\mathrm{coh}} - k^{\mathrm{sep}} = \mathrm{const}$ whenever the two agents have distinct
positions. -/
theorem inertialTK2020_two_shift_invariant (v₀ : ℝ)
    (X : EuclideanSpace ℝ (Fin 2)) {Y : EuclideanSpace ℝ (Fin (3 * 2))}
    (hY : unpackInertialPos Y 0 ≠ unpackInertialPos Y 1)
    (p : EuclideanSpace ℝ (Fin 5)) (s : ℝ) (i : Fin 2) :
    inertialTK2020Drift v₀ X Y (p + s • inertialTK2020DegenerateDir) i =
      inertialTK2020Drift v₀ X Y p i ∧
    inertialTK2020Diffusion X Y (p + s • inertialTK2020DegenerateDir) i =
      inertialTK2020Diffusion X Y p i := by
  refine ⟨?_, ?_⟩
  · have hp1 : (p + s • inertialTK2020DegenerateDir) 1 = p 1 := by
      simp [inertialTK2020DegenerateDir]
    have hp2 : (p + s • inertialTK2020DegenerateDir) 2 = p 2 + s := by
      simp [inertialTK2020DegenerateDir]
    have hp3 : (p + s • inertialTK2020DegenerateDir) 3 = p 3 + s := by
      simp [inertialTK2020DegenerateDir]
    have hp4 : (p + s • inertialTK2020DegenerateDir) 4 = p 4 := by
      simp [inertialTK2020DegenerateDir]
    fin_cases i
    · change inertialTK2020Drift v₀ X Y (p + s • inertialTK2020DegenerateDir) 0 =
        inertialTK2020Drift v₀ X Y p 0
      simp only [inertialTK2020Drift_apply, (voronoiNeighbors_two hY).1,
        neighborMeanPos_def, Finset.card_singleton, Nat.cast_one, inv_one, one_smul,
        Finset.sum_singleton, hp1, hp2, hp3, hp4]
      refine congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦
        -((X 0 - inner ℝ z (perpUnitVec (unpackInertialTheta Y 0))) / p 1)) ?_
      module
    · change inertialTK2020Drift v₀ X Y (p + s • inertialTK2020DegenerateDir) 1 =
        inertialTK2020Drift v₀ X Y p 1
      simp only [inertialTK2020Drift_apply, (voronoiNeighbors_two hY).2,
        neighborMeanPos_def, Finset.card_singleton, Nat.cast_one, inv_one, one_smul,
        Finset.sum_singleton, hp1, hp2, hp3, hp4]
      refine congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦
        -((X 1 - inner ℝ z (perpUnitVec (unpackInertialTheta Y 1))) / p 1)) ?_
      module
  · simp [inertialTK2020Diffusion_apply, inertialTK2020DegenerateDir]

/-- Two-agent Inertial-TK2020 is completely degenerate at every parameter vector $p^*$ whenever
the two agents have distinct positions almost surely at each time step. -/
theorem inertialTK2020_two_isCompletelyDegenerate (v₀ : ℝ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin (3 * 2)))
    (P : Measure Ω)
    (hY : ∀ n, ∀ᵐ ω ∂P, unpackInertialPos (Y n ω) 0 ≠ unpackInertialPos (Y n ω) 1)
    (p_star : EuclideanSpace ℝ (Fin 5)) :
    IsCompletelyDegenerate (inertialTK2020Drift v₀) inertialTK2020Diffusion X Y P p_star := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 5) := fun s ↦ p_star + s • inertialTK2020DegenerateDir
  have hγ_deriv : HasDerivAt γ inertialTK2020DegenerateDir 0 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).smul_const inertialTK2020DegenerateDir).const_add p_star
    simpa only [id_eq, one_smul] using hd
  refine ⟨γ, by simp [γ], hγ_deriv.differentiableAt, fun h0 ↦ ?_, fun n ↦ ?_⟩
  · have h1 := congrFun (congrArg WithLp.ofLp h0) 2
    rw [hγ_deriv.deriv] at h1
    simp [inertialTK2020DegenerateDir] at h1
  · filter_upwards [hY n] with ω hω i
    exact ⟨Eventually.of_forall fun s ↦
        (inertialTK2020_two_shift_invariant v₀ (X n ω) hω p_star s i).1,
      Eventually.of_forall fun s ↦
        (inertialTK2020_two_shift_invariant v₀ (X n ω) hω p_star s i).2⟩

/-- **Sublinear $o(\sqrt{t}\log t)$ eigenvalue envelope for two-agent Inertial-TK2020**:
instantiation of the general complete-degeneracy scaling theorem to $N = 2$ Inertial-TK2020. -/
theorem inertialTK2020_two_eigenvalue_envelope (v₀ : ℝ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Pset : Set (EuclideanSpace ℝ (Fin 5))} {Δt : ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin (3 * 2))}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {p_star : EuclideanSpace ℝ (Fin 5)}
    (hreg : IsSdeRegular (inertialTK2020Drift (N := 2) v₀)
      (inertialTK2020Diffusion (N := 2)) Pset)
    (hmeas : IsSdeMeasurable (inertialTK2020Drift (N := 2) v₀)
      (inertialTK2020Diffusion (N := 2)))
    (hΔt : 0 < Δt) (hp_star : p_star ∈ Pset)
    (hEM : IsEulerMaruyamaTrajectory (inertialTK2020Drift (N := 2) v₀)
      (inertialTK2020Diffusion (N := 2)) Δt hΔt X Y ℱ P p_star)
    (hint : IsQmleIntegrable (inertialTK2020Drift (N := 2) v₀)
      (inertialTK2020Diffusion (N := 2)) X Y P p_star)
    (hY : ∀ n, ∀ᵐ ω ∂P, unpackInertialPos (Y n ω) 0 ≠ unpackInertialPos (Y n ω) 1)
    (hM_sq_int : ∀ k, Integrable (fun ω ↦
      ‖logHessianMartingale (inertialTK2020Drift (N := 2) v₀)
          (inertialTK2020Diffusion (N := 2)) Δt X Y ℱ P p_star (k + 1) ω -
        logHessianMartingale (inertialTK2020Drift (N := 2) v₀)
          (inertialTK2020Diffusion (N := 2)) Δt X Y ℱ P p_star k ω‖ ^ 2) P)
    (hM_cond_bdd : ∃ C : ℝ, 0 < C ∧ ∀ k, ∀ᵐ ω ∂P,
      P[fun ω' ↦ ‖logHessianMartingale (inertialTK2020Drift (N := 2) v₀)
          (inertialTK2020Diffusion (N := 2)) Δt X Y ℱ P p_star (k + 1) ω' -
        logHessianMartingale (inertialTK2020Drift (N := 2) v₀)
          (inertialTK2020Diffusion (N := 2)) Δt X Y ℱ P p_star k ω'‖ ^ 2 | ℱ k] ω ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦
      (logHessian (inertialTK2020Drift (N := 2) v₀)
        (inertialTK2020Diffusion (N := 2))
        Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t (paramLog p_star)).lambdaMin /
        (Real.sqrt (t : ℝ) * Real.log (t : ℝ))) atTop (𝓝 0) :=
  eigenvalue_envelope_completely_degenerate hreg hmeas hΔt hp_star hEM hint
    (inertialTK2020_two_isCompletelyDegenerate v₀ X Y P hY p_star) hM_sq_int hM_cond_bdd

/-! ### 2. Resolution of TK2020 Degeneracy for $N \ge 3$ -/

/-- **Non-degeneracy of TK2020 for $N = 3$**: on the non-collinear configuration
$\boldsymbol{x}_0 = (0, 0), \boldsymbol{x}_1 = (1, 0), \boldsymbol{x}_2 = (0, 2)$ with
$\boldsymbol{\theta} = (0, 0, 0)$, shifting $(k^{\mathrm{sep}}, k^{\mathrm{coh}}) \mapsto
(k^{\mathrm{sep}} + s, k^{\mathrm{coh}} + s)$ for any $s \neq 0$ strictly alters
$\omega_0^{\mathrm{soc}}$, breaking the $N = 2$ structural degeneracy. -/
theorem not_shift_invariant_socTK2020_three (p : EuclideanSpace ℝ (Fin 3)) {s : ℝ} (hs : s ≠ 0) :
    ∃ (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) (θ : Fin 3 → ℝ),
      socTK2020 1 x θ
          (p + s • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))) 0 ≠
        socTK2020 1 x θ p 0 := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![
    WithLp.toLp 2 (fun c : Fin 2 ↦ if c = 0 then (0 : ℝ) else 0),
    WithLp.toLp 2 (fun c : Fin 2 ↦ if c = 0 then (1 : ℝ) else 0),
    WithLp.toLp 2 (fun c : Fin 2 ↦ if c = 0 then (0 : ℝ) else 2)]
  let θ : Fin 3 → ℝ := fun _ ↦ 0
  refine ⟨x, θ, ?_⟩
  have hx0_mem : x 0 ∈ Set.range x := ⟨0, rfl⟩
  have hx1_mem : x 1 ∈ Set.range x := ⟨1, rfl⟩
  have hx2_mem : x 2 ∈ Set.range x := ⟨2, rfl⟩
  have hnc : ¬ Collinear ℝ (Set.range x) := by
    rw [collinear_iff_of_mem hx0_mem]
    rintro ⟨v, hv⟩
    obtain ⟨t₁, ht₁⟩ := hv (x 1) hx1_mem
    obtain ⟨t₂, ht₂⟩ := hv (x 2) hx2_mem
    have ht₁0 : t₁ * v 0 = 1 := by simpa [x] using (congrFun (congrArg WithLp.ofLp ht₁) 0).symm
    have ht₁1 : t₁ * v 1 = 0 := by simpa [x] using (congrFun (congrArg WithLp.ofLp ht₁) 1).symm
    have ht₂0 : t₂ * v 0 = 0 := by simpa [x] using (congrFun (congrArg WithLp.ofLp ht₂) 0).symm
    have ht₂1 : t₂ * v 1 = 2 := by simpa [x] using (congrFun (congrArg WithLp.ofLp ht₂) 1).symm
    have hv0 : v 0 ≠ 0 := right_ne_zero_of_mul (ht₁0 ▸ one_ne_zero)
    have ht₂ : t₂ = 0 := (mul_eq_zero.mp ht₂0).resolve_right hv0
    simp [ht₂] at ht₂1
  have hN0 : voronoiNeighbors x 0 = {1, 2} := by
    rw [voronoiNeighbors_three_of_not_collinear hnc 0]
    ext j; fin_cases j <;> simp
  have hperp : perpUnitVec (θ 0) =
      WithLp.toLp 2 (fun c : Fin 2 ↦ if c = 0 then (0 : ℝ) else 1) := by
    ext c; fin_cases c <;> simp [perpUnitVec_def, θ]
  have hinner_perp : ∀ u : EuclideanSpace ℝ (Fin 2), inner ℝ u (perpUnitVec (θ 0)) = u 1 := by
    intro u; rw [PiLp.inner_apply, Fin.sum_univ_two, hperp]; simp
  have hx10 : x 1 - x 0 = WithLp.toLp 2 (fun c : Fin 2 ↦ if c = 0 then (1 : ℝ) else 0) := by
    ext c; fin_cases c <;> simp [x]
  have hx20 : x 2 - x 0 = WithLp.toLp 2 (fun c : Fin 2 ↦ if c = 0 then (0 : ℝ) else 2) := by
    ext c; fin_cases c <;> simp [x]
  have hn10 : ‖x 1 - x 0‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, hx10]; norm_num
  have hn20 : ‖x 2 - x 0‖ = 2 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, hx20]; norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm1 : ‖WithLp.toLp 2 (fun c : Fin 2 ↦ if c = 0 then (1 : ℝ) else 0)‖ = 1 := by
    rw [← hx10]; exact hn10
  have hnorm2 : ‖WithLp.toLp 2 (fun c : Fin 2 ↦ if c = 0 then (0 : ℝ) else 2)‖ = 2 := by
    rw [← hx20]; exact hn20
  have hmean : neighborMeanPos x 0 - x 0 =
      WithLp.toLp 2 (fun c : Fin 2 ↦ if c = 0 then (1 / 2 : ℝ) else 1) := by
    rw [neighborMeanPos_def, hN0]
    ext c; fin_cases c <;> simp [x]
  have hnmean : ‖neighborMeanPos x 0 - x 0‖ = Real.sqrt (5 / 4) := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, hmean]; norm_num
  have hnorm_mean : ‖WithLp.toLp 2 (fun c : Fin 2 ↦ if c = 0 then (1 / 2 : ℝ) else 1)‖ =
      Real.sqrt (5 / 4) := by
    rw [← hmean]; exact hnmean
  have heval : ∀ q : EuclideanSpace ℝ (Fin 3),
      socTK2020 1 x θ q 0 = -q 0 / 2 + q 1 * (1 / Real.sqrt (5 / 4)) := by
    intro q
    simp only [socTK2020_def, hinner_perp]
    rw [hN0, Finset.card_insert_of_notMem (by decide : (1 : Fin 3) ∉ ({2} : Finset _)),
      Finset.card_singleton,
      Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset _)),
      Finset.sum_singleton, unitVec_def, unitVec_def, unitVec_def, unitVec_def,
      hx10, hx20, hnorm1, hnorm2, hmean, hnorm_mean, neighborMeanVel_def, velocityVec_def]
    norm_num [Fin.sum_univ_two, θ]
    ring
  intro heq
  rw [heval, heval] at heq
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul] at heq
  norm_num at heq
  have hcoeff : s * (Real.sqrt 4 / Real.sqrt 5 - 1 / 2) = 0 := by linarith
  have hne : Real.sqrt 4 / Real.sqrt 5 - 1 / 2 ≠ 0 := by
    intro h0
    have hsq : (Real.sqrt 4 / Real.sqrt 5) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [sub_eq_zero.mp h0]
    rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact hs ((mul_eq_zero.mp hcoeff).resolve_right hne)

/-! ### 3. KR2021 Linearization Around $d^{\mathrm{eq}}$ and Cubic Remainder -/

/-- Linearized Klamser--Romanczuk (KR2021) interaction around the equilibrium distance
$d^{\mathrm{eq}} = p_3$:
$\omega_i^{\mathrm{soc,lin}} = \frac{1}{|\mathcal{N}_i|} \sum_{j \in \mathcal{N}_i}
[k^{\mathrm{alg}}\sin(\theta_j - \theta_i) + \hat{k}^{\mathrm{pos}} m
(\|\boldsymbol{x}_j - \boldsymbol{x}_i\| - d^{\mathrm{eq}})\sin\phi_{ij}]$. -/
def socKR2021Linearized {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin 4)) (i : Fin N) : ℝ :=
  ((voronoiNeighbors x i).card : ℝ)⁻¹ *
    ∑ j ∈ voronoiNeighbors x i,
      (p 0 * Real.sin (θ j - θ i) +
        p 1 * p 2 * (‖x j - x i‖ - p 3) * Real.sin (bearingAngle (x j - x i) (θ i)))

/-- Definitional equality for `socKR2021Linearized`. -/
lemma socKR2021Linearized_def {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin 4)) (i : Fin N) :
    socKR2021Linearized x θ p i =
      ((voronoiNeighbors x i).card : ℝ)⁻¹ *
        ∑ j ∈ voronoiNeighbors x i,
          (p 0 * Real.sin (θ j - θ i) +
            p 1 * p 2 * (‖x j - x i‖ - p 3) * Real.sin (bearingAngle (x j - x i) (θ i))) := rfl

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - (Real.tanh x) ^ 2) x := by
  have heq : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  convert hd using 1
  change 1 - (Real.sinh x / Real.cosh x) ^ 2 =
    (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hid : (Real.cosh x) ^ 2 - (Real.sinh x) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  field_simp [hcosh]

private lemma differentiable_tanh : Differentiable ℝ Real.tanh :=
  fun x ↦ (hasDerivAt_tanh x).differentiableAt

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos x).le

private lemma tanh_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.tanh u ≤ u := by
  have hmono : MonotoneOn (fun t : ℝ ↦ t - Real.tanh t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_id.sub differentiable_tanh.continuous).continuousOn
      (fun t _ ↦ (differentiableAt_id.sub (differentiable_tanh t)).differentiableWithinAt)
      fun t _ ↦ ?_
    have hd : HasDerivAt (fun r : ℝ ↦ r - Real.tanh r) (1 - (1 - (Real.tanh t) ^ 2)) t :=
      (hasDerivAt_id t).sub (hasDerivAt_tanh t)
    rw [hd.deriv]
    have : 1 - (1 - (Real.tanh t) ^ 2) = (Real.tanh t) ^ 2 := by ring
    rw [this]; exact sq_nonneg (Real.tanh t)
  have h0 := hmono le_rfl hu hu
  simp only [sub_zero, Real.tanh_zero] at h0
  linarith

/-- Cubic Taylor bound $|\tanh u - u| \le |u|^3 / 3$ for all $u \in \mathbb{R}$. -/
theorem abs_tanh_sub_self_le_cube_div_three (u : ℝ) : |Real.tanh u - u| ≤ |u| ^ 3 / 3 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.tanh t ∧ t - Real.tanh t ≤ t ^ 3 / 3 := by
    intro t ht
    refine ⟨sub_nonneg.mpr (tanh_le_self_of_nonneg ht), ?_⟩
    have hmono : MonotoneOn (fun s : ℝ ↦ s ^ 3 / 3 - (s - Real.tanh s)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (((continuous_id.pow 3).div_const 3).sub
          (continuous_id.sub differentiable_tanh.continuous)).continuousOn
        (fun s _ ↦ ((((differentiableAt_id (x := s)).pow 3).div_const 3).sub
          (differentiableAt_id.sub (differentiable_tanh s))).differentiableWithinAt)
        fun s hs ↦ ?_
      rw [interior_Ici] at hs
      have hs0 : 0 ≤ s := le_of_lt hs
      have hderiv : deriv (fun r : ℝ ↦ r ^ 3 / 3 - (r - Real.tanh r)) s =
          s ^ 2 - (Real.tanh s) ^ 2 := by
        have hd : HasDerivAt (fun r : ℝ ↦ r ^ 3 / 3 - (r - Real.tanh r))
            ((3 : ℕ) * id s ^ (3 - 1) * 1 / 3 - (1 - (1 - (Real.tanh s) ^ 2))) s :=
          (((hasDerivAt_id s).pow 3).div_const 3).sub
            ((hasDerivAt_id s).sub (hasDerivAt_tanh s))
        rw [hd.deriv]; dsimp only [id_eq]; norm_num
      rw [hderiv]
      have h1 : 0 ≤ s - Real.tanh s := sub_nonneg.mpr (tanh_le_self_of_nonneg hs0)
      have h2 : 0 ≤ s + Real.tanh s := add_nonneg hs0 (tanh_nonneg_of_nonneg hs0)
      nlinarith
    have h0 := hmono le_rfl ht ht
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      Real.tanh_zero] at h0
    linarith
  rcases le_total 0 u with hu | hu
  · obtain ⟨h1, h2⟩ := hnonneg u hu
    rw [abs_sub_comm, abs_of_nonneg h1, abs_of_nonneg hu]
    exact h2
  · have hu' : 0 ≤ -u := neg_nonneg.mpr hu
    obtain ⟨h1, h2⟩ := hnonneg (-u) hu'
    simp only [Real.tanh_neg, sub_neg_eq_add] at h1 h2
    have heq : -u + Real.tanh u = Real.tanh u - u := by rw [add_comm, sub_eq_add_neg]
    rw [heq] at h1 h2
    rw [abs_of_nonneg h1, abs_of_nonpos hu]
    exact h2

/-- Cubic approximation error between `socKR2021` and `socKR2021Linearized` around
$d^{\mathrm{eq}} = p_3$:
$|\omega_i^{\mathrm{soc}} - \omega_i^{\mathrm{soc,lin}}| \le
\frac{|\hat{k}^{\mathrm{pos}}|\,|m|^3}{3|\mathcal{N}_i|} \sum_{j \in \mathcal{N}_i}
\lvert\|\boldsymbol{x}_j - \boldsymbol{x}_i\| - d^{\mathrm{eq}}\rvert^3 |\sin\phi_{ij}|$. -/
theorem abs_socKR2021_sub_linearized_le {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin 4)) (i : Fin N) :
    |socKR2021 x θ p i - socKR2021Linearized x θ p i| ≤
      (|p 1| * |p 2| ^ 3 / 3) * ((voronoiNeighbors x i).card : ℝ)⁻¹ *
        ∑ j ∈ voronoiNeighbors x i,
          |‖x j - x i‖ - p 3| ^ 3 * |Real.sin (bearingAngle (x j - x i) (θ i))| := by
  rw [socKR2021_def, socKR2021Linearized_def, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), ← Finset.sum_sub_distrib]
  have hsum : |∑ j ∈ voronoiNeighbors x i,
        ((p 0 * Real.sin (θ j - θ i) +
            p 1 * Real.tanh (p 2 * (‖x j - x i‖ - p 3)) *
              Real.sin (bearingAngle (x j - x i) (θ i))) -
          (p 0 * Real.sin (θ j - θ i) +
            p 1 * p 2 * (‖x j - x i‖ - p 3) * Real.sin (bearingAngle (x j - x i) (θ i))))| ≤
      ∑ j ∈ voronoiNeighbors x i,
        (|p 1| * |p 2| ^ 3 / 3) *
          (|‖x j - x i‖ - p 3| ^ 3 * |Real.sin (bearingAngle (x j - x i) (θ i))|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hdiff : (p 0 * Real.sin (θ j - θ i) +
          p 1 * Real.tanh (p 2 * (‖x j - x i‖ - p 3)) *
            Real.sin (bearingAngle (x j - x i) (θ i))) -
        (p 0 * Real.sin (θ j - θ i) +
          p 1 * p 2 * (‖x j - x i‖ - p 3) * Real.sin (bearingAngle (x j - x i) (θ i))) =
        p 1 * (Real.tanh (p 2 * (‖x j - x i‖ - p 3)) - p 2 * (‖x j - x i‖ - p 3)) *
          Real.sin (bearingAngle (x j - x i) (θ i)) := by ring
    rw [hdiff, abs_mul, abs_mul]
    have hcube := abs_tanh_sub_self_le_cube_div_three (p 2 * (‖x j - x i‖ - p 3))
    rw [abs_mul, mul_pow] at hcube
    calc |p 1| * |Real.tanh (p 2 * (‖x j - x i‖ - p 3)) - p 2 * (‖x j - x i‖ - p 3)| *
          |Real.sin (bearingAngle (x j - x i) (θ i))|
        ≤ |p 1| * (|p 2| ^ 3 * |‖x j - x i‖ - p 3| ^ 3 / 3) *
            |Real.sin (bearingAngle (x j - x i) (θ i))| := by
          gcongr
      _ = (|p 1| * |p 2| ^ 3 / 3) *
            (|‖x j - x i‖ - p 3| ^ 3 * |Real.sin (bearingAngle (x j - x i) (θ i))|) := by ring
  calc ((voronoiNeighbors x i).card : ℝ)⁻¹ *
        |∑ j ∈ voronoiNeighbors x i, _|
      ≤ ((voronoiNeighbors x i).card : ℝ)⁻¹ *
          ∑ j ∈ voronoiNeighbors x i,
            (|p 1| * |p 2| ^ 3 / 3) *
              (|‖x j - x i‖ - p 3| ^ 3 * |Real.sin (bearingAngle (x j - x i) (θ i))|) := by
        gcongr
    _ = (|p 1| * |p 2| ^ 3 / 3) * ((voronoiNeighbors x i).card : ℝ)⁻¹ *
          ∑ j ∈ voronoiNeighbors x i,
            |‖x j - x i‖ - p 3| ^ 3 * |Real.sin (bearingAngle (x j - x i) (θ i))| := by
        rw [← Finset.mul_sum]; ring

/-- Overdamped linearized KR2021 drift ($d_p = 5$, $p_0 = \sigma_\theta$, $p_1 = k^{\mathrm{alg}}$,
$p_2 = \hat{k}^{\mathrm{pos}}$, $p_3 = m$, $p_4 = d^{\mathrm{eq}}$). -/
def overdampedKR2021LinearizedDrift {N : ℕ} (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (p : EuclideanSpace ℝ (Fin 5)) (i : Fin N) : ℝ :=
  overdampedDrift socKR2021Linearized X Y p i

/-- Inertial linearized KR2021 drift ($d_p = 6$, $p_0 = \sigma_\omega$, $p_1 = \tau$,
$p_2 = k^{\mathrm{alg}}$, $p_3 = \hat{k}^{\mathrm{pos}}$, $p_4 = m$, $p_5 = d^{\mathrm{eq}}$). -/
def inertialKR2021LinearizedDrift {N : ℕ} (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (p : EuclideanSpace ℝ (Fin 6)) (i : Fin N) : ℝ :=
  inertialDrift socKR2021Linearized X Y p i

/-- Hyperbolic reparameterization curve $s \mapsto (\sigma_\theta, k^{\mathrm{alg}},
\hat{k}^{\mathrm{pos}} e^s, m e^{-s}, d^{\mathrm{eq}})$ along the degenerate manifold
$\hat{k}^{\mathrm{pos}} m = \mathrm{const}$ in Overdamped-KR2021. -/
def kr2021HyperbolicCurve (p : EuclideanSpace ℝ (Fin 5)) (s : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![p 0, p 1, p 2 * Real.exp s, p 3 * Real.exp (-s), p 4]

/-- Exact invariance of `overdampedKR2021LinearizedDrift` and `overdampedKR2021Diffusion`
along `kr2021HyperbolicCurve` ($\hat{k}^{\mathrm{pos}} m = \mathrm{const}$). -/
theorem overdampedKR2021Linearized_hyperbolic_invariant {N : ℕ}
    (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (2 * N)))
    (p : EuclideanSpace ℝ (Fin 5)) (s : ℝ) (i : Fin N) :
    overdampedKR2021LinearizedDrift X Y (kr2021HyperbolicCurve p s) i =
      overdampedKR2021LinearizedDrift X Y p i ∧
    overdampedKR2021Diffusion X Y (kr2021HyperbolicCurve p s) i =
      overdampedKR2021Diffusion X Y p i := by
  have h1 : tailParams (d_soc := 4) 1 (kr2021HyperbolicCurve p s) 0 =
      tailParams (d_soc := 4) 1 p 0 := by simp [tailParams_apply, kr2021HyperbolicCurve]
  have h2 : tailParams (d_soc := 4) 1 (kr2021HyperbolicCurve p s) 1 = p 2 * Real.exp s := by
    simp [tailParams_apply, kr2021HyperbolicCurve]
  have h3 : tailParams (d_soc := 4) 1 (kr2021HyperbolicCurve p s) 2 = p 3 * Real.exp (-s) := by
    simp [tailParams_apply, kr2021HyperbolicCurve]
  have h4 : tailParams (d_soc := 4) 1 (kr2021HyperbolicCurve p s) 3 =
      tailParams (d_soc := 4) 1 p 3 := by simp [tailParams_apply, kr2021HyperbolicCurve]
  have h2p : tailParams (d_soc := 4) 1 p 1 = p 2 := by simp [tailParams_apply]
  have h3p : tailParams (d_soc := 4) 1 p 2 = p 3 := by simp [tailParams_apply]
  refine ⟨?_, ?_⟩
  · simp only [overdampedKR2021LinearizedDrift, overdampedDrift_def, socKR2021Linearized_def]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h1, h2, h3, h4, h2p, h3p]
    have hprod : p 2 * Real.exp s * (p 3 * Real.exp (-s)) = p 2 * p 3 := by
      calc p 2 * Real.exp s * (p 3 * Real.exp (-s))
          = (p 2 * p 3) * (Real.exp s * Real.exp (-s)) := by ring
        _ = (p 2 * p 3) * Real.exp (s + -s) := by rw [← Real.exp_add]
        _ = p 2 * p 3 := by simp
    rw [hprod]
  · simp [overdampedKR2021Diffusion_apply, kr2021HyperbolicCurve]

/-- Linearized Overdamped-KR2021 is completely degenerate at every positive parameter vector
$p^* \in \mathbb{R}_{>0}^5$ along $\hat{k}^{\mathrm{pos}} m = \mathrm{const}$. -/
theorem overdampedKR2021Linearized_isCompletelyDegenerate {N : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin (2 * N)))
    (P : Measure Ω) {p_star : EuclideanSpace ℝ (Fin 5)}
    (hp_star : p_star ∈ positiveOrthantFlocking 5) :
    IsCompletelyDegenerate overdampedKR2021LinearizedDrift
      overdampedKR2021Diffusion X Y P p_star := by
  let v : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, p_star 2, -p_star 3, 0]
  have hcurve_eq : kr2021HyperbolicCurve p_star = fun s : ℝ ↦
      p_star 0 • EuclideanSpace.single 0 (1 : ℝ) +
      p_star 1 • EuclideanSpace.single 1 (1 : ℝ) +
      (p_star 2 * Real.exp s) • EuclideanSpace.single 2 (1 : ℝ) +
      (p_star 3 * Real.exp (-s)) • EuclideanSpace.single 3 (1 : ℝ) +
      p_star 4 • EuclideanSpace.single 4 (1 : ℝ) := by
    ext s k; fin_cases k <;> simp [kr2021HyperbolicCurve]
  have hv_eq : v =
      (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
      (0 : ℝ) • EuclideanSpace.single 1 (1 : ℝ) +
      p_star 2 • EuclideanSpace.single 2 (1 : ℝ) +
      (-p_star 3) • EuclideanSpace.single 3 (1 : ℝ) +
      (0 : ℝ) • EuclideanSpace.single 4 (1 : ℝ) := by
    ext k; fin_cases k <;> simp [v]
  have hneg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-1) 0 := by
    convert (Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) using 1
    · rfl
    · norm_num
  have hv_deriv : HasDerivAt (kr2021HyperbolicCurve p_star) v 0 := by
    rw [hcurve_eq, hv_eq]
    exact (((((hasDerivAt_const (0 : ℝ) (p_star 0)).smul_const _).add
      ((hasDerivAt_const (0 : ℝ) (p_star 1)).smul_const _)).add
      (((by simpa using (Real.hasDerivAt_exp (0 : ℝ)).const_mul (p_star 2) :
        HasDerivAt (fun s : ℝ ↦ p_star 2 * Real.exp s) (p_star 2) 0)).smul_const _)).add
      (((by simpa using hneg.const_mul (p_star 3) :
        HasDerivAt (fun s : ℝ ↦ p_star 3 * Real.exp (-s)) (-p_star 3) 0)).smul_const _)).add
      ((hasDerivAt_const (0 : ℝ) (p_star 4)).smul_const _)
  refine ⟨kr2021HyperbolicCurve p_star, ?_, hv_deriv.differentiableAt, fun h0 ↦ ?_, fun n ↦ ?_⟩
  · ext k; fin_cases k <;> simp [kr2021HyperbolicCurve]
  · have h2 := congrFun (congrArg WithLp.ofLp h0) 2
    rw [hv_deriv.deriv] at h2
    change p_star 2 = 0 at h2
    exact (hp_star 2).ne' h2
  · refine ae_of_all _ fun ω i ↦ ?_
    exact ⟨Eventually.of_forall fun s ↦
        (overdampedKR2021Linearized_hyperbolic_invariant (X n ω) (Y n ω) p_star s i).1,
      Eventually.of_forall fun s ↦
        (overdampedKR2021Linearized_hyperbolic_invariant (X n ω) (Y n ω) p_star s i).2⟩

/-- **Sublinear $o(\sqrt{t}\log t)$ eigenvalue envelope for linearized Overdamped-KR2021**:
when $\hat{k}^{\mathrm{pos}}$ and $m$ interact solely through their product,
$\lambda^{\min}(\mathcal{H}_t(\boldsymbol{q}^*)) / (\sqrt{t}\log t) \to 0$ almost surely. -/
theorem overdampedKR2021Linearized_eigenvalue_envelope {N : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Pset : Set (EuclideanSpace ℝ (Fin 5))} {Δt : ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin N)} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin (2 * N))}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {p_star : EuclideanSpace ℝ (Fin 5)}
    (hreg : IsSdeRegular (overdampedKR2021LinearizedDrift (N := N))
      (overdampedKR2021Diffusion (N := N)) Pset)
    (hmeas : IsSdeMeasurable (overdampedKR2021LinearizedDrift (N := N))
      (overdampedKR2021Diffusion (N := N)))
    (hΔt : 0 < Δt) (hp_star : p_star ∈ Pset)
    (hEM : IsEulerMaruyamaTrajectory (overdampedKR2021LinearizedDrift (N := N))
      (overdampedKR2021Diffusion (N := N)) Δt hΔt X Y ℱ P p_star)
    (hint : IsQmleIntegrable (overdampedKR2021LinearizedDrift (N := N))
      (overdampedKR2021Diffusion (N := N)) X Y P p_star)
    (hM_sq_int : ∀ k, Integrable (fun ω ↦
      ‖logHessianMartingale (overdampedKR2021LinearizedDrift (N := N))
          (overdampedKR2021Diffusion (N := N)) Δt X Y ℱ P p_star (k + 1) ω -
        logHessianMartingale (overdampedKR2021LinearizedDrift (N := N))
          (overdampedKR2021Diffusion (N := N)) Δt X Y ℱ P p_star k ω‖ ^ 2) P)
    (hM_cond_bdd : ∃ C : ℝ, 0 < C ∧ ∀ k, ∀ᵐ ω ∂P,
      P[fun ω' ↦ ‖logHessianMartingale (overdampedKR2021LinearizedDrift (N := N))
          (overdampedKR2021Diffusion (N := N)) Δt X Y ℱ P p_star (k + 1) ω' -
        logHessianMartingale (overdampedKR2021LinearizedDrift (N := N))
          (overdampedKR2021Diffusion (N := N)) Δt X Y ℱ P p_star k ω'‖ ^ 2 | ℱ k] ω ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦
      (logHessian (overdampedKR2021LinearizedDrift (N := N))
        (overdampedKR2021Diffusion (N := N))
        Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t (paramLog p_star)).lambdaMin /
        (Real.sqrt (t : ℝ) * Real.log (t : ℝ))) atTop (𝓝 0) :=
  eigenvalue_envelope_completely_degenerate hreg hmeas hΔt hp_star hEM hint
    (overdampedKR2021Linearized_isCompletelyDegenerate X Y P
      (hreg.subset_positiveOrthant hp_star)) hM_sq_int hM_cond_bdd

/-- **Non-invariance of full nonlinear KR2021 along $\hat{k}^{\mathrm{pos}} m = \mathrm{const}$**:
away from $d^{\mathrm{eq}}$ ($r \neq d^{\mathrm{eq}}$) and non-aligned bearings
($\sin\phi_{01} \neq 0$), scaling $(\hat{k}^{\mathrm{pos}}, m) \mapsto (\hat{k}^{\mathrm{pos}} e^s,
m e^{-s})$ with $s \neq 0$ strictly changes `socKR2021`, isolating the cubic nonlinearity
as the sole source of identifiability between $\hat{k}^{\mathrm{pos}}$ and $m$. -/
theorem not_hyperbolic_invariant_socKR2021 {p : EuclideanSpace ℝ (Fin 4)}
    (hp1 : p 1 ≠ 0) (hp2 : p 2 ≠ 0) {s : ℝ} (hs : s ≠ 0) :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (θ : Fin 2 → ℝ),
      socKR2021 x θ (WithLp.toLp 2 ![p 0, p 1 * Real.exp s, p 2 * Real.exp (-s), p 3]) 0 ≠
        socKR2021 x θ p 0 := by
  let r : ℝ := |p 3| + 1
  have hr_pos : 0 < r := by positivity
  have hr_ne_d : r - p 3 ≠ 0 := by
    have : p 3 ≤ |p 3| := le_abs_self (p 3)
    dsimp [r]; linarith
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![
    WithLp.toLp 2 (fun c : Fin 2 ↦ if c = 0 then (0 : ℝ) else 0),
    WithLp.toLp 2 (fun c : Fin 2 ↦ if c = 0 then (0 : ℝ) else r)]
  let θ : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨x, θ, ?_⟩
  have hx01 : x 0 ≠ x 1 := by
    intro h01
    have h1 := congrFun (congrArg WithLp.ofLp h01) 1
    simp [x] at h1
    linarith
  have hn10 : ‖x 1 - x 0‖ = r := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, PiLp.sub_apply, ↓reduceIte, sub_self, Real.norm_eq_abs,
      abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_ne_zero, sub_zero,
      abs_of_pos hr_pos, zero_add]
    exact Real.sqrt_sq hr_pos.le
  have hsin : Real.sin (bearingAngle (x 1 - x 0) (θ 0)) = 1 := by
    have hmul := norm_mul_sin_bearingAngle (x 1 - x 0) (θ 0)
    rw [hn10, PiLp.inner_apply, Fin.sum_univ_two] at hmul
    simp [x, perpUnitVec_def, θ] at hmul
    exact mul_left_cancel₀ hr_pos.ne' (hmul.trans (mul_one r).symm)
  rw [socKR2021_def, socKR2021_def, (voronoiNeighbors_two hx01).1]
  simp only [Finset.card_singleton, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, θ, sub_self, Real.sin_zero,
    mul_zero, zero_add, hn10, hsin, mul_one]
  intro heq
  have hdiff : Real.exp s * Real.tanh (p 2 * Real.exp (-s) * (r - p 3)) =
      Real.tanh (p 2 * (r - p 3)) := by
    apply mul_left_cancel₀ hp1
    calc p 1 * (Real.exp s * Real.tanh (p 2 * Real.exp (-s) * (r - p 3)))
        = p 1 * Real.exp s * Real.tanh (p 2 * Real.exp (-s) * (r - p 3)) := by ring
      _ = p 1 * Real.tanh (p 2 * (r - p 3)) := heq
  let a : ℝ := p 2 * (r - p 3)
  have ha_ne : a ≠ 0 := mul_ne_zero hp2 hr_ne_d
  have harg : p 2 * Real.exp (-s) * (r - p 3) = Real.exp (-s) * a := by dsimp [a]; ring
  rw [harg] at hdiff
  have hpos_case : ∀ c : ℝ, 0 < c → ∀ t : ℝ, 0 < t → t ≠ 1 →
      t * Real.tanh (t⁻¹ * c) ≠ Real.tanh c := by
    intro c hc t ht ht1
    have hψ_pos : ∀ z : ℝ, 0 < z → 0 < Real.tanh z - z * (1 - (Real.tanh z) ^ 2) := by
      intro z hz
      have hstrict_ψ : StrictMonoOn (fun w : ℝ ↦ Real.tanh w - w * (1 - (Real.tanh w) ^ 2))
          (Set.Ici 0) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici 0)
          (differentiable_tanh.continuous.sub
            (continuous_id.mul (continuous_const.sub
              (differentiable_tanh.continuous.pow 2)))).continuousOn fun w hw ↦ ?_
        rw [interior_Ici] at hw
        have hd : deriv (fun r : ℝ ↦ Real.tanh r - r * (1 - (Real.tanh r) ^ 2)) w =
            2 * w * Real.tanh w * (1 - (Real.tanh w) ^ 2) := by
          have h1 := hasDerivAt_tanh w
          have h2 : HasDerivAt (fun r : ℝ ↦ 1 - (Real.tanh r) ^ 2)
              (0 - 2 * (Real.tanh w) ^ (2 - 1) * (1 - (Real.tanh w) ^ 2)) w :=
            (hasDerivAt_const w (1 : ℝ)).sub (h1.pow 2)
          have h3 : HasDerivAt (fun r : ℝ ↦ Real.tanh r - r * (1 - (Real.tanh r) ^ 2))
              ((1 - (Real.tanh w) ^ 2) -
                (1 * (1 - (Real.tanh w) ^ 2) +
                  w * (0 - 2 * (Real.tanh w) ^ (2 - 1) * (1 - (Real.tanh w) ^ 2)))) w :=
            h1.sub ((hasDerivAt_id w).mul h2)
          rw [h3.deriv]; ring
        rw [hd]
        have ht_lt : Real.tanh w < 1 := Real.tanh_lt_one w
        have ht_gt : -1 < Real.tanh w := Real.neg_one_lt_tanh w
        have h1m : 0 < 1 - (Real.tanh w) ^ 2 := by nlinarith
        exact mul_pos (mul_pos (mul_pos (by norm_num) hw) (tanh_pos_of_pos hw)) h1m
      have h0 := hstrict_ψ le_rfl hz.le hz
      simpa [Real.tanh_zero] using h0
    have hstrict_f : StrictMonoOn (fun y : ℝ ↦ y * Real.tanh (y⁻¹ * c)) (Set.Ioi 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun y hy ↦ ?_
      · intro y hy
        have hy0 : y ≠ 0 := (Set.mem_Ioi.mp hy).ne'
        exact (continuousAt_id : ContinuousAt (fun r : ℝ ↦ r) y).mul
          (differentiable_tanh.continuous.continuousAt.comp
            ((continuousAt_inv₀ hy0).mul (continuousAt_const (y := c)))) |>.continuousWithinAt
      · rw [interior_Ioi] at hy
        have hy_ne : y ≠ 0 := hy.ne'
        have hd1 : HasDerivAt (fun r : ℝ ↦ r * Real.tanh (r⁻¹ * c))
            (1 * Real.tanh (y⁻¹ * c) +
              y * ((1 - (Real.tanh (y⁻¹ * c)) ^ 2) * (-y ^ (-2 : ℤ) * c))) y := by
          refine (hasDerivAt_id y).mul ?_
          have hinv : HasDerivAt (fun r : ℝ ↦ r⁻¹ * c) (-y ^ (-2 : ℤ) * c) y :=
            (hasDerivAt_inv hy_ne).mul_const c
          exact (hasDerivAt_tanh (y⁻¹ * c)).comp y hinv
        rw [hd1.deriv]
        set z := y⁻¹ * c
        have hz_pos : 0 < z := mul_pos (inv_pos.mpr hy) hc
        have hpow : y * (-y ^ (-2 : ℤ) * c) = -z := by
          dsimp [z]; field_simp [hy_ne]
        have hval : 1 * Real.tanh z + y * ((1 - (Real.tanh z) ^ 2) * (-y ^ (-2 : ℤ) * c)) =
            Real.tanh z - z * (1 - (Real.tanh z) ^ 2) := by
          dsimp [z] at hpow ⊢
          calc 1 * Real.tanh (y⁻¹ * c) +
                y * ((1 - (Real.tanh (y⁻¹ * c)) ^ 2) * (-y ^ (-2 : ℤ) * c))
              = Real.tanh (y⁻¹ * c) + (1 - (Real.tanh (y⁻¹ * c)) ^ 2) *
                  (y * (-y ^ (-2 : ℤ) * c)) := by ring
            _ = Real.tanh (y⁻¹ * c) - y⁻¹ * c * (1 - (Real.tanh (y⁻¹ * c)) ^ 2) := by
                rw [hpow]; ring
        rw [hval]
        exact hψ_pos z hz_pos
    rcases lt_trichotomy t 1 with ht_lt | rfl | ht_gt
    · have hlt := hstrict_f ht (Set.mem_Ioi.mpr zero_lt_one) ht_lt
      simp only [inv_one, one_mul] at hlt
      exact ne_of_lt hlt
    · exact (ht1 rfl).elim
    · have hlt := hstrict_f (Set.mem_Ioi.mpr zero_lt_one) ht ht_gt
      simp only [inv_one, one_mul] at hlt
      exact ne_of_gt hlt
  have hstrict : ∀ t : ℝ, 0 < t → t ≠ 1 → t * Real.tanh (t⁻¹ * a) ≠ Real.tanh a := by
    intro t ht ht1
    rcases lt_trichotomy a 0 with ha_neg | ha0 | ha_pos
    · have hneg := hpos_case (-a) (neg_pos.mpr ha_neg) t ht ht1
      intro heq
      apply hneg
      have harg_neg : t⁻¹ * (-a) = -(t⁻¹ * a) := by ring
      rw [harg_neg, Real.tanh_neg, Real.tanh_neg, mul_neg, heq]
    · exact (ha_ne ha0).elim
    · exact hpos_case a ha_pos t ht ht1
  exact hstrict (Real.exp s) (Real.exp_pos s) (by simp [hs]) (by simpa [Real.exp_neg] using hdiff)

end

end Papers.arxiv_2610_38615
