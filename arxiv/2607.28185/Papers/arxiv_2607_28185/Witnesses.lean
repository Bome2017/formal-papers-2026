module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Haghir Chehreghani, "Persistent
   Gaussian Perturbations Prevent Oversmoothing in Recurrent Graph Neural Networks",
   arXiv:2607.28185 (v1), https://arxiv.org/abs/2607.28185. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2607_28185.Asymptotics

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Intended-Domain Witnesses and Errata Counterexamples

This module provides concrete non-degenerate intended-domain witnesses and formal errata
counterexamples complementing `Papers.arxiv_2607_28185.Asymptotics`:

1. **Non-degenerate intended-domain witness (`K_3`, `d = 2`)**: `witnessProbSpace`,
   `witnessNoiseSeq`, `witnessInitMatrix`, and `witnessContractiveMap` satisfy all assumptions of
   Sections 3–4 (connected graph `K_3`, `d = 2`, projection invariance, `1/2`-contraction,
   `1/2`-coercivity, `\Delta(0) = 0`, and i.i.d. standard Gaussian matrix noise), yielding
   `witness_completeThree_escape_oversmoothing`,
   `witness_completeThree_escape_oversmoothing_coercive`, and the deterministic baseline
   `witness_completeThree_deterministic_oversmoothing`.
2. **Formal errata counterexamples (`K_2`, `d = 1`)**:
   `counterexample_stationaryProjected_secondMoment_lt` and
   `counterexample_stationary_dirichletEnergy_lt` instantiate Assumptions 3.1–3.4 on `K_2` with
   `F = 0`, `\alpha = 1 / 2`, `\sigma = 1`, `d = 1`, proving
   `\mathbb{E}_\mu[\|\bar H\|_F^2] = 1 < 4 / 3` and
   `\mathbb{E}_\mu[\mathcal{E}(\bar H)] = 2 < 8 / 3`, refuting the unamended `(1 - \alpha^2)^{-1}`
   lower-bound factor in Theorem 4.4 and Theorem 4.6 of `arXiv:2607.28185v1` (see
   `README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2607_28185.witnessProbSpace`, `Papers.arxiv_2607_28185.witnessNoiseSeq`,
  `Papers.arxiv_2607_28185.witnessInitMatrix`, `Papers.arxiv_2607_28185.witnessContractiveMap`:
  canonical `K_3` (`d = 2`) stochastic and deterministic system.
- `Papers.arxiv_2607_28185.witness_completeThree_escape_oversmoothing`,
  `Papers.arxiv_2607_28185.witness_completeThree_escape_oversmoothing_coercive`, and
  `Papers.arxiv_2607_28185.witness_completeThree_deterministic_oversmoothing`: non-vacuity and
  contrast between noisy escape and deterministic collapse on `K_3`.
- `Papers.arxiv_2607_28185.counterexample_stationaryProjected_secondMoment_lt` and
  `Papers.arxiv_2607_28185.counterexample_stationary_dirichletEnergy_lt`: formal counterexamples
  to the unamended `(1 - \alpha^2)^{-1}` factor in Theorem 4.4 and Theorem 4.6.

## Source correspondence

Complements `main.tex` (`arXiv:2607.28185v1`, Section 4):
- Joint satisfiability of Assumptions `\ref{ass:connected}`, `\ref{ass:projection}`,
  `\ref{ass:contraction}`, `\ref{ass:noise}` and Theorem `\ref{thm:main}`:
  `witness_completeThree_escape_oversmoothing`,
  `witness_completeThree_escape_oversmoothing_coercive`,
  `witness_completeThree_deterministic_oversmoothing`.
- Refutation of the unamended `(1 - \alpha^2)^{-1}` inequality sign in
  `\label{thm:variance_persistence}` and `\label{thm:main}`:
  `counterexample_stationaryProjected_secondMoment_lt`,
  `counterexample_stationary_dirichletEnergy_lt`.

## Formalization Notes

See `README.md#formalization-notes` (Theorem 4.4 `\label{thm:variance_persistence}` and Theorem
4.6 `\label{thm:main}` inequality direction in `arXiv:2607.28185v1`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2607_28185

section IntendedDomainWitness

/-- Canonical product probability space carrying an i.i.d. sequence of `3 × 2` standard normal
matrices. -/
noncomputable def witnessProbSpace :
    Measure (ℕ → (Fin 3 × Fin 2 → ℝ)) :=
  Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin 3 × Fin 2 ↦ gaussianReal 0 1

/-- `witnessProbSpace` is a probability measure. -/
instance : IsProbabilityMeasure witnessProbSpace := by
  rw [witnessProbSpace]
  infer_instance

/-- Coordinate-projection sequence `(\Xi^{(t)})_{t \ge 0}` on `witnessProbSpace`. -/
def witnessNoiseSeq (t : ℕ) (ω : ℕ → (Fin 3 × Fin 2 → ℝ)) :
    Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ ω t (i, j)

/-- Non-constant initial feature matrix `H^{(0)} \in \mathbb{R}^{3 \times 2}` supported on
vertex `0`. -/
def witnessInitMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0

/-- Linear `1 / 2`-contractive deterministic propagation map `F(H) = \frac{1}{2} H` on
`\mathbb{R}^{3 \times 2}`. -/
noncomputable def witnessContractiveMap (H : Matrix (Fin 3) (Fin 2) ℝ) :
    Matrix (Fin 3) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • H

/-- Projection invariance `P F(H) = P F(P H)` for `witnessContractiveMap`. -/
lemma witness_proj_invariance (H : Matrix (Fin 3) (Fin 2) ℝ) :
    Matrix.centeringProj (Fin 3) * witnessContractiveMap H =
      Matrix.centeringProj (Fin 3) *
        witnessContractiveMap (Matrix.centeringProj (Fin 3) * H) := by
  simp only [witnessContractiveMap, Matrix.mul_smul, ← Matrix.mul_assoc,
    Matrix.centeringProj_mul_centeringProj]

private lemma coe_projectedUpdate_witness (x : zeroMeanSubspace (Fin 3) 2) :
    (projectedUpdate (Fin 3) 2 witnessContractiveMap x : Matrix (Fin 3) (Fin 2) ℝ) =
      (1 / 2 : ℝ) • (x : Matrix (Fin 3) (Fin 2) ℝ) := by
  rw [coe_projectedUpdate, witnessContractiveMap, Matrix.mul_smul,
    (mem_zeroMeanSubspace_iff (Fin 3) 2 _).mp x.2]

/-- Global `(1 / 2)`-Lipschitz contraction on `zeroMeanSubspace (Fin 3) 2` for
`witnessContractiveMap`. -/
lemma witness_lipschitz :
    LipschitzWith (1 / 2 : ℝ≥0) (projectedUpdate (Fin 3) 2 witnessContractiveMap) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(projectedUpdate (Fin 3) 2 witnessContractiveMap x : Matrix (Fin 3) (Fin 2) ℝ) -
      (projectedUpdate (Fin 3) 2 witnessContractiveMap y : Matrix (Fin 3) (Fin 2) ℝ)‖ ≤
    ((1 / 2 : ℝ≥0) : ℝ) *
      ‖(x : Matrix (Fin 3) (Fin 2) ℝ) - (y : Matrix (Fin 3) (Fin 2) ℝ)‖
  rw [coe_projectedUpdate_witness x, coe_projectedUpdate_witness y, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  norm_num

/-- Exact `(1 / 2)`-coercivity `(1 / 2) ‖\bar H‖_F \le ‖\Delta(\bar H)‖_F` on
`zeroMeanSubspace (Fin 3) 2` for `witnessContractiveMap`. -/
lemma witness_coercive (x : zeroMeanSubspace (Fin 3) 2) :
    ((1 / 2 : ℝ≥0) : ℝ) * ‖x‖ ≤
      ‖projectedUpdate (Fin 3) 2 witnessContractiveMap x‖ := by
  change ((1 / 2 : ℝ≥0) : ℝ) * ‖(x : Matrix (Fin 3) (Fin 2) ℝ)‖ ≤
    ‖(projectedUpdate (Fin 3) 2 witnessContractiveMap x : Matrix (Fin 3) (Fin 2) ℝ)‖
  rw [coe_projectedUpdate_witness x, norm_smul, Real.norm_of_nonneg (by norm_num)]
  norm_num

/-- Consensus equilibrium condition `\Delta(0) = 0` for `witnessContractiveMap`. -/
lemma witness_origin_fixed :
    projectedUpdate (Fin 3) 2 witnessContractiveMap 0 = 0 :=
  Subtype.ext (by ext v k; simp [witnessContractiveMap])

/-- Measurability, entrywise i.i.d. `\mathcal{N}(0, 1)` marginals, and temporal independence of
`witnessNoiseSeq` under `witnessProbSpace`. -/
lemma witness_noise_props :
    (∀ t, Measurable (witnessNoiseSeq t)) ∧
    (∀ t : ℕ, iIndepFun (fun (p : Fin 3 × Fin 2) ω ↦ witnessNoiseSeq t ω p.1 p.2)
      witnessProbSpace) ∧
    (∀ (t : ℕ) (i : Fin 3) (j : Fin 2),
      HasLaw (fun ω ↦ witnessNoiseSeq t ω i j) (gaussianReal 0 1) witnessProbSpace) ∧
    iIndepFun witnessNoiseSeq witnessProbSpace := by
  have hmeas : ∀ t, Measurable (witnessNoiseSeq t) := fun t ↦
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply (i, j)).comp (measurable_pi_apply t)
  let stepFn : (Fin 3 × Fin 2 → ℝ) → Matrix (Fin 3) (Fin 2) ℝ :=
    fun f ↦ Matrix.of fun i j ↦ f (i, j)
  have hstep_meas : Measurable stepFn :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)
  have hTimeIndep : iIndepFun witnessNoiseSeq witnessProbSpace :=
    ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ Measure.pi fun _ : Fin 3 × Fin 2 ↦ gaussianReal 0 1)
      (X := fun (_ : ℕ) ↦ stepFn) (fun _ ↦ hstep_meas)
  have heval_map : ∀ t : ℕ,
      witnessProbSpace.map (fun ω ↦ ω t) =
        Measure.pi fun _ : Fin 3 × Fin 2 ↦ gaussianReal 0 1 := fun t ↦
    Measure.infinitePi_map_eval
      (μ := fun _ : ℕ ↦ Measure.pi fun _ : Fin 3 × Fin 2 ↦ gaussianReal 0 1) t
  have hEntriesGauss : ∀ (t : ℕ) (i : Fin 3) (j : Fin 2),
      HasLaw (fun ω ↦ witnessNoiseSeq t ω i j) (gaussianReal 0 1) witnessProbSpace :=
    fun t i j ↦ by
      refine ⟨((measurable_pi_apply (i, j)).comp (measurable_pi_apply t)).aemeasurable, ?_⟩
      change witnessProbSpace.map (Function.eval (i, j) ∘ fun ω ↦ ω t) = gaussianReal 0 1
      rw [← Measure.map_map (measurable_pi_apply (i, j)) (measurable_pi_apply t), heval_map t,
        Measure.pi_map_eval]
      simp
  have hEntriesIndep : ∀ t : ℕ,
      iIndepFun (fun (p : Fin 3 × Fin 2) ω ↦ witnessNoiseSeq t ω p.1 p.2)
        witnessProbSpace := fun t ↦ by
    refine (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (μ := witnessProbSpace)
      (f := fun (p : Fin 3 × Fin 2) ω ↦ witnessNoiseSeq t ω p.1 p.2)
      fun p ↦ ((measurable_pi_apply p).comp (measurable_pi_apply t)).aemeasurable).2 ?_
    have hmap_marg :
        (fun p : Fin 3 × Fin 2 ↦ witnessProbSpace.map (fun ω ↦ witnessNoiseSeq t ω p.1 p.2)) =
        fun _ : Fin 3 × Fin 2 ↦ gaussianReal 0 1 :=
      funext fun p ↦ (hEntriesGauss t p.1 p.2).map_eq
    rw [hmap_marg]
    exact heval_map t
  exact ⟨hmeas, hEntriesIndep, hEntriesGauss, hTimeIndep⟩

/-- Intended-domain witness on the connected complete graph `K_3` with `d = 2` features,
contractive linear propagation `F(H) = (1 / 2) H`, and unit-intensity i.i.d. Gaussian noise
`\sigma = 1`: all hypotheses of Theorem 4.6 are jointly satisfied,
establishing `EscapesOversmoothing`, `¬ ExhibitsOversmoothing`, and strictly positive stationary
Dirichlet energy. -/
theorem witness_completeThree_escape_oversmoothing :
    let G : SimpleGraph (Fin 3) := ⊤
    let hF : Measurable witnessContractiveMap := continuous_const_smul (1 / 2 : ℝ) |>.measurable
    let hα : (1 / 2 : ℝ≥0) < 1 := by norm_num
    let H := noisyRecurrence witnessContractiveMap 1 (fun _ ↦ witnessInitMatrix) witnessNoiseSeq
    let μ := ((stationaryProjectedMeasure (Fin 3) 2 witnessContractiveMap hF 1
      hα witness_lipschitz : ProbabilityMeasure (zeroMeanEuclideanSubspace (Fin 3) 2)) :
      Measure (zeroMeanEuclideanSubspace (Fin 3) 2))
    0 < ∫ x, dirichletEnergyEuclidean G x ∂μ ∧
    EscapesOversmoothing G witnessProbSpace H ∧
    ¬ ExhibitsOversmoothing G witnessProbSpace H := by
  intro G hF hα H μ
  have hG : G.Connected := SimpleGraph.connected_top
  obtain ⟨hmeas, hEntriesIndep, hEntriesGauss, hTimeIndep⟩ := witness_noise_props
  obtain ⟨_, hle, hpos, hesc, hno⟩ := escape_from_oversmoothing_deterministic G hG (by norm_num)
    witnessContractiveMap hF witness_proj_invariance hα witness_lipschitz
    1 zero_lt_one witnessInitMatrix witnessProbSpace hmeas hEntriesIndep hEntriesGauss hTimeIndep
  exact ⟨lt_of_lt_of_le hpos hle, hesc, hno⟩

/-- Coercive intended-domain witness on `K_3` (`d = 2`, `F(H) = (1 / 2) H`, `\sigma = 1`): since
`\Delta(H) = (1 / 2) H` has exact contraction and coercivity rate `\alpha = \beta = 1 / 2`, the
stationary expected Dirichlet energy satisfies the exact `(1 - (1 / 2)^2)^{-1} = 4 / 3` lower
bound. -/
theorem witness_completeThree_escape_oversmoothing_coercive :
    let G : SimpleGraph (Fin 3) := ⊤
    let hF : Measurable witnessContractiveMap := continuous_const_smul (1 / 2 : ℝ) |>.measurable
    let hα : (1 / 2 : ℝ≥0) < 1 := by norm_num
    let H := noisyRecurrence witnessContractiveMap 1 (fun _ ↦ witnessInitMatrix) witnessNoiseSeq
    let μ := ((stationaryProjectedMeasure (Fin 3) 2 witnessContractiveMap hF 1
      hα witness_lipschitz : ProbabilityMeasure (zeroMeanEuclideanSubspace (Fin 3) 2)) :
      Measure (zeroMeanEuclideanSubspace (Fin 3) 2))
    (G.algebraicConnectivity / (G.edgeFinset.card : ℝ)) *
        (1 ^ 2 * ((Fintype.card (Fin 3) - 1 : ℕ) * 2 : ℝ) / (1 - (1 / 2 : ℝ) ^ 2)) ≤
      ∫ x, dirichletEnergyEuclidean G x ∂μ ∧
    EscapesOversmoothing G witnessProbSpace H ∧
    ¬ ExhibitsOversmoothing G witnessProbSpace H := by
  intro G hF hα H μ
  have hG : G.Connected := SimpleGraph.connected_top
  obtain ⟨hmeas, hEntriesIndep, hEntriesGauss, hTimeIndep⟩ := witness_noise_props
  obtain ⟨_, hle, _, hesc, hno⟩ := escape_from_oversmoothing_coercive G hG (by norm_num)
    witnessContractiveMap hF witness_proj_invariance hα witness_lipschitz hα witness_coercive
    1 zero_lt_one witnessProbSpace measurable_const (integrable_const _)
    hmeas hEntriesIndep hEntriesGauss hTimeIndep
    (indepFun_const_left witnessInitMatrix (fun ω s ↦ witnessNoiseSeq s ω))
  exact ⟨hle, hesc, hno⟩

/-- Deterministic oversmoothing baseline on the same `K_3` system (`\sigma = 0`,
`H^{(0)} = witnessInitMatrix`): the initial Dirichlet energy is strictly positive, yet repeated
deterministic propagation `H^{(t+1)} = (1 / 2) H^{(t)}` exhibits complete asymptotic
oversmoothing (`ExhibitsOversmoothing`). -/
theorem witness_completeThree_deterministic_oversmoothing :
    let G : SimpleGraph (Fin 3) := ⊤
    0 < dirichletEnergy G witnessInitMatrix ∧
    ExhibitsOversmoothing G witnessProbSpace
      (fun t _ ↦ deterministicRecurrence witnessContractiveMap witnessInitMatrix t) := by
  intro G
  have hE_pos : 0 < dirichletEnergy G witnessInitMatrix := by
    have hnot : ¬ ∀ u v : Fin 3, witnessInitMatrix u = witnessInitMatrix v := by
      intro h
      have h01 := congr_fun (h 0 1) 0
      simp [witnessInitMatrix] at h01
    have hne : dirichletEnergy G witnessInitMatrix ≠ 0 :=
      mt (dirichletEnergy_eq_zero_iff SimpleGraph.connected_top witnessInitMatrix).1 hnot
    exact lt_of_le_of_ne (dirichletEnergy_nonneg G witnessInitMatrix) hne.symm
  have hov := exhibitsOversmoothing_deterministicRecurrence G witnessContractiveMap
    witness_proj_invariance (by norm_num : (1 / 2 : ℝ≥0) < 1) witness_lipschitz
    witness_origin_fixed witnessInitMatrix witnessProbSpace
  exact ⟨hE_pos, hov⟩

end IntendedDomainWitness

section ErrataCounterexamples

/-- **Counterexample to unamended Theorem 4.4 in
`arXiv:2607.28185v1`**: on `G = K_2` (`N = 2`), `d = 1`, zero deterministic map `F(H) = 0`
(which is `P`-invariant, fixes `0`, and is `\alpha`-Lipschitz for `\alpha = 1 / 2 < 1`), and
unit noise `\sigma = 1 > 0`, the unique stationary measure `\mu` has exact projected second moment
`\mathbb{E}_\mu[\|\bar H\|_F^2] = 1 < \frac{4}{3} = \frac{\sigma^2 (N - 1) d}{1 - \alpha^2}`.
See `README.md#formalization-notes`. -/
theorem counterexample_stationaryProjected_secondMoment_lt :
    let V := Fin 2
    let G : SimpleGraph V := ⊤
    have hG : G.Connected := SimpleGraph.connected_top
    let d : ℕ := 1
    have hd : 0 < d := zero_lt_one
    let F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ := fun _ ↦ 0
    have hF : Measurable F := measurable_const
    have hProj : ∀ H : Matrix V (Fin d) ℝ,
        Matrix.centeringProj V * F H =
          Matrix.centeringProj V * F (Matrix.centeringProj V * H) := fun _ ↦ rfl
    have h0 : projectedUpdate V d F 0 = 0 := Subtype.ext (by ext v k; simp [F])
    let α : ℝ≥0 := 1 / 2
    have hα : α < 1 := by norm_num
    have hLip : LipschitzWith α (projectedUpdate V d F) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm]
        change ‖(projectedUpdate V d F x : Matrix V (Fin d) ℝ) -
            (projectedUpdate V d F y : Matrix V (Fin d) ℝ)‖ ≤ (α : ℝ) * dist x y
        rw [coe_projectedUpdate, coe_projectedUpdate]
        dsimp only [F]
        rw [sub_self, norm_zero]
        positivity
    let σ : ℝ := 1
    have hσ : 0 < σ := zero_lt_one
    let μ := ((stationaryProjectedMeasure V d F hF σ hα hLip :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d))
    ∫ x, ‖x‖ ^ 2 ∂μ = 1 ∧
    (∫ x, ‖x‖ ^ 2 ∂μ : ℝ) <
      σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) / (1 - (α : ℝ) ^ 2) := by
  intro V G hG d hd F hF hProj h0 α hα hLip σ hσ μ
  have hid := stationaryProjected_secondMoment_eq (V := V) (d := d)
    (F := F) (hF := hF) (σ := σ) (hα := hα) (hLip := hLip)
  change ∫ x, ‖x‖ ^ 2 ∂μ =
      (∫ x, ‖projectedUpdateEuclidean V d F x‖ ^ 2 ∂μ) +
        σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) at hid
  have hzero : (fun x : zeroMeanEuclideanSubspace V d ↦
      ‖projectedUpdateEuclidean V d F x‖ ^ 2) = fun _ ↦ 0 := by
    ext x
    have hx : projectedUpdate V d F ((zeroMeanIsoEuclidean V d).symm x) = 0 :=
      Subtype.ext (by ext v k; simp [F])
    rw [projectedUpdateEuclidean_apply, hx, map_zero, norm_zero, sq, zero_mul]
  have hcard : Fintype.card V = 2 := Fintype.card_fin 2
  have hmoment : ∫ x, ‖x‖ ^ 2 ∂μ = 1 := by
    simp only [hzero, integral_const, smul_eq_mul, mul_zero, zero_add, hcard] at hid
    norm_num [σ, d] at hid
    exact hid
  have hbound : σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) / (1 - (α : ℝ) ^ 2) = 4 / 3 := by
    rw [hcard]
    norm_num [σ, d, α]
  exact ⟨hmoment, by rw [hmoment, hbound]; norm_num⟩

/-- **Counterexample to unamended Theorem 4.6 in `arXiv:2607.28185v1`**:
on `G = K_2` (`N = 2`, `m = 1`, `\lambda_2(L) = 2`), `d = 1`, zero deterministic map `F(H) = 0`
(`\alpha = 1 / 2 < 1`), and unit noise `\sigma = 1 > 0`, the unique stationary measure `\mu` has
exact stationary expected Dirichlet energy
`\mathbb{E}_\mu[\mathcal{E}(\bar H)] = 2 < \frac{8}{3} =`
`\frac{\lambda_2(L)}{m} \frac{\sigma^2 (N - 1) d}{1 - \alpha^2}`.
See `README.md#formalization-notes`. -/
theorem counterexample_stationary_dirichletEnergy_lt :
    let V := Fin 2
    let G : SimpleGraph V := ⊤
    have hG : G.Connected := SimpleGraph.connected_top
    let d : ℕ := 1
    have hd : 0 < d := zero_lt_one
    let F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ := fun _ ↦ 0
    have hF : Measurable F := measurable_const
    have hProj : ∀ H : Matrix V (Fin d) ℝ,
        Matrix.centeringProj V * F H =
          Matrix.centeringProj V * F (Matrix.centeringProj V * H) := fun _ ↦ rfl
    have h0 : projectedUpdate V d F 0 = 0 := Subtype.ext (by ext v k; simp [F])
    let α : ℝ≥0 := 1 / 2
    have hα : α < 1 := by norm_num
    have hLip : LipschitzWith α (projectedUpdate V d F) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm]
        change ‖(projectedUpdate V d F x : Matrix V (Fin d) ℝ) -
            (projectedUpdate V d F y : Matrix V (Fin d) ℝ)‖ ≤ (α : ℝ) * dist x y
        rw [coe_projectedUpdate, coe_projectedUpdate]
        dsimp only [F]
        rw [sub_self, norm_zero]
        positivity
    let σ : ℝ := 1
    have hσ : 0 < σ := zero_lt_one
    let μ := ((stationaryProjectedMeasure V d F hF σ hα hLip :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d))
    ∫ x, dirichletEnergyEuclidean G x ∂μ = 2 ∧
    (∫ x, dirichletEnergyEuclidean G x ∂μ : ℝ) <
      (G.algebraicConnectivity / (G.edgeFinset.card : ℝ)) *
        (σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) / (1 - (α : ℝ) ^ 2)) := by
  intro V G hG d hd F hF hProj h0 α hα hLip σ hσ μ
  have hmom := (counterexample_stationaryProjected_secondMoment_lt).1
  change ∫ x, ‖x‖ ^ 2 ∂μ = 1 at hmom
  have heq : (fun x : zeroMeanEuclideanSubspace V d ↦ dirichletEnergyEuclidean G x) =
      fun x : zeroMeanEuclideanSubspace V d ↦ 2 * ‖x‖ ^ 2 := by
    ext x
    let Hbar : zeroMeanSubspace V d := (zeroMeanIsoEuclidean V d).symm x
    have hnorm : ‖x‖ ^ 2 = ‖Hbar‖ ^ 2 :=
      congrArg (· ^ 2) ((zeroMeanIsoEuclidean V d).symm.norm_map x).symm
    have hsum : (Hbar : Matrix V (Fin d) ℝ) 0 0 + (Hbar : Matrix V (Fin d) ℝ) 1 0 = 0 := by
      have hs := (mem_zeroMeanSubspace_iff_sum_col_eq_zero V d _).mp Hbar.2 0
      rwa [Fin.sum_univ_two] at hs
    have h1 : (Hbar : Matrix V (Fin d) ℝ) 1 0 = - (Hbar : Matrix V (Fin d) ℝ) 0 0 :=
      eq_neg_of_add_eq_zero_right hsum
    have hHnorm : ‖Hbar‖ ^ 2 = 2 * (Hbar : Matrix V (Fin d) ℝ) 0 0 ^ 2 := by
      change ‖(Hbar : Matrix V (Fin d) ℝ)‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [V, d, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Fin.sum_univ_two, h1]
      ring
    have hedge : G.edgeFinset.card = 1 := by decide
    have hE : dirichletEnergyEuclidean G x = 4 * (Hbar : Matrix V (Fin d) ℝ) 0 0 ^ 2 := by
      change dirichletEnergy G (Hbar : Matrix V (Fin d) ℝ) = _
      rw [dirichletEnergy_eq_sum_col_dotProduct]
      simp only [V, d, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hedge,
        Nat.cast_one, inv_one, one_mul]
      have hquad :
          (fun v : Fin 2 ↦ (Hbar : Matrix V (Fin d) ℝ) v 0) ⬝ᵥ
            (G.lapMatrix ℝ *ᵥ fun v : Fin 2 ↦ (Hbar : Matrix V (Fin d) ℝ) v 0) =
          (∑ u : Fin 2, ∑ v : Fin 2,
            if G.Adj u v then
              ((Hbar : Matrix V (Fin d) ℝ) u 0 - (Hbar : Matrix V (Fin d) ℝ) v 0) ^ 2
            else 0) / 2 := by
        have h := G.lapMatrix_toLinearMap₂' ℝ (fun v : Fin 2 ↦ (Hbar : Matrix V (Fin d) ℝ) v 0)
        rwa [Matrix.toLinearMap₂'_apply'] at h
      rw [hquad]
      simp_rw [Fin.sum_univ_two]
      have hadj00 : ¬ G.Adj 0 0 := G.loopless.irrefl 0
      have hadj01 : G.Adj 0 1 := by decide
      have hadj10 : G.Adj 1 0 := by decide
      have hadj11 : ¬ G.Adj 1 1 := G.loopless.irrefl 1
      simp only [hadj00, hadj01, hadj10, hadj11, ite_true, ite_false, h1]
      ring
    rw [hE, hnorm, hHnorm]
    ring
  have hdir : ∫ x, dirichletEnergyEuclidean G x ∂μ = 2 := by
    rw [heq, integral_const_mul, hmom, mul_one]
  have hlam : G.algebraicConnectivity = 2 := SimpleGraph.algebraicConnectivity_top_fin_two
  have hedge : G.edgeFinset.card = 1 := by decide
  have hcard : Fintype.card V = 2 := Fintype.card_fin 2
  have hbound :
      (G.algebraicConnectivity / (G.edgeFinset.card : ℝ)) *
        (σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) / (1 - (α : ℝ) ^ 2)) = 8 / 3 := by
    rw [hlam, hedge, hcard]
    norm_num [σ, d, α]
  exact ⟨hdir, by rw [hdir, hbound]; norm_num⟩

end ErrataCounterexamples

end Papers.arxiv_2607_28185
