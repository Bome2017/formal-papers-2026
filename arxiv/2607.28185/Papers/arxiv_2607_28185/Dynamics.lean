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

public import PaperLib.Probability.MarkovChain.Contractive.Ergodicity
public import Papers.arxiv_2607_28185.Setting

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Noisy Recurrent Graph Neural Networks and Markov Formulation

This module formalizes Section 3 of *Persistent Gaussian Perturbations Prevent Oversmoothing in
Recurrent Graph Neural Networks* (`arXiv:2607.28185v1`):

1. **Deterministic and noisy recurrent GNN dynamics**: `deterministicRecurrence`
   (`H^{(t+1)} = F(H^{(t)})`) and `noisyRecurrence` (`H^{(t+1)} = F(H^{(t)}) + \sigma \Xi^{(t)}`).
2. **Projection onto the zero-mean subspace**: `projectedUpdate` (`\Delta(\bar H) = P F(\bar H)`),
   its Euclidean-Hilbert counterpart `projectedUpdateEuclidean` on `zeroMeanEuclideanSubspace V d`,
   and the projected recursion `\bar H^{(t+1)} = \Delta(\bar H^{(t)}) + \sigma \bar\Xi^{(t)}`
   under projection invariance `P F(H) = P F(P H)`.
3. **Deterministic oversmoothing baseline**: when `\sigma = 0` and `\Delta` is contractive with
   `\Delta(0) = 0`, the deterministic trajectory converges to zero Dirichlet energy.
4. **Canonical projected Gaussian noise law and Markov kernel**: `projectedNoiseLaw`,
   `scaledProjectedNoiseLaw`, `projectedDynamicsKernel`, and the Markov chain path-law and
   marginal-law characterizations (`hasLaw_projectedNoisyRecurrence_markovChainLaw` and
   `hasLaw_projectedNoisyRecurrence_eval`).

## Main declarations

- `Papers.arxiv_2607_28185.deterministicRecurrence` and
  `Papers.arxiv_2607_28185.noisyRecurrence`: deterministic and noisy recurrent GNN trajectories.
- `Papers.arxiv_2607_28185.projectedUpdate` and
  `Papers.arxiv_2607_28185.projectedUpdateEuclidean`: restricted update map on the zero-mean
  subspace `\mathcal{X} = \mathrm{Im}(P)`.
- `Papers.arxiv_2607_28185.dirichletEnergyEuclidean`: normalized graph Dirichlet energy
  transported to `zeroMeanEuclideanSubspace V d`.
- `Papers.arxiv_2607_28185.projectedNoiseLaw` and
  `Papers.arxiv_2607_28185.scaledProjectedNoiseLaw`: laws of `\bar\Xi = P\Xi` and
  `\sigma \bar\Xi` on `zeroMeanEuclideanSubspace V d`.
- `Papers.arxiv_2607_28185.projectedDynamicsKernel`,
  `Papers.arxiv_2607_28185.hasLaw_projectedNoisyRecurrence_markovChainLaw`, and
  `Papers.arxiv_2607_28185.hasLaw_projectedNoisyRecurrence_eval`: time-homogeneous Markov kernel
  and path/marginal laws of the projected noisy dynamics.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.28185v1`, Section 3):
- Section 3.1: `deterministicRecurrence`, `deterministicRecurrence_zero`,
  `deterministicRecurrence_succ`, `deterministicRecurrence_eq_iterate`,
  `tendsto_dirichletEnergy_deterministicRecurrence_zero`,
  `exhibitsOversmoothing_deterministicRecurrence`.
- Section 3.2: `noisyRecurrence`, `noisyRecurrence_zero`, `noisyRecurrence_succ`,
  `measurable_noisyRecurrence`.
- Section 3.3: `projectedUpdate`, `projectedUpdateEuclidean`,
  `projectedRep_noisyRecurrence_eq_additiveNoiseChain`,
  `zeroMeanIsoEuclidean_projectedRep_noisyRecurrence_eq_additiveNoiseChain`.
- Section 3.4 & `\label{prop:markov}`: `projectedNoiseLaw`, `scaledProjectedNoiseLaw`,
  `projectedDynamicsKernel`, `projectedDynamicsKernel_apply_eq_measure`,
  `hasLaw_projectedNoisyRecurrence_markovChainLaw`, `hasLaw_projectedNoisyRecurrence_eval`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2607_28185

section Recurrences

variable {V : Type*} {d : ℕ}

/-- Deterministic recurrent GNN trajectory `H^{(0)} = X`, `H^{(t+1)} = F(H^{(t)})`. -/
def deterministicRecurrence (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ)
    (X : Matrix V (Fin d) ℝ) : ℕ → Matrix V (Fin d) ℝ
  | 0 => X
  | t + 1 => F (deterministicRecurrence F X t)

@[simp]
theorem deterministicRecurrence_zero (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ)
    (X : Matrix V (Fin d) ℝ) :
    deterministicRecurrence F X 0 = X := rfl

@[simp]
theorem deterministicRecurrence_succ (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ)
    (X : Matrix V (Fin d) ℝ) (t : ℕ) :
    deterministicRecurrence F X (t + 1) = F (deterministicRecurrence F X t) := rfl

/-- Iteration form `H^{(t)} = F^[t](X)` of `deterministicRecurrence`. -/
theorem deterministicRecurrence_eq_iterate (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ)
    (X : Matrix V (Fin d) ℝ) (t : ℕ) :
    deterministicRecurrence F X t = F^[t] X := by
  induction t with
  | zero => rfl
  | succ t ih => rw [deterministicRecurrence_succ, ih, Function.iterate_succ_apply']

/-- Noisy recurrent GNN trajectory `H^{(0)} = X_0`, `H^{(t+1)} = F(H^{(t)}) + \sigma \Xi^{(t)}`. -/
def noisyRecurrence (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (σ : ℝ)
    {Ω : Type*} (X₀ : Ω → Matrix V (Fin d) ℝ) (Ξ : ℕ → Ω → Matrix V (Fin d) ℝ) :
    ℕ → Ω → Matrix V (Fin d) ℝ
  | 0, ω => X₀ ω
  | t + 1, ω => F (noisyRecurrence F σ X₀ Ξ t ω) + σ • Ξ t ω

@[simp]
theorem noisyRecurrence_zero (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (σ : ℝ)
    {Ω : Type*} (X₀ : Ω → Matrix V (Fin d) ℝ) (Ξ : ℕ → Ω → Matrix V (Fin d) ℝ) (ω : Ω) :
    noisyRecurrence F σ X₀ Ξ 0 ω = X₀ ω := rfl

@[simp]
theorem noisyRecurrence_succ (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (σ : ℝ)
    {Ω : Type*} (X₀ : Ω → Matrix V (Fin d) ℝ) (Ξ : ℕ → Ω → Matrix V (Fin d) ℝ)
    (t : ℕ) (ω : Ω) :
    noisyRecurrence F σ X₀ Ξ (t + 1) ω = F (noisyRecurrence F σ X₀ Ξ t ω) + σ • Ξ t ω := rfl

private lemma measurable_matrix_add {Ω : Type*} [MeasurableSpace Ω]
    {f g : Ω → Matrix V (Fin d) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω ↦ f ω + g ω :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)).add
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hg))

private lemma measurable_matrix_const_smul {Ω : Type*} [MeasurableSpace Ω]
    (σ : ℝ) {f : Ω → Matrix V (Fin d) ℝ} (hf : Measurable f) :
    Measurable fun ω ↦ σ • f ω :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)).const_mul σ

/-- Measurability of every time slice `H^{(t)}` of `noisyRecurrence`. -/
theorem measurable_noisyRecurrence (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ)
    (hF : Measurable F) (σ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {X₀ : Ω → Matrix V (Fin d) ℝ} (hX₀ : Measurable X₀)
    {Ξ : ℕ → Ω → Matrix V (Fin d) ℝ} (hΞ : ∀ t, Measurable (Ξ t)) (t : ℕ) :
    Measurable (noisyRecurrence F σ X₀ Ξ t) := by
  induction t with
  | zero => exact hX₀
  | succ t ih => exact measurable_matrix_add (hF.comp ih) (measurable_matrix_const_smul σ (hΞ t))

end Recurrences

section ProjectedUpdate

variable (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ)

/-- Restricted deterministic update map `\Delta : \mathcal{X} \to \mathcal{X}`,
`\Delta(\bar H) = P F(\bar H)`. -/
noncomputable def projectedUpdate (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) :
    zeroMeanSubspace V d → zeroMeanSubspace V d :=
  fun Hbar ↦ projectedRep V d (F (Hbar : Matrix V (Fin d) ℝ))

@[simp, grind =]
theorem projectedUpdate_apply (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ)
    (Hbar : zeroMeanSubspace V d) :
    projectedUpdate V d F Hbar = projectedRep V d (F (Hbar : Matrix V (Fin d) ℝ)) := rfl

@[simp]
theorem coe_projectedUpdate (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ)
    (Hbar : zeroMeanSubspace V d) :
    (projectedUpdate V d F Hbar : Matrix V (Fin d) ℝ) =
      Matrix.centeringProj V * F (Hbar : Matrix V (Fin d) ℝ) := rfl

/-- Restricted deterministic update map transported along `zeroMeanIsoEuclidean V d` to the
complete separable real Hilbert space `zeroMeanEuclideanSubspace V d`. -/
noncomputable def projectedUpdateEuclidean (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) :
    zeroMeanEuclideanSubspace V d → zeroMeanEuclideanSubspace V d :=
  fun x ↦ zeroMeanIsoEuclidean V d (projectedUpdate V d F ((zeroMeanIsoEuclidean V d).symm x))

@[simp, grind =]
theorem projectedUpdateEuclidean_apply (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ)
    (x : zeroMeanEuclideanSubspace V d) :
    projectedUpdateEuclidean V d F x =
      zeroMeanIsoEuclidean V d (projectedUpdate V d F ((zeroMeanIsoEuclidean V d).symm x)) := rfl

theorem projectedUpdateEuclidean_zeroMeanIsoEuclidean
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (Hbar : zeroMeanSubspace V d) :
    projectedUpdateEuclidean V d F (zeroMeanIsoEuclidean V d Hbar) =
      zeroMeanIsoEuclidean V d (projectedUpdate V d F Hbar) := by
  simp

private lemma measurable_projToEuclidean :
    Measurable fun M : Matrix V (Fin d) ℝ ↦ zeroMeanIsoEuclidean V d (projectedRep V d M) := by
  have hcoord : Measurable fun (M : Matrix V (Fin d) ℝ) (p : V × Fin d) ↦
      ∑ u : V, Matrix.centeringProj V p.1 u * M u p.2 :=
    measurable_pi_iff.mpr fun p ↦ Finset.measurable_sum Finset.univ fun u _ ↦
      measurable_const.mul ((measurable_pi_apply p.2).comp (measurable_pi_apply u))
  have htoLp : Measurable (WithLp.toLp 2 : (V × Fin d → ℝ) → EuclideanSpace ℝ (V × Fin d)) := by
    fun_prop
  exact (htoLp.comp hcoord).subtype_mk

variable {V d}

/-- Measurability of `projectedUpdateEuclidean` whenever `F` is Borel measurable. -/
theorem measurable_projectedUpdateEuclidean (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ)
    (hF : Measurable F) :
    Measurable (projectedUpdateEuclidean V d F) := by
  have hsymm : Measurable fun x : zeroMeanEuclideanSubspace V d ↦
      (((zeroMeanIsoEuclidean V d).symm x : zeroMeanSubspace V d) : Matrix V (Fin d) ℝ) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact ((PiLp.continuous_apply 2 (fun _ : V × Fin d ↦ ℝ) (i, j)).measurable.comp
      continuous_subtype_val.measurable)
  exact (measurable_projToEuclidean V d).comp (hF.comp hsymm)

/-- Lipschitz equivalence between `projectedUpdateEuclidean V d F` and `projectedUpdate V d F`. -/
theorem lipschitzWith_projectedUpdateEuclidean_iff (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ)
    (α : ℝ≥0) :
    LipschitzWith α (projectedUpdateEuclidean V d F) ↔ LipschitzWith α (projectedUpdate V d F) := by
  simp only [lipschitzWith_iff_dist_le_mul, dist_eq_norm]
  constructor
  · intro h x y
    have hxy := h (zeroMeanIsoEuclidean V d x) (zeroMeanIsoEuclidean V d y)
    simpa only [projectedUpdateEuclidean_zeroMeanIsoEuclidean, ← map_sub,
      LinearIsometryEquiv.norm_map] using hxy
  · intro h x y
    have hxy := h ((zeroMeanIsoEuclidean V d).symm x) ((zeroMeanIsoEuclidean V d).symm y)
    rw [projectedUpdateEuclidean_apply, projectedUpdateEuclidean_apply, ← map_sub,
      LinearIsometryEquiv.norm_map]
    simpa only [← map_sub, LinearIsometryEquiv.norm_map] using hxy

/-- Origin fixed-point equivalence between `projectedUpdateEuclidean` and `projectedUpdate`. -/
theorem projectedUpdateEuclidean_zero_iff (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) :
    projectedUpdateEuclidean V d F 0 = 0 ↔ projectedUpdate V d F 0 = 0 := by
  rw [projectedUpdateEuclidean_apply, map_zero]
  exact (zeroMeanIsoEuclidean V d).map_eq_zero_iff

/-- Under projection invariance `P F(H) = P F(P H)`, the projected deterministic recurrence
satisfies `\bar H^{(t)} = \Delta^[t](\bar H^{(0)})`. -/
theorem projectedRep_deterministicRecurrence_eq
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ)
    (hProj : ∀ H : Matrix V (Fin d) ℝ,
      Matrix.centeringProj V * F H = Matrix.centeringProj V * F (Matrix.centeringProj V * H))
    (X : Matrix V (Fin d) ℝ) (t : ℕ) :
    projectedRep V d (deterministicRecurrence F X t) =
      (projectedUpdate V d F)^[t] (projectedRep V d X) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [deterministicRecurrence_succ, Function.iterate_succ_apply', ← ih]
    ext v k
    rw [projectedUpdate_apply, coe_projectedRep, coe_projectedRep, coe_projectedRep]
    exact congr_fun (congr_fun (hProj (deterministicRecurrence F X t)) v) k

/-- Norm contraction along the deterministic recurrence when `\Delta` is `\alpha`-Lipschitz with
`\Delta(0) = 0`. -/
theorem norm_projectedRep_deterministicRecurrence_le
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ)
    (hProj : ∀ H : Matrix V (Fin d) ℝ,
      Matrix.centeringProj V * F H = Matrix.centeringProj V * F (Matrix.centeringProj V * H))
    {α : ℝ≥0} (hLip : LipschitzWith α (projectedUpdate V d F))
    (h0 : projectedUpdate V d F 0 = 0) (X : Matrix V (Fin d) ℝ) (t : ℕ) :
    ‖projectedRep V d (deterministicRecurrence F X t)‖ ≤
      (α : ℝ) ^ t * ‖projectedRep V d X‖ := by
  rw [projectedRep_deterministicRecurrence_eq F hProj X t]
  induction t with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    have hstep : ‖projectedUpdate V d F ((projectedUpdate V d F)^[t] (projectedRep V d X))‖ ≤
        (α : ℝ) * ‖(projectedUpdate V d F)^[t] (projectedRep V d X)‖ := by
      simpa only [h0, dist_zero_right] using
        hLip.dist_le_mul ((projectedUpdate V d F)^[t] (projectedRep V d X)) 0
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (NNReal.coe_nonneg α))

/-- Deterministic oversmoothing baseline: when `\sigma = 0` and `\Delta` is a global contraction
`\alpha < 1` with `\Delta(0) = 0`, the Dirichlet energy of the deterministic trajectory converges
exponentially to `0` as `t \to \infty`. -/
theorem tendsto_dirichletEnergy_deterministicRecurrence_zero
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ)
    (hProj : ∀ H : Matrix V (Fin d) ℝ,
      Matrix.centeringProj V * F H = Matrix.centeringProj V * F (Matrix.centeringProj V * H))
    {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α (projectedUpdate V d F))
    (h0 : projectedUpdate V d F 0 = 0) (X : Matrix V (Fin d) ℝ) :
    Tendsto (fun t : ℕ ↦ dirichletEnergy G (deterministicRecurrence F X t)) atTop (nhds 0) := by
  let C : ℝ := (G.maxLapEigenvalue / (G.edgeFinset.card : ℝ)) * ‖projectedRep V d X‖ ^ 2
  have hC_nn : 0 ≤ C :=
    mul_nonneg (div_nonneg G.maxLapEigenvalue_nonneg (Nat.cast_nonneg _)) (sq_nonneg _)
  have hupper : Tendsto (fun t : ℕ ↦ C * ((α : ℝ) ^ 2) ^ t) atTop (nhds 0) := by
    have hα2_nn : 0 ≤ (α : ℝ) ^ 2 := sq_nonneg _
    have hα2_lt : (α : ℝ) ^ 2 < 1 := by
      have hα_nn : 0 ≤ (α : ℝ) := NNReal.coe_nonneg α
      have hα_lt : (α : ℝ) < 1 := hα
      nlinarith
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hα2_nn hα2_lt)
  refine squeeze_zero (fun t ↦ dirichletEnergy_nonneg G _) (fun t ↦ ?_) hupper
  refine (dirichletEnergy_le_maxLapEigenvalue G (deterministicRecurrence F X t)).trans ?_
  have hcoef : 0 ≤ G.maxLapEigenvalue / (G.edgeFinset.card : ℝ) :=
    div_nonneg G.maxLapEigenvalue_nonneg (Nat.cast_nonneg _)
  have hsq : ‖projectedRep V d (deterministicRecurrence F X t)‖ ^ 2 ≤
      ((α : ℝ) ^ 2) ^ t * ‖projectedRep V d X‖ ^ 2 := by
    have hnorm := norm_projectedRep_deterministicRecurrence_le F hProj hLip h0 X t
    calc ‖projectedRep V d (deterministicRecurrence F X t)‖ ^ 2
        ≤ ((α : ℝ) ^ t * ‖projectedRep V d X‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = ((α : ℝ) ^ 2) ^ t * ‖projectedRep V d X‖ ^ 2 := by ring
  calc (G.maxLapEigenvalue / (G.edgeFinset.card : ℝ)) *
          ‖projectedRep V d (deterministicRecurrence F X t)‖ ^ 2
      ≤ (G.maxLapEigenvalue / (G.edgeFinset.card : ℝ)) *
          (((α : ℝ) ^ 2) ^ t * ‖projectedRep V d X‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hcoef
    _ = C * ((α : ℝ) ^ 2) ^ t := by
        simp only [C]
        ring

/-- Deterministic trajectories (`\sigma = 0`) under projection-invariant contractive dynamics
exhibit asymptotic oversmoothing in the sense of `ExhibitsOversmoothing`. -/
theorem exhibitsOversmoothing_deterministicRecurrence
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ)
    (hProj : ∀ H : Matrix V (Fin d) ℝ,
      Matrix.centeringProj V * F H = Matrix.centeringProj V * F (Matrix.centeringProj V * H))
    {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α (projectedUpdate V d F))
    (h0 : projectedUpdate V d F 0 = 0) (X : Matrix V (Fin d) ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω) [IsProbabilityMeasure PΩ] :
    ExhibitsOversmoothing G PΩ (fun t _ ↦ deterministicRecurrence F X t) := by
  rw [exhibitsOversmoothing_def]
  simp_rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
  exact tendsto_dirichletEnergy_deterministicRecurrence_zero G F hProj hα hLip h0 X

/-- Projected recursion identity: under projection invariance `P F(H) = P F(P H)`, the projected
noisy representations `\bar H^{(t)} = P H^{(t)}` satisfy the autonomous additive-noise recursion
`\bar H^{(t+1)} = \Delta(\bar H^{(t)}) + \sigma \bar\Xi^{(t)}` on `zeroMeanSubspace V d`. -/
theorem projectedRep_noisyRecurrence_eq_additiveNoiseChain
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ)
    (hProj : ∀ H : Matrix V (Fin d) ℝ,
      Matrix.centeringProj V * F H = Matrix.centeringProj V * F (Matrix.centeringProj V * H))
    (σ : ℝ) {Ω : Type*} (X₀ : Ω → Matrix V (Fin d) ℝ)
    (Ξ : ℕ → Ω → Matrix V (Fin d) ℝ) (t : ℕ) (ω : Ω) :
    projectedRep V d (noisyRecurrence F σ X₀ Ξ t ω) =
      ProbabilityTheory.Kernel.additiveNoiseChain (projectedUpdate V d F)
        (fun ω' ↦ projectedRep V d (X₀ ω'))
        (fun s ω' ↦ σ • projectedRep V d (Ξ s ω')) t ω := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ProbabilityTheory.Kernel.additiveNoiseChain_succ, ← ih, noisyRecurrence_succ,
      projectedRep_add, projectedRep_smul]
    congr 1
    ext v k
    rw [projectedUpdate_apply, coe_projectedRep, coe_projectedRep, coe_projectedRep]
    exact congr_fun (congr_fun (hProj (noisyRecurrence F σ X₀ Ξ t ω)) v) k

/-- Euclidean-Hilbert form of the autonomous projected recursion: under projection invariance,
`zeroMeanIsoEuclidean V d (\bar H^{(t)})` evolves as `additiveNoiseChain` driven by
`projectedUpdateEuclidean V d F` and `\sigma \bar\Xi^{(t)}`. -/
theorem zeroMeanIsoEuclidean_projectedRep_noisyRecurrence_eq_additiveNoiseChain
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ)
    (hProj : ∀ H : Matrix V (Fin d) ℝ,
      Matrix.centeringProj V * F H = Matrix.centeringProj V * F (Matrix.centeringProj V * H))
    (σ : ℝ) {Ω : Type*} (X₀ : Ω → Matrix V (Fin d) ℝ)
    (Ξ : ℕ → Ω → Matrix V (Fin d) ℝ) (t : ℕ) (ω : Ω) :
    zeroMeanIsoEuclidean V d (projectedRep V d (noisyRecurrence F σ X₀ Ξ t ω)) =
      ProbabilityTheory.Kernel.additiveNoiseChain (projectedUpdateEuclidean V d F)
        (fun ω' ↦ zeroMeanIsoEuclidean V d (projectedRep V d (X₀ ω')))
        (fun s ω' ↦ σ • zeroMeanIsoEuclidean V d (projectedRep V d (Ξ s ω'))) t ω := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ProbabilityTheory.Kernel.additiveNoiseChain_succ, ← ih, noisyRecurrence_succ,
      projectedRep_add, projectedRep_smul, map_add, map_smul]
    congr 1
    rw [projectedUpdateEuclidean_zeroMeanIsoEuclidean]
    congr 1
    ext v k
    rw [projectedUpdate_apply, coe_projectedRep, coe_projectedRep, coe_projectedRep]
    exact congr_fun (congr_fun (hProj (noisyRecurrence F σ X₀ Ξ t ω)) v) k

end ProjectedUpdate

section ProjectedEnergy

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Normalized Dirichlet energy transported to `zeroMeanEuclideanSubspace V d`. -/
noncomputable def dirichletEnergyEuclidean (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : zeroMeanEuclideanSubspace V d) : ℝ :=
  dirichletEnergy G
    (((zeroMeanIsoEuclidean V d).symm x : zeroMeanSubspace V d) : Matrix V (Fin d) ℝ)

lemma dirichletEnergyEuclidean_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : zeroMeanEuclideanSubspace V d) :
    dirichletEnergyEuclidean G x =
      dirichletEnergy G
        (((zeroMeanIsoEuclidean V d).symm x : zeroMeanSubspace V d) : Matrix V (Fin d) ℝ) := rfl

@[simp]
theorem dirichletEnergyEuclidean_zeroMeanIsoEuclidean_projectedRep
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Matrix V (Fin d) ℝ) :
    dirichletEnergyEuclidean G (zeroMeanIsoEuclidean V d (projectedRep V d H)) =
      dirichletEnergy G H := by
  rw [dirichletEnergyEuclidean_def, (zeroMeanIsoEuclidean V d).symm_apply_apply,
    dirichletEnergy_projectedRep]

/-- Nonnegativity of `dirichletEnergyEuclidean`. -/
theorem dirichletEnergyEuclidean_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : zeroMeanEuclideanSubspace V d) :
    0 ≤ dirichletEnergyEuclidean G x :=
  dirichletEnergy_nonneg G _

/-- Lower spectral-gap Rayleigh bound on `zeroMeanEuclideanSubspace V d`:
`(\lambda_2(L) / m) ‖x‖^2 ≤ \mathcal{E}(x)`. -/
theorem dirichletEnergyEuclidean_ge_spectral_gap (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : zeroMeanEuclideanSubspace V d) :
    (G.algebraicConnectivity / (G.edgeFinset.card : ℝ)) * ‖x‖ ^ 2 ≤
      dirichletEnergyEuclidean G x := by
  let Hbar : zeroMeanSubspace V d := (zeroMeanIsoEuclidean V d).symm x
  have hx : x = zeroMeanIsoEuclidean V d Hbar :=
    ((zeroMeanIsoEuclidean V d).apply_symm_apply x).symm
  have hnorm : ‖x‖ = ‖Hbar‖ := by
    rw [hx, (zeroMeanIsoEuclidean V d).norm_map]
  have hE : dirichletEnergyEuclidean G x = dirichletEnergy G (Hbar : Matrix V (Fin d) ℝ) := rfl
  have hproj : projectedRep V d (Hbar : Matrix V (Fin d) ℝ) = Hbar := projectedRep_coe V d Hbar
  have hgap := dirichletEnergy_ge_spectral_gap G (Hbar : Matrix V (Fin d) ℝ)
  rw [hproj, ← hnorm, ← hE] at hgap
  exact hgap

/-- Quadratic Lipschitz bound for `dirichletEnergyEuclidean` on `zeroMeanEuclideanSubspace V d`. -/
theorem abs_dirichletEnergyEuclidean_sub_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : zeroMeanEuclideanSubspace V d) :
    |dirichletEnergyEuclidean G x - dirichletEnergyEuclidean G y| ≤
      (G.maxLapEigenvalue / (G.edgeFinset.card : ℝ)) * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  let Hx : zeroMeanSubspace V d := (zeroMeanIsoEuclidean V d).symm x
  let Hy : zeroMeanSubspace V d := (zeroMeanIsoEuclidean V d).symm y
  have hquad := abs_dirichletEnergy_sub_le G (Hx : Matrix V (Fin d) ℝ) (Hy : Matrix V (Fin d) ℝ)
  have hnorm_x : ‖(Hx : Matrix V (Fin d) ℝ)‖ = ‖x‖ := by
    change ‖Hx‖ = ‖x‖
    simp [Hx]
  have hnorm_y : ‖(Hy : Matrix V (Fin d) ℝ)‖ = ‖y‖ := by
    change ‖Hy‖ = ‖y‖
    simp [Hy]
  have hnorm_sub : ‖(Hx : Matrix V (Fin d) ℝ) - (Hy : Matrix V (Fin d) ℝ)‖ = ‖x - y‖ := by
    change ‖Hx - Hy‖ = ‖x - y‖
    simp [Hx, Hy, ← map_sub]
  simpa only [dirichletEnergyEuclidean_def, Hx, Hy, hnorm_x, hnorm_y, hnorm_sub] using hquad

/-- Continuity of `dirichletEnergyEuclidean` on `zeroMeanEuclideanSubspace V d`. -/
theorem continuous_dirichletEnergyEuclidean (G : SimpleGraph V) [DecidableRel G.Adj] :
    Continuous (dirichletEnergyEuclidean (d := d) G) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  let C : ℝ := G.maxLapEigenvalue / (G.edgeFinset.card : ℝ)
  have hC : 0 ≤ C := div_nonneg G.maxLapEigenvalue_nonneg (Nat.cast_nonneg _)
  let δ : ℝ := min 1 (ε / (2 * (C + 1) * (2 * ‖x‖ + 2)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
  rw [dist_comm, dist_eq_norm] at hy
  have hy_norm : ‖y‖ ≤ ‖x‖ + 1 := by
    have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      simpa [sub_sub_cancel] using norm_sub_le x (x - y)
    linarith [hy.le.trans (min_le_left _ _)]
  have hquad := abs_dirichletEnergyEuclidean_sub_le G y x
  rw [norm_sub_rev y x] at hquad
  change |dirichletEnergyEuclidean G y - dirichletEnergyEuclidean G x| ≤
    C * (‖y‖ + ‖x‖) * ‖x - y‖ at hquad
  have hyx : ‖y‖ + ‖x‖ ≤ 2 * ‖x‖ + 2 := by linarith
  have hden : 0 < 2 * (C + 1) * (2 * ‖x‖ + 2) := by positivity
  have hstep : C * (‖y‖ + ‖x‖) * ‖x - y‖ ≤ C * (2 * ‖x‖ + 2) * ‖x - y‖ := by
    gcongr
  have hε_bound : C * (2 * ‖x‖ + 2) * δ ≤ ε / 2 := by
    have hδ2 : δ ≤ ε / (2 * (C + 1) * (2 * ‖x‖ + 2)) := min_le_right _ _
    have hmul : C * (2 * ‖x‖ + 2) * δ ≤
        C * (2 * ‖x‖ + 2) * (ε / (2 * (C + 1) * (2 * ‖x‖ + 2))) :=
      mul_le_mul_of_nonneg_left hδ2 (by positivity)
    have hnum : C * (2 * ‖x‖ + 2) * ε ≤ (C + 1) * (2 * ‖x‖ + 2) * ε := by
      have h0 : 0 ≤ (2 * ‖x‖ + 2) * ε := by positivity
      nlinarith
    calc C * (2 * ‖x‖ + 2) * δ
        ≤ C * (2 * ‖x‖ + 2) * (ε / (2 * (C + 1) * (2 * ‖x‖ + 2))) := hmul
      _ = (C * (2 * ‖x‖ + 2) * ε) / (2 * (C + 1) * (2 * ‖x‖ + 2)) := by ring
      _ ≤ ((C + 1) * (2 * ‖x‖ + 2) * ε) / (2 * (C + 1) * (2 * ‖x‖ + 2)) :=
          div_le_div_of_nonneg_right hnum hden.le
      _ = ε / 2 := by field_simp [hden.ne']
  have hstrict : C * (2 * ‖x‖ + 2) * ‖x - y‖ ≤ C * (2 * ‖x‖ + 2) * δ :=
    mul_le_mul_of_nonneg_left hy.le (by positivity)
  rw [Real.dist_eq]
  linarith

/-- Borel measurability of `dirichletEnergyEuclidean`. -/
theorem measurable_dirichletEnergyEuclidean (G : SimpleGraph V) [DecidableRel G.Adj] :
    Measurable (dirichletEnergyEuclidean (d := d) G) :=
  (continuous_dirichletEnergyEuclidean G).measurable

end ProjectedEnergy

section MarkovFormulation

variable (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ)

omit [Fintype V] [DecidableEq V] in
private lemma measurable_uncurryMatrix :
    Measurable (fun (f : V × Fin d → ℝ) (i : V) (j : Fin d) ↦ f (i, j)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)

omit [DecidableEq V] in
/-- Canonical law of an `N × d` matrix with i.i.d. standard Gaussian `\mathcal{N}(0, 1)` entries. -/
noncomputable def standardGaussianMatrixLaw : Measure (Matrix V (Fin d) ℝ) :=
  (Measure.pi fun _ : V × Fin d ↦ gaussianReal 0 1).map fun f i j ↦ f (i, j)

omit [DecidableEq V] in
instance instIsProbabilityMeasureStandardGaussianMatrixLaw :
    IsProbabilityMeasure (standardGaussianMatrixLaw V d) := by
  rw [standardGaussianMatrixLaw]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_uncurryMatrix V d).aemeasurable).2 inferInstance

/-- Canonical law of projected standard Gaussian noise `\bar\Xi = P \Xi` on
`zeroMeanEuclideanSubspace V d`. -/
noncomputable def projectedNoiseLaw : Measure (zeroMeanEuclideanSubspace V d) :=
  (standardGaussianMatrixLaw V d).map fun M ↦ zeroMeanIsoEuclidean V d (projectedRep V d M)

instance instIsProbabilityMeasureProjectedNoiseLaw :
    IsProbabilityMeasure (projectedNoiseLaw V d) := by
  rw [projectedNoiseLaw]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_projToEuclidean V d).aemeasurable).2 inferInstance

/-- Canonical law of scaled projected Gaussian noise `\sigma \bar\Xi` on
`zeroMeanEuclideanSubspace V d`. -/
noncomputable def scaledProjectedNoiseLaw (σ : ℝ) : Measure (zeroMeanEuclideanSubspace V d) :=
  (projectedNoiseLaw V d).map fun x ↦ σ • x

instance instIsProbabilityMeasureScaledProjectedNoiseLaw (σ : ℝ) :
    IsProbabilityMeasure (scaledProjectedNoiseLaw V d σ) := by
  rw [scaledProjectedNoiseLaw]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_const_smul σ).aemeasurable).2 inferInstance

variable {V d}

/-- Any random matrix `\Xi : \Omega \to \mathbb{R}^{V \times d}` with i.i.d. `\mathcal{N}(0, 1)`
entries induces `projectedNoiseLaw V d` under zero-mean projection. -/
theorem hasLaw_projectedNoise_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {PΩ : Measure Ω} {Ξ : Ω → Matrix V (Fin d) ℝ}
    (hΞ : Measurable Ξ)
    (hIndep : iIndepFun (fun (p : V × Fin d) ω ↦ Ξ ω p.1 p.2) PΩ)
    (hGauss : ∀ (i : V) (j : Fin d), HasLaw (fun ω ↦ Ξ ω i j) (gaussianReal 0 1) PΩ) :
    HasLaw (fun ω ↦ zeroMeanIsoEuclidean V d (projectedRep V d (Ξ ω)))
      (projectedNoiseLaw V d) PΩ := by
  have hpi : HasLaw (fun ω (p : V × Fin d) ↦ Ξ ω p.1 p.2)
      (Measure.pi fun _ : V × Fin d ↦ gaussianReal 0 1) PΩ := by
    refine ⟨AEMeasurable.of_eval fun p : V × Fin d ↦ (hGauss p.1 p.2).aemeasurable, ?_⟩
    rw [hIndep.map_fun_eq_pi_map fun p : V × Fin d ↦ (hGauss p.1 p.2).aemeasurable]
    exact congrArg Measure.pi (funext fun p : V × Fin d ↦ (hGauss p.1 p.2).map_eq)
  have hmat : HasLaw Ξ (standardGaussianMatrixLaw V d) PΩ := by
    rw [standardGaussianMatrixLaw]
    refine ⟨hΞ.aemeasurable, ?_⟩
    change PΩ.map ((fun (f : V × Fin d → ℝ) (i : V) (j : Fin d) ↦ f (i, j)) ∘
      fun ω (p : V × Fin d) ↦ Ξ ω p.1 p.2) = _
    rw [← AEMeasurable.map_map_of_aemeasurable
      (measurable_uncurryMatrix V d).aemeasurable hpi.aemeasurable, hpi.map_eq]
    rfl
  exact (hasLaw_map (measurable_projToEuclidean V d).aemeasurable).comp hmat

/-- Scaled projected Gaussian noise `\sigma \bar\Xi` has law `scaledProjectedNoiseLaw V d σ`. -/
theorem hasLaw_scaledProjectedNoise_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {PΩ : Measure Ω} {Ξ : Ω → Matrix V (Fin d) ℝ}
    (hΞ : Measurable Ξ)
    (hIndep : iIndepFun (fun (p : V × Fin d) ω ↦ Ξ ω p.1 p.2) PΩ)
    (hGauss : ∀ (i : V) (j : Fin d), HasLaw (fun ω ↦ Ξ ω i j) (gaussianReal 0 1) PΩ)
    (σ : ℝ) :
    HasLaw (fun ω ↦ σ • zeroMeanIsoEuclidean V d (projectedRep V d (Ξ ω)))
      (scaledProjectedNoiseLaw V d σ) PΩ :=
  (hasLaw_map (measurable_const_smul σ).aemeasurable).comp
    (hasLaw_projectedNoise_of_iIndepFun hΞ hIndep hGauss)

omit [DecidableEq V] in
private lemma hasLaw_canonicalMatrix_entries :
    iIndepFun
      (fun (p : V × Fin d) (M : Matrix V (Fin d) ℝ) ↦ M p.1 p.2)
      (standardGaussianMatrixLaw V d) ∧
    ∀ (i : V) (j : Fin d),
      HasLaw (fun M : Matrix V (Fin d) ℝ ↦ M i j) (gaussianReal 0 1)
        (standardGaussianMatrixLaw V d) := by
  classical
  let Ω₀ := V × Fin d → ℝ
  let P₀ : Measure Ω₀ := Measure.pi fun _ : V × Fin d ↦ gaussianReal 0 1
  let X₀ : Ω₀ → Matrix V (Fin d) ℝ := fun f i j ↦ f (i, j)
  have hX₀ : Measurable X₀ := measurable_uncurryMatrix V d
  have hLawX₀ : HasLaw X₀ (standardGaussianMatrixLaw V d) P₀ :=
    ⟨hX₀.aemeasurable, rfl⟩
  have hIndep₀ : iIndepFun (fun (p : V × Fin d) (f : Ω₀) ↦ f p) P₀ :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : V × Fin d ↦ gaussianReal 0 1)
      (X := fun _ x ↦ x) fun _ ↦ measurable_id.aemeasurable
  have hGauss₀ : ∀ (i : V) (j : Fin d),
      HasLaw (fun f : Ω₀ ↦ f (i, j)) (gaussianReal 0 1) P₀ := fun i j ↦
    ⟨(measurable_pi_apply (i, j)).aemeasurable, by
      change Measure.map (Function.eval (i, j))
        (Measure.pi fun _ : V × Fin d ↦ gaussianReal 0 1) = gaussianReal 0 1
      rw [Measure.pi_map_eval]
      simp⟩
  have hGaussM : ∀ (i : V) (j : Fin d),
      HasLaw (fun M : Matrix V (Fin d) ℝ ↦ M i j) (gaussianReal 0 1)
        (standardGaussianMatrixLaw V d) := fun i j ↦ by
    refine ⟨(by fun_prop : Measurable fun M : Matrix V (Fin d) ℝ ↦ M i j).aemeasurable, ?_⟩
    rw [← hLawX₀.map_eq, Measure.map_map (by fun_prop) hX₀]
    exact (hGauss₀ i j).map_eq
  refine ⟨?_, hGaussM⟩
  have hmeas : ∀ p : V × Fin d,
      AEMeasurable (fun M : Matrix V (Fin d) ℝ ↦ M p.1 p.2)
        (standardGaussianMatrixLaw V d) :=
    fun p ↦ (hGaussM p.1 p.2).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hmeas]
  have h1 :
      (standardGaussianMatrixLaw V d).map
          (fun (M : Matrix V (Fin d) ℝ) (p : V × Fin d) ↦ M p.1 p.2) =
        P₀.map (fun (f : Ω₀) (p : V × Fin d) ↦ f p) := by
    rw [← hLawX₀.map_eq, Measure.map_map (by fun_prop) hX₀]
    rfl
  rw [h1, hIndep₀.map_fun_eq_pi_map fun p ↦ (measurable_pi_apply p).aemeasurable]
  refine congrArg Measure.pi (funext fun p : V × Fin d ↦ ?_)
  rw [← hLawX₀.map_eq, Measure.map_map (by fun_prop) hX₀]
  rfl

/-- Scaled projected Gaussian noise has mean zero in `zeroMeanEuclideanSubspace V d`. -/
theorem integral_scaledProjectedNoiseLaw_eq_zero (σ : ℝ) :
    ∫ z, z ∂(scaledProjectedNoiseLaw V d σ) = 0 := by
  obtain ⟨_, hGauss₀⟩ := hasLaw_canonicalMatrix_entries (V := V) (d := d)
  have hmeas : Measurable (fun M : Matrix V (Fin d) ℝ ↦
      σ • zeroMeanIsoEuclidean V d (projectedRep V d M)) :=
    (measurable_const_smul σ).comp (measurable_projToEuclidean V d)
  have hLaw :
      HasLaw (fun M : Matrix V (Fin d) ℝ ↦
        σ • zeroMeanIsoEuclidean V d (projectedRep V d M))
        (scaledProjectedNoiseLaw V d σ) (standardGaussianMatrixLaw V d) :=
    ⟨hmeas.aemeasurable, by
      rw [scaledProjectedNoiseLaw, projectedNoiseLaw,
        Measure.map_map (measurable_const_smul σ) (measurable_projToEuclidean V d)]
      rfl⟩
  rw [← hLaw.integral_eq, integral_smul,
    projectedNoise_integral_eq_zero (standardGaussianMatrixLaw V d) hGauss₀, smul_zero]

/-- Scaled projected Gaussian noise has finite second moment (`TauCeti.HasFiniteMoment 2`). -/
theorem hasFiniteMoment_scaledProjectedNoiseLaw (σ : ℝ) :
    TauCeti.HasFiniteMoment 2 (scaledProjectedNoiseLaw V d σ) := by
  obtain ⟨_, hGauss₀⟩ := hasLaw_canonicalMatrix_entries (V := V) (d := d)
  let P₀ := standardGaussianMatrixLaw V d
  let φ : Matrix V (Fin d) ℝ →ₗ[ℝ] zeroMeanEuclideanSubspace V d :=
    (zeroMeanIsoEuclidean V d).toLinearMap.comp
      ({ toFun := projectedRep V d
         map_add' := projectedRep_add V d
         map_smul' := projectedRep_smul V d } : Matrix V (Fin d) ℝ →ₗ[ℝ] zeroMeanSubspace V d)
  let e : V → Fin d → zeroMeanEuclideanSubspace V d :=
    fun i j ↦ σ • φ (Matrix.single i j (1 : ℝ))
  have hsingle : ∀ (i : V) (j : Fin d) (c : ℝ),
      Matrix.single i j c = c • Matrix.single i j (1 : ℝ) := fun i j c ↦ by
    ext a b
    simp [Matrix.single]
  have hdecomp : ∀ M : Matrix V (Fin d) ℝ,
      σ • zeroMeanIsoEuclidean V d (projectedRep V d M) =
        ∑ i : V, ∑ j : Fin d, M i j • e i j := fun M ↦ by
    change σ • φ M = ∑ i : V, ∑ j : Fin d, M i j • (σ • φ (Matrix.single i j (1 : ℝ)))
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsingle i j (M i j), map_smul, smul_comm]
  have hmem_entry : ∀ (i : V) (j : Fin d), MemLp (fun M : Matrix V (Fin d) ℝ ↦ M i j) 2 P₀ :=
    fun i j ↦ (hGauss₀ i j).memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have hmem_map : MemLp (fun M : Matrix V (Fin d) ℝ ↦
      σ • zeroMeanIsoEuclidean V d (projectedRep V d M)) 2 P₀ := by
    simp_rw [hdecomp]
    refine memLp_finsetSum _ fun i _ ↦ memLp_finsetSum _ fun j _ ↦ ?_
    exact (hmem_entry i j).smul (memLp_top_const (e i j))
  have hmeas_g : Measurable (fun M : Matrix V (Fin d) ℝ ↦
      σ • zeroMeanIsoEuclidean V d (projectedRep V d M)) :=
    (measurable_const_smul σ).comp (measurable_projToEuclidean V d)
  have hmap_eq : scaledProjectedNoiseLaw V d σ =
      P₀.map (fun M : Matrix V (Fin d) ℝ ↦
        σ • zeroMeanIsoEuclidean V d (projectedRep V d M)) := by
    rw [scaledProjectedNoiseLaw, projectedNoiseLaw,
      Measure.map_map (measurable_const_smul σ) (measurable_projToEuclidean V d)]
    rfl
  have hmem_id : MemLp id 2 (scaledProjectedNoiseLaw V d σ) := by
    rw [hmap_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hmeas_g.aemeasurable).2 hmem_map
  have hen : MemLp (fun y : zeroMeanEuclideanSubspace V d ↦
      ‖(y : EuclideanSpace ℝ (V × Fin d))‖ₑ) 2 (scaledProjectedNoiseLaw V d σ) :=
    hmem_id.eNorm
  exact (TauCeti.hasFiniteMoment_def (p := 2) (ν := scaledProjectedNoiseLaw V d σ)).2
    ⟨0, by simpa [edist_dist, dist_zero_left] using hen⟩

/-- Expected squared Frobenius norm of scaled projected Gaussian noise `\sigma \bar\Xi`:
`\mathbb{E}‖\sigma \bar\Xi‖_F^2 = \sigma^2 (N - 1) d`. -/
theorem integral_norm_sq_scaledProjectedNoiseLaw [Nonempty V] (σ : ℝ) :
    ∫ z, ‖z‖ ^ 2 ∂(scaledProjectedNoiseLaw V d σ) =
      σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) := by
  obtain ⟨hIndep₀, hGauss₀⟩ := hasLaw_canonicalMatrix_entries (V := V) (d := d)
  have hmeas : Measurable (fun M : Matrix V (Fin d) ℝ ↦
      σ • zeroMeanIsoEuclidean V d (projectedRep V d M)) :=
    (measurable_const_smul σ).comp (measurable_projToEuclidean V d)
  have hLaw :
      HasLaw (fun M : Matrix V (Fin d) ℝ ↦
        σ • zeroMeanIsoEuclidean V d (projectedRep V d M))
        (scaledProjectedNoiseLaw V d σ) (standardGaussianMatrixLaw V d) :=
    ⟨hmeas.aemeasurable, by
      rw [scaledProjectedNoiseLaw, projectedNoiseLaw,
        Measure.map_map (measurable_const_smul σ) (measurable_projToEuclidean V d)]
      rfl⟩
  have hfn : (fun M : Matrix V (Fin d) ℝ ↦
      ‖σ • zeroMeanIsoEuclidean V d (projectedRep V d M)‖ ^ 2) =
      fun M : Matrix V (Fin d) ℝ ↦ σ ^ 2 * ‖projectedRep V d M‖ ^ 2 := by
    ext M
    simp only [norm_smul, Real.norm_eq_abs, (zeroMeanIsoEuclidean V d).norm_map]
    rw [mul_pow, sq_abs]
  rw [← hLaw.map_eq, integral_map hLaw.aemeasurable (by fun_prop), hfn, integral_const_mul,
    projectedNoise_integral_norm_sq (standardGaussianMatrixLaw V d) hIndep₀ hGauss₀]

variable (V d)

/-- Time-homogeneous Markov transition kernel of the projected noisy recurrent dynamics on
`zeroMeanEuclideanSubspace V d`:
`K(x, A) = \mathbb{P}(\Delta(x) + \sigma \bar\Xi \in A)`. -/
noncomputable def projectedDynamicsKernel
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (hF : Measurable F) (σ : ℝ) :
    Kernel (zeroMeanEuclideanSubspace V d) (zeroMeanEuclideanSubspace V d) :=
  ProbabilityTheory.Kernel.additiveNoiseKernel (projectedUpdateEuclidean V d F)
    (measurable_projectedUpdateEuclidean F hF) (scaledProjectedNoiseLaw V d σ)

lemma projectedDynamicsKernel_def
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (hF : Measurable F) (σ : ℝ) :
    projectedDynamicsKernel V d F hF σ =
      ProbabilityTheory.Kernel.additiveNoiseKernel (projectedUpdateEuclidean V d F)
        (measurable_projectedUpdateEuclidean F hF) (scaledProjectedNoiseLaw V d σ) := rfl

instance instIsMarkovKernelProjectedDynamicsKernel
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (hF : Measurable F) (σ : ℝ) :
    IsMarkovKernel (projectedDynamicsKernel V d F hF σ) :=
  ProbabilityTheory.Kernel.instIsMarkovKernelAdditiveNoiseKernel _ _ _

variable {V d}

/-- Pointwise measure formula `K(x, A) = \mathbb{P}(\Delta(x) + \sigma \bar\Xi \in A)` for
`projectedDynamicsKernel`. -/
theorem projectedDynamicsKernel_apply_eq_measure
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (hF : Measurable F) (σ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω)
    {Ξ : Ω → Matrix V (Fin d) ℝ} (hΞ : Measurable Ξ)
    (hIndep : iIndepFun (fun (p : V × Fin d) ω ↦ Ξ ω p.1 p.2) PΩ)
    (hGauss : ∀ (i : V) (j : Fin d), HasLaw (fun ω ↦ Ξ ω i j) (gaussianReal 0 1) PΩ)
    (x : zeroMeanEuclideanSubspace V d) {A : Set (zeroMeanEuclideanSubspace V d)}
    (hA : MeasurableSet A) :
    projectedDynamicsKernel V d F hF σ x A =
      PΩ {ω | projectedUpdateEuclidean V d F x +
        σ • zeroMeanIsoEuclidean V d (projectedRep V d (Ξ ω)) ∈ A} := by
  have hLaw := hasLaw_scaledProjectedNoise_of_iIndepFun hΞ hIndep hGauss σ
  have hm : Measurable (fun z : zeroMeanEuclideanSubspace V d ↦
      projectedUpdateEuclidean V d F x + z) := measurable_const.add measurable_id
  rw [projectedDynamicsKernel_def, ProbabilityTheory.Kernel.additiveNoiseKernel_apply,
    ← hLaw.map_eq, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hLaw.aemeasurable,
    Measure.map_apply_of_aemeasurable (hm.comp_aemeasurable hLaw.aemeasurable) hA]
  rfl

/-- **Proposition 3.1, Path Law**: under projection invariance
`P F(H) = P F(P H)`, Borel measurability of `F`, and i.i.d. standard Gaussian perturbations
`(\Xi^{(t)})_{t \ge 0}` independent of the initial representation `X_0`, the projected process
`(\bar H^{(t)})_{t \ge 0}` has the canonical time-homogeneous Markov chain path law with initial
distribution `P\Omega.\mathrm{map} \bar H^{(0)}` and transition kernel
`projectedDynamicsKernel V d F hF σ`. -/
theorem hasLaw_projectedNoisyRecurrence_markovChainLaw
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (hF : Measurable F)
    (hProj : ∀ H : Matrix V (Fin d) ℝ,
      Matrix.centeringProj V * F H = Matrix.centeringProj V * F (Matrix.centeringProj V * H))
    (σ : ℝ) {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω) [IsProbabilityMeasure PΩ]
    {X₀ : Ω → Matrix V (Fin d) ℝ} (hX₀ : Measurable X₀)
    {Ξ : ℕ → Ω → Matrix V (Fin d) ℝ} (hΞ : ∀ t, Measurable (Ξ t))
    (hEntriesIndep : ∀ t : ℕ, iIndepFun (fun (p : V × Fin d) ω ↦ Ξ t ω p.1 p.2) PΩ)
    (hEntriesGauss : ∀ (t : ℕ) (i : V) (j : Fin d),
      HasLaw (fun ω ↦ Ξ t ω i j) (gaussianReal 0 1) PΩ)
    (hTimeIndep : iIndepFun Ξ PΩ)
    (hInitIndep : IndepFun X₀ (fun ω t ↦ Ξ t ω) PΩ) :
    let Hbar : ℕ → Ω → zeroMeanEuclideanSubspace V d :=
      fun t ω ↦ zeroMeanIsoEuclidean V d (projectedRep V d (noisyRecurrence F σ X₀ Ξ t ω))
    HasLaw (fun ω t ↦ Hbar t ω)
      (TauCeti.Probability.markovChainLaw (PΩ.map (Hbar 0))
        (projectedDynamicsKernel V d F hF σ))
      PΩ := by
  intro Hbar
  let g : Matrix V (Fin d) ℝ → zeroMeanEuclideanSubspace V d :=
    fun M ↦ σ • zeroMeanIsoEuclidean V d (projectedRep V d M)
  have hg : Measurable g :=
    (measurable_const_smul σ).comp (measurable_projToEuclidean V d)
  let Z : ℕ → Ω → zeroMeanEuclideanSubspace V d := fun t ω ↦ g (Ξ t ω)
  have hZ : ∀ t, Measurable (Z t) := fun t ↦ hg.comp (hΞ t)
  have hIndepZ : iIndepFun Z PΩ := hTimeIndep.comp (fun _ ↦ g) (fun _ ↦ hg)
  have hIndep₀ : IndepFun (Hbar 0) (fun ω t ↦ Z t ω) PΩ := by
    have hf₁ : Measurable (fun M : Matrix V (Fin d) ℝ ↦
        zeroMeanIsoEuclidean V d (projectedRep V d M)) := measurable_projToEuclidean V d
    have hf₂ : Measurable (fun (seq : ℕ → Matrix V (Fin d) ℝ) (t : ℕ) ↦ g (seq t)) :=
      measurable_pi_iff.mpr fun t ↦ hg.comp (measurable_pi_apply t)
    exact hInitIndep.comp hf₁ hf₂
  have hLawZ : ∀ t, HasLaw (Z t) (scaledProjectedNoiseLaw V d σ) PΩ := fun t ↦
    hasLaw_scaledProjectedNoise_of_iIndepFun (hΞ t) (hEntriesIndep t) (hEntriesGauss t) σ
  have hHbar0 : Measurable (Hbar 0) := (measurable_projToEuclidean V d).comp hX₀
  have hchain := ProbabilityTheory.Kernel.hasLaw_additiveNoiseChain_markovChainLaw
    (projectedUpdateEuclidean V d F) (measurable_projectedUpdateEuclidean F hF)
    PΩ hHbar0 hZ hIndepZ hIndep₀ hLawZ
  have hpath :
      (fun ω t ↦ ProbabilityTheory.Kernel.additiveNoiseChain
        (projectedUpdateEuclidean V d F) (Hbar 0) Z t ω) =
      fun ω t ↦ Hbar t ω :=
    funext fun ω ↦ funext fun t ↦
      (zeroMeanIsoEuclidean_projectedRep_noisyRecurrence_eq_additiveNoiseChain
        F hProj σ X₀ Ξ t ω).symm
  rwa [← hpath]

/-- **Proposition 3.1, Marginal Law**: for every step `t : \mathbb{N}`, the
projected state `\bar H^{(t)}` has law
`((projectedDynamicsKernel V d F hF \sigma ^ t) ∘ₘ (P\Omega.\mathrm{map} \bar H^{(0)}))`. -/
theorem hasLaw_projectedNoisyRecurrence_eval
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (hF : Measurable F)
    (hProj : ∀ H : Matrix V (Fin d) ℝ,
      Matrix.centeringProj V * F H = Matrix.centeringProj V * F (Matrix.centeringProj V * H))
    (σ : ℝ) {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω) [IsProbabilityMeasure PΩ]
    {X₀ : Ω → Matrix V (Fin d) ℝ} (hX₀ : Measurable X₀)
    {Ξ : ℕ → Ω → Matrix V (Fin d) ℝ} (hΞ : ∀ t, Measurable (Ξ t))
    (hEntriesIndep : ∀ t : ℕ, iIndepFun (fun (p : V × Fin d) ω ↦ Ξ t ω p.1 p.2) PΩ)
    (hEntriesGauss : ∀ (t : ℕ) (i : V) (j : Fin d),
      HasLaw (fun ω ↦ Ξ t ω i j) (gaussianReal 0 1) PΩ)
    (hTimeIndep : iIndepFun Ξ PΩ)
    (hInitIndep : IndepFun X₀ (fun ω t ↦ Ξ t ω) PΩ) (t : ℕ) :
    let Hbar : ℕ → Ω → zeroMeanEuclideanSubspace V d :=
      fun s ω ↦ zeroMeanIsoEuclidean V d (projectedRep V d (noisyRecurrence F σ X₀ Ξ s ω))
    HasLaw (Hbar t)
      (((projectedDynamicsKernel V d F hF σ ^ t :
          Kernel (zeroMeanEuclideanSubspace V d) (zeroMeanEuclideanSubspace V d))) ∘ₘ
        (PΩ.map (Hbar 0)))
      PΩ :=
  (hasLaw_projectedNoisyRecurrence_markovChainLaw F hF hProj σ PΩ hX₀ hΞ
    hEntriesIndep hEntriesGauss hTimeIndep hInitIndep).eval_markovChainLaw
      (PΩ.map _) (projectedDynamicsKernel V d F hF σ) t

end MarkovFormulation

end Papers.arxiv_2607_28185
