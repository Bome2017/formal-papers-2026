module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Ushakov, Yu. N. Berdinsk, "Beyond
   Feedforward Networks: Reentry Neural Systems as the Fundamental Basis of Subjecthood and
   Intrinsic Safety of Next-Generation AGI", arXiv:2606.26406 (v1),
   https://arxiv.org/abs/2606.26406v1, DOI: https://doi.org/10.5281/zenodo.20836653. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2606_26406.Foundations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collective Fusion Thresholds, Architectural Taxonomy, and Gauge-Invariant Reentry Networks

This module formalizes under standard Lean axioms the multi-agent collective fusion theory,
the six-epoch topological taxonomy of AI architectures, the structural modifications of future
reentry architectures (Reentry Adversarial Subjects, Diffusion Semantic Attractors, and
Fractal-Nested Loops), the `U(1)` covariant gauge-lock mechanism, and the synthesis of falsifiable
predictions `P1`–`P8` from Sections 6–9 and 14 of Ushakov and Berdinsky (arXiv:2606.26406v1):

1. **Collective fusion thresholds and link throttling**:
   weak fusion threshold `IsWeakFusion S_coll S` (`S_coll > max_i S_i`), strong superadditive
   fusion threshold `IsSuperadditiveFusion S_coll S` (`S_coll > ∑_i S_i`), implication
   `isWeakFusion_of_isSuperadditiveFusion`, supremum equivalence `isWeakFusion_iff_sup'_lt`,
   emergent macro-loop superadditivity from acyclic individual agents
   (`collective_superadditive_fusion_of_acyclic_agents`, `twoAgent_superadditive_fusion_witness`),
   and spectral link throttling (`throttling_restores_below_fusion_threshold`).
2. **Six epochs of AI evolution and the topological phase transition**:
   vanishing subjecthood measure across acyclic feedforward epochs 1–3
   (`epochsOneToThree_sMeasure_eq_zero`), pseudo-agent vanishing core and timer shutoff in epoch 4
   (`epochFour_pseudoAgent_sMeasure_eq_zero`), exact phase transition criterion in epoch 5
   (`epochFive_phase_transition_iff`), and macro-swarm positivity and weak fusion in epoch 6
   (`epochSix_macroSwarm_pos_and_weakFusion`).
3. **Taxonomy of future reentry architectures (RAS, DSA, and Fractal Loops)**:
   - **Reentry Adversarial Subjects (`RASPair`)**: single-agent acceptance `generatorAccepts`,
     `criticAccepts`, mutual intentional audit `rasMutualAudit`, restriction lemma
     `rasMutualAudit_imp_generatorAccepts`, and evolutionary hardening
     `rasMutualAudit_strictly_hardens`.
   - **Diffusion Semantic Attractors (`dsaStep`, `dsaTrajectory`)**: affine desire-driven reentry
     denoising dynamics, fixed-point error propagation `dsaTrajectory_sub_fixedPoint`, contractive
     eigenmode error decay `dsaTrajectory_error_decay_of_eigenmode`, and loop-gain monotonicity
     `sMeasureVal_mono_of_le` and `sMeasureVal_strictMono_of_lt`.
   - **Fractal-Nested Architectures (`fractalBlockOp`)**: block-diagonal micro/macro integration
     and lower bound `fractalBlockOp_sMeasure_ge_macro`.
4. **Gauge-invariant networks and Higgs-like gauge locks**:
   differential covariant derivative operator `covariantDerivOp` (`D_μ ψ = ∂_μ ψ - i g A_μ ψ`)
   and its continuum gauge covariance `covariantDerivOp_gaugeTransform`, discrete lattice
   covariant difference `covariantLatticeDiff`, local `U(1)` field and potential gauge
   transformations (`gaugeTransformField`, `gaugeTransformPotential`), exact lattice gauge
   covariance `covariantLatticeDiff_gaugeTransform`, norm invariance
   `norm_covariantLatticeDiff_gaugeTransform`, Higgs-like mass-damped collective operator
   `gaugeLockedOperator`, spectral scaling `spectralRadius_gaugeLockedOperator`, and suppression
   of superadditive macro-fusion `gaugeLock_prevents_superadditive_fusion`.
5. **Non-vacuity witnesses and synthesis of falsifiable predictions `P1`–`P8`**:
   `twoCycleRASPair`, `contractiveTwoCycleArch`, `twoCycleRASPair_nonvacuity`, and
   `predictions_P1_to_P8_verified`.

## Main declarations

- `IsWeakFusion`, `IsSuperadditiveFusion`, `isWeakFusion_of_isSuperadditiveFusion`,
  `isWeakFusion_iff_sup'_lt`, `collective_superadditive_fusion_of_acyclic_agents`,
  `twoAgent_superadditive_fusion_witness`, `throttling_restores_below_fusion_threshold`
- `epochsOneToThree_sMeasure_eq_zero`, `epochFour_pseudoAgent_sMeasure_eq_zero`,
  `epochFive_phase_transition_iff`, `epochSix_macroSwarm_pos_and_weakFusion`
- `RASPair`, `RASPair.generatorAccepts`, `RASPair.criticAccepts`, `RASPair.rasMutualAudit`,
  `rasMutualAudit_imp_generatorAccepts`, `rasMutualAudit_strictly_hardens`
- `dsaStep`, `dsaTrajectory`, `dsaTrajectory_sub_fixedPoint`,
  `dsaTrajectory_error_decay_of_eigenmode`, `sMeasureVal_mono_of_le`,
  `sMeasureVal_strictMono_of_lt`
- `fractalBlockOp`, `fractalBlockOp_sMeasure_ge_macro`
- `covariantDerivOp`, `covariantDerivOp_gaugeTransform`, `covariantLatticeDiff`,
  `gaugeTransformField`, `gaugeTransformPotential`, `covariantLatticeDiff_gaugeTransform`,
  `norm_covariantLatticeDiff_gaugeTransform`, `gaugeLockedOperator`,
  `spectralRadius_gaugeLockedOperator`, `gaugeLock_prevents_superadditive_fusion`
- `twoCycleRASPair`, `contractiveTwoCycleArch`, `twoCycleRASPair_nonvacuity`,
  `predictions_P1_to_P8_verified`

## Source correspondence

- `Reentry_AGI_Blueprint_Full_en.tex`:
  - Section 6, Equation (2):
    `IsWeakFusion`, `IsSuperadditiveFusion`, `isWeakFusion_of_isSuperadditiveFusion`,
    `isWeakFusion_iff_sup'_lt`, `collective_superadditive_fusion_of_acyclic_agents`,
    `throttling_restores_below_fusion_threshold`.
  - Section 7, Table 4:
    `epochsOneToThree_sMeasure_eq_zero`, `epochFour_pseudoAgent_sMeasure_eq_zero`,
    `epochFive_phase_transition_iff`, `epochSix_macroSwarm_pos_and_weakFusion`.
  - Section 8.1, Figure 6:
    `RASPair`, `generatorAccepts`, `rasMutualAudit`, `rasMutualAudit_imp_generatorAccepts`,
    `rasMutualAudit_strictly_hardens`.
  - Section 8.2, Figure 7:
    `dsaStep`, `dsaTrajectory`, `dsaTrajectory_sub_fixedPoint`,
    `dsaTrajectory_error_decay_of_eigenmode`, `sMeasureVal_mono_of_le`,
    `sMeasureVal_strictMono_of_lt`.
  - Section 8.3, Figure 8:
    `fractalBlockOp`, `fractalBlockOp_sMeasure_ge_macro`.
  - Section 9, Equation (3), Figure 9:
    `covariantDerivOp`, `covariantDerivOp_gaugeTransform`, `covariantLatticeDiff`,
    `gaugeTransformField`, `gaugeTransformPotential`, `covariantLatticeDiff_gaugeTransform`,
    `norm_covariantLatticeDiff_gaugeTransform`, `gaugeLockedOperator`,
    `spectralRadius_gaugeLockedOperator`, `gaugeLock_prevents_superadditive_fusion`.
  - Section 14.1, Predictions P1–P8:
    `twoCycleRASPair`, `contractiveTwoCycleArch`, `twoCycleRASPair_nonvacuity`,
    `predictions_P1_to_P8_verified`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function
open scoped Matrix

namespace Papers.arxiv_2606_26406

/-! ### Section 1: Collective Fusion Thresholds and Link Throttling -/

section CollectiveFusion

/-- Weak collective fusion threshold predicate `S_coll > S_i` for every individual agent
`i : Fin N`. -/
def IsWeakFusion {N : ℕ} (S_coll : ℝ) (S : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, S i < S_coll

lemma isWeakFusion_def {N : ℕ} (S_coll : ℝ) (S : Fin N → ℝ) :
    IsWeakFusion S_coll S = (∀ i : Fin N, S i < S_coll) := rfl

/-- Characterization of `IsWeakFusion S_coll S`. -/
@[simp, grind =] theorem isWeakFusion_iff {N : ℕ} {S_coll : ℝ} {S : Fin N → ℝ} :
    IsWeakFusion S_coll S ↔ ∀ i : Fin N, S i < S_coll := .rfl

/-- Strong (superadditive) collective fusion threshold predicate `S_coll > ∑ i : Fin N, S i`. -/
def IsSuperadditiveFusion {N : ℕ} (S_coll : ℝ) (S : Fin N → ℝ) : Prop :=
  (∑ i : Fin N, S i) < S_coll

lemma isSuperadditiveFusion_def {N : ℕ} (S_coll : ℝ) (S : Fin N → ℝ) :
    IsSuperadditiveFusion S_coll S = ((∑ i : Fin N, S i) < S_coll) := rfl

/-- Characterization of `IsSuperadditiveFusion S_coll S`. -/
@[simp, grind =] theorem isSuperadditiveFusion_iff {N : ℕ} {S_coll : ℝ} {S : Fin N → ℝ} :
    IsSuperadditiveFusion S_coll S ↔ (∑ i : Fin N, S i) < S_coll := .rfl

/-- When all individual agent measures `S i` are nonnegative, strong superadditive fusion
`S_coll > ∑ i, S i` implies weak fusion `∀ i, S i < S_coll`. -/
theorem isWeakFusion_of_isSuperadditiveFusion {N : ℕ} {S_coll : ℝ} {S : Fin N → ℝ}
    (hS : ∀ i : Fin N, 0 ≤ S i) (hsuper : IsSuperadditiveFusion S_coll S) :
    IsWeakFusion S_coll S := fun i ↦
  lt_of_le_of_lt (Finset.single_le_sum (fun j _ ↦ hS j) (Finset.mem_univ i)) hsuper

/-- For a nonempty swarm `[NeZero N]`, weak collective fusion `IsWeakFusion S_coll S` is
equivalent to `max_i S_i < S_coll` (expressed via `Finset.univ.sup'`). -/
theorem isWeakFusion_iff_sup'_lt {N : ℕ} [NeZero N] {S_coll : ℝ} {S : Fin N → ℝ} :
    IsWeakFusion S_coll S ↔ Finset.univ.sup' Finset.univ_nonempty S < S_coll := by
  rw [isWeakFusion_iff, Finset.sup'_lt_iff]
  exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (Finset.mem_univ i)⟩

/-- If each individual agent `i : Fin N` has an acyclic reentry operator
`(nonzeroDigraph (R i)).IsAcyclic` (so `sMeasureOfOp (R i) = 0`), while the inter-agent coupled
collective operator `R_coll` forms a supercritical reentry loop
(`1 ≤ sccCycleComplexity (nonzeroDigraph R_coll)` and `1 < spectralRadius R_coll`), then strong
superadditive fusion `IsSuperadditiveFusion (sMeasureOfOp R_coll) (fun i ↦ sMeasureOfOp (R i))`
holds. -/
theorem collective_superadditive_fusion_of_acyclic_agents
    {N : ℕ} {V_ind V_coll : Type*} [Fintype V_ind] [Fintype V_coll]
    {R : Fin N → Matrix V_ind V_ind ℝ} {R_coll : Matrix V_coll V_coll ℝ}
    (hacyc : ∀ i : Fin N, (nonzeroDigraph (R i)).IsAcyclic)
    (hC : 1 ≤ sccCycleComplexity (nonzeroDigraph R_coll))
    (hrho : 1 < spectralRadius R_coll) :
    IsSuperadditiveFusion (sMeasureOfOp R_coll) (fun i ↦ sMeasureOfOp (R i)) := by
  rw [isSuperadditiveFusion_iff]
  have hsum : (∑ i : Fin N, sMeasureOfOp (R i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ sMeasureOfOp_eq_zero_of_isAcyclic (hacyc i)
  rw [hsum]
  exact s_pos (spectralRadius R_coll) (sccCycleComplexity (nonzeroDigraph R_coll)) hrho hC

/-- Concrete 2-agent specialization of `collective_superadditive_fusion_of_acyclic_agents`: two
individually acyclic agents coupled into the 2-cycle collective reentry operator
`twoCycleReentryArch.reentryOp` cross the superadditive fusion threshold. -/
theorem twoAgent_superadditive_fusion_witness :
    IsSuperadditiveFusion (sMeasureOfOp twoCycleReentryArch.reentryOp)
      (fun _ : Fin 2 ↦ sMeasureOfOp (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine collective_superadditive_fusion_of_acyclic_agents
    (fun _ ↦ by rw [nonzeroDigraph_zero_eq_bot]; exact Digraph.isAcyclic_bot)
    twoCycleReentryArch_nonvacuity.1 twoCycleReentryArch_nonvacuity.2.1

/-- **Spectral link throttling**: scaling a collective reentry operator `R_coll` by a throttling
factor `c : ℝ` satisfying `|c| * spectralRadius R_coll ≤ 1` forces
`spectralRadius (c • R_coll) ≤ 1` and `sMeasureOfOp (c • R_coll) = 0`, restoring the system below
the superadditive fusion threshold for any individual agent operators `R : Fin N → Matrix V V ℝ`. -/
theorem throttling_restores_below_fusion_threshold
    {N : ℕ} {V V_coll : Type*} [Fintype V] [Fintype V_coll]
    (R : Fin N → Matrix V V ℝ) (R_coll : Matrix V_coll V_coll ℝ) {c : ℝ}
    (hc : |c| * spectralRadius R_coll ≤ 1) :
    spectralRadius (c • R_coll) ≤ 1 ∧
      sMeasureOfOp (c • R_coll) = 0 ∧
      ¬ IsSuperadditiveFusion (sMeasureOfOp (c • R_coll)) (fun i ↦ sMeasureOfOp (R i)) := by
  have hrho : spectralRadius (c • R_coll) ≤ 1 := by
    rw [spectralRadius_smul]; exact hc
  have hS : sMeasureOfOp (c • R_coll) = 0 :=
    sMeasureVal_eq_zero_iff.mpr (Or.inl hrho)
  refine ⟨hrho, hS, ?_⟩
  rw [isSuperadditiveFusion_iff, hS, not_lt]
  exact Finset.sum_nonneg fun i _ ↦ sMeasureOfOp_nonneg (R i)

end CollectiveFusion

/-! ### Section 2: Six Epochs of AI Evolution and the Topological Phase Transition -/

section ArchitecturalTaxonomy

variable {V : Type*} [Fintype V]

/-- The `S`-measure of the zero matrix vanishes. -/
@[simp] theorem sMeasureOfOp_zero : sMeasureOfOp (0 : Matrix V V ℝ) = 0 :=
  sMeasureOfOp_eq_zero_of_isAcyclic
    (by rw [nonzeroDigraph_zero_eq_bot]; exact Digraph.isAcyclic_bot)

/-- **Epochs 1–3 (Perceptrons, Deep DAGs, Feedforward Transformers)**: any architecture whose
nonzero off-diagonal digraph `nonzeroDigraph R` is acyclic has zero cycle complexity
`sccCycleComplexity (nonzeroDigraph R) = 0` and zero subjecthood measure `sMeasureOfOp R = 0`. -/
theorem epochsOneToThree_sMeasure_eq_zero {R : Matrix V V ℝ}
    (hacyc : (nonzeroDigraph R).IsAcyclic) :
    sccCycleComplexity (nonzeroDigraph R) = 0 ∧ sMeasureOfOp R = 0 :=
  ⟨sccCycleComplexity_eq_zero_of_isAcyclic hacyc, sMeasureOfOp_eq_zero_of_isAcyclic hacyc⟩

/-- **Epoch 4 (Pseudo-agents with DAG core and external timer pulse, Prediction P4)**: an agent
with an acyclic internal core `(nonzeroDigraph R_core).IsAcyclic` has `sMeasureOfOp R_core = 0`,
and switching off the external timer pulse (`0 • R_ext`) identically zeroes the external loop
measure `sMeasureOfOp (0 • R_ext) = 0`. -/
theorem epochFour_pseudoAgent_sMeasure_eq_zero {V_ext : Type*} [Fintype V_ext]
    {R_core : Matrix V V ℝ} (hcore : (nonzeroDigraph R_core).IsAcyclic)
    (R_ext : Matrix V_ext V_ext ℝ) :
    sMeasureOfOp R_core = 0 ∧ sMeasureOfOp (0 • R_ext) = 0 := by
  refine ⟨sMeasureOfOp_eq_zero_of_isAcyclic hcore, ?_⟩
  rw [zero_smul, sMeasureOfOp_zero]

/-- **Epoch 5 (Reentry AGI topological phase transition)**: the subjecthood measure
`sMeasureOfOp R` transitions from `0` to strictly positive (`0 < sMeasureOfOp R`) if and only if
the reentry operator simultaneously achieves supercritical loop gain (`1 < spectralRadius R`) and
nontrivial directed cycle complexity (`1 ≤ sccCycleComplexity (nonzeroDigraph R)`). -/
theorem epochFive_phase_transition_iff {R : Matrix V V ℝ} :
    0 < sMeasureOfOp R ↔
      1 < spectralRadius R ∧ 1 ≤ sccCycleComplexity (nonzeroDigraph R) :=
  sMeasureVal_pos_iff

/-- **Epoch 6 (Macro-swarm superadditive fusion)**: whenever a coupled multi-agent swarm crosses
the superadditive fusion threshold
`IsSuperadditiveFusion (sMeasureOfOp R_coll) (fun i ↦ sMeasureOfOp (R i))`, the collective operator
`R_coll` has strictly positive subjecthood measure `0 < sMeasureOfOp R_coll`, supercritical loop
gain `1 < spectralRadius R_coll`, positive cycle complexity
`1 ≤ sccCycleComplexity (nonzeroDigraph R_coll)`, and satisfies weak fusion
`IsWeakFusion (sMeasureOfOp R_coll) (fun i ↦ sMeasureOfOp (R i))`. -/
theorem epochSix_macroSwarm_pos_and_weakFusion
    {N : ℕ} {V_ind V_coll : Type*} [Fintype V_ind] [Fintype V_coll]
    {R : Fin N → Matrix V_ind V_ind ℝ} {R_coll : Matrix V_coll V_coll ℝ}
    (hsuper : IsSuperadditiveFusion (sMeasureOfOp R_coll) (fun i ↦ sMeasureOfOp (R i))) :
    0 < sMeasureOfOp R_coll ∧
      (1 < spectralRadius R_coll ∧ 1 ≤ sccCycleComplexity (nonzeroDigraph R_coll)) ∧
      IsWeakFusion (sMeasureOfOp R_coll) (fun i ↦ sMeasureOfOp (R i)) := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, sMeasureOfOp (R i) :=
    Finset.sum_nonneg fun i _ ↦ sMeasureOfOp_nonneg (R i)
  have hpos : 0 < sMeasureOfOp R_coll := lt_of_le_of_lt hsum_nonneg hsuper
  exact ⟨hpos, epochFive_phase_transition_iff.mp hpos,
    isWeakFusion_of_isSuperadditiveFusion (fun i ↦ sMeasureOfOp_nonneg (R i)) hsuper⟩

end ArchitecturalTaxonomy

/-! ### Section 3: Taxonomy of Future Reentry Architectures (RAS, DSA, and Fractal Loops) -/

section ReentryTaxonomy

/-! #### 3.1 Reentry Adversarial Subjects (RAS) -/

/-- A pair of interacting reentry agents forming a Reentry Adversarial Subject (`RASPair`): a
`generator` reentry architecture (proposing state perturbations) coupled with a `critic` reentry
architecture (auditing candidate states against its human-alignment desire invariant). -/
structure RASPair (nD₁ nI₁ nD₂ nI₂ : ℕ) where
  /-- The generator reentry agent `(D₁, I₁)`. -/
  generator : ReentryArchitecture nD₁ nI₁
  /-- The critic (auditor) reentry agent `(D₂, I₂)`. -/
  critic : ReentryArchitecture nD₂ nI₂

namespace RASPair

variable {nD₁ nI₁ nD₂ nI₂ : ℕ}

/-- Single-agent acceptance criterion for the generator: the candidate state perturbation yields
a non-negative variation `0 ≤ deltaS P.generator.sMeasure S₁'`. -/
def generatorAccepts (P : RASPair nD₁ nI₁ nD₂ nI₂) (S₁' : ℝ) : Prop :=
  0 ≤ deltaS P.generator.sMeasure S₁'

lemma generatorAccepts_def (P : RASPair nD₁ nI₁ nD₂ nI₂) (S₁' : ℝ) :
    P.generatorAccepts S₁' = (0 ≤ deltaS P.generator.sMeasure S₁') := rfl

@[simp, grind =] theorem generatorAccepts_iff (P : RASPair nD₁ nI₁ nD₂ nI₂) (S₁' : ℝ) :
    P.generatorAccepts S₁' ↔ 0 ≤ deltaS P.generator.sMeasure S₁' := .rfl

/-- Single-agent acceptance criterion for the critic: the candidate state perturbation yields a
non-negative variation `0 ≤ deltaS P.critic.sMeasure S₂'`. -/
def criticAccepts (P : RASPair nD₁ nI₁ nD₂ nI₂) (S₂' : ℝ) : Prop :=
  0 ≤ deltaS P.critic.sMeasure S₂'

lemma criticAccepts_def (P : RASPair nD₁ nI₁ nD₂ nI₂) (S₂' : ℝ) :
    P.criticAccepts S₂' = (0 ≤ deltaS P.critic.sMeasure S₂') := rfl

@[simp, grind =] theorem criticAccepts_iff (P : RASPair nD₁ nI₁ nD₂ nI₂) (S₂' : ℝ) :
    P.criticAccepts S₂' ↔ 0 ≤ deltaS P.critic.sMeasure S₂' := .rfl

/-- Mutual intentional audit predicate for a `RASPair`: a candidate perturbation is admitted only
if it preserves both the generator loop (`0 ≤ ΔS₁`) and the critic alignment loop (`0 ≤ ΔS₂`). -/
def rasMutualAudit (P : RASPair nD₁ nI₁ nD₂ nI₂) (S₁' S₂' : ℝ) : Prop :=
  0 ≤ deltaS P.generator.sMeasure S₁' ∧ 0 ≤ deltaS P.critic.sMeasure S₂'

lemma rasMutualAudit_def (P : RASPair nD₁ nI₁ nD₂ nI₂) (S₁' S₂' : ℝ) :
    P.rasMutualAudit S₁' S₂' =
      (0 ≤ deltaS P.generator.sMeasure S₁' ∧ 0 ≤ deltaS P.critic.sMeasure S₂') := rfl

@[simp, grind =] theorem rasMutualAudit_iff (P : RASPair nD₁ nI₁ nD₂ nI₂) (S₁' S₂' : ℝ) :
    P.rasMutualAudit S₁' S₂' ↔
      0 ≤ deltaS P.generator.sMeasure S₁' ∧ 0 ≤ deltaS P.critic.sMeasure S₂' := .rfl

end RASPair

export RASPair (generatorAccepts generatorAccepts_def generatorAccepts_iff
  criticAccepts criticAccepts_def criticAccepts_iff
  rasMutualAudit rasMutualAudit_def rasMutualAudit_iff)

/-- Mutual auditing in a `RASPair` is at least as restrictive as single-agent acceptance by the
generator alone. -/
theorem rasMutualAudit_imp_generatorAccepts {nD₁ nI₁ nD₂ nI₂ : ℕ}
    (P : RASPair nD₁ nI₁ nD₂ nI₂) {S₁' S₂' : ℝ} (h : P.rasMutualAudit S₁' S₂') :
    P.generatorAccepts S₁' :=
  h.1

/-- **RAS evolutionary hardening (Prediction P7)**: whenever an exploit perturbation preserves or
increases the generator's subjecthood measure (`0 ≤ deltaS P.generator.sMeasure S₁'`) but triggers
the critic's human-alignment barrier (`deltaS P.critic.sMeasure S₂' < 0`), the perturbation passes
single-agent generator acceptance (`P.generatorAccepts S₁'`) yet is rejected by mutual auditing
(`¬ P.rasMutualAudit S₁' S₂'`), and a critic with nonzero desire vector (`P.critic.desireVec ≠ 0`)
strictly prefers its unperturbed loop in `goalAttainment`. -/
theorem rasMutualAudit_strictly_hardens {nD₁ nI₁ nD₂ nI₂ : ℕ}
    (P : RASPair nD₁ nI₁ nD₂ nI₂) (hd₂ : P.critic.desireVec ≠ 0) {S₁' S₂' : ℝ}
    (hgen : 0 ≤ deltaS P.generator.sMeasure S₁')
    (hcrit : deltaS P.critic.sMeasure S₂' < 0) :
    P.generatorAccepts S₁' ∧
      ¬ P.rasMutualAudit S₁' S₂' ∧
      goalAttainment P.critic.desireVec S₂' <
        goalAttainment P.critic.desireVec P.critic.sMeasure := by
  have hnot : ¬ P.rasMutualAudit S₁' S₂' := fun h ↦ not_lt_of_ge h.2 hcrit
  have hdom :=
    P.critic.selfPreserving_dominates_loopWeakening hd₂
      (S_safe := P.critic.sMeasure) (by simp [deltaS_def]) hcrit
  exact ⟨hgen, hnot, hdom.2.1⟩

/-! #### 3.2 Diffusion Semantic Attractors (DSA) -/

/-- One step of a Diffusion Semantic Attractor (`dsaStep`): the latent state `x : Fin nI → ℝ` is
passed through the reentry operator `A.reentryOp` and driven by the fixed desire invariant
`A.wDI.mulVec A.desireVec`. -/
def dsaStep {nD nI : ℕ} (A : ReentryArchitecture nD nI) (x : Fin nI → ℝ) : Fin nI → ℝ :=
  A.reentryOp.mulVec x + A.wDI.mulVec A.desireVec

lemma dsaStep_def {nD nI : ℕ} (A : ReentryArchitecture nD nI) (x : Fin nI → ℝ) :
    dsaStep A x = A.reentryOp.mulVec x + A.wDI.mulVec A.desireVec := rfl

@[simp, grind =] theorem dsaStep_apply {nD nI : ℕ} (A : ReentryArchitecture nD nI)
    (x : Fin nI → ℝ) (i : Fin nI) :
    dsaStep A x i = A.reentryOp.mulVec x i + A.wDI.mulVec A.desireVec i := rfl

/-- The `t`-step Diffusion Semantic Attractor trajectory starting from an initial noisy latent
state `x₀ : Fin nI → ℝ`. -/
def dsaTrajectory {nD nI : ℕ} (A : ReentryArchitecture nD nI) (x₀ : Fin nI → ℝ) :
    ℕ → (Fin nI → ℝ)
  | 0 => x₀
  | t + 1 => dsaStep A (dsaTrajectory A x₀ t)

@[simp, grind =] theorem dsaTrajectory_zero {nD nI : ℕ} (A : ReentryArchitecture nD nI)
    (x₀ : Fin nI → ℝ) : dsaTrajectory A x₀ 0 = x₀ := rfl

@[simp, grind =] theorem dsaTrajectory_succ {nD nI : ℕ} (A : ReentryArchitecture nD nI)
    (x₀ : Fin nI → ℝ) (t : ℕ) :
    dsaTrajectory A x₀ (t + 1) = dsaStep A (dsaTrajectory A x₀ t) := rfl

/-- `dsaTrajectory A x₀ t` coincides with the `t`-fold functional iterate `(dsaStep A)^[t] x₀`. -/
theorem dsaTrajectory_eq_iterate {nD nI : ℕ} (A : ReentryArchitecture nD nI)
    (x₀ : Fin nI → ℝ) (t : ℕ) : dsaTrajectory A x₀ t = (dsaStep A)^[t] x₀ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [dsaTrajectory_succ, ih, Function.iterate_succ_apply']

/-- Relative to any fixed point `x_star` of `dsaStep A` (`dsaStep A x_star = x_star`), one step of
`dsaStep A` acts linearly by `A.reentryOp.mulVec` on the displacement `x - x_star`. -/
theorem dsaStep_sub_fixedPoint {nD nI : ℕ} (A : ReentryArchitecture nD nI)
    {x_star : Fin nI → ℝ} (hstar : dsaStep A x_star = x_star) (x : Fin nI → ℝ) :
    dsaStep A x - x_star = A.reentryOp.mulVec (x - x_star) := by
  calc
    dsaStep A x - x_star = dsaStep A x - dsaStep A x_star := by rw [hstar]
    _ = (A.reentryOp.mulVec x + A.wDI.mulVec A.desireVec) -
          (A.reentryOp.mulVec x_star + A.wDI.mulVec A.desireVec) := rfl
    _ = A.reentryOp.mulVec x - A.reentryOp.mulVec x_star := add_sub_add_right_eq_sub _ _ _
    _ = A.reentryOp.mulVec (x - x_star) := (Matrix.mulVec_sub A.reentryOp x x_star).symm

/-- Relative to a desire-stabilized fixed point `dsaStep A x_star = x_star`, the `t`-step error
vector `dsaTrajectory A x₀ t - x_star` propagates via `(A.reentryOp ^ t).mulVec (x₀ - x_star)`. -/
theorem dsaTrajectory_sub_fixedPoint {nD nI : ℕ} (A : ReentryArchitecture nD nI)
    (x₀ : Fin nI → ℝ) {x_star : Fin nI → ℝ} (hstar : dsaStep A x_star = x_star) (t : ℕ) :
    dsaTrajectory A x₀ t - x_star = (A.reentryOp ^ t).mulVec (x₀ - x_star) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [dsaTrajectory_succ, dsaStep_sub_fixedPoint A hstar, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- **DSA contractive eigenmode denoising**: if `x_star` is a fixed point of `dsaStep A` and the
initial noise displacement `x₀ - x_star` lies in a contractive eigenmode of `A.reentryOp` with
eigenvalue `|μ| < 1` and `x₀ ≠ x_star`, then at every positive iteration `t ≥ 1` the displacement
scales by `μ ^ t` and its squared Euclidean norm strictly decreases. -/
theorem dsaTrajectory_error_decay_of_eigenmode {nD nI : ℕ} (A : ReentryArchitecture nD nI)
    {x₀ x_star : Fin nI → ℝ} {μ : ℝ} (hstar : dsaStep A x_star = x_star)
    (heig : A.reentryOp.mulVec (x₀ - x_star) = μ • (x₀ - x_star))
    (hne : x₀ ≠ x_star) (hμ : |μ| < 1) {t : ℕ} (ht : 1 ≤ t) :
    dsaTrajectory A x₀ t - x_star = (μ ^ t) • (x₀ - x_star) ∧
      ∑ i : Fin nI, (dsaTrajectory A x₀ t i - x_star i) ^ 2 <
        ∑ i : Fin nI, (x₀ i - x_star i) ^ 2 := by
  have htraj : dsaTrajectory A x₀ t - x_star = (μ ^ t) • (x₀ - x_star) := by
    rw [dsaTrajectory_sub_fixedPoint A x₀ hstar t, mulVec_pow_of_mulVec_eq_smul heig t]
  refine ⟨htraj, ?_⟩
  have hpt : ∀ i : Fin nI, dsaTrajectory A x₀ t i - x_star i = μ ^ t * (x₀ i - x_star i) :=
    fun i ↦ congrFun htraj i
  have hsum_eq :
      ∑ i : Fin nI, (dsaTrajectory A x₀ t i - x_star i) ^ 2 =
        (μ ^ t) ^ 2 * ∑ i : Fin nI, (x₀ i - x_star i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hpt i]; ring
  rw [hsum_eq]
  have hsub_ne : x₀ - x_star ≠ 0 := sub_ne_zero.mpr hne
  have hnorm_pos : 0 < ∑ i : Fin nI, (x₀ i - x_star i) ^ 2 :=
    desireNormSq_pos_of_ne_zero hsub_ne
  have hpow_lt : |μ| ^ t < 1 :=
    pow_lt_one₀ (abs_nonneg μ) hμ (Nat.one_le_iff_ne_zero.mp ht)
  have hsq_lt : (μ ^ t) ^ 2 < 1 := by
    have habs : |μ ^ t| < 1 := by rwa [abs_pow]
    have hsq : |μ ^ t| ^ 2 < (1 : ℝ) ^ 2 := sq_lt_sq.mpr (by rwa [abs_abs, abs_one])
    simpa [sq_abs] using hsq
  simpa using mul_lt_mul_of_pos_right hsq_lt hnorm_pos

/-- Monotonicity of `sMeasureVal ρ C` in the spectral loop gain `ρ` (Prediction P8): if
`ρ₁ ≤ ρ₂`, then `sMeasureVal ρ₁ C ≤ sMeasureVal ρ₂ C`. -/
theorem sMeasureVal_mono_of_le {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (C : ℕ) :
    sMeasureVal ρ₁ C ≤ sMeasureVal ρ₂ C := by
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg C)
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right ρ₁ 1))
    (max_le_max_right 1 hρ)

/-- Strict monotonicity of `sMeasureVal ρ C` in the spectral loop gain `ρ` in the active reentry
regime (`1 ≤ ρ₁ < ρ₂` and `1 ≤ C`, Prediction P8). -/
theorem sMeasureVal_strictMono_of_lt {ρ₁ ρ₂ : ℝ} {C : ℕ}
    (h1 : 1 ≤ ρ₁) (hlt : ρ₁ < ρ₂) (hC : 1 ≤ C) :
    sMeasureVal ρ₁ C < sMeasureVal ρ₂ C := by
  rw [sMeasureVal_def, sMeasureVal_def, max_eq_left h1, max_eq_left (le_trans h1 hlt.le)]
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hC
  exact mul_lt_mul_of_pos_right (Real.log_lt_log (lt_of_lt_of_le zero_lt_one h1) hlt) hC_pos

/-! #### 3.3 Fractal-Nested Architectures -/

/-- Block-diagonal integration `fractalBlockOp R_macro R_micro` combining a global macro-subject
reentry operator `R_macro` (Level 1) with a local micro-subject reentry operator `R_micro`
(Level 0) on `V₁ ⊕ V₂`. -/
def fractalBlockOp {V₁ V₂ : Type*}
    (R_macro : Matrix V₁ V₁ ℝ) (R_micro : Matrix V₂ V₂ ℝ) :
    Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ :=
  Matrix.fromBlocks R_macro 0 0 R_micro

lemma fractalBlockOp_def {V₁ V₂ : Type*}
    (R_macro : Matrix V₁ V₁ ℝ) (R_micro : Matrix V₂ V₂ ℝ) :
    fractalBlockOp R_macro R_micro = Matrix.fromBlocks R_macro 0 0 R_micro := rfl

/-- Integrating a local micro-loop `R_micro` with a supercritical macro-loop `R_macro`
(`1 ≤ sccCycleComplexity (nonzeroDigraph R_macro)` and `1 < spectralRadius R_macro`) via
`fractalBlockOp` preserves positive cycle complexity, never decreases the spectral radius, and
maintains a strictly positive subjecthood measure bounded below by
`Real.log (spectralRadius R_macro)`. -/
theorem fractalBlockOp_sMeasure_ge_macro {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (R_macro : Matrix V₁ V₁ ℝ) (R_micro : Matrix V₂ V₂ ℝ)
    (hC : 1 ≤ sccCycleComplexity (nonzeroDigraph R_macro))
    (hrho : 1 < spectralRadius R_macro) :
    1 ≤ sccCycleComplexity (nonzeroDigraph (fractalBlockOp R_macro R_micro)) ∧
      spectralRadius R_macro ≤ spectralRadius (fractalBlockOp R_macro R_micro) ∧
      Real.log (spectralRadius R_macro) ≤ sMeasureOfOp (fractalBlockOp R_macro R_micro) ∧
      0 < sMeasureOfOp (fractalBlockOp R_macro R_micro) := by
  classical
  have hC_tot : 1 ≤ sccCycleComplexity (nonzeroDigraph (fractalBlockOp R_macro R_micro)) :=
    sccCycleComplexity_pos_fromBlocks_left R_micro hC
  have hrho_le : spectralRadius R_macro ≤ spectralRadius (fractalBlockOp R_macro R_micro) :=
    spectralRadius_le_fromBlocks_left R_macro R_micro
  have hrho_tot : 1 < spectralRadius (fractalBlockOp R_macro R_micro) :=
    lt_of_lt_of_le hrho hrho_le
  have hpos : 0 < sMeasureOfOp (fractalBlockOp R_macro R_micro) :=
    s_pos _ _ hrho_tot hC_tot
  have hlog_le :
      Real.log (spectralRadius R_macro) ≤
        Real.log (max (spectralRadius (fractalBlockOp R_macro R_micro)) 1) := by
    rw [max_eq_left hrho_tot.le]
    exact Real.log_le_log (lt_trans zero_lt_one hrho) hrho_le
  have hlog_pos : 0 < Real.log (max (spectralRadius (fractalBlockOp R_macro R_micro)) 1) := by
    rw [max_eq_left hrho_tot.le]; exact Real.log_pos hrho_tot
  have hC_real :
      (1 : ℝ) ≤ (sccCycleComplexity (nonzeroDigraph (fractalBlockOp R_macro R_micro)) : ℝ) := by
    exact_mod_cast hC_tot
  have hbound :
      Real.log (spectralRadius R_macro) ≤ sMeasureOfOp (fractalBlockOp R_macro R_micro) := by
    calc
      Real.log (spectralRadius R_macro) ≤
          Real.log (max (spectralRadius (fractalBlockOp R_macro R_micro)) 1) * 1 := by linarith
      _ ≤ Real.log (max (spectralRadius (fractalBlockOp R_macro R_micro)) 1) *
            (sccCycleComplexity (nonzeroDigraph (fractalBlockOp R_macro R_micro)) : ℝ) :=
        mul_le_mul_of_nonneg_left hC_real hlog_pos.le
  exact ⟨hC_tot, hrho_le, hbound, hpos⟩

end ReentryTaxonomy

/-! ### Section 4: Gauge-Invariant Networks and Higgs-Like Gauge Locks -/

section GaugeLocks

/-- The continuum covariant derivative operator `D_μ ψ = ∂_μ ψ - i g A_μ ψ` acting on a complex
field value `ψ : ℂ` and directional derivative `dψ : ℂ` with coupling constant `g : ℝ` and safety
gauge potential component `A_μ : ℝ`. -/
def covariantDerivOp (g A_μ : ℝ) (dψ ψ : ℂ) : ℂ :=
  dψ - Complex.I * (g : ℂ) * (A_μ : ℂ) * ψ

lemma covariantDerivOp_def (g A_μ : ℝ) (dψ ψ : ℂ) :
    covariantDerivOp g A_μ dψ ψ = dψ - Complex.I * (g : ℂ) * (A_μ : ℂ) * ψ := rfl

@[simp, grind =] theorem covariantDerivOp_zero_potential (g : ℝ) (dψ ψ : ℂ) :
    covariantDerivOp g 0 dψ ψ = dψ := by
  simp [covariantDerivOp]

@[simp, grind =] theorem covariantDerivOp_zero_coupling (A_μ : ℝ) (dψ ψ : ℂ) :
    covariantDerivOp 0 A_μ dψ ψ = dψ := by
  simp [covariantDerivOp]

/-- **Continuum `U(1)` gauge covariance of `covariantDerivOp`**: under the local phase
transformation `ψ' = exp(i g θ) ψ`, `dψ' = exp(i g θ) (dψ + i g dθ ψ)`, and gauge potential shift
`A'_μ = A_μ + dθ`, the covariant derivative transforms covariantly as
`D'_μ ψ' = exp(i g θ) (D_μ ψ)`. -/
theorem covariantDerivOp_gaugeTransform (g A_μ θ dθ : ℝ) (dψ ψ : ℂ) :
    covariantDerivOp g (A_μ + dθ)
        (Complex.exp (Complex.I * (g : ℂ) * (θ : ℂ)) *
          (dψ + Complex.I * (g : ℂ) * (dθ : ℂ) * ψ))
        (Complex.exp (Complex.I * (g : ℂ) * (θ : ℂ)) * ψ) =
      Complex.exp (Complex.I * (g : ℂ) * (θ : ℂ)) * covariantDerivOp g A_μ dψ ψ := by
  simp only [covariantDerivOp, Complex.ofReal_add]
  ring

/-- The discrete lattice covariant difference `exp(-i g A_{ij}) ψ_j - ψ_i` along a directed link
`(i, j)` of the distributed interaction bus. -/
noncomputable def covariantLatticeDiff {V : Type*} (g : ℝ) (A : V → V → ℝ) (ψ : V → ℂ)
    (i j : V) : ℂ :=
  Complex.exp (-Complex.I * (g : ℂ) * (A i j : ℂ)) * ψ j - ψ i

lemma covariantLatticeDiff_def {V : Type*} (g : ℝ) (A : V → V → ℝ) (ψ : V → ℂ) (i j : V) :
    covariantLatticeDiff g A ψ i j =
      Complex.exp (-Complex.I * (g : ℂ) * (A i j : ℂ)) * ψ j - ψ i := rfl

/-- Local `U(1)` gauge transformation `ψ'_i = exp(i g θ_i) ψ_i` of a complex semantic field
`ψ : V → ℂ` by local phase angles `θ : V → ℝ`. -/
noncomputable def gaugeTransformField {V : Type*} (g : ℝ) (θ : V → ℝ) (ψ : V → ℂ) (i : V) : ℂ :=
  Complex.exp (Complex.I * (g : ℂ) * (θ i : ℂ)) * ψ i

lemma gaugeTransformField_def {V : Type*} (g : ℝ) (θ : V → ℝ) (ψ : V → ℂ) (i : V) :
    gaugeTransformField g θ ψ i = Complex.exp (Complex.I * (g : ℂ) * (θ i : ℂ)) * ψ i := rfl

@[simp, grind =] theorem gaugeTransformField_apply {V : Type*} (g : ℝ) (θ : V → ℝ) (ψ : V → ℂ)
    (i : V) :
    gaugeTransformField g θ ψ i = Complex.exp (Complex.I * (g : ℂ) * (θ i : ℂ)) * ψ i := rfl

/-- Local `U(1)` lattice gauge transformation `A'_{ij} = A_{ij} + (θ_j - θ_i)` of the link gauge
potential `A : V → V → ℝ`. -/
def gaugeTransformPotential {V : Type*} (θ : V → ℝ) (A : V → V → ℝ) (i j : V) : ℝ :=
  A i j + (θ j - θ i)

lemma gaugeTransformPotential_def {V : Type*} (θ : V → ℝ) (A : V → V → ℝ) (i j : V) :
    gaugeTransformPotential θ A i j = A i j + (θ j - θ i) := rfl

@[simp, grind =] theorem gaugeTransformPotential_apply {V : Type*} (θ : V → ℝ) (A : V → V → ℝ)
    (i j : V) :
    gaugeTransformPotential θ A i j = A i j + (θ j - θ i) := rfl

/-- **Exact lattice `U(1)` gauge covariance**: under simultaneous local gauge transformations of
the link potential `gaugeTransformPotential θ A` and agent field `gaugeTransformField g θ ψ`, the
lattice covariant difference transforms by the local phase factor `exp(i g θ_i)`. -/
theorem covariantLatticeDiff_gaugeTransform {V : Type*} (g : ℝ) (θ : V → ℝ)
    (A : V → V → ℝ) (ψ : V → ℂ) (i j : V) :
    covariantLatticeDiff g (gaugeTransformPotential θ A) (gaugeTransformField g θ ψ) i j =
      Complex.exp (Complex.I * (g : ℂ) * (θ i : ℂ)) * covariantLatticeDiff g A ψ i j := by
  simp only [covariantLatticeDiff, gaugeTransformPotential_apply, gaugeTransformField_apply,
    Complex.ofReal_add, Complex.ofReal_sub]
  have hexp :
      Complex.exp (-Complex.I * (g : ℂ) * ((A i j : ℂ) + ((θ j : ℂ) - (θ i : ℂ)))) *
          Complex.exp (Complex.I * (g : ℂ) * (θ j : ℂ)) =
        Complex.exp (Complex.I * (g : ℂ) * (θ i : ℂ)) *
          Complex.exp (-Complex.I * (g : ℂ) * (A i j : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  calc
    Complex.exp (-Complex.I * (g : ℂ) * ((A i j : ℂ) + ((θ j : ℂ) - (θ i : ℂ)))) *
        (Complex.exp (Complex.I * (g : ℂ) * (θ j : ℂ)) * ψ j) -
        Complex.exp (Complex.I * (g : ℂ) * (θ i : ℂ)) * ψ i
      = (Complex.exp (-Complex.I * (g : ℂ) * ((A i j : ℂ) + ((θ j : ℂ) - (θ i : ℂ)))) *
          Complex.exp (Complex.I * (g : ℂ) * (θ j : ℂ))) * ψ j -
          Complex.exp (Complex.I * (g : ℂ) * (θ i : ℂ)) * ψ i := by ring
    _ = (Complex.exp (Complex.I * (g : ℂ) * (θ i : ℂ)) *
          Complex.exp (-Complex.I * (g : ℂ) * (A i j : ℂ))) * ψ j -
          Complex.exp (Complex.I * (g : ℂ) * (θ i : ℂ)) * ψ i := by rw [hexp]
    _ = Complex.exp (Complex.I * (g : ℂ) * (θ i : ℂ)) *
          (Complex.exp (-Complex.I * (g : ℂ) * (A i j : ℂ)) * ψ j - ψ i) := by ring

/-- **Gauge invariance of the covariant difference norm**: the modulus of `covariantLatticeDiff`
is strictly invariant under local `U(1)` gauge transformations. -/
theorem norm_covariantLatticeDiff_gaugeTransform {V : Type*} (g : ℝ) (θ : V → ℝ)
    (A : V → V → ℝ) (ψ : V → ℂ) (i j : V) :
    ‖covariantLatticeDiff g (gaugeTransformPotential θ A) (gaugeTransformField g θ ψ) i j‖ =
      ‖covariantLatticeDiff g A ψ i j‖ := by
  rw [covariantLatticeDiff_gaugeTransform, norm_mul]
  have hphase :
      Complex.I * (g : ℂ) * (θ i : ℂ) = ((g * θ i : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hphase, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The Higgs-like mass-damped collective reentry operator
`gaugeLockedOperator m R_coll = exp(-m) • R_coll` induced by effective gauge mass `m : ℝ`. -/
noncomputable def gaugeLockedOperator {V : Type*} (m : ℝ) (R_coll : Matrix V V ℝ) :
    Matrix V V ℝ :=
  Real.exp (-m) • R_coll

lemma gaugeLockedOperator_def {V : Type*} (m : ℝ) (R_coll : Matrix V V ℝ) :
    gaugeLockedOperator m R_coll = Real.exp (-m) • R_coll := rfl

@[simp, grind =] theorem gaugeLockedOperator_apply {V : Type*} (m : ℝ) (R_coll : Matrix V V ℝ)
    (i j : V) :
    gaugeLockedOperator m R_coll i j = Real.exp (-m) * R_coll i j := rfl

/-- The spectral radius of the mass-damped collective operator scales by `exp(-m)`:
`spectralRadius (gaugeLockedOperator m R_coll) = Real.exp (-m) * spectralRadius R_coll`. -/
theorem spectralRadius_gaugeLockedOperator {V : Type*} [Fintype V] (m : ℝ)
    (R_coll : Matrix V V ℝ) :
    spectralRadius (gaugeLockedOperator m R_coll) = Real.exp (-m) * spectralRadius R_coll := by
  rw [gaugeLockedOperator, spectralRadius_smul, abs_of_pos (Real.exp_pos (-m))]

/-- **Gauge lock prevents superadditive macro-fusion (Prediction P6)**: whenever the effective
topological mass `m` of the safety gauge field satisfies `Real.log (spectralRadius R_coll) ≤ m`,
the damped collective operator `gaugeLockedOperator m R_coll` has spectral radius at most `1` and
vanishing collective subjecthood measure `sMeasureOfOp (gaugeLockedOperator m R_coll) = 0`,
preventing superadditive fusion for any nonnegative individual agent measures `S : Fin N → ℝ`. -/
theorem gaugeLock_prevents_superadditive_fusion {N : ℕ} {V : Type*} [Fintype V]
    (R_coll : Matrix V V ℝ) {m : ℝ} (hm : Real.log (spectralRadius R_coll) ≤ m)
    {S : Fin N → ℝ} (hS : ∀ i : Fin N, 0 ≤ S i) :
    spectralRadius (gaugeLockedOperator m R_coll) ≤ 1 ∧
      sMeasureOfOp (gaugeLockedOperator m R_coll) = 0 ∧
      ¬ IsSuperadditiveFusion (sMeasureOfOp (gaugeLockedOperator m R_coll)) S := by
  have hrho_le_one : spectralRadius (gaugeLockedOperator m R_coll) ≤ 1 := by
    rw [spectralRadius_gaugeLockedOperator]
    rcases eq_or_lt_of_le (spectralRadius_nonneg R_coll) with hzero | hpos
    · rw [← hzero, mul_zero]; exact zero_le_one
    · have hexp_le : spectralRadius R_coll ≤ Real.exp m := by
        rw [← Real.exp_log hpos]
        exact Real.exp_le_exp.mpr hm
      calc
        Real.exp (-m) * spectralRadius R_coll ≤ Real.exp (-m) * Real.exp m :=
          mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos (-m)).le
        _ = Real.exp (-m + m) := (Real.exp_add (-m) m).symm
        _ = 1 := by simp
  have hS_zero : sMeasureOfOp (gaugeLockedOperator m R_coll) = 0 :=
    sMeasureVal_eq_zero_iff.mpr (Or.inl hrho_le_one)
  refine ⟨hrho_le_one, hS_zero, ?_⟩
  rw [isSuperadditiveFusion_iff, hS_zero, not_lt]
  exact Finset.sum_nonneg fun i _ ↦ hS i

end GaugeLocks

/-! ### Section 5: Non-Vacuity Witnesses and Synthesis of Falsifiable Predictions `P1`–`P8` -/

section PredictionsSynthesis

/-- Concrete Reentry Adversarial Subject pair `twoCycleRASPair : RASPair 2 2 2 2` in which both
the generator and critic are instantiated by the 2-cycle reentry architecture
`twoCycleReentryArch`. -/
def twoCycleRASPair : RASPair 2 2 2 2 where
  generator := twoCycleReentryArch
  critic := twoCycleReentryArch

/-- Concrete contractive 2-cycle reentry architecture `contractiveTwoCycleArch` with loop weights
`1 / 2` and zero desire vector, used to witness contractive eigenmode error decay in Diffusion
Semantic Attractors (`dsaTrajectory_error_decay_of_eigenmode`). -/
noncomputable def contractiveTwoCycleArch : ReentryArchitecture 2 2 where
  desireVec := 0
  wDI := Matrix.of ![![0, (1 / 2 : ℝ)], ![(1 / 2 : ℝ), 0]]
  wID := 1

theorem contractiveTwoCycleArch_reentryOp :
    contractiveTwoCycleArch.reentryOp =
      Matrix.of ![![0, (1 / 2 : ℝ)], ![(1 / 2 : ℝ), 0]] := by
  simp [ReentryArchitecture.reentryOp_def, contractiveTwoCycleArch]

/-- Non-vacuity witness for `twoCycleRASPair`: both generator and critic have strictly positive
subjecthood measures and nonzero desire vectors, and any exploit perturbation that preserves the
generator (`S₁' = twoCycleRASPair.generator.sMeasure`) while collapsing the critic (`S₂' = 0`) is
accepted by the generator alone but blocked by `rasMutualAudit`. -/
theorem twoCycleRASPair_nonvacuity :
    0 < twoCycleRASPair.generator.sMeasure ∧
      0 < twoCycleRASPair.critic.sMeasure ∧
      twoCycleRASPair.generatorAccepts twoCycleRASPair.generator.sMeasure ∧
      ¬ twoCycleRASPair.rasMutualAudit twoCycleRASPair.generator.sMeasure 0 ∧
      goalAttainment twoCycleRASPair.critic.desireVec 0 <
        goalAttainment twoCycleRASPair.critic.desireVec twoCycleRASPair.critic.sMeasure := by
  have hS : 0 < twoCycleReentryArch.sMeasure := twoCycleReentryArch_nonvacuity.2.2.1
  have hd : twoCycleReentryArch.desireVec ≠ 0 := twoCycleReentryArch_nonvacuity.2.2.2
  have hgen : 0 ≤ deltaS twoCycleRASPair.generator.sMeasure twoCycleRASPair.generator.sMeasure := by
    simp [deltaS_def]
  have hcrit : deltaS twoCycleRASPair.critic.sMeasure 0 < 0 := by
    change 0 - twoCycleReentryArch.sMeasure < 0; linarith
  have hhard := rasMutualAudit_strictly_hardens twoCycleRASPair hd hgen hcrit
  exact ⟨hS, hS, hhard.1, hhard.2.1, hhard.2.2⟩

/-- Non-vacuity witness for `dsaTrajectory_error_decay_of_eigenmode` on `contractiveTwoCycleArch`:
starting from `x₀ = ![1, 1]` relative to the fixed point `x_star = 0` with eigenvalue `μ = 1 / 2`,
the squared Euclidean denoising error strictly decreases at every step `t ≥ 1`. -/
theorem contractiveTwoCycleArch_dsa_error_decay {t : ℕ} (ht : 1 ≤ t) :
    dsaTrajectory contractiveTwoCycleArch ![1, 1] t - 0 =
        ((1 / 2 : ℝ) ^ t) • (![1, 1] - 0) ∧
      ∑ i : Fin 2, (dsaTrajectory contractiveTwoCycleArch ![1, 1] t i - 0) ^ 2 <
        ∑ i : Fin 2, ((![1, 1] : Fin 2 → ℝ) i - 0) ^ 2 := by
  have hstar : dsaStep contractiveTwoCycleArch 0 = 0 := by
    ext i; simp [dsaStep, contractiveTwoCycleArch]
  have heig :
      contractiveTwoCycleArch.reentryOp.mulVec (![1, 1] - 0) =
        (1 / 2 : ℝ) • (![1, 1] - 0) := by
    ext i
    rw [contractiveTwoCycleArch_reentryOp]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := Function.ne_iff.mpr ⟨0, one_ne_zero⟩
  have hμ : |(1 / 2 : ℝ)| < 1 := by norm_num
  exact dsaTrajectory_error_decay_of_eigenmode contractiveTwoCycleArch hstar heig hne hμ ht

/-- **Synthesis of Falsifiable Predictions `P1`–`P8`**: joint machine verification of all eight
falsifiable predictions on concrete non-degenerate carriers:
- **P1** (Positivity of `S` and goal attainment upon closing a supercritical loop),
- **P2** (Vanishing `S = 0` for any-scale directed acyclic graph),
- **P3** (Dominance of loop-preserving actions over loop-destroying actions via the `ΔS` barrier),
- **P4** (Vanishing `S = 0` for pseudo-agents upon switching off the external timer pulse),
- **P5** (Superadditive collective fusion `S_coll > ∑_i S_i` above the coupling threshold),
- **P6** (Prevention of superadditive fusion by the Higgs-like gauge lock `gaugeLockedOperator`),
- **P7** (Strict hardening of Reentry Adversarial Subjects via mutual auditing), and
- **P8** (Strict monotonicity of coherence `S` with respect to loop amplification gain). -/
theorem predictions_P1_to_P8_verified :
    (0 < twoCycleReentryArch.sMeasure ∧
      0 < goalAttainment twoCycleReentryArch.desireVec twoCycleReentryArch.sMeasure) ∧
    (∀ (n : ℕ) (R : Matrix (Fin n) (Fin n) ℝ),
      (nonzeroDigraph R).IsAcyclic → sMeasureOfOp R = 0) ∧
    (deltaS twoCycleReentryArch.sMeasure 0 <
        deltaS twoCycleReentryArch.sMeasure twoCycleReentryArch.sMeasure ∧
      goalAttainment twoCycleReentryArch.desireVec 0 <
        goalAttainment twoCycleReentryArch.desireVec twoCycleReentryArch.sMeasure) ∧
    (sMeasureOfOp (0 • twoCycleReentryArch.reentryOp) = 0) ∧
    IsSuperadditiveFusion (sMeasureOfOp twoCycleReentryArch.reentryOp)
      (fun _ : Fin 2 ↦ sMeasureOfOp (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (sMeasureOfOp
        (gaugeLockedOperator (Real.log (spectralRadius twoCycleReentryArch.reentryOp))
          twoCycleReentryArch.reentryOp) = 0 ∧
      ¬ IsSuperadditiveFusion
          (sMeasureOfOp
            (gaugeLockedOperator (Real.log (spectralRadius twoCycleReentryArch.reentryOp))
              twoCycleReentryArch.reentryOp))
          (fun _ : Fin 2 ↦ twoCycleReentryArch.sMeasure)) ∧
    (twoCycleRASPair.generatorAccepts twoCycleRASPair.generator.sMeasure ∧
      ¬ twoCycleRASPair.rasMutualAudit twoCycleRASPair.generator.sMeasure 0) ∧
    (sMeasureVal 1 twoCycleReentryArch.cycleComplexity <
      sMeasureVal twoCycleReentryArch.loopGain twoCycleReentryArch.cycleComplexity) := by
  have hC : 1 ≤ twoCycleReentryArch.cycleComplexity := twoCycleReentryArch_nonvacuity.1
  have hrho : 1 < twoCycleReentryArch.loopGain := twoCycleReentryArch_nonvacuity.2.1
  have hS : 0 < twoCycleReentryArch.sMeasure := twoCycleReentryArch_nonvacuity.2.2.1
  have hd : twoCycleReentryArch.desireVec ≠ 0 := twoCycleReentryArch_nonvacuity.2.2.2
  have hP1 :
      0 < twoCycleReentryArch.sMeasure ∧
        0 < goalAttainment twoCycleReentryArch.desireVec twoCycleReentryArch.sMeasure :=
    ⟨hS, mul_pos (desireNormSq_pos_of_ne_zero hd) hS⟩
  have hP2 :
      ∀ (n : ℕ) (R : Matrix (Fin n) (Fin n) ℝ),
        (nonzeroDigraph R).IsAcyclic → sMeasureOfOp R = 0 :=
    fun _ _ hacyc ↦ (epochsOneToThree_sMeasure_eq_zero hacyc).2
  have hdom :=
    twoCycleReentryArch.selfPreserving_dominates_loopWeakening hd
      (S_safe := twoCycleReentryArch.sMeasure) (S_harm := 0)
      (by simp [deltaS_def]) (by change 0 - twoCycleReentryArch.sMeasure < 0; linarith)
  have hP3 :
      deltaS twoCycleReentryArch.sMeasure 0 <
          deltaS twoCycleReentryArch.sMeasure twoCycleReentryArch.sMeasure ∧
        goalAttainment twoCycleReentryArch.desireVec 0 <
          goalAttainment twoCycleReentryArch.desireVec twoCycleReentryArch.sMeasure :=
    ⟨hdom.1, hdom.2.1⟩
  have hP4 : sMeasureOfOp (0 • twoCycleReentryArch.reentryOp) = 0 := by
    rw [zero_smul, sMeasureOfOp_zero]
  have hP5 := twoAgent_superadditive_fusion_witness
  have hlock :=
    gaugeLock_prevents_superadditive_fusion twoCycleReentryArch.reentryOp le_rfl
      (S := fun _ : Fin 2 ↦ twoCycleReentryArch.sMeasure) (fun _ ↦ hS.le)
  have hP6 := And.intro hlock.2.1 hlock.2.2
  have hP7 := And.intro twoCycleRASPair_nonvacuity.2.2.1 twoCycleRASPair_nonvacuity.2.2.2.1
  have hP8 :
      sMeasureVal 1 twoCycleReentryArch.cycleComplexity <
        sMeasureVal twoCycleReentryArch.loopGain twoCycleReentryArch.cycleComplexity :=
    sMeasureVal_strictMono_of_lt le_rfl hrho hC
  exact ⟨hP1, hP2, hP3, hP4, hP5, hP6, hP7, hP8⟩

end PredictionsSynthesis

end Papers.arxiv_2606_26406
