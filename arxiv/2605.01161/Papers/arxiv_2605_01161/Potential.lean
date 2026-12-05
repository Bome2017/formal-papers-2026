module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemanta Ban, Seddik M. Djouadi, Kevin
   Tomsovic, "Distributed Attraction-Repulsion Potential for Multi-Agent Formation Control",
   arXiv:2605.01161 (v1), https://arxiv.org/abs/2605.01161v1, DOI:
   https://doi.org/10.1109/ACC62118.2026.11615769. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2605_01161.ScalarPotential

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Multi-Agent Lennard-Jones Potential, Formation Forces, Dynamics, and Collision Bounds

This module formalizes the multi-agent portions of Section II ("Model and Basic Properties") of
Hemanta Ban, Seddik M. Djouadi, and Kevin Tomsovic, *"Distributed Attraction-Repulsion Potential
for Multi-Agent Formation Control"* (`arXiv:2605.01161v1`), under standard Lean axioms, while
re-exporting all scalar Lennard-Jones 12-6 pair potential declarations from
`Papers.arxiv_2605_01161.ScalarPotential`:

1. **Multi-agent configuration space, collision set, and total potential**: the Euclidean agent
   position space $\mathbb{R}^d$, $N$-agent configuration space $(\mathbb{R}^d)^N$, phase space
   $(\mathbb{R}^d)^N \times (\mathbb{R}^d)^N$, bubble contact distances
   $\sigma_{ij} = (q_i + q_j)/2$, pairwise distances $r_{ij} = \|x_i - x_j\|$, normalized ratios
   $w_{ij} = r_{ij} / \sigma_{ij}$, unit relative direction vectors
   $\mathbf{r}_{ij} = (x_i - x_j) / \|x_i - x_j\|$, the closed collision set $\mathcal{C}$ and its
   open collision-free complement, translation invariance, Newton's third law (vanishing total
   force), uniform gradient bounds away from collisions, the Fréchet derivative of the total
   Lennard-Jones potential $U$ on the collision-free domain, real-analyticity and $C^\infty$
   smoothness of $U$, $\nabla U$, and the net forces away from collisions, and a concrete
   counterexample documenting the sign discrepancy in the printed force/gradient expressions.
2. **State-space dynamics, mechanical energy, equilibria, and coercive collision bounds**: kinetic
   energy $E_K$, total mechanical energy $E = E_K + U$, the damped second-order state-space vector
   field, the equilibrium set $\Omega_e$, energy dissipation
   $\dot{E} = -\sum_i c_i \|v_i\|^2 \le 0$, the global lower bound $U \ge -a\binom{N}{2}$, the
   coercive lower bound $U \ge 2a\sigma_{\min}^{12}\sum_{i<j} r_{ij}^{-12} - 2a\binom{N}{2}$, and
   the uniform positive pairwise distance lower bound
   $r_{ij} \ge (2a\sigma_{\min}^{12} / (E_0 + 2a\binom{N}{2}))^{1/12} > 0$ on sublevel sets of the
   total energy.

## Main declarations

- `Papers.arxiv_2605_01161.AgentPos`, `Papers.arxiv_2605_01161.Config`,
  `Papers.arxiv_2605_01161.PhaseState`, `Papers.arxiv_2605_01161.sigmaPair`,
  `Papers.arxiv_2605_01161.pairDist`, `Papers.arxiv_2605_01161.pairRatio`,
  `Papers.arxiv_2605_01161.unitDir`, `Papers.arxiv_2605_01161.collisionSet`,
  `Papers.arxiv_2605_01161.collisionFreeSet`, `Papers.arxiv_2605_01161.IsCollisionFreeConfig`:
  multi-agent configuration carriers, relative geometry, and collision-free domain.
- `Papers.arxiv_2605_01161.totalPotential`, `Papers.arxiv_2605_01161.potentialGrad`,
  `Papers.arxiv_2605_01161.netForce`,
  `Papers.arxiv_2605_01161.ljPairForce_pairDist_comm`,
  `Papers.arxiv_2605_01161.norm_potentialGrad_apply_le_of_pairDist_ge`,
  `Papers.arxiv_2605_01161.errata_eq2_eq15_eq17_sign_counterexample`,
  `Papers.arxiv_2605_01161.hasFDerivAt_totalPotential`,
  `Papers.arxiv_2605_01161.analyticOnNhd_totalPotential`,
  `Papers.arxiv_2605_01161.analyticOnNhd_potentialGrad`,
  `Papers.arxiv_2605_01161.contDiffOn_totalPotential`,
  `Papers.arxiv_2605_01161.contDiffOn_potentialGrad`: total potential, partial gradients, net
  forces, pairwise force symmetry, uniform gradient bound, sign-discrepancy counterexample, Fréchet
  derivative, and real-analyticity on the collision-free open set.
- `Papers.arxiv_2605_01161.kineticEnergy`, `Papers.arxiv_2605_01161.totalEnergy`,
  `Papers.arxiv_2605_01161.ljStateVectorField`, `Papers.arxiv_2605_01161.equilibriumSet`,
  `Papers.arxiv_2605_01161.errata_eq15_energy_increase_counterexample`,
  `Papers.arxiv_2605_01161.sigmaMin`, `Papers.arxiv_2605_01161.totalPotential_ge_coercive`,
  `Papers.arxiv_2605_01161.collisionLowerBound`,
  `Papers.arxiv_2605_01161.collisionLowerBound_le_pairDist`: state-space dynamics, energy
  dissipation, printed-ODE energy-increase counterexample, minimum contact distance, coercive
  potential bound, and uniform pairwise collision avoidance bound.

## Source correspondence

From `ACC2026_arxiv2.tex`:
- `\label{eq1}`, `\label{eq6}` (lines 164–195): `AgentPos`, `Config`, `sigmaPair`,
  `pairDist`, `pairRatio`, `unitDir`, `netForce`, `ljPairForce_pairDist_comm`,
  `errata_eq2_eq15_eq17_sign_counterexample`.
- `\label{eq7}` (lines 199–205): `upperPairs`, `totalPotential`.
- `\label{eq13}`,
  `\label{eq18a}` (lines 254–326): `PhaseState`, `potentialGrad`, `ljStateVectorField`,
  `equilibriumSet`, `netForce_eq_sum_eq18a`, `norm_potentialGrad_apply_le_of_pairDist_ge`,
  `hasFDerivAt_totalPotential`, `totalPotential_translateConfig`, `potentialGrad_translateConfig`.
- `\label{eq16}`, `\label{eq23}` (lines 368–425): `kineticEnergy`, `totalEnergy`, `collisionSet`,
  `collisionFreeSet`, `hasDerivAt_totalEnergy`, `errata_eq15_energy_increase_counterexample`,
  `sigmaMin`, `sigmaMin_le`, `sigmaMin_pos`, `sigmaMin_const`, `totalPotential_ge_coercive`,
  `one_div_pairDist_pow_twelve_le_sum_upperPairs`, `sum_one_div_pairDist_pow_twelve_le`,
  `collisionLowerBound`, `collisionLowerBound_le_pairDist`.

## Formalization notes

- In `ACC2026_arxiv2.tex` (`arXiv:2605.01161v1`), equations (2)
  (line 179) and (12) (`\label{eq15}`, line 280) print the net force with a leading minus sign
  $\mathbf{F}_i^{\mathrm{printed}} = -\sum_{j \ne i} f_{ij}\mathbf{r}_{ij}$, while equation (14)
  (`\label{eq17}`, line 300) prints $\nabla_{\mathbf{x}_i}^{\mathrm{printed}} U =
  +\sum_{j \ne i} f_{ij}\mathbf{r}_{ij}$. With $f_{ij} = -\phi'(\sigma_{ij}, r_{ij})$ and
  $\mathbf{r}_{ij} = (\mathbf{x}_i - \mathbf{x}_j) / \|\mathbf{x}_i - \mathbf{x}_j\|$, the chain
  rule gives $\nabla_{\mathbf{x}_i} U = \sum_{j \ne i} \phi'(\sigma_{ij}, r_{ij})\mathbf{r}_{ij} =
  -\sum_{j \ne i} f_{ij}\mathbf{r}_{ij}$ and $\mathbf{F}_i = -\nabla_{\mathbf{x}_i} U =
  +\sum_{j \ne i} f_{ij}\mathbf{r}_{ij}$, matching equation (15) (`\label{eq18a}`, line 309).
  `errata_eq2_eq15_eq17_sign_counterexample` exhibits a concrete collision-free two-agent witness
  certifying this sign discrepancy, and `errata_eq15_energy_increase_counterexample` proves that
  the printed equation (12) dynamics can strictly increase the total mechanical energy with
  $\dot{E} = 48 - 4/5 > 0$, contradicting the energy dissipation law.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_01161

open Filter Topology
open scoped InnerProductSpace

/-! ### 2. Multi-Agent Configuration Space, Collision Set, and Total Potential -/

section MultiAgentPotential

variable {N d : ℕ}

/-- Position vector $\mathbf{x}_i \in \mathbb{R}^d$ of a single agent in $d$-dimensional Euclidean
space. -/
abbrev AgentPos (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Configuration $\mathbf{x} = (\mathbf{x}_1, \dots, \mathbf{x}_N) \in (\mathbb{R}^d)^N$ of an
$N$-agent system in $\mathbb{R}^d$. -/
abbrev Config (N d : ℕ) := Fin N → AgentPos d

/-- Phase-space state $\mathbf{z} = (\mathbf{x}, \mathbf{v}) \in (\mathbb{R}^d)^N \times
(\mathbb{R}^d)^N$ consisting of agent positions and velocities. -/
abbrev PhaseState (N d : ℕ) := Config N d × Config N d

/-- Pairwise contact distance $\sigma_{ij} = (q_i + q_j) / 2$ determined by agent bubble radii
$q : \mathrm{Fin}\, N \to \mathbb{R}$. -/
def sigmaPair (q : Fin N → ℝ) (i j : Fin N) : ℝ := (q i + q j) / 2

/-- Definitional equality for `sigmaPair`. -/
lemma sigmaPair_def (q : Fin N → ℝ) (i j : Fin N) : sigmaPair q i j = (q i + q j) / 2 := rfl

/-- Symmetry $\sigma_{ij} = \sigma_{ji}$ of the bubble contact distance. -/
lemma sigmaPair_comm (q : Fin N → ℝ) (i j : Fin N) : sigmaPair q i j = sigmaPair q j i := by
  simp only [sigmaPair, add_comm]

/-- Diagonal evaluation $\sigma_{ii} = q_i$ of `sigmaPair`. -/
@[simp, grind =]
lemma sigmaPair_self (q : Fin N → ℝ) (i : Fin N) : sigmaPair q i i = q i := by
  unfold sigmaPair; ring

/-- Strict positivity of `sigmaPair` when all bubble radii are strictly positive. -/
lemma sigmaPair_pos {q : Fin N → ℝ} (hq : ∀ i, 0 < q i) (i j : Fin N) : 0 < sigmaPair q i j :=
  div_pos (add_pos (hq i) (hq j)) zero_lt_two

/-- Pairwise Euclidean distance $r_{ij} = \|\mathbf{x}_i - \mathbf{x}_j\|$ between agents $i$ and
$j$. -/
def pairDist (x : Config N d) (i j : Fin N) : ℝ := ‖x i - x j‖

/-- Definitional equality for `pairDist`. -/
lemma pairDist_def (x : Config N d) (i j : Fin N) : pairDist x i j = ‖x i - x j‖ := rfl

/-- Symmetry $r_{ij} = r_{ji}$ of `pairDist`. -/
lemma pairDist_comm (x : Config N d) (i j : Fin N) : pairDist x i j = pairDist x j i :=
  norm_sub_rev (x i) (x j)

/-- Vanishing self-distance $r_{ii} = 0$. -/
@[simp, grind =]
lemma pairDist_self (x : Config N d) (i : Fin N) : pairDist x i i = 0 := by simp [pairDist]

/-- Nonnegativity $r_{ij} \ge 0$ of `pairDist`. -/
lemma pairDist_nonneg (x : Config N d) (i j : Fin N) : 0 ≤ pairDist x i j := norm_nonneg _

/-- Strict positivity of `pairDist x i j` is equivalent to $x_i \ne x_j$. -/
@[simp, grind =]
lemma pairDist_pos_iff {x : Config N d} {i j : Fin N} : 0 < pairDist x i j ↔ x i ≠ x j :=
  norm_sub_pos_iff

/-- Vanishing of `pairDist x i j` is equivalent to $x_i = x_j$. -/
@[simp, grind =]
lemma pairDist_eq_zero_iff {x : Config N d} {i j : Fin N} : pairDist x i j = 0 ↔ x i = x j :=
  norm_sub_eq_zero_iff

/-- Normalized pairwise distance ratio $w_{ij} = r_{ij} / \sigma_{ij}$. -/
def pairRatio (σ : Fin N → Fin N → ℝ) (x : Config N d) (i j : Fin N) : ℝ :=
  pairDist x i j / σ i j

/-- Definitional equality for `pairRatio`. -/
lemma pairRatio_def (σ : Fin N → Fin N → ℝ) (x : Config N d) (i j : Fin N) :
    pairRatio σ x i j = pairDist x i j / σ i j := rfl

/-- Symmetry $w_{ij} = w_{ji}$ of `pairRatio` for a symmetric contact-distance matrix $\sigma$. -/
lemma pairRatio_comm {σ : Fin N → Fin N → ℝ} (hσ : ∀ i j, σ i j = σ j i)
    (x : Config N d) (i j : Fin N) : pairRatio σ x i j = pairRatio σ x j i := by
  rw [pairRatio, pairRatio, pairDist_comm, hσ]

/-- Unit relative direction vector
$\mathbf{r}_{ij} = (\mathbf{x}_i - \mathbf{x}_j) / \|\mathbf{x}_i - \mathbf{x}_j\|$ from agent $j$
to agent $i$. -/
def unitDir (x : Config N d) (i j : Fin N) : AgentPos d := (‖x i - x j‖⁻¹) • (x i - x j)

/-- Definitional equality for `unitDir`. -/
lemma unitDir_def (x : Config N d) (i j : Fin N) :
    unitDir x i j = (‖x i - x j‖⁻¹) • (x i - x j) := rfl

/-- Self direction vector $\mathbf{r}_{ii} = 0$. -/
@[simp, grind =]
lemma unitDir_self (x : Config N d) (i : Fin N) : unitDir x i i = 0 := by simp [unitDir]

/-- Antisymmetry $\mathbf{r}_{ji} = -\mathbf{r}_{ij}$ under index swap. -/
lemma unitDir_swap (x : Config N d) (i j : Fin N) : unitDir x j i = -unitDir x i j := by
  rw [unitDir, unitDir, norm_sub_rev (x j) (x i), ← smul_neg, neg_sub]

/-- Unit Euclidean norm $\|\mathbf{r}_{ij}\| = 1$ whenever $\mathbf{x}_i \ne \mathbf{x}_j$. -/
@[simp, grind =]
lemma norm_unitDir {x : Config N d} {i j : Fin N} (hij : x i ≠ x j) : ‖unitDir x i j‖ = 1 := by
  rw [unitDir, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_sub_eq_zero_iff.not.mpr hij)]

/-- Reconstruction $r_{ij} \mathbf{r}_{ij} = \mathbf{x}_i - \mathbf{x}_j$ for distinct agent
positions $\mathbf{x}_i \ne \mathbf{x}_j$. -/
lemma pairDist_smul_unitDir {x : Config N d} {i j : Fin N} (hij : x i ≠ x j) :
    pairDist x i j • unitDir x i j = x i - x j := by
  rw [pairDist, unitDir, smul_smul,
    mul_inv_cancel₀ (norm_sub_eq_zero_iff.not.mpr hij), one_smul]

/-- Multi-agent collision set
$\mathcal{C} = \{\mathbf{x} \in (\mathbb{R}^d)^N : \exists i \ne j,\, r_{ij} = 0\}$. -/
def collisionSet (N d : ℕ) : Set (Config N d) :=
  {x | ∃ i j : Fin N, i ≠ j ∧ pairDist x i j = 0}

/-- Definitional equality for `collisionSet`. -/
lemma collisionSet_def (N d : ℕ) :
    collisionSet N d = {x | ∃ i j : Fin N, i ≠ j ∧ pairDist x i j = 0} := rfl

/-- Open collision-free configuration domain $(\mathbb{R}^d)^N \setminus \mathcal{C}$. -/
def collisionFreeSet (N d : ℕ) : Set (Config N d) := (collisionSet N d)ᶜ

/-- Definitional equality for `collisionFreeSet`. -/
lemma collisionFreeSet_def (N d : ℕ) : collisionFreeSet N d = (collisionSet N d)ᶜ := rfl

/-- Collision-free configuration predicate requiring distinct agents to occupy distinct positions
$\mathbf{x}_i \ne \mathbf{x}_j$ for all $i \ne j$. -/
def IsCollisionFreeConfig (x : Config N d) : Prop := ∀ i j : Fin N, i ≠ j → x i ≠ x j

/-- Definitional equality for `IsCollisionFreeConfig`. -/
lemma isCollisionFreeConfig_def (x : Config N d) :
    IsCollisionFreeConfig x = (∀ i j : Fin N, i ≠ j → x i ≠ x j) := rfl

/-- Unfolding characterization of `IsCollisionFreeConfig`. -/
@[simp, grind =]
lemma isCollisionFreeConfig_iff {x : Config N d} :
    IsCollisionFreeConfig x ↔ ∀ i j : Fin N, i ≠ j → x i ≠ x j := Iff.rfl

/-- Distinct agents in a collision-free configuration occupy distinct positions. -/
lemma IsCollisionFreeConfig.ne {x : Config N d} (hx : IsCollisionFreeConfig x)
    {i j : Fin N} (hij : i ≠ j) : x i ≠ x j := hx i j hij

/-- Relative position vector $\mathbf{x}_i - \mathbf{x}_j$ is nonzero for $i \ne j$ in a
collision-free configuration. -/
lemma IsCollisionFreeConfig.sub_ne_zero {x : Config N d} (hx : IsCollisionFreeConfig x)
    {i j : Fin N} (hij : i ≠ j) : x i - x j ≠ 0 :=
  _root_.sub_ne_zero.mpr (hx i j hij)

/-- Pairwise distances between distinct agents in a collision-free configuration are strictly
positive. -/
lemma IsCollisionFreeConfig.pairDist_pos {x : Config N d} (hx : IsCollisionFreeConfig x)
    {i j : Fin N} (hij : i ≠ j) : 0 < pairDist x i j :=
  pairDist_pos_iff.mpr (hx i j hij)

/-- Pairwise distances between distinct agents in a collision-free configuration are nonzero. -/
lemma IsCollisionFreeConfig.pairDist_ne_zero {x : Config N d} (hx : IsCollisionFreeConfig x)
    {i j : Fin N} (hij : i ≠ j) : pairDist x i j ≠ 0 :=
  (hx.pairDist_pos hij).ne'

/-- Membership in `collisionFreeSet` is equivalent to `IsCollisionFreeConfig`. -/
@[simp, grind =]
theorem mem_collisionFreeSet_iff {x : Config N d} :
    x ∈ collisionFreeSet N d ↔ IsCollisionFreeConfig x := by
  simp only [collisionFreeSet, Set.mem_compl_iff, collisionSet, Set.mem_ofPred_eq,
    pairDist_eq_zero_iff, isCollisionFreeConfig_iff]
  push Not
  rfl

/-- The collision set $\mathcal{C}$ is closed in $(\mathbb{R}^d)^N$. -/
theorem isClosed_collisionSet (N d : ℕ) : IsClosed (collisionSet N d) := by
  have heq : collisionSet N d =
      ⋃ i : Fin N, ⋃ j : {j : Fin N // i ≠ j}, {x : Config N d | x i = x j.1} := by
    ext x; simp [collisionSet]
  rw [heq]
  exact isClosed_iUnion_of_finite fun i ↦
    isClosed_iUnion_of_finite fun j ↦ isClosed_eq (continuous_apply i) (continuous_apply j.1)

/-- The collision-free domain $(\mathbb{R}^d)^N \setminus \mathcal{C}$ is open in
$(\mathbb{R}^d)^N$. -/
theorem isOpen_collisionFreeSet (N d : ℕ) : IsOpen (collisionFreeSet N d) :=
  (isClosed_collisionSet N d).isOpen_compl

/-- Simultaneous spatial translation $\mathbf{x}_i \mapsto \mathbf{x}_i + \mathbf{c}$ of all agents
by a common displacement vector $\mathbf{c} \in \mathbb{R}^d$. -/
def translateConfig (c : AgentPos d) (x : Config N d) : Config N d := fun i ↦ x i + c

/-- Definitional equality for `translateConfig`. -/
lemma translateConfig_def (c : AgentPos d) (x : Config N d) :
    translateConfig c x = fun i ↦ x i + c := rfl

/-- Componentwise evaluation of `translateConfig`. -/
@[simp, grind =]
lemma translateConfig_apply (c : AgentPos d) (x : Config N d) (i : Fin N) :
    translateConfig c x i = x i + c := rfl

/-- Translation by the zero vector is the identity on configurations. -/
@[simp, grind =]
lemma translateConfig_zero (x : Config N d) : translateConfig 0 x = x := by
  ext i; simp [translateConfig]

/-- Pairwise distances are invariant under uniform spatial translation. -/
@[simp, grind =]
lemma pairDist_translateConfig (c : AgentPos d) (x : Config N d) (i j : Fin N) :
    pairDist (translateConfig c x) i j = pairDist x i j := by
  simp [pairDist, translateConfig, add_sub_add_right_eq_sub]

/-- Unit relative direction vectors are invariant under uniform spatial translation. -/
@[simp, grind =]
lemma unitDir_translateConfig (c : AgentPos d) (x : Config N d) (i j : Fin N) :
    unitDir (translateConfig c x) i j = unitDir x i j := by
  simp [unitDir, translateConfig, add_sub_add_right_eq_sub]

/-- Uniform spatial translation preserves `IsCollisionFreeConfig`. -/
lemma isCollisionFreeConfig_translateConfig_iff (c : AgentPos d) (x : Config N d) :
    IsCollisionFreeConfig (translateConfig c x) ↔ IsCollisionFreeConfig x := by
  simp [IsCollisionFreeConfig, translateConfig]

/-- Uniform spatial translation preserves membership in `collisionFreeSet`. -/
lemma mem_collisionFreeSet_translateConfig_iff (c : AgentPos d) (x : Config N d) :
    translateConfig c x ∈ collisionFreeSet N d ↔ x ∈ collisionFreeSet N d := by simp

/-- Finset of upper-triangular agent index pairs $\{(i, j) \in \mathrm{Fin}\, N \times
\mathrm{Fin}\, N : i < j\}$. -/
def upperPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)

/-- Definitional equality for `upperPairs`. -/
lemma upperPairs_def (N : ℕ) :
    upperPairs N = Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2) := rfl

/-- Membership in `upperPairs N` is equivalent to $p.1 < p.2$. -/
@[simp, grind =]
lemma mem_upperPairs {p : Fin N × Fin N} : p ∈ upperPairs N ↔ p.1 < p.2 := by simp [upperPairs]

private lemma sum_add_swap_upperPairs {M : Type*} [AddCommMonoid M] (F : Fin N → Fin N → M) :
    ∑ p ∈ upperPairs N, (F p.1 p.2 + F p.2 p.1) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j := by
  rw [upperPairs, Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
  have hswap : (∑ p : Fin N × Fin N, if p.1 < p.2 then F p.2 p.1 else 0) =
      ∑ p : Fin N × Fin N, if p.2 < p.1 then F p.1 p.2 else 0 :=
    Fintype.sum_equiv (Equiv.prodComm (Fin N) (Fin N)) _ _ (fun _ ↦ rfl)
  rw [hswap, ← Finset.sum_add_distrib]
  have htrich : (∑ x : Fin N × Fin N,
      ((if x.1 < x.2 then F x.1 x.2 else 0) + if x.2 < x.1 then F x.1 x.2 else 0)) =
      ∑ x : Fin N × Fin N, if x.1 ≠ x.2 then F x.1 x.2 else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases lt_trichotomy x.1 x.2 with hlt | heq | hgt
    · simp [hlt, lt_asymm hlt, ne_of_lt hlt]
    · simp [heq]
    · simp [hgt, lt_asymm hgt, ne_of_gt hgt]
  rw [htrich, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext j; simp [ne_comm]

/-- The number of unordered distinct agent pairs $(i, j)$ with $i < j$ is $\binom{N}{2}$. -/
@[simp, grind =]
theorem card_upperPairs (N : ℕ) : (upperPairs N).card = Nat.choose N 2 := by
  have hsum := sum_add_swap_upperPairs (N := N) (fun _ _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hsum
  rw [Nat.choose_two_right]
  omega

/-- Total multi-agent Lennard-Jones potential energy
$U(\mathbf{x}) = \sum_{i < j} \phi(\sigma_{ij}, \|\mathbf{x}_i - \mathbf{x}_j\|)$. -/
def totalPotential (a : ℝ) (σ : Fin N → Fin N → ℝ) (x : Config N d) : ℝ :=
  ∑ p ∈ upperPairs N, ljPairPotential a (σ p.1 p.2) (pairDist x p.1 p.2)

/-- Definitional equality for `totalPotential`. -/
lemma totalPotential_def (a : ℝ) (σ : Fin N → Fin N → ℝ) (x : Config N d) :
    totalPotential a σ x =
      ∑ p ∈ upperPairs N, ljPairPotential a (σ p.1 p.2) (pairDist x p.1 p.2) := rfl

/-- Partial gradient
$\nabla_{\mathbf{x}_i} U(\mathbf{x}) = \sum_{j \ne i} \phi'(\sigma_{ij}, r_{ij})\,\mathbf{r}_{ij}$
of the total Lennard-Jones potential with respect to agent $i$'s position. -/
def potentialGrad (a : ℝ) (σ : Fin N → Fin N → ℝ)
    (x : Config N d) (i : Fin N) : AgentPos d :=
  ∑ j ∈ Finset.univ.erase i, ljPairDeriv a (σ i j) (pairDist x i j) • unitDir x i j

/-- Definitional equality for `potentialGrad`. -/
lemma potentialGrad_def (a : ℝ) (σ : Fin N → Fin N → ℝ) (x : Config N d) :
    potentialGrad a σ x = fun i ↦
      ∑ j ∈ Finset.univ.erase i, ljPairDeriv a (σ i j) (pairDist x i j) • unitDir x i j := rfl

/-- Componentwise evaluation of `potentialGrad`. -/
@[simp, grind =]
lemma potentialGrad_apply (a : ℝ) (σ : Fin N → Fin N → ℝ) (x : Config N d) (i : Fin N) :
    potentialGrad a σ x i =
      ∑ j ∈ Finset.univ.erase i, ljPairDeriv a (σ i j) (pairDist x i j) • unitDir x i j := rfl

/-- Net force $\mathbf{F}_i(\mathbf{x}) = -\nabla_{\mathbf{x}_i} U(\mathbf{x})$ acting on agent
$i$. -/
def netForce (a : ℝ) (σ : Fin N → Fin N → ℝ) (x : Config N d) (i : Fin N) : AgentPos d :=
  -potentialGrad a σ x i

/-- Definitional equality for `netForce`. -/
lemma netForce_def (a : ℝ) (σ : Fin N → Fin N → ℝ) (x : Config N d) :
    netForce a σ x = -potentialGrad a σ x := rfl

/-- Componentwise evaluation of `netForce`. -/
@[simp, grind =]
lemma netForce_apply (a : ℝ) (σ : Fin N → Fin N → ℝ) (x : Config N d) (i : Fin N) :
    netForce a σ x i = -potentialGrad a σ x i := rfl

/-- Expansion of `netForce` as the sum of pairwise forces
$\sum_{j \ne i} f(\sigma_{ij}, r_{ij})\,\mathbf{r}_{ij}$. -/
theorem netForce_eq_sum (a : ℝ) (σ : Fin N → Fin N → ℝ) (x : Config N d) (i : Fin N) :
    netForce a σ x i =
      ∑ j ∈ Finset.univ.erase i, ljPairForce a (σ i j) (pairDist x i j) • unitDir x i j := by
  simp only [netForce_apply, potentialGrad_apply, ← Finset.sum_neg_distrib, ← neg_smul,
    ljPairForce_def]

/-- Expansion of `netForce` in the normalized ratio form
$\sum_{j \ne i} 24a(2(\sigma_{ij}/r_{ij})^{12} - (\sigma_{ij}/r_{ij})^6)
\frac{\mathbf{r}_{ij}}{r_{ij}}$. -/
theorem netForce_eq_sum_eq18a (a : ℝ) (σ : Fin N → Fin N → ℝ) (x : Config N d) (i : Fin N) :
    netForce a σ x i =
      ∑ j ∈ Finset.univ.erase i,
        (24 * a / pairDist x i j *
          (2 * (σ i j / pairDist x i j) ^ 12 - (σ i j / pairDist x i j) ^ 6)) •
          unitDir x i j := by
  rw [netForce_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← ljPairForce_eq_twenty_four_div]

/-- Symmetry $f_{ij} = f_{ji}$ of the pairwise Lennard-Jones force magnitude when
$\sigma_{ij} = \sigma_{ji}$. -/
theorem ljPairForce_pairDist_comm (a : ℝ) {σ : Fin N → Fin N → ℝ}
    (hσ : ∀ i j, σ i j = σ j i) (x : Config N d) (i j : Fin N) :
    ljPairForce a (σ i j) (pairDist x i j) = ljPairForce a (σ j i) (pairDist x j i) := by
  rw [hσ i j, pairDist_comm]

/-- Uniform bound on each agent's potential gradient norm $\|\nabla_{\mathbf{x}_i} U(\mathbf{x})\|$
whenever all distinct pairwise distances are bounded below by $r_{\min} > 0$ and all off-diagonal
contact distances satisfy $0 < \sigma_{ij} \le \sigma_{\max}$. -/
theorem norm_potentialGrad_apply_le_of_pairDist_ge {a σ_max r_min : ℝ}
    (ha : 0 < a) (hσ_max : 0 < σ_max) (hr_min : 0 < r_min)
    {σ : Fin N → Fin N → ℝ} (hσ_pos : ∀ i j, i ≠ j → 0 < σ i j)
    (hσ_le : ∀ i j, i ≠ j → σ i j ≤ σ_max)
    {x : Config N d} (hdist : ∀ i j : Fin N, i ≠ j → r_min ≤ pairDist x i j) (i : Fin N) :
    ‖potentialGrad a σ x i‖ ≤
      (N : ℝ) * (24 * a * (2 * σ_max ^ 12 / r_min ^ 13 + σ_max ^ 6 / r_min ^ 7)) := by
  set C : ℝ := 24 * a * (2 * σ_max ^ 12 / r_min ^ 13 + σ_max ^ 6 / r_min ^ 7)
  have hC_nonneg : 0 ≤ C := by positivity
  rw [potentialGrad_apply]
  have hterm : ∀ j ∈ Finset.univ.erase i,
      ‖ljPairDeriv a (σ i j) (pairDist x i j) • unitDir x i j‖ ≤ C := by
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hrij : r_min ≤ pairDist x i j := hdist i j hij
    have hxij : x i ≠ x j := pairDist_pos_iff.mp (hr_min.trans_le hrij)
    rw [norm_smul, Real.norm_eq_abs, norm_unitDir hxij, mul_one]
    have hσ_ij_pos : 0 < σ i j := hσ_pos i j hij
    have hσ_ij_le : σ i j ≤ σ_max := hσ_le i j hij
    have hderiv := abs_ljPairDeriv_le_of_ge ha hσ_ij_pos hr_min hrij
    have h12 : 2 * (σ i j) ^ 12 / r_min ^ 13 ≤ 2 * σ_max ^ 12 / r_min ^ 13 := by
      gcongr
    have h6 : (σ i j) ^ 6 / r_min ^ 7 ≤ σ_max ^ 6 / r_min ^ 7 := by
      gcongr
    refine hderiv.trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add h12 h6) (by linarith)
  have hsum : ‖∑ j ∈ Finset.univ.erase i,
      ljPairDeriv a (σ i j) (pairDist x i j) • unitDir x i j‖ ≤
      ∑ _j ∈ Finset.univ.erase i, C :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  have hcard_nat : (Finset.univ.erase i).card ≤ N := by
    calc (Finset.univ.erase i).card
        ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.erase_subset i _)
      _ = N := by simp
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hcard_nat
  calc ‖∑ j ∈ Finset.univ.erase i,
        ljPairDeriv a (σ i j) (pairDist x i j) • unitDir x i j‖
      ≤ ∑ _j ∈ Finset.univ.erase i, C := hsum
    _ = ((Finset.univ.erase i).card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * C := mul_le_mul_of_nonneg_right hcard hC_nonneg

/-- Concrete counterexample showing that negating the conservative net force
$\mathbf{F}_i = \sum_{j \ne i} f_{ij}\,\mathbf{r}_{ij}$ (or reversing the sign of the partial
gradient $\nabla_{\mathbf{x}_i} U = -\sum_{j \ne i} f_{ij}\,\mathbf{r}_{ij}$) contradicts
for two planar agents in $\mathbb{R}^2$ ($N = 2, d = 2$) at unit separation $r_{01} = 1 < 2^{1/6}$
with bubble radii $q_i = 1$ ($\sigma_{ij} = (q_i + q_j)/2 = 1$) and $a = 1$, the true net force
pushes agent $0$ away from agent $1$ ($\langle \mathbf{F}_0, \mathbf{x}_0 - \mathbf{x}_1 \rangle >
0$), whereas the sign-reversed expression equals $+\nabla_{\mathbf{x}_0} U$ and points
attractively. -/
theorem errata_eq2_eq15_eq17_sign_counterexample :
    ∃ (x : Config 2 2) (σ : Fin 2 → Fin 2 → ℝ),
      (∃ q : Fin 2 → ℝ, (∀ i, 0 < q i) ∧ σ = sigmaPair q) ∧
      (∀ i j, 0 < σ i j) ∧ (∀ i j, σ i j = σ j i) ∧ IsCollisionFreeConfig x ∧
      let printedForce0 : AgentPos 2 :=
        -∑ j ∈ Finset.univ.erase (0 : Fin 2),
          ljPairForce 1 (σ 0 j) (pairDist x 0 j) • unitDir x 0 j
      let printedGrad0 : AgentPos 2 :=
        ∑ j ∈ Finset.univ.erase (0 : Fin 2),
          ljPairForce 1 (σ 0 j) (pairDist x 0 j) • unitDir x 0 j
      printedForce0 ≠ netForce 1 σ x 0 ∧
      printedGrad0 ≠ potentialGrad 1 σ x 0 ∧
      printedForce0 = potentialGrad 1 σ x 0 ∧
      0 < ⟪netForce 1 σ x 0, x 0 - x 1⟫_ℝ ∧
      ⟪printedForce0, x 0 - x 1⟫_ℝ < 0 := by
  let e0 : AgentPos 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let x : Config 2 2 := fun i ↦ if i = 0 then e0 else 0
  let σ : Fin 2 → Fin 2 → ℝ := sigmaPair (fun _ : Fin 2 ↦ (1 : ℝ))
  have hσ_val : ∀ i j : Fin 2, σ i j = 1 := fun _ _ ↦ by
    simp only [σ, sigmaPair_def]
    norm_num
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_ne : e0 ≠ 0 := by
    intro h
    have h0 := congr_arg norm h
    simp [he0_norm] at h0
  have hx_cf : IsCollisionFreeConfig x := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [x] using he0_ne
    · simpa [x] using he0_ne.symm
    · exact (hij rfl).elim
  have hx01 : x 0 - x 1 = e0 := by simp [x]
  have hdist01 : pairDist x 0 1 = 1 := by
    rw [pairDist_def, hx01, he0_norm]
  have hdir01 : unitDir x 0 1 = e0 := by
    rw [unitDir_def, hx01, he0_norm, inv_one, one_smul]
  have hforce01 : ljPairForce 1 1 1 = 24 := by
    rw [ljPairForce_def, ljPairDeriv_def]
    norm_num
  have hderiv01 : ljPairDeriv 1 1 1 = -24 := by
    rw [ljPairDeriv_def]
    norm_num
  have herase : Finset.univ.erase (0 : Fin 2) = {(1 : Fin 2)} := by decide
  have hprintedGrad :
      ∑ j ∈ Finset.univ.erase (0 : Fin 2),
        ljPairForce 1 (σ 0 j) (pairDist x 0 j) • unitDir x 0 j = (24 : ℝ) • e0 := by
    rw [herase, Finset.sum_singleton, hσ_val]
    simp [hdist01, hdir01, hforce01]
  have hprintedForce :
      -∑ j ∈ Finset.univ.erase (0 : Fin 2),
        ljPairForce 1 (σ 0 j) (pairDist x 0 j) • unitDir x 0 j = (-24 : ℝ) • e0 := by
    rw [hprintedGrad, neg_smul]
  have hnetForce : netForce 1 σ x 0 = (24 : ℝ) • e0 := by
    rw [netForce_eq_sum, hprintedGrad]
  have hpotGrad : potentialGrad 1 σ x 0 = (-24 : ℝ) • e0 := by
    rw [potentialGrad_apply, herase, Finset.sum_singleton, hσ_val]
    simp [hdist01, hdir01, hderiv01]
  have hne_smul : (-24 : ℝ) • e0 ≠ (24 : ℝ) • e0 := by
    intro h
    have h0 : ((-24 : ℝ) • e0) 0 = ((24 : ℝ) • e0) 0 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [e0] at h0
    norm_num at h0
  refine ⟨x, σ, ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩,
    fun i j ↦ by rw [hσ_val]; exact zero_lt_one,
    fun i j ↦ by rw [hσ_val, hσ_val], hx_cf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hprintedForce, hnetForce]
    exact hne_smul
  · rw [hprintedGrad, hpotGrad]
    exact hne_smul.symm
  · rw [hprintedForce, hpotGrad]
  · rw [hnetForce, hx01, real_inner_smul_left, real_inner_self_eq_norm_sq, he0_norm]
    norm_num
  · rw [hprintedForce, hx01, real_inner_smul_left, real_inner_self_eq_norm_sq, he0_norm]
    norm_num

/-- Translation invariance of the total Lennard-Jones potential $U(\mathbf{x} + \mathbf{c}) =
U(\mathbf{x})$. -/
@[simp, grind =]
theorem totalPotential_translateConfig (a : ℝ) (σ : Fin N → Fin N → ℝ)
    (c : AgentPos d) (x : Config N d) :
    totalPotential a σ (translateConfig c x) = totalPotential a σ x := by simp [totalPotential]

/-- Translation invariance of the partial gradients
$\nabla U(\mathbf{x} + \mathbf{c}) = \nabla U(\mathbf{x})$. -/
@[simp, grind =]
theorem potentialGrad_translateConfig (a : ℝ) (σ : Fin N → Fin N → ℝ)
    (c : AgentPos d) (x : Config N d) :
    potentialGrad a σ (translateConfig c x) = potentialGrad a σ x := by
  ext i k; simp [potentialGrad]

/-- Translation invariance of the net forces
$\mathbf{F}(\mathbf{x} + \mathbf{c}) = \mathbf{F}(\mathbf{x})$. -/
@[simp, grind =]
theorem netForce_translateConfig (a : ℝ) (σ : Fin N → Fin N → ℝ)
    (c : AgentPos d) (x : Config N d) :
    netForce a σ (translateConfig c x) = netForce a σ x := by
  ext i k; simp [netForce]

/-- Newton's third law for the potential gradients: when $\sigma_{ij} = \sigma_{ji}$, the sum of
all partial gradients $\sum_{i=1}^N \nabla_{\mathbf{x}_i} U(\mathbf{x})$ vanishes identically. -/
theorem sum_potentialGrad_eq_zero (a : ℝ) {σ : Fin N → Fin N → ℝ}
    (hσ : ∀ i j, σ i j = σ j i) (x : Config N d) :
    ∑ i : Fin N, potentialGrad a σ x i = 0 := by
  simp only [potentialGrad_apply]
  rw [← sum_add_swap_upperPairs
    (fun i j ↦ ljPairDeriv a (σ i j) (pairDist x i j) • unitDir x i j)]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [hσ p.2 p.1, pairDist_comm x p.2 p.1, unitDir_swap x p.1 p.2, smul_neg, add_neg_cancel]

/-- Newton's third law for the net forces: when $\sigma_{ij} = \sigma_{ji}$, the sum of all net
forces $\sum_{i=1}^N \mathbf{F}_i(\mathbf{x})$ vanishes identically. -/
theorem sum_netForce_eq_zero (a : ℝ) {σ : Fin N → Fin N → ℝ}
    (hσ : ∀ i j, σ i j = σ j i) (x : Config N d) :
    ∑ i : Fin N, netForce a σ x i = 0 := by
  simp only [netForce_apply, Finset.sum_neg_distrib, sum_potentialGrad_eq_zero a hσ x, neg_zero]

/-- Fréchet derivative of `totalPotential` at any collision-free configuration $\mathbf{x}$ for a
symmetric contact-distance matrix $\sigma$: its differential is
$\delta\mathbf{x} \mapsto \sum_{i=1}^N \langle \nabla_{\mathbf{x}_i} U(\mathbf{x}),
\delta\mathbf{x}_i \rangle$. -/
theorem hasFDerivAt_totalPotential (a : ℝ) {σ : Fin N → Fin N → ℝ}
    (hσ : ∀ i j, σ i j = σ j i) {x : Config N d} (hx : IsCollisionFreeConfig x) :
    HasFDerivAt (totalPotential a σ)
      (∑ i : Fin N,
        (innerSL ℝ (potentialGrad a σ x i)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ AgentPos d) i)) x := by
  let projE := fun i : Fin N ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ AgentPos d) i
  have hpair : ∀ p ∈ upperPairs N,
      HasFDerivAt (fun y : Config N d ↦ ljPairPotential a (σ p.1 p.2) (pairDist y p.1 p.2))
        (ljPairDeriv a (σ p.1 p.2) (pairDist x p.1 p.2) •
          ((‖x p.1 - x p.2‖⁻¹ • innerSL ℝ (x p.1 - x p.2)).comp (projE p.1 - projE p.2))) x := by
    intro p hp
    have hlt : p.1 < p.2 := mem_upperPairs.mp hp
    have hsub : x p.1 - x p.2 ≠ 0 := hx.sub_ne_zero (ne_of_lt hlt)
    have hr : pairDist x p.1 p.2 ≠ 0 := hx.pairDist_ne_zero (ne_of_lt hlt)
    have hproj : HasFDerivAt (fun y : Config N d ↦ y p.1 - y p.2) (projE p.1 - projE p.2) x :=
      (projE p.1 - projE p.2).hasFDerivAt
    have hdist : HasFDerivAt (fun y : Config N d ↦ pairDist y p.1 p.2)
        ((‖x p.1 - x p.2‖⁻¹ • innerSL ℝ (x p.1 - x p.2)).comp (projE p.1 - projE p.2)) x :=
      (TauCeti.hasFDerivAt_norm_of_ne hsub).comp x hproj
    have hcomp := (hasDerivAt_ljPairPotential a (σ p.1 p.2) hr).comp_hasFDerivAt x hdist
    exact hcomp
  refine (HasFDerivAt.sum hpair).congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp [totalPotential]) |>.congr_fderiv ?_
  ext δx
  simp only [projE, sum_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, potentialGrad_apply,
    sum_inner, real_inner_smul_left]
  rw [← sum_add_swap_upperPairs
    (fun i j ↦ ljPairDeriv a (σ i j) (pairDist x i j) * ⟪unitDir x i j, δx i⟫_ℝ)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hσ p.2 p.1, pairDist_comm x p.2 p.1, unitDir_swap x p.1 p.2]
  simp only [unitDir_def, inner_neg_left, real_inner_smul_left, inner_sub_right]
  ring

/-- Evaluation of `fderiv ℝ (totalPotential a σ) x` on a variation $\mathbf{v}$ at a
collision-free configuration $\mathbf{x}$. -/
theorem fderiv_totalPotential_apply (a : ℝ) {σ : Fin N → Fin N → ℝ}
    (hσ : ∀ i j, σ i j = σ j i) {x : Config N d} (hx : IsCollisionFreeConfig x)
    (v : Config N d) :
    fderiv ℝ (totalPotential a σ) x v = ∑ i : Fin N, ⟪potentialGrad a σ x i, v i⟫_ℝ := by
  rw [(hasFDerivAt_totalPotential a hσ hx).fderiv]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    innerSL_apply_apply]

/-- Chain rule for `totalPotential` along any differentiable collision-free configuration curve
$\gamma : \mathbb{R} \to (\mathbb{R}^d)^N$. -/
theorem hasDerivAt_totalPotential_comp (a : ℝ) {σ : Fin N → Fin N → ℝ}
    (hσ : ∀ i j, σ i j = σ j i) {γ : ℝ → Config N d} {v : Config N d} {t₀ : ℝ}
    (hx : IsCollisionFreeConfig (γ t₀)) (hγ : ∀ i, HasDerivAt (fun t ↦ γ t i) (v i) t₀) :
    HasDerivAt (fun t ↦ totalPotential a σ (γ t))
      (∑ i : Fin N, ⟪potentialGrad a σ (γ t₀) i, v i⟫_ℝ) t₀ := by
  let S := fun i : Fin N ↦
    ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ AgentPos d) i
  have hγ_sum : HasDerivAt (fun t ↦ ∑ i : Fin N, S i (γ t i))
      (∑ i : Fin N, S i (v i)) t₀ :=
    HasDerivAt.fun_sum fun i _ ↦ (S i).hasFDerivAt.comp_hasDerivAt t₀ (hγ i)
  have hγ_pi : HasDerivAt γ v t₀ := by
    refine hγ_sum.congr_of_eventuallyEq (.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · ext i k; simp [S, ContinuousLinearMap.single_apply, Pi.single_apply]
    · ext i k; simp [S, ContinuousLinearMap.single_apply, Pi.single_apply]
  have hd := (hasFDerivAt_totalPotential a hσ hx).comp_hasDerivAt t₀ hγ_pi
  simpa only [Function.comp_def, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply] using hd

/-! #### Real-analyticity and smoothness on the collision-free domain -/

private lemma analyticAt_inner_sub_self (i j : Fin N) (x : Config N d) :
    AnalyticAt ℝ (fun y : Config N d ↦ ⟪y i - y j, y i - y j⟫_ℝ) x := by
  let L : Config N d →L[ℝ] AgentPos d :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ AgentPos d) i -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ AgentPos d) j
  let B : AgentPos d →L[ℝ] AgentPos d →L[ℝ] ℝ := innerSL ℝ
  exact (B.analyticAt_bilinear (L x, L x)).comp₂ (L.analyticAt x) (L.analyticAt x)

private lemma ljPairPotential_pairDist_eq_inner (a : ℝ) (σ : Fin N → Fin N → ℝ)
    (y : Config N d) (i j : Fin N) :
    ljPairPotential a (σ i j) (pairDist y i j) =
      4 * a * ((σ i j) ^ 12 * (⟪y i - y j, y i - y j⟫_ℝ ^ 6)⁻¹ -
        (σ i j) ^ 6 * (⟪y i - y j, y i - y j⟫_ℝ ^ 3)⁻¹) := by
  have h12 : (pairDist y i j) ^ 12 = ⟪y i - y j, y i - y j⟫_ℝ ^ 6 := by
    calc (pairDist y i j) ^ 12 = (‖y i - y j‖ ^ 2) ^ 6 := by rw [pairDist]; ring
      _ = ⟪y i - y j, y i - y j⟫_ℝ ^ 6 := by rw [real_inner_self_eq_norm_sq]
  have h6 : (pairDist y i j) ^ 6 = ⟪y i - y j, y i - y j⟫_ℝ ^ 3 := by
    calc (pairDist y i j) ^ 6 = (‖y i - y j‖ ^ 2) ^ 3 := by rw [pairDist]; ring
      _ = ⟪y i - y j, y i - y j⟫_ℝ ^ 3 := by rw [real_inner_self_eq_norm_sq]
  rw [ljPairPotential_def, div_pow, div_pow, h12, h6, div_eq_mul_inv, div_eq_mul_inv]

private lemma ljPairDeriv_smul_unitDir_eq_inner (a : ℝ) (σ : Fin N → Fin N → ℝ)
    (y : Config N d) (i j : Fin N) :
    ljPairDeriv a (σ i j) (pairDist y i j) • unitDir y i j =
      (24 * a * (-2 * (σ i j) ^ 12 * (⟪y i - y j, y i - y j⟫_ℝ ^ 7)⁻¹ +
        (σ i j) ^ 6 * (⟪y i - y j, y i - y j⟫_ℝ ^ 4)⁻¹)) • (y i - y j) := by
  rw [unitDir, ← pairDist_def, smul_smul]
  congr 1
  have h14 : (pairDist y i j) ^ 13 * pairDist y i j = ⟪y i - y j, y i - y j⟫_ℝ ^ 7 := by
    calc (pairDist y i j) ^ 13 * pairDist y i j = (‖y i - y j‖ ^ 2) ^ 7 := by
          rw [pairDist]; ring
      _ = ⟪y i - y j, y i - y j⟫_ℝ ^ 7 := by rw [real_inner_self_eq_norm_sq]
  have h8 : (pairDist y i j) ^ 7 * pairDist y i j = ⟪y i - y j, y i - y j⟫_ℝ ^ 4 := by
    calc (pairDist y i j) ^ 7 * pairDist y i j = (‖y i - y j‖ ^ 2) ^ 4 := by
          rw [pairDist]; ring
      _ = ⟪y i - y j, y i - y j⟫_ℝ ^ 4 := by rw [real_inner_self_eq_norm_sq]
  rw [ljPairDeriv_def, ← h14, ← h8]
  ring

/-- The total Lennard-Jones potential $U$ is real-analytic at every collision-free configuration
$\mathbf{x}$. -/
theorem analyticAt_totalPotential (a : ℝ) (σ : Fin N → Fin N → ℝ)
    {x : Config N d} (hx : IsCollisionFreeConfig x) :
    AnalyticAt ℝ (totalPotential a σ) x := by
  unfold totalPotential
  refine Finset.analyticAt_fun_sum (upperPairs N) fun p hp ↦ ?_
  have hlt : p.1 < p.2 := mem_upperPairs.mp hp
  have hne : ⟪x p.1 - x p.2, x p.1 - x p.2⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (hx.pairDist_ne_zero (ne_of_lt hlt))
  have hsq : AnalyticAt ℝ (fun y : Config N d ↦ ⟪y p.1 - y p.2, y p.1 - y p.2⟫_ℝ) x :=
    analyticAt_inner_sub_self p.1 p.2 x
  have hterm : AnalyticAt ℝ (fun y : Config N d ↦
      4 * a * ((σ p.1 p.2) ^ 12 * (⟪y p.1 - y p.2, y p.1 - y p.2⟫_ℝ ^ 6)⁻¹ -
        (σ p.1 p.2) ^ 6 * (⟪y p.1 - y p.2, y p.1 - y p.2⟫_ℝ ^ 3)⁻¹)) x :=
    analyticAt_const.mul
      ((analyticAt_const.mul ((hsq.pow 6).inv (pow_ne_zero 6 hne))).sub
        (analyticAt_const.mul ((hsq.pow 3).inv (pow_ne_zero 3 hne))))
  simpa only [← ljPairPotential_pairDist_eq_inner] using hterm

/-- The total Lennard-Jones potential $U$ is real-analytic on the open collision-free domain
$(\mathbb{R}^d)^N \setminus \mathcal{C}$. -/
theorem analyticOnNhd_totalPotential (a : ℝ) (σ : Fin N → Fin N → ℝ) :
    AnalyticOnNhd ℝ (totalPotential a σ) (collisionFreeSet N d) :=
  fun _ hx ↦ analyticAt_totalPotential a σ (mem_collisionFreeSet_iff.mp hx)

/-- The total Lennard-Jones potential $U$ is $C^\infty$ on the open collision-free domain
$(\mathbb{R}^d)^N \setminus \mathcal{C}$. -/
theorem contDiffOn_totalPotential (a : ℝ) (σ : Fin N → Fin N → ℝ) :
    ContDiffOn ℝ ⊤ (totalPotential a σ) (collisionFreeSet N d) :=
  fun x hx ↦ (analyticOnNhd_totalPotential a σ x hx).contDiffAt.contDiffWithinAt

/-- Each agent's partial gradient $\nabla_{\mathbf{x}_i} U$ is real-analytic at every
collision-free configuration $\mathbf{x}$. -/
theorem analyticAt_potentialGrad_apply (a : ℝ) (σ : Fin N → Fin N → ℝ)
    {x : Config N d} (hx : IsCollisionFreeConfig x) (i : Fin N) :
    AnalyticAt ℝ (fun y : Config N d ↦ potentialGrad a σ y i) x := by
  simp only [potentialGrad_apply]
  refine Finset.analyticAt_fun_sum (Finset.univ.erase i) fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  have hne : ⟪x i - x j, x i - x j⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (hx.pairDist_ne_zero hij)
  have hsq : AnalyticAt ℝ (fun y : Config N d ↦ ⟪y i - y j, y i - y j⟫_ℝ) x :=
    analyticAt_inner_sub_self i j x
  let L : Config N d →L[ℝ] AgentPos d :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ AgentPos d) i -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ AgentPos d) j
  have hcoef : AnalyticAt ℝ (fun y : Config N d ↦
      24 * a * (-2 * (σ i j) ^ 12 * (⟪y i - y j, y i - y j⟫_ℝ ^ 7)⁻¹ +
        (σ i j) ^ 6 * (⟪y i - y j, y i - y j⟫_ℝ ^ 4)⁻¹)) x :=
    analyticAt_const.mul
      ((analyticAt_const.mul ((hsq.pow 7).inv (pow_ne_zero 7 hne))).add
        (analyticAt_const.mul ((hsq.pow 4).inv (pow_ne_zero 4 hne))))
  have hterm : AnalyticAt ℝ (fun y : Config N d ↦
      (24 * a * (-2 * (σ i j) ^ 12 * (⟪y i - y j, y i - y j⟫_ℝ ^ 7)⁻¹ +
        (σ i j) ^ 6 * (⟪y i - y j, y i - y j⟫_ℝ ^ 4)⁻¹)) • (y i - y j)) x :=
    hcoef.smul (L.analyticAt x)
  simpa only [← ljPairDeriv_smul_unitDir_eq_inner] using hterm

/-- The full gradient map $\nabla U : (\mathbb{R}^d)^N \to (\mathbb{R}^d)^N$ is real-analytic at
every collision-free configuration $\mathbf{x}$. -/
theorem analyticAt_potentialGrad (a : ℝ) (σ : Fin N → Fin N → ℝ)
    {x : Config N d} (hx : IsCollisionFreeConfig x) :
    AnalyticAt ℝ (potentialGrad a σ) x :=
  AnalyticAt.pi (analyticAt_potentialGrad_apply a σ hx)

/-- The full gradient map $\nabla U$ is real-analytic on the open collision-free domain
$(\mathbb{R}^d)^N \setminus \mathcal{C}$. -/
theorem analyticOnNhd_potentialGrad (a : ℝ) (σ : Fin N → Fin N → ℝ) :
    AnalyticOnNhd ℝ (potentialGrad a σ) (collisionFreeSet N d) :=
  fun _ hx ↦ analyticAt_potentialGrad a σ (mem_collisionFreeSet_iff.mp hx)

/-- The full gradient map $\nabla U$ is $C^\infty$ on the open collision-free domain
$(\mathbb{R}^d)^N \setminus \mathcal{C}$. -/
theorem contDiffOn_potentialGrad (a : ℝ) (σ : Fin N → Fin N → ℝ) :
    ContDiffOn ℝ ⊤ (potentialGrad a σ) (collisionFreeSet N d) :=
  fun x hx ↦ (analyticOnNhd_potentialGrad a σ x hx).contDiffAt.contDiffWithinAt

/-- The net force map $\mathbf{F} = -\nabla U$ is real-analytic on the open collision-free domain
$(\mathbb{R}^d)^N \setminus \mathcal{C}$. -/
theorem analyticOnNhd_netForce (a : ℝ) (σ : Fin N → Fin N → ℝ) :
    AnalyticOnNhd ℝ (netForce a σ) (collisionFreeSet N d) :=
  fun x hx ↦ (analyticOnNhd_potentialGrad a σ x hx).neg

/-- The net force map $\mathbf{F} = -\nabla U$ is $C^\infty$ on the open collision-free domain
$(\mathbb{R}^d)^N \setminus \mathcal{C}$. -/
theorem contDiffOn_netForce (a : ℝ) (σ : Fin N → Fin N → ℝ) :
    ContDiffOn ℝ ⊤ (netForce a σ) (collisionFreeSet N d) :=
  fun x hx ↦ (analyticOnNhd_netForce a σ x hx).contDiffAt.contDiffWithinAt

end MultiAgentPotential

/-! ### 3. State-Space Dynamics, Energy, Equilibrium Set, and Coercive Collision Bounds -/

section DynamicsAndCollisionBounds

variable {N d : ℕ}

/-- Kinetic energy $E_K(\mathbf{v}) = \frac{1}{2}\sum_{i=1}^N m_i \|\mathbf{v}_i\|^2$ of the
multi-agent system. -/
def kineticEnergy (m : Fin N → ℝ) (v : Config N d) : ℝ :=
  (1 / 2) * ∑ i : Fin N, m i * ‖v i‖ ^ 2

/-- Definitional equality for `kineticEnergy`. -/
lemma kineticEnergy_def (m : Fin N → ℝ) (v : Config N d) :
    kineticEnergy m v = (1 / 2) * ∑ i : Fin N, m i * ‖v i‖ ^ 2 := rfl

/-- The kinetic energy vanishes at zero velocity. -/
@[simp, grind =]
lemma kineticEnergy_zero (m : Fin N → ℝ) : kineticEnergy m (0 : Config N d) = 0 := by
  simp [kineticEnergy]

/-- Nonnegativity of `kineticEnergy` for nonnegative masses $m_i \ge 0$. -/
lemma kineticEnergy_nonneg {m : Fin N → ℝ} (hm : ∀ i, 0 ≤ m i) (v : Config N d) :
    0 ≤ kineticEnergy m v :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hm i) (sq_nonneg _))

/-- For strictly positive masses $m_i > 0$, the kinetic energy vanishes if and only if all agent
velocities are zero. -/
@[simp, grind =]
theorem kineticEnergy_eq_zero_iff {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) {v : Config N d} :
    kineticEnergy m v = 0 ↔ v = 0 := by
  rw [kineticEnergy, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hm i).le (sq_nonneg _))]
  simp only [Finset.mem_univ, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero, forall_true_left,
    funext_iff, Pi.zero_apply]
  exact forall_congr' fun i ↦ or_iff_right (hm i).ne'

/-- Total mechanical energy $E(\mathbf{x}, \mathbf{v}) = E_K(\mathbf{v}) + U(\mathbf{x})$ on phase
space. -/
def totalEnergy (m : Fin N → ℝ) (a : ℝ) (σ : Fin N → Fin N → ℝ) (z : PhaseState N d) : ℝ :=
  kineticEnergy m z.2 + totalPotential a σ z.1

/-- Definitional equality for `totalEnergy`. -/
lemma totalEnergy_def (m : Fin N → ℝ) (a : ℝ) (σ : Fin N → Fin N → ℝ) (z : PhaseState N d) :
    totalEnergy m a σ z = kineticEnergy m z.2 + totalPotential a σ z.1 := rfl

/-- For nonnegative masses $m_i \ge 0$, the potential energy never exceeds the total energy:
$U(\mathbf{x}) \le E(\mathbf{x}, \mathbf{v})$. -/
lemma totalPotential_le_totalEnergy {m : Fin N → ℝ} (hm : ∀ i, 0 ≤ m i)
    (a : ℝ) (σ : Fin N → Fin N → ℝ) (z : PhaseState N d) :
    totalPotential a σ z.1 ≤ totalEnergy m a σ z :=
  le_add_of_nonneg_left (kineticEnergy_nonneg hm z.2)

/-- First-order state-space vector field
$\dot{\mathbf{z}} = (\mathbf{v},\, (m_i^{-1}(-c_i \mathbf{v}_i - \nabla_{\mathbf{x}_i}
U(\mathbf{x})))_{i=1}^N)$ of the damped multi-agent Lennard-Jones system. -/
def ljStateVectorField (m c : Fin N → ℝ) (a : ℝ) (σ : Fin N → Fin N → ℝ)
    (z : PhaseState N d) : PhaseState N d :=
  (z.2, fun i ↦ (m i)⁻¹ • (-c i • z.2 i - potentialGrad a σ z.1 i))

/-- Definitional equality for `ljStateVectorField`. -/
lemma ljStateVectorField_def (m c : Fin N → ℝ) (a : ℝ) (σ : Fin N → Fin N → ℝ)
    (z : PhaseState N d) :
    ljStateVectorField m c a σ z =
      (z.2, fun i ↦ (m i)⁻¹ • (-c i • z.2 i - potentialGrad a σ z.1 i)) := rfl

/-- Position component of `ljStateVectorField`. -/
@[simp, grind =]
lemma ljStateVectorField_fst (m c : Fin N → ℝ) (a : ℝ) (σ : Fin N → Fin N → ℝ)
    (z : PhaseState N d) : (ljStateVectorField m c a σ z).1 = z.2 := rfl

/-- Velocity component of `ljStateVectorField`. -/
@[simp, grind =]
lemma ljStateVectorField_snd (m c : Fin N → ℝ) (a : ℝ) (σ : Fin N → Fin N → ℝ)
    (z : PhaseState N d) (i : Fin N) :
    (ljStateVectorField m c a σ z).2 i =
      (m i)⁻¹ • (-c i • z.2 i - potentialGrad a σ z.1 i) := rfl

/-- Set of collision-free equilibrium states
$\Omega_e = \{(\mathbf{x}, \mathbf{v}) : \mathbf{x} \notin \mathcal{C},\; \mathbf{v} = 0,\;
\nabla U(\mathbf{x}) = 0\}$. -/
def equilibriumSet (a : ℝ) (σ : Fin N → Fin N → ℝ) : Set (PhaseState N d) :=
  {z | IsCollisionFreeConfig z.1 ∧ z.2 = 0 ∧ potentialGrad a σ z.1 = 0}

/-- Definitional equality for `equilibriumSet`. -/
lemma equilibriumSet_def (a : ℝ) (σ : Fin N → Fin N → ℝ) :
    equilibriumSet a σ =
      {z : PhaseState N d | IsCollisionFreeConfig z.1 ∧ z.2 = 0 ∧ potentialGrad a σ z.1 = 0} := rfl

/-- Membership characterization for `equilibriumSet`. -/
@[simp, grind =]
lemma mem_equilibriumSet_iff {a : ℝ} {σ : Fin N → Fin N → ℝ} {z : PhaseState N d} :
    z ∈ equilibriumSet a σ ↔
      IsCollisionFreeConfig z.1 ∧ z.2 = 0 ∧ potentialGrad a σ z.1 = 0 := Iff.rfl

/-- Uniform spatial translation of the position component preserves `equilibriumSet`. -/
theorem mem_equilibriumSet_translateConfig_iff (a : ℝ) (σ : Fin N → Fin N → ℝ)
    (c : AgentPos d) (z : PhaseState N d) :
    (translateConfig c z.1, z.2) ∈ equilibriumSet a σ ↔ z ∈ equilibriumSet a σ := by
  simp [equilibriumSet]

/-- The state-space vector field vanishes at every state in `equilibriumSet`. -/
theorem ljStateVectorField_eq_zero_of_mem_equilibriumSet (m c : Fin N → ℝ)
    {a : ℝ} {σ : Fin N → Fin N → ℝ} {z : PhaseState N d} (hz : z ∈ equilibriumSet a σ) :
    ljStateVectorField m c a σ z = 0 := by
  rcases hz with ⟨_, hv, hg⟩
  rw [ljStateVectorField_def, hv, hg]
  ext i : 2 <;> simp

/-- Time derivative of `kineticEnergy` along a differentiable velocity curve. -/
theorem hasDerivAt_kineticEnergy (m : Fin N → ℝ) {v : ℝ → Config N d} {a_acc : Config N d}
    {t₀ : ℝ} (hdv : ∀ i, HasDerivAt (fun t ↦ v t i) (a_acc i) t₀) :
    HasDerivAt (fun t ↦ kineticEnergy m (v t))
      (∑ i : Fin N, m i * ⟪v t₀ i, a_acc i⟫_ℝ) t₀ := by
  have hsum : HasDerivAt (fun t ↦ ∑ i : Fin N, m i * ‖v t i‖ ^ 2)
      (∑ i : Fin N, m i * (2 * ⟪v t₀ i, a_acc i⟫_ℝ)) t₀ := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hnorm : HasDerivAt (fun t ↦ ‖v t i‖ ^ 2) (2 * ⟪v t₀ i, a_acc i⟫_ℝ) t₀ := by
      have hinner := HasDerivAt.inner ℝ (hdv i) (hdv i)
      rw [real_inner_comm (v t₀ i) (a_acc i), ← two_mul] at hinner
      simpa only [real_inner_self_eq_norm_sq] using hinner
    exact hnorm.const_mul (m i)
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Energy dissipation law $\frac{dE}{dt} = -\sum_{i=1}^N c_i \|\mathbf{v}_i\|^2$ along any
collision-free trajectory of the damped multi-agent Lennard-Jones state-space system. -/
theorem hasDerivAt_totalEnergy {m c : Fin N → ℝ} (hm : ∀ i, m i ≠ 0) (a : ℝ)
    {σ : Fin N → Fin N → ℝ} (hσ : ∀ i j, σ i j = σ j i) {x v : ℝ → Config N d} {t₀ : ℝ}
    (hx : IsCollisionFreeConfig (x t₀))
    (hdx : ∀ i, HasDerivAt (fun t ↦ x t i) (v t₀ i) t₀)
    (hdv : ∀ i, HasDerivAt (fun t ↦ v t i)
      ((m i)⁻¹ • (-c i • v t₀ i - potentialGrad a σ (x t₀) i)) t₀) :
    HasDerivAt (fun t ↦ totalEnergy m a σ (x t, v t))
      (-∑ i : Fin N, c i * ‖v t₀ i‖ ^ 2) t₀ := by
  have hK := hasDerivAt_kineticEnergy m hdv
  have hU := hasDerivAt_totalPotential_comp a hσ hx hdx
  refine (hK.add hU).congr_deriv ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmi : m i ≠ 0 := hm i
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (potentialGrad a σ (x t₀) i) (v t₀ i)]
  field_simp [hmi]
  ring

/-- Concrete counterexample showing that the printed Eq. (12) state-space
dynamics with the sign-reversed force $-\sum_{j \ne i} f_{ij}\mathbf{r}_{ij}$ can strictly
increase the total mechanical energy $E = E_K + U$, contradicting the energy dissipation law
$\dot{E} \le 0$. Under the Table I parameters $m_i = 1$, $c_i = 4/5$, $a = 1$,
$\sigma_{ij} = 1$, at the collision-free two-agent state $\mathbf{x}_0 = e_0$, $\mathbf{x}_1 = 0$,
$\mathbf{v}_0 = -e_0$, $\mathbf{v}_1 = 0$, any curve solving the printed Eq. (12) ODE at $t = 0$
satisfies $\dot{E}(0) = 48 - 4/5 > 0$, and an explicit affine curve realizes this initial
velocity and acceleration. -/
theorem errata_eq15_energy_increase_counterexample :
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let c : Fin 2 → ℝ := fun _ ↦ 4 / 5
    let σ : Fin 2 → Fin 2 → ℝ := sigmaPair (fun _ : Fin 2 ↦ (1 : ℝ))
    let e0 : AgentPos 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let x : Config 2 2 := fun i ↦ if i = 0 then e0 else 0
    let v : Config 2 2 := fun i ↦ if i = 0 then -e0 else 0
    let printedVF (z : PhaseState 2 2) : PhaseState 2 2 :=
      (z.2, fun i ↦ (m i)⁻¹ • (-c i • z.2 i -
        ∑ j ∈ Finset.univ.erase i, ljPairForce 1 (σ i j) (pairDist z.1 i j) • unitDir z.1 i j))
    IsCollisionFreeConfig x ∧
      (∃ z : ℝ → PhaseState 2 2, z 0 = (x, v) ∧ HasDerivAt z (printedVF (z 0)) 0) ∧
      (∀ z : ℝ → PhaseState 2 2, z 0 = (x, v) → HasDerivAt z (printedVF (z 0)) 0 →
        HasDerivAt (fun t ↦ totalEnergy m 1 σ (z t)) (48 - 4 / 5) 0) ∧
      (0 : ℝ) < 48 - 4 / 5 := by
  intro m c σ e0 x v printedVF
  have hσ_symm : ∀ i j : Fin 2, σ i j = σ j i := fun i j ↦ sigmaPair_comm _ i j
  have hσ_val : ∀ i j : Fin 2, σ i j = 1 := fun _ _ ↦ by
    simp only [σ, sigmaPair_def]
    norm_num
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_ne : e0 ≠ 0 := by
    intro h
    have h0 := congr_arg norm h
    simp [he0_norm] at h0
  have hx_cf : IsCollisionFreeConfig x := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [x] using he0_ne
    · simpa [x] using he0_ne.symm
    · exact (hij rfl).elim
  have hx01 : x 0 - x 1 = e0 := by simp [x]
  have hdist01 : pairDist x 0 1 = 1 := by rw [pairDist_def, hx01, he0_norm]
  have hdir01 : unitDir x 0 1 = e0 := by
    rw [unitDir_def, hx01, he0_norm, inv_one, one_smul]
  have hforce01 : ljPairForce 1 1 1 = 24 := by
    rw [ljPairForce_def, ljPairDeriv_def]
    norm_num
  have hderiv01 : ljPairDeriv 1 1 1 = -24 := by
    rw [ljPairDeriv_def]
    norm_num
  have herase0 : Finset.univ.erase (0 : Fin 2) = {(1 : Fin 2)} := by decide
  have hsum0 :
      ∑ j ∈ Finset.univ.erase (0 : Fin 2),
        ljPairForce 1 (σ 0 j) (pairDist x 0 j) • unitDir x 0 j = (24 : ℝ) • e0 := by
    rw [herase0, Finset.sum_singleton, hσ_val]
    simp [hdist01, hdir01, hforce01]
  have hgrad0 : potentialGrad 1 σ x 0 = (-24 : ℝ) • e0 := by
    rw [potentialGrad_apply, herase0, Finset.sum_singleton, hσ_val]
    simp [hdist01, hdir01, hderiv01]
  have hvf0 : (printedVF (x, v)).2 0 = (4 / 5 - 24 : ℝ) • e0 := by
    have hv0 : v 0 = -e0 := rfl
    simp only [printedVF, m, c, inv_one, one_smul, hsum0, hv0]
    module
  refine ⟨hx_cf, ?_, ?_, by norm_num⟩
  · refine ⟨fun t ↦ (x + t • v, v + t • (printedVF (x, v)).2), ?_, ?_⟩
    · simp
    · simpa [printedVF] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (v, (printedVF (x, v)).2)).const_add (x, v)
  · intro z hz0 hdz
    rw [hz0] at hdz
    have hdx_pi : HasDerivAt (fun t ↦ (z t).1) v 0 :=
      (ContinuousLinearMap.fst ℝ (Config 2 2) (Config 2 2)).hasFDerivAt.comp_hasDerivAt 0 hdz
    have hdv_pi : HasDerivAt (fun t ↦ (z t).2) (printedVF (x, v)).2 0 :=
      (ContinuousLinearMap.snd ℝ (Config 2 2) (Config 2 2)).hasFDerivAt.comp_hasDerivAt 0 hdz
    have hdx : ∀ i : Fin 2, HasDerivAt (fun t ↦ (z t).1 i) (v i) 0 := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ AgentPos 2)
        i).hasFDerivAt.comp_hasDerivAt 0 hdx_pi
    have hdv : ∀ i : Fin 2, HasDerivAt (fun t ↦ (z t).2 i) ((printedVF (x, v)).2 i) 0 :=
      fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ AgentPos 2)
        i).hasFDerivAt.comp_hasDerivAt 0 hdv_pi
    have hK := hasDerivAt_kineticEnergy m hdv
    have hU := hasDerivAt_totalPotential_comp 1 hσ_symm (by simpa [hz0] using hx_cf) hdx
    refine (hK.add hU).congr_deriv ?_
    have hz10 : (z 0).1 = x := congrArg Prod.fst hz0
    have hz20 : (z 0).2 = v := congrArg Prod.snd hz0
    rw [hz10, hz20, Fin.sum_univ_two, Fin.sum_univ_two]
    have hv0 : v 0 = -e0 := rfl
    have hv1 : v 1 = 0 := by simp [v]
    rw [hv0, hv1, hvf0, hgrad0]
    simp only [inner_zero_left, inner_zero_right, mul_zero, add_zero,
      real_inner_smul_left, real_inner_smul_right, inner_neg_left, inner_neg_right,
      real_inner_self_eq_norm_sq, he0_norm]
    norm_num

/-- Global lower bound $U(\mathbf{x}) \ge -a\binom{N}{2}$ on the total Lennard-Jones potential for
$a \ge 0$. -/
theorem totalPotential_ge_neg_mul_choose {a : ℝ} (ha : 0 ≤ a)
    (σ : Fin N → Fin N → ℝ) (x : Config N d) :
    -a * (Nat.choose N 2 : ℝ) ≤ totalPotential a σ x := by
  calc -a * (Nat.choose N 2 : ℝ)
      = ∑ _p ∈ upperPairs N, (-a) := by
          rw [Finset.sum_const, card_upperPairs, nsmul_eq_mul]; ring
    _ ≤ ∑ p ∈ upperPairs N, ljPairPotential a (σ p.1 p.2) (pairDist x p.1 p.2) :=
          Finset.sum_le_sum fun p _ ↦ neg_le_ljPairPotential ha (σ p.1 p.2) (pairDist x p.1 p.2)

/-- Global lower bound $E(\mathbf{x}, \mathbf{v}) \ge -a\binom{N}{2}$ on the total mechanical
energy for $m_i \ge 0$ and $a \ge 0$. -/
theorem totalEnergy_ge_neg_mul_choose {m : Fin N → ℝ} (hm : ∀ i, 0 ≤ m i)
    {a : ℝ} (ha : 0 ≤ a) (σ : Fin N → Fin N → ℝ) (z : PhaseState N d) :
    -a * (Nat.choose N 2 : ℝ) ≤ totalEnergy m a σ z :=
  (totalPotential_ge_neg_mul_choose ha σ z.1).trans (totalPotential_le_totalEnergy hm a σ z)

/-- Nonemptiness of `upperPairs N` when $N \ge 2$. -/
lemma nonempty_upperPairs (hN : 2 ≤ N) : (upperPairs N).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), mem_upperPairs.mpr ?_⟩
  simp

/-- Minimum off-diagonal contact distance $\sigma_{\min} = \min_{i < j} \sigma_{ij}$ for
$N \ge 2$ agents. -/
def sigmaMin (hN : 2 ≤ N) (σ : Fin N → Fin N → ℝ) : ℝ :=
  (upperPairs N).inf' (nonempty_upperPairs hN) (fun p ↦ σ p.1 p.2)

/-- Definitional equality for `sigmaMin`. -/
lemma sigmaMin_def (hN : 2 ≤ N) (σ : Fin N → Fin N → ℝ) :
    sigmaMin hN σ = (upperPairs N).inf' (nonempty_upperPairs hN) (fun p ↦ σ p.1 p.2) := rfl

/-- For any symmetric contact-distance matrix $\sigma$ and distinct agents $i \ne j$,
$\sigma_{\min} \le \sigma_{ij}$. -/
lemma sigmaMin_le (hN : 2 ≤ N) {σ : Fin N → Fin N → ℝ} (hσ_symm : ∀ i j, σ i j = σ j i)
    {i j : Fin N} (hij : i ≠ j) : sigmaMin hN σ ≤ σ i j := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Finset.inf'_le (fun p : Fin N × Fin N ↦ σ p.1 p.2)
      (mem_upperPairs (p := (i, j)).mpr hlt)
  · rw [hσ_symm i j]
    exact Finset.inf'_le (fun p : Fin N × Fin N ↦ σ p.1 p.2)
      (mem_upperPairs (p := (j, i)).mpr hgt)

/-- Strict positivity of `sigmaMin` when all off-diagonal contact distances are strictly
positive. -/
lemma sigmaMin_pos (hN : 2 ≤ N) {σ : Fin N → Fin N → ℝ}
    (hσ_pos : ∀ i j, i ≠ j → 0 < σ i j) : 0 < sigmaMin hN σ := by
  rw [sigmaMin_def, Finset.lt_inf'_iff]
  intro p hp
  exact hσ_pos p.1 p.2 (ne_of_lt (mem_upperPairs.mp hp))

/-- Evaluation of `sigmaMin` on a constant contact-distance matrix. -/
@[simp] lemma sigmaMin_const (hN : 2 ≤ N) (s : ℝ) :
    sigmaMin hN (fun _ _ : Fin N ↦ s) = s := by
  refine le_antisymm ?_ ?_
  · have hmem : (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ upperPairs N := by
      simp [mem_upperPairs]
    exact Finset.inf'_le (fun _ : Fin N × Fin N ↦ s) hmem
  · rw [sigmaMin_def, Finset.le_inf'_iff]
    intro p _
    exact le_rfl

/-- Coercive lower bound on the total Lennard-Jones potential:
$U(\mathbf{x}) \ge 2a\sigma_{\min}^{12}\sum_{i<j} r_{ij}^{-12} - 2a\binom{N}{2}$ whenever
$a \ge 0$ and $0 \le \sigma_{\min} \le \sigma_{ij}$ for all $i < j$. -/
theorem totalPotential_ge_coercive {a σ_min : ℝ} (ha : 0 ≤ a) (hσ_min : 0 ≤ σ_min)
    {σ : Fin N → Fin N → ℝ} (hσ : ∀ p ∈ upperPairs N, σ_min ≤ σ p.1 p.2) (x : Config N d) :
    2 * a * σ_min ^ 12 * (∑ p ∈ upperPairs N, 1 / (pairDist x p.1 p.2) ^ 12) -
        2 * a * (Nat.choose N 2 : ℝ) ≤
      totalPotential a σ x := by
  have hsum : 2 * a * σ_min ^ 12 * (∑ p ∈ upperPairs N, 1 / (pairDist x p.1 p.2) ^ 12) -
        2 * a * (Nat.choose N 2 : ℝ) =
      ∑ p ∈ upperPairs N, (2 * a * (σ_min / pairDist x p.1 p.2) ^ 12 - 2 * a) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, card_upperPairs, nsmul_eq_mul]
    congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [div_pow]; ring
    · ring
  rw [hsum, totalPotential]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hdiv : σ_min / pairDist x p.1 p.2 ≤ σ p.1 p.2 / pairDist x p.1 p.2 :=
    div_le_div_of_nonneg_right (hσ p hp) (pairDist_nonneg x p.1 p.2)
  have hpow : (σ_min / pairDist x p.1 p.2) ^ 12 ≤ (σ p.1 p.2 / pairDist x p.1 p.2) ^ 12 :=
    pow_le_pow_left₀ (div_nonneg hσ_min (pairDist_nonneg x p.1 p.2)) hdiv 12
  have hmul : 2 * a * (σ_min / pairDist x p.1 p.2) ^ 12 - 2 * a ≤
      2 * a * (σ p.1 p.2 / pairDist x p.1 p.2) ^ 12 - 2 * a := by
    linarith [mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ 2 * a)]
  exact hmul.trans (ljPairPotential_ge_two_mul_pow_twelve_sub ha (σ p.1 p.2) (pairDist x p.1 p.2))

/-- Uniform positive pairwise distance lower bound
$r_{\min} = \left(\frac{2a\sigma_{\min}^{12}}{E_0 + 2a\binom{N}{2}}\right)^{1/12}$ guaranteed on
the energy sublevel set $E(\mathbf{x}, \mathbf{v}) \le E_0$. -/
def collisionLowerBound (N : ℕ) (a σ_min E₀ : ℝ) : ℝ :=
  ((2 * a * σ_min ^ 12) / (E₀ + 2 * a * (Nat.choose N 2 : ℝ))) ^ ((1 : ℝ) / 12)

/-- Definitional equality for `collisionLowerBound`. -/
lemma collisionLowerBound_def (N : ℕ) (a σ_min E₀ : ℝ) :
    collisionLowerBound N a σ_min E₀ =
      ((2 * a * σ_min ^ 12) / (E₀ + 2 * a * (Nat.choose N 2 : ℝ))) ^ ((1 : ℝ) / 12) := rfl

/-- For $N \ge 2$, $a > 0$, $m_i \ge 0$, and any state $\mathbf{z}$ with $E(\mathbf{z}) \le E_0$,
the denominator $E_0 + 2a\binom{N}{2}$ is strictly positive. -/
theorem add_two_mul_choose_pos_of_totalEnergy_le (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ i, 0 ≤ m i) {a : ℝ} (ha : 0 < a) (σ : Fin N → Fin N → ℝ)
    {z : PhaseState N d} {E₀ : ℝ} (hE : totalEnergy m a σ z ≤ E₀) :
    0 < E₀ + 2 * a * (Nat.choose N 2 : ℝ) := by
  have hchoose : 1 ≤ Nat.choose N 2 := by simpa using Nat.choose_le_choose 2 hN
  have hchoose_pos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hchoose
  have hlow := (totalEnergy_ge_neg_mul_choose hm ha.le σ z).trans hE
  nlinarith

/-- Strict positivity of `collisionLowerBound N a σ_min E₀` for $N \ge 2$, $a > 0$,
$\sigma_{\min} > 0$, and $E(\mathbf{z}) \le E_0$. -/
theorem collisionLowerBound_pos (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 ≤ m i)
    {a σ_min : ℝ} (ha : 0 < a) (hσ_min : 0 < σ_min) (σ : Fin N → Fin N → ℝ)
    {z : PhaseState N d} {E₀ : ℝ} (hE : totalEnergy m a σ z ≤ E₀) :
    0 < collisionLowerBound N a σ_min E₀ := by
  have hden := add_two_mul_choose_pos_of_totalEnergy_le hN hm ha σ hE
  have hnum : 0 < 2 * a * σ_min ^ 12 := mul_pos (by linarith) (pow_pos hσ_min 12)
  exact Real.rpow_pos_of_pos (div_pos hnum hden) _

/-- Any single inverse twelfth power $1 / r_{ij}^{12}$ with $i \ne j$ is bounded above by the
upper-triangular sum $\sum_{p \in \mathrm{upperPairs}\, N} 1 / r_{p_1 p_2}^{12}$. -/
theorem one_div_pairDist_pow_twelve_le_sum_upperPairs (x : Config N d)
    {i j : Fin N} (hij : i ≠ j) :
    1 / (pairDist x i j) ^ 12 ≤ ∑ p ∈ upperPairs N, 1 / (pairDist x p.1 p.2) ^ 12 := by
  have hnonneg : ∀ p ∈ upperPairs N, 0 ≤ 1 / (pairDist x p.1 p.2) ^ 12 :=
    fun p _ ↦ one_div_nonneg.mpr (pow_nonneg (pairDist_nonneg x p.1 p.2) 12)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Finset.single_le_sum (f := fun p : Fin N × Fin N ↦ 1 / (pairDist x p.1 p.2) ^ 12)
      (a := (i, j)) hnonneg (mem_upperPairs.mpr hlt)
  · rw [pairDist_comm x i j]
    exact Finset.single_le_sum (f := fun p : Fin N × Fin N ↦ 1 / (pairDist x p.1 p.2) ^ 12)
      (a := (j, i)) hnonneg (mem_upperPairs.mpr hgt)

/-- Upper bound on the sum of inverse twelfth powers of pairwise distances on the energy sublevel
set $E(\mathbf{z}) \le E_0$:
$\sum_{i<j} r_{ij}^{-12} \le (E_0 + 2a\binom{N}{2}) / (2a\sigma_{\min}^{12})$. -/
theorem sum_one_div_pairDist_pow_twelve_le {m : Fin N → ℝ} (hm : ∀ i, 0 ≤ m i)
    {a σ_min : ℝ} (ha : 0 < a) (hσ_min : 0 < σ_min) {σ : Fin N → Fin N → ℝ}
    (hσ : ∀ i j, i ≠ j → σ_min ≤ σ i j) {z : PhaseState N d} {E₀ : ℝ}
    (hE : totalEnergy m a σ z ≤ E₀) :
    ∑ p ∈ upperPairs N, 1 / (pairDist z.1 p.1 p.2) ^ 12 ≤
      (E₀ + 2 * a * (Nat.choose N 2 : ℝ)) / (2 * a * σ_min ^ 12) := by
  have hcoercive := totalPotential_ge_coercive ha.le hσ_min.le
    (fun p hp ↦ hσ p.1 p.2 (ne_of_lt (mem_upperPairs.mp hp))) z.1
  have hU : totalPotential a σ z.1 ≤ E₀ := (totalPotential_le_totalEnergy hm a σ z).trans hE
  have hdenom : 0 < 2 * a * σ_min ^ 12 := mul_pos (by linarith) (pow_pos hσ_min 12)
  rw [le_div_iff₀' hdenom]
  linarith

/-- Pairwise inverse twelfth-power upper bound
$1 / r_{ij}^{12} \le (E_0 + 2a\binom{N}{2}) / (2a\sigma_{\min}^{12})$ for all $i \ne j$ on the
energy sublevel set $E(\mathbf{z}) \le E_0$. -/
theorem one_div_pairDist_pow_twelve_le {m : Fin N → ℝ} (hm : ∀ i, 0 ≤ m i)
    {a σ_min : ℝ} (ha : 0 < a) (hσ_min : 0 < σ_min) {σ : Fin N → Fin N → ℝ}
    (hσ : ∀ i j, i ≠ j → σ_min ≤ σ i j) {z : PhaseState N d} {E₀ : ℝ}
    (hE : totalEnergy m a σ z ≤ E₀) {i j : Fin N} (hij : i ≠ j) :
    1 / (pairDist z.1 i j) ^ 12 ≤
      (E₀ + 2 * a * (Nat.choose N 2 : ℝ)) / (2 * a * σ_min ^ 12) :=
  (one_div_pairDist_pow_twelve_le_sum_upperPairs z.1 hij).trans
    (sum_one_div_pairDist_pow_twelve_le hm ha hσ_min hσ hE)

/-- Uniform pairwise collision avoidance bound: for every collision-free state $\mathbf{z}$ with
$E(\mathbf{z}) \le E_0$ and all $i \ne j$,
$r_{ij} \ge \left(\frac{2a\sigma_{\min}^{12}}{E_0 + 2a\binom{N}{2}}\right)^{1/12}$. -/
theorem collisionLowerBound_le_pairDist {m : Fin N → ℝ} (hm : ∀ i, 0 ≤ m i)
    {a σ_min : ℝ} (ha : 0 < a) (hσ_min : 0 < σ_min) {σ : Fin N → Fin N → ℝ}
    (hσ : ∀ i j, i ≠ j → σ_min ≤ σ i j) {z : PhaseState N d}
    (hx : IsCollisionFreeConfig z.1) {E₀ : ℝ} (hE : totalEnergy m a σ z ≤ E₀)
    {i j : Fin N} (hij : i ≠ j) :
    collisionLowerBound N a σ_min E₀ ≤ pairDist z.1 i j := by
  have hr : 0 < pairDist z.1 i j := hx.pairDist_pos hij
  have hr12 : 0 < (pairDist z.1 i j) ^ 12 := pow_pos hr 12
  have hnum : 0 < 2 * a * σ_min ^ 12 := mul_pos (by linarith) (pow_pos hσ_min 12)
  have hinv := one_div_pairDist_pow_twelve_le hm ha hσ_min hσ hE hij
  have hden : 0 < E₀ + 2 * a * (Nat.choose N 2 : ℝ) := by
    have hpos : 0 < (E₀ + 2 * a * (Nat.choose N 2 : ℝ)) / (2 * a * σ_min ^ 12) :=
      (one_div_pos.mpr hr12).trans_le hinv
    exact (div_pos_iff_of_pos_right hnum).mp hpos
  have hpow12 : (2 * a * σ_min ^ 12) / (E₀ + 2 * a * (Nat.choose N 2 : ℝ)) ≤
      (pairDist z.1 i j) ^ 12 := by
    rw [div_le_iff₀ hden]
    have h1 := (le_div_iff₀ hnum).mp hinv
    rw [div_mul_eq_mul_div, div_le_iff₀ hr12, one_mul] at h1
    linarith
  have hrpow := Real.rpow_le_rpow (div_pos hnum hden).le hpow12 (by positivity : (0 : ℝ) ≤ 1 / 12)
  have hrhs : ((pairDist z.1 i j) ^ (12 : ℕ)) ^ ((1 : ℝ) / 12) = pairDist z.1 i j := by
    rw [← Real.rpow_natCast (pairDist z.1 i j) 12, ← Real.rpow_mul hr.le]
    norm_num
  rw [← collisionLowerBound_def, hrhs] at hrpow
  exact hrpow

end DynamicsAndCollisionBounds

end Papers.arxiv_2605_01161

end
