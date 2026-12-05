module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Carmen Calatayud Fernandez,
   Susana N. Gomes, "Emergent structures in coupled opinion and network dynamics",
   arXiv:2602.03738 (v1), https://arxiv.org/abs/2602.03738v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coupled Opinion and Adaptive Network Dynamics: Model Setup

Formalizes Section 2 (`Model Setup`) of Nugent, Calatayud Fernández, and Gomes
(`arXiv:2602.03738v1`), introducing the coupled system of ordinary differential equations for
individuals' opinions $x_i(t) \in [-1, 1]$ and adaptive network edge weights
$w_{ij}(t) \in [0, 1]$, standing assumptions on initial conditions, interaction functions, and
weight dynamics, concrete weight dynamics (memory, logistic, and friend-of-a-friend), the root
set and interaction radius, and fundamental invariance and monotonicity lemmas.

## Main declarations

- `degree`, `minOpinion`, `maxOpinion`, `opinionDiameter`, `orderParameter`: basic network and
  opinion observables (`main.tex:47, 69, 73`).
- `IsCoupledTrajectory`: coupled ODE system (`Eqn: general dynamic network system`,
  `main.tex:78-84`).
- `StandardAssumptions`, `WeightDynamicsAssumptions`: standing assumptions (`Assumption group:
  standard`, `main.tex:55-63`; `Assumption group: weight dynamics`, `main.tex:93-100`).
- `IsMemoryWeightDynamics`, `IsLogisticWeightDynamics`, `IsFoafWeightDynamics`: concrete
  weight update rules (`eqn: memory weight dynamics`, `eqn: logistic weight dynamics`,
  `main.tex:105-117, 342`).
- `interactionRoots`, `interactionRadius`: root set and interaction radius (Definition 2.1,
  `main.tex:121-127`).
- `ReachesConsensus`, `reachesConsensus_iff_diameter_tendsto_zero`: consensus characterization
  (`main.tex:67-70`).
- `minOpinion_monotoneOn`, `maxOpinion_antitoneOn`, `memory_weight_duhamel`: invariance and
  Duhamel representation lemmas.

## Source correspondence

- `main.tex`: Section 2 (`Section: Model setup`, lines 41–128),
  Equation `Eqn: Opinion ODEs` (line 50), `Assumption group: standard` (lines 55–63),
  Equation `eqn: order parameter` (line 72), `Eqn: general dynamic network system` (lines 78–84),
  `Assumption group: weight dynamics` (lines 93–100), `eqn: memory weight dynamics` (line 106),
  `eqn: logistic weight dynamics` (line 114), Definition 2.1 (lines 121–127), and FOAF dynamics
  (line 342).

## Formalization Notes

- None in Section 2; see `README.md#formalization-notes` for discrepancies in later sections.
-/

open Filter MeasureTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2602_03738

public section

/-- Weighted out-degree $k_i = \sum_{j=1}^N w_{ij}$ of individual $i$ (`main.tex:47`). -/
@[expose] noncomputable def degree {N : ℕ} (w : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  w.outWeight i

theorem degree_def {N : ℕ} (w : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    degree w i = w.outWeight i := rfl

@[simp]
theorem degree_eq_sum {N : ℕ} (w : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    degree w i = ∑ j : Fin N, w i j :=
  Matrix.outWeight_def w i

/-- Minimum opinion $\min_{1 \le i \le N} x_i$ in a nonempty population. -/
@[expose] noncomputable def minOpinion {N : ℕ} [NeZero N] (x : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty x

/-- Maximum opinion $\max_{1 \le i \le N} x_i$ in a nonempty population. -/
@[expose] noncomputable def maxOpinion {N : ℕ} [NeZero N] (x : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

theorem minOpinion_def {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    minOpinion x = Finset.univ.inf' Finset.univ_nonempty x := rfl

theorem maxOpinion_def {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    maxOpinion x = Finset.univ.sup' Finset.univ_nonempty x := rfl

theorem minOpinion_le {N : ℕ} [NeZero N] (x : Fin N → ℝ) (i : Fin N) :
    minOpinion x ≤ x i :=
  Finset.inf'_le x (Finset.mem_univ i)

theorem le_maxOpinion {N : ℕ} [NeZero N] (x : Fin N → ℝ) (i : Fin N) :
    x i ≤ maxOpinion x :=
  Finset.le_sup' x (Finset.mem_univ i)

theorem minOpinion_le_maxOpinion {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    minOpinion x ≤ maxOpinion x :=
  (minOpinion_le x 0).trans (le_maxOpinion x 0)

theorem exists_minOpinion {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    ∃ i : Fin N, x i = minOpinion x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  exact ⟨i, hi.symm⟩

theorem exists_maxOpinion {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    ∃ i : Fin N, x i = maxOpinion x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  exact ⟨i, hi.symm⟩

/-- Opinion diameter $D(x) = \max_{i,j} |x_j - x_i| = \max_i x_i - \min_i x_i$ (`main.tex:69`). -/
@[expose] noncomputable def opinionDiameter {N : ℕ} [NeZero N] (x : Fin N → ℝ) : ℝ :=
  maxOpinion x - minOpinion x

theorem opinionDiameter_def {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    opinionDiameter x = maxOpinion x - minOpinion x := rfl

theorem opinionDiameter_nonneg {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    0 ≤ opinionDiameter x :=
  sub_nonneg.mpr (minOpinion_le_maxOpinion x)

theorem abs_sub_le_opinionDiameter {N : ℕ} [NeZero N] (x : Fin N → ℝ) (i j : Fin N) :
    |x j - x i| ≤ opinionDiameter x := by
  rw [opinionDiameter_def, abs_le]
  exact ⟨by linarith [le_maxOpinion x i, minOpinion_le x j],
    by linarith [le_maxOpinion x j, minOpinion_le x i]⟩

theorem opinionDiameter_eq_zero_iff {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    opinionDiameter x = 0 ↔ ∀ i j : Fin N, x i = x j := by
  rw [opinionDiameter_def, sub_eq_zero]
  constructor
  · intro h i j
    linarith [minOpinion_le x i, le_maxOpinion x i, minOpinion_le x j, le_maxOpinion x j]
  · intro h
    obtain ⟨i, hi⟩ := exists_maxOpinion x
    obtain ⟨j, hj⟩ := exists_minOpinion x
    rw [← hi, ← hj, h i j]

/-- Order parameter $Q = \frac{1}{N^2 M_\phi} \sum_{i,j=1}^N \phi(x_j - x_i)$
(`eqn: order parameter`, `main.tex:73`), where $M_\phi = \sup_{r \in [-2,2]} \phi(r)$. -/
@[expose] noncomputable def orderParameter (N : ℕ) (φ : ℝ → ℝ) (x : Fin N → ℝ) : ℝ :=
  let mPhi := sSup (φ '' Set.Icc (-2 : ℝ) 2)
  (1 / ((N : ℝ) ^ 2 * mPhi)) * ∑ i : Fin N, ∑ j : Fin N, φ (x j - x i)

theorem orderParameter_def (N : ℕ) (φ : ℝ → ℝ) (x : Fin N → ℝ) :
    orderParameter N φ x =
      (1 / ((N : ℝ) ^ 2 * sSup (φ '' Set.Icc (-2 : ℝ) 2))) *
        ∑ i : Fin N, ∑ j : Fin N, φ (x j - x i) := rfl

/-- Hypercube $[0, 1]^{N \times N}$ of valid network edge-weight matrices (`main.tex:89-90`). -/
@[expose] def weightBox (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {w | ∀ i j, w i j ∈ Set.Icc (0 : ℝ) 1}

@[simp]
theorem mem_weightBox_iff {N : ℕ} {w : Matrix (Fin N) (Fin N) ℝ} :
    w ∈ weightBox N ↔ ∀ i j, w i j ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Boundary face $\mathcal{W}_{ij}^0 = \{w \in [0, 1]^{N \times N} : w_{ij} = 0\}$
(`main.tex:89`). -/
@[expose] def weightZeroSet (N : ℕ) (i j : Fin N) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {w ∈ weightBox N | w i j = 0}

/-- Boundary face $\mathcal{W}_{ij}^1 = \{w \in [0, 1]^{N \times N} : w_{ij} = 1\}$
(`main.tex:90`). -/
@[expose] def weightOneSet (N : ℕ) (i j : Fin N) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {w ∈ weightBox N | w i j = 1}

@[simp]
theorem mem_weightZeroSet_iff {N : ℕ} {i j : Fin N} {w : Matrix (Fin N) (Fin N) ℝ} :
    w ∈ weightZeroSet N i j ↔ w ∈ weightBox N ∧ w i j = 0 := Iff.rfl

@[simp]
theorem mem_weightOneSet_iff {N : ℕ} {i j : Fin N} {w : Matrix (Fin N) (Fin N) ℝ} :
    w ∈ weightOneSet N i j ↔ w ∈ weightBox N ∧ w i j = 1 := Iff.rfl

/-- Entrywise $\ell^1$ distance $\sum_{i,j} |w_{1,ij} - w_{2,ij}|$ between two $N \times N$
matrices. -/
@[expose] noncomputable def matrixDist {N : ℕ} (w₁ w₂ : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, |w₁ i j - w₂ i j|

theorem matrixDist_def {N : ℕ} (w₁ w₂ : Matrix (Fin N) (Fin N) ℝ) :
    matrixDist w₁ w₂ = ∑ i : Fin N, ∑ j : Fin N, |w₁ i j - w₂ i j| := rfl

theorem matrixDist_nonneg {N : ℕ} (w₁ w₂ : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ matrixDist w₁ w₂ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_entry_sub_le_matrixDist {N : ℕ} (w₁ w₂ : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    |w₁ i j - w₂ i j| ≤ matrixDist w₁ w₂ := by
  unfold matrixDist
  have h1 : |w₁ i j - w₂ i j| ≤ ∑ b : Fin N, |w₁ i b - w₂ i b| :=
    Finset.single_le_sum (fun b _ => abs_nonneg (w₁ i b - w₂ i b)) (Finset.mem_univ j)
  have h2 : ∑ b : Fin N, |w₁ i b - w₂ i b| ≤ ∑ a : Fin N, ∑ b : Fin N, |w₁ a b - w₂ a b| :=
    Finset.single_le_sum (f := fun a => ∑ b : Fin N, |w₁ a b - w₂ a b|) (s := Finset.univ)
      (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ i)
  exact h1.trans h2

theorem degree_ge_one {N : ℕ} {w : Matrix (Fin N) (Fin N) ℝ}
    (hw : w ∈ weightBox N) (hdiag : ∀ i, w i i = 1) (i : Fin N) :
    1 ≤ degree w i := by
  rw [degree_eq_sum]
  calc (1 : ℝ) = w i i := (hdiag i).symm
    _ ≤ ∑ j : Fin N, w i j :=
      Finset.single_le_sum (fun j _ => (hw i j).1) (Finset.mem_univ i)

theorem degree_pos {N : ℕ} {w : Matrix (Fin N) (Fin N) ℝ}
    (hw : w ∈ weightBox N) (hdiag : ∀ i, w i i = 1) (i : Fin N) :
    0 < degree w i :=
  lt_of_lt_of_le zero_lt_one (degree_ge_one hw hdiag i)

theorem degree_le_card {N : ℕ} {w : Matrix (Fin N) (Fin N) ℝ}
    (hw : w ∈ weightBox N) (i : Fin N) :
    degree w i ≤ (N : ℝ) := by
  rw [degree_eq_sum]
  calc ∑ j : Fin N, w i j ≤ ∑ _j : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => (hw i j).2
    _ = (N : ℝ) := by simp

/-- Coupled opinion and network ODE trajectory on $[0, \infty)$
(`Eqn: general dynamic network system`, `main.tex:78-84`). -/
structure IsCoupledTrajectory (N : ℕ) (φ : ℝ → ℝ)
    (fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (x : ℝ → Fin N → ℝ) (w : ℝ → Matrix (Fin N) (Fin N) ℝ) : Prop where
  opinion_mem_Icc : ∀ t ≥ 0, ∀ i, x t i ∈ Set.Icc (-1 : ℝ) 1
  weight_mem_box : ∀ t ≥ 0, w t ∈ weightBox N
  diag_eq_one : ∀ t ≥ 0, ∀ i, w t i i = 1
  hasDerivAt_opinion : ∀ t ≥ 0, ∀ i,
    HasDerivAt (fun s => x s i)
      ((1 / degree (w t) i) *
        ∑ j ∈ Finset.univ.erase i, w t i j * φ (x t j - x t i) * (x t j - x t i)) t
  hasDerivAt_weight : ∀ t ≥ 0, ∀ i j, i ≠ j →
    HasDerivAt (fun s => w s i j)
      (φ (x t j - x t i) * fPlus (w t) i j - (1 - φ (x t j - x t i)) * fMinus (w t) i j) t
  hasDerivAt_diag : ∀ t ≥ 0, ∀ i, HasDerivAt (fun s => w s i i) 0 t

theorem IsCoupledTrajectory.hasDerivAt_opinion_sum_univ {N : ℕ} {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    HasDerivAt (fun s => x s i)
      ((1 / degree (w t) i) *
        ∑ j : Fin N, w t i j * φ (x t j - x t i) * (x t j - x t i)) t := by
  have h := htraj.hasDerivAt_opinion t ht i
  have hsum : ∑ j ∈ Finset.univ.erase i, w t i j * φ (x t j - x t i) * (x t j - x t i) =
      ∑ j : Fin N, w t i j * φ (x t j - x t i) * (x t j - x t i) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp
  rwa [hsum] at h

theorem IsCoupledTrajectory.opinion_diff_mem_Icc {N : ℕ} {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w) {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    x t j - x t i ∈ Set.Icc (-2 : ℝ) 2 := by
  have hi := htraj.opinion_mem_Icc t ht i
  have hj := htraj.opinion_mem_Icc t ht j
  exact ⟨by linarith [hi.2, hj.1], by linarith [hi.1, hj.2]⟩

theorem IsCoupledTrajectory.continuousOn_opinion {N : ℕ} {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w) (i : Fin N) :
    ContinuousOn (fun s => x s i) (Set.Ici 0) :=
  fun t ht => (htraj.hasDerivAt_opinion t ht i).continuousAt.continuousWithinAt

theorem IsCoupledTrajectory.continuousOn_weight {N : ℕ} {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w) (i j : Fin N) :
    ContinuousOn (fun s => w s i j) (Set.Ici 0) := by
  intro t ht
  by_cases hij : i = j
  · subst hij
    exact (htraj.hasDerivAt_diag t ht i).continuousAt.continuousWithinAt
  · exact (htraj.hasDerivAt_weight t ht i j hij).continuousAt.continuousWithinAt

/-- Standing assumptions on $\phi$, initial opinions $x(0)$, and initial network $w(0)$
(`Assumption group: standard`, `main.tex:55-63`). -/
structure StandardAssumptions (N : ℕ) (φ : ℝ → ℝ)
    (x₀ : Fin N → ℝ) (w₀ : Matrix (Fin N) (Fin N) ℝ) : Prop where
  phi_lipschitz : ∃ Lφ : NNReal, LipschitzOnWith Lφ φ (Set.Icc (-2 : ℝ) 2)
  phi_range : ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r ∈ Set.Icc (0 : ℝ) 1
  phi_symm : ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ (-r) = φ r
  phi_zero_pos : 0 < φ 0
  x₀_mem_Icc : ∀ i, x₀ i ∈ Set.Icc (-1 : ℝ) 1
  x₀_monotone : Monotone x₀
  w₀_mem_box : w₀ ∈ weightBox N
  w₀_diag_one : ∀ i, w₀ i i = 1
  w₀_stronglyConnected : w₀.IsStronglyConnected

/-- Standing assumptions on edge-growth and edge-removal functions $f^+, f^-$
(`Assumption group: weight dynamics`, `main.tex:93-100`). -/
structure WeightDynamicsAssumptions (N : ℕ)
    (fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ) : Prop where
  nonneg : ∀ w ∈ weightBox N, ∀ i j, 0 ≤ fPlus w i j ∧ 0 ≤ fMinus w i j
  lipschitz : ∃ LPlus LMinus : ℝ, 0 ≤ LPlus ∧ 0 ≤ LMinus ∧
    (∀ w₁ ∈ weightBox N, ∀ w₂ ∈ weightBox N, ∀ i j,
      |fPlus w₁ i j - fPlus w₂ i j| ≤ LPlus * matrixDist w₁ w₂) ∧
    (∀ w₁ ∈ weightBox N, ∀ w₂ ∈ weightBox N, ∀ i j,
      |fMinus w₁ i j - fMinus w₂ i j| ≤ LMinus * matrixDist w₁ w₂)
  vanish_one : ∀ w ∈ weightBox N, ∀ i j, w i j = 1 → fPlus w i j = 0
  vanish_zero : ∀ w ∈ weightBox N, ∀ i j, w i j = 0 → fMinus w i j = 0

/-- Edge-growth term $f^+(w)_{ij} = 1 - w_{ij}$ for memory weight dynamics (`main.tex:104`). -/
@[expose] def memoryFPlus (N : ℕ) (w : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => 1 - w i j

/-- Edge-removal term $f^-(w)_{ij} = w_{ij}$ for memory weight dynamics (`main.tex:104`). -/
@[expose] def memoryFMinus (N : ℕ) (w : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  w

@[simp]
theorem memoryFPlus_apply (N : ℕ) (w : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    memoryFPlus N w i j = 1 - w i j := rfl

@[simp]
theorem memoryFMinus_apply (N : ℕ) (w : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    memoryFMinus N w i j = w i j := rfl

/-- Predicate that `(x, w)` evolves under memory weight dynamics
$\dot{w}_{ij} = \phi(x_j - x_i) - w_{ij}$ (`eqn: memory weight dynamics`, `main.tex:106-109`). -/
def IsMemoryWeightDynamics (N : ℕ) (φ : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) (w : ℝ → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  IsCoupledTrajectory N φ (memoryFPlus N) (memoryFMinus N) x w

@[simp]
theorem isMemoryWeightDynamics_iff {N : ℕ} {φ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ} :
    IsMemoryWeightDynamics N φ x w ↔
      IsCoupledTrajectory N φ (memoryFPlus N) (memoryFMinus N) x w :=
  Iff.rfl

theorem weightDynamicsAssumptions_memory (N : ℕ) :
    WeightDynamicsAssumptions N (memoryFPlus N) (memoryFMinus N) where
  nonneg _ hw i j := ⟨sub_nonneg.mpr (hw i j).2, (hw i j).1⟩
  lipschitz := by
    refine ⟨1, 1, zero_le_one, zero_le_one, ?_, ?_⟩
    · intro w₁ _ w₂ _ i j
      simp only [memoryFPlus_apply, sub_sub_sub_cancel_left, abs_sub_comm, one_mul]
      exact abs_entry_sub_le_matrixDist w₁ w₂ i j
    · intro w₁ _ w₂ _ i j
      simp only [memoryFMinus_apply, one_mul]
      exact abs_entry_sub_le_matrixDist w₁ w₂ i j
  vanish_one _ _ i j h := sub_eq_zero.mpr h.symm
  vanish_zero _ _ _ _ h := h

/-- Edge-growth and removal term $f^+(w)_{ij} = f^-(w)_{ij} = w_{ij}(1 - w_{ij})$ for logistic
weight dynamics (`main.tex:112`). -/
@[expose] def logisticF (N : ℕ) (w : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => w i j * (1 - w i j)

@[simp]
theorem logisticF_apply (N : ℕ) (w : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    logisticF N w i j = w i j * (1 - w i j) := rfl

/-- Predicate that `(x, w)` evolves under logistic weight dynamics
$\dot{w}_{ij} = w_{ij}(1 - w_{ij})(2\phi(x_j - x_i) - 1)$
(`eqn: logistic weight dynamics`, `main.tex:114-117`). -/
def IsLogisticWeightDynamics (N : ℕ) (φ : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) (w : ℝ → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  IsCoupledTrajectory N φ (logisticF N) (logisticF N) x w

@[simp]
theorem isLogisticWeightDynamics_iff {N : ℕ} {φ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ} :
    IsLogisticWeightDynamics N φ x w ↔
      IsCoupledTrajectory N φ (logisticF N) (logisticF N) x w :=
  Iff.rfl

theorem weightDynamicsAssumptions_logistic (N : ℕ) :
    WeightDynamicsAssumptions N (logisticF N) (logisticF N) where
  nonneg _ hw i j := by
    have h := mul_nonneg (hw i j).1 (sub_nonneg.mpr (hw i j).2)
    exact ⟨h, h⟩
  lipschitz := by
    have hlip : ∀ w₁ ∈ weightBox N, ∀ w₂ ∈ weightBox N, ∀ i j,
        |logisticF N w₁ i j - logisticF N w₂ i j| ≤ 1 * matrixDist w₁ w₂ := by
      intro w₁ hw₁ w₂ hw₂ i j
      simp only [logisticF_apply, one_mul]
      have hdiff : w₁ i j * (1 - w₁ i j) - w₂ i j * (1 - w₂ i j) =
          (1 - w₁ i j - w₂ i j) * (w₁ i j - w₂ i j) := by ring
      have hbnd : |1 - w₁ i j - w₂ i j| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [(hw₁ i j).1, (hw₁ i j).2, (hw₂ i j).1, (hw₂ i j).2]
      calc |w₁ i j * (1 - w₁ i j) - w₂ i j * (1 - w₂ i j)|
          = |1 - w₁ i j - w₂ i j| * |w₁ i j - w₂ i j| := by rw [hdiff, abs_mul]
        _ ≤ 1 * |w₁ i j - w₂ i j| := mul_le_mul_of_nonneg_right hbnd (abs_nonneg _)
        _ = |w₁ i j - w₂ i j| := one_mul _
        _ ≤ matrixDist w₁ w₂ := abs_entry_sub_le_matrixDist w₁ w₂ i j
    exact ⟨1, 1, zero_le_one, zero_le_one, hlip, hlip⟩
  vanish_one _ _ i j h := by simp [h]
  vanish_zero _ _ i j h := by simp [h]

/-- Edge-growth term $f^+(w)_{ij} = (w_{ij} + N^{-1}(w^2)_{ij})(1 - w_{ij})$ for
Friend-Of-A-Friend (FOAF) weight dynamics (`main.tex:342`). -/
@[expose] noncomputable def foafFPlus (N : ℕ) (w : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => (w i j + (N : ℝ)⁻¹ * (w * w) i j) * (1 - w i j)

@[simp]
theorem foafFPlus_apply (N : ℕ) (w : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    foafFPlus N w i j = (w i j + (N : ℝ)⁻¹ * (w * w) i j) * (1 - w i j) := rfl

/-- Predicate that `(x, w)` evolves under Friend-Of-A-Friend (FOAF) weight dynamics
(`main.tex:342`). -/
def IsFoafWeightDynamics (N : ℕ) (φ : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) (w : ℝ → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  IsCoupledTrajectory N φ (foafFPlus N) (memoryFMinus N) x w

@[simp]
theorem isFoafWeightDynamics_iff {N : ℕ} {φ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ} :
    IsFoafWeightDynamics N φ x w ↔
      IsCoupledTrajectory N φ (foafFPlus N) (memoryFMinus N) x w :=
  Iff.rfl

theorem weightDynamicsAssumptions_foaf (N : ℕ) :
    WeightDynamicsAssumptions N (foafFPlus N) (memoryFMinus N) where
  nonneg w hw i j := by
    refine ⟨?_, (hw i j).1⟩
    have hsq : 0 ≤ (w * w) i j := by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hw i k).1 (hw k j).1
    exact mul_nonneg (add_nonneg (hw i j).1 (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) hsq))
      (sub_nonneg.mpr (hw i j).2)
  lipschitz := by
    refine ⟨5, 1, by norm_num, zero_le_one, ?_, ?_⟩
    · intro w₁ hw₁ w₂ hw₂ i j
      simp only [foafFPlus_apply]
      set d := matrixDist w₁ w₂
      have hd_nn : 0 ≤ d := matrixDist_nonneg w₁ w₂
      have hd : ∀ a b, |w₁ a b - w₂ a b| ≤ d := fun a b =>
        abs_entry_sub_le_matrixDist w₁ w₂ a b
      have hsq1 : (w₁ * w₁) i j ∈ Set.Icc (0 : ℝ) (N : ℝ) := by
        rw [Matrix.mul_apply]
        refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (hw₁ i k).1 (hw₁ k j).1, ?_⟩
        calc ∑ k : Fin N, w₁ i k * w₁ k j ≤ ∑ _k : Fin N, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ =>
                calc w₁ i k * w₁ k j ≤ 1 * 1 :=
                      mul_le_mul (hw₁ i k).2 (hw₁ k j).2 (hw₁ k j).1 zero_le_one
                  _ = 1 := one_mul 1
          _ = (N : ℝ) := by simp
      have hsq_diff : |(w₁ * w₁) i j - (w₂ * w₂) i j| ≤ 2 * (N : ℝ) * d := by
        rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
        calc |∑ k : Fin N, (w₁ i k * w₁ k j - w₂ i k * w₂ k j)|
            ≤ ∑ k : Fin N, |w₁ i k * w₁ k j - w₂ i k * w₂ k j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin N, 2 * d := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hsplit : w₁ i k * w₁ k j - w₂ i k * w₂ k j =
                  (w₁ i k - w₂ i k) * w₁ k j + w₂ i k * (w₁ k j - w₂ k j) := by ring
              rw [hsplit]
              calc |(w₁ i k - w₂ i k) * w₁ k j + w₂ i k * (w₁ k j - w₂ k j)|
                  ≤ |(w₁ i k - w₂ i k) * w₁ k j| + |w₂ i k * (w₁ k j - w₂ k j)| := abs_add_le _ _
                _ = |w₁ i k - w₂ i k| * |w₁ k j| + |w₂ i k| * |w₁ k j - w₂ k j| := by
                    rw [abs_mul, abs_mul]
                _ ≤ d * 1 + 1 * d := by
                    gcongr
                    · exact hd i k
                    · rw [abs_of_nonneg (hw₁ k j).1]; exact (hw₁ k j).2
                    · rw [abs_of_nonneg (hw₂ i k).1]; exact (hw₂ i k).2
                    · exact hd k j
                _ = 2 * d := by ring
          _ = (N : ℝ) * (2 * d) := by simp
          _ = 2 * (N : ℝ) * d := by ring
      have hinv_nn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
      have ha1 : |w₁ i j + (N : ℝ)⁻¹ * (w₁ * w₁) i j| ≤ 2 := by
        have hnonneg : 0 ≤ w₁ i j + (N : ℝ)⁻¹ * (w₁ * w₁) i j :=
          add_nonneg (hw₁ i j).1 (mul_nonneg hinv_nn hsq1.1)
        rw [abs_of_nonneg hnonneg]
        by_cases hN : N = 0
        · subst hN; simp; linarith [(hw₁ i j).2]
        · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
          have hinv : (N : ℝ)⁻¹ * (w₁ * w₁) i j ≤ 1 := by
            rw [inv_mul_le_iff₀ hNpos]; linarith [hsq1.2]
          linarith [(hw₁ i j).2]
      have ha_diff : |(w₁ i j + (N : ℝ)⁻¹ * (w₁ * w₁) i j) -
          (w₂ i j + (N : ℝ)⁻¹ * (w₂ * w₂) i j)| ≤ 3 * d := by
        have hrew : (w₁ i j + (N : ℝ)⁻¹ * (w₁ * w₁) i j) -
            (w₂ i j + (N : ℝ)⁻¹ * (w₂ * w₂) i j) =
            (w₁ i j - w₂ i j) + (N : ℝ)⁻¹ * ((w₁ * w₁) i j - (w₂ * w₂) i j) := by ring
        rw [hrew]
        calc |(w₁ i j - w₂ i j) + (N : ℝ)⁻¹ * ((w₁ * w₁) i j - (w₂ * w₂) i j)|
            ≤ |w₁ i j - w₂ i j| + |(N : ℝ)⁻¹ * ((w₁ * w₁) i j - (w₂ * w₂) i j)| := abs_add_le _ _
          _ = |w₁ i j - w₂ i j| + (N : ℝ)⁻¹ * |(w₁ * w₁) i j - (w₂ * w₂) i j| := by
              rw [abs_mul, abs_of_nonneg hinv_nn]
          _ ≤ d + 2 * d := by
              refine add_le_add (hd i j) ?_
              by_cases hN : N = 0
              · subst hN; simp [hd_nn]
              · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
                calc (N : ℝ)⁻¹ * |(w₁ * w₁) i j - (w₂ * w₂) i j|
                    ≤ (N : ℝ)⁻¹ * (2 * (N : ℝ) * d) :=
                      mul_le_mul_of_nonneg_left hsq_diff hinv_nn
                  _ = 2 * d := by field_simp [ne_of_gt hNpos]
          _ = 3 * d := by ring
      set A₁ := w₁ i j + (N : ℝ)⁻¹ * (w₁ * w₁) i j
      set A₂ := w₂ i j + (N : ℝ)⁻¹ * (w₂ * w₂) i j
      have hdecomp : A₁ * (1 - w₁ i j) - A₂ * (1 - w₂ i j) =
          (A₁ - A₂) * (1 - w₂ i j) - A₁ * (w₁ i j - w₂ i j) := by ring
      rw [hdecomp]
      calc |(A₁ - A₂) * (1 - w₂ i j) - A₁ * (w₁ i j - w₂ i j)|
          ≤ |(A₁ - A₂) * (1 - w₂ i j)| + |A₁ * (w₁ i j - w₂ i j)| := abs_sub _ _
        _ = |A₁ - A₂| * |1 - w₂ i j| + |A₁| * |w₁ i j - w₂ i j| := by rw [abs_mul, abs_mul]
        _ ≤ (3 * d) * 1 + 2 * d := by
            have h1w : |1 - w₂ i j| ≤ 1 := by
              rw [abs_of_nonneg (sub_nonneg.mpr (hw₂ i j).2)]
              linarith [(hw₂ i j).1]
            gcongr
            exact hd i j
        _ = 5 * d := by ring
    · intro w₁ _ w₂ _ i j
      simp only [memoryFMinus_apply, one_mul]
      exact abs_entry_sub_le_matrixDist w₁ w₂ i j
  vanish_one _ _ i j h := by simp [h]
  vanish_zero _ _ _ _ h := h

/-- Root set $\mathcal{R}_\phi = \{r \in [0, 2] : \phi(|r|) = 0\}$ of an interaction function
(Definition 2.1, `main.tex:124`). -/
def interactionRoots (φ : ℝ → ℝ) : Set ℝ :=
  {r ∈ Set.Icc (0 : ℝ) 2 | φ |r| = 0}

theorem interactionRoots_def (φ : ℝ → ℝ) :
    interactionRoots φ = {r ∈ Set.Icc (0 : ℝ) 2 | φ |r| = 0} := by
  rfl

@[simp]
theorem mem_interactionRoots_iff {φ : ℝ → ℝ} {r : ℝ} :
    r ∈ interactionRoots φ ↔ r ∈ Set.Icc (0 : ℝ) 2 ∧ φ |r| = 0 := by
  rfl

/-- Interaction radius $R(\phi)$: equals $2$ if $\mathcal{R}_\phi = \emptyset$, and
$\inf \mathcal{R}_\phi$ otherwise (Definition 2.1, `main.tex:126`). -/
noncomputable def interactionRadius (φ : ℝ → ℝ) : ℝ :=
  by
    classical
    exact if (interactionRoots φ).Nonempty then sInf (interactionRoots φ) else 2

theorem interactionRadius_eq_sInf {φ : ℝ → ℝ} (h : (interactionRoots φ).Nonempty) :
    interactionRadius φ = sInf (interactionRoots φ) := by
  classical
  dsimp [interactionRadius]
  split_ifs
  rfl

theorem interactionRadius_eq_two {φ : ℝ → ℝ} (h : ¬ (interactionRoots φ).Nonempty) :
    interactionRadius φ = 2 := by
  classical
  dsimp [interactionRadius]
  split_ifs
  rfl

/-- Convergence to consensus: there exists $x^* \in [-1, 1]$ such that $x_i(t) \to x^*$ for all
$i$ (`main.tex:67-70`). -/
def ReachesConsensus {N : ℕ} (x : ℝ → Fin N → ℝ) : Prop :=
  ∃ xStar ∈ Set.Icc (-1 : ℝ) 1, ∀ i : Fin N, Tendsto (fun t => x t i) atTop (𝓝 xStar)

theorem reachesConsensus_iff {N : ℕ} {x : ℝ → Fin N → ℝ} :
    ReachesConsensus x ↔
      ∃ xStar ∈ Set.Icc (-1 : ℝ) 1, ∀ i : Fin N, Tendsto (fun t => x t i) atTop (𝓝 xStar) :=
  Iff.rfl

/-- Under non-negative interactions, the maximum opinion $t \mapsto \max_i x_i(t)$ is
non-increasing on $[0, \infty)$. -/
theorem maxOpinion_antitoneOn {N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hφ_nonneg : ∀ r ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ φ r) :
    AntitoneOn (fun t => maxOpinion (x t)) (Set.Ici 0) := by
  intro a ha b hb hab
  have hcont_max : ContinuousOn (fun t => maxOpinion (x t)) (Set.Ici 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Set.Ici (0 : ℝ)).domRestrict (fun t => maxOpinion (x t)) =
        fun t : Set.Ici (0 : ℝ) => Finset.univ.sup' Finset.univ_nonempty (fun i => x t.1 i) := by
      ext t; rfl
    rw [heq]
    refine Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => ?_
    exact continuousOn_iff_continuous_domRestrict.mp (htraj.continuousOn_opinion i)
  have hcont : ContinuousOn (fun t => maxOpinion (x t)) (Set.Icc a b) :=
    hcont_max.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha))
  have hliminf : ∀ t ∈ Set.Ico a b, ∀ r : ℝ, (0 : ℝ) < r →
      ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (maxOpinion (x z) - maxOpinion (x t)) < r := by
    intro t ht r hr
    have ht0 : 0 ≤ t := le_trans ha ht.1
    obtain ⟨u, _, hu_gt, hu_tendsto⟩ := exists_seq_strictAnti_tendsto t
    have h_all : ∀ k : ℕ, ∃ i : Fin N, maxOpinion (x (u k)) = x (u k) i := fun k =>
      let ⟨i, hi⟩ := exists_maxOpinion (x (u k)); ⟨i, hi.symm⟩
    choose idx hidx using h_all
    obtain ⟨i₀, hi₀⟩ := Finite.exists_infinite_fiber idx
    have hfreq_idx : ∃ᶠ k in atTop, idx k = i₀ :=
      Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hi₀)
    have hu_nhds : Tendsto u atTop (𝓝[>] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
        (Eventually.of_forall hu_gt)
    have hmax_tendsto : Tendsto (fun k => maxOpinion (x (u k))) atTop (𝓝 (maxOpinion (x t))) :=
      (hcont_max.continuousWithinAt ht0).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
          (Eventually.of_forall fun k => le_trans ht0 (le_of_lt (hu_gt k))))
    have hi₀_tendsto : Tendsto (fun k => x (u k) i₀) atTop (𝓝 (x t i₀)) :=
      (htraj.hasDerivAt_opinion t ht0 i₀).continuousAt.tendsto.comp hu_tendsto
    have hi₀_max : x t i₀ = maxOpinion (x t) := by
      refine tendsto_nhds_unique_of_frequently_eq hi₀_tendsto hmax_tendsto ?_
      exact hfreq_idx.mono fun k hk => by rw [hidx k, hk]
    set d₀ := (1 / degree (w t) i₀) *
      ∑ j ∈ Finset.univ.erase i₀, w t i₀ j * φ (x t j - x t i₀) * (x t j - x t i₀)
    have hd₀_nonpos : d₀ ≤ 0 := by
      have hdeg : 0 < degree (w t) i₀ :=
        degree_pos (htraj.weight_mem_box t ht0) (htraj.diag_eq_one t ht0) i₀
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
      refine Finset.sum_nonpos fun j _ => ?_
      have hw_nn : 0 ≤ w t i₀ j := (htraj.weight_mem_box t ht0 i₀ j).1
      have hφ_nn : 0 ≤ φ (x t j - x t i₀) := hφ_nonneg _ (htraj.opinion_diff_mem_Icc ht0 i₀ j)
      have hdiff_np : x t j - x t i₀ ≤ 0 := by linarith [le_maxOpinion (x t) j, hi₀_max]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw_nn hφ_nn) hdiff_np
    have hslopes : Tendsto (fun k => (u k - t)⁻¹ * (x (u k) i₀ - x t i₀)) atTop (𝓝 d₀) := by
      have hslope := (htraj.hasDerivAt_opinion t ht0 i₀).tendsto_slope_zero
      have hcomp : Tendsto (fun k => (u k - t)⁻¹ • (x (t + (u k - t)) i₀ - x t i₀))
          atTop (𝓝 d₀) :=
        hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          (fun k => u k - t)
          (by simpa using hu_tendsto.sub_const t)
          (Eventually.of_forall fun k => ne_of_gt (sub_pos.mpr (hu_gt k))))
      simpa [smul_eq_mul, add_sub_cancel] using hcomp
    have hev_lt : ∀ᶠ k in atTop, (u k - t)⁻¹ * (x (u k) i₀ - x t i₀) < r :=
      hslopes.eventually (Iio_mem_nhds (lt_of_le_of_lt hd₀_nonpos hr))
    have hfreq_u : ∃ᶠ k in atTop,
        (u k - t)⁻¹ * (maxOpinion (x (u k)) - maxOpinion (x t)) < r := by
      refine (hfreq_idx.and_eventually hev_lt).mono fun k ⟨hk, hlt⟩ => ?_
      rw [hidx k, hk, ← hi₀_max]
      exact hlt
    exact hu_nhds.frequently hfreq_u
  have hgron := le_gronwallBound_of_liminf_deriv_right_le (K := 0) (ε := 0) hcont hliminf le_rfl
    (fun t _ => by simp only [zero_mul, add_zero, le_rfl]) b ⟨hab, le_rfl⟩
  have hzero : gronwallBound (maxOpinion (x a)) 0 0 (b - a) = maxOpinion (x a) := by
    rw [gronwallBound_K0]; dsimp only; ring
  rwa [hzero] at hgron

/-- Under non-negative interactions, the minimum opinion $t \mapsto \min_i x_i(t)$ is
non-decreasing on $[0, \infty)$. -/
theorem minOpinion_monotoneOn {N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hφ_nonneg : ∀ r ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ φ r) :
    MonotoneOn (fun t => minOpinion (x t)) (Set.Ici 0) := by
  intro a ha b hb hab
  have hcont_min : ContinuousOn (fun t => minOpinion (x t)) (Set.Ici 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Set.Ici (0 : ℝ)).domRestrict (fun t => minOpinion (x t)) =
        fun t : Set.Ici (0 : ℝ) => Finset.univ.inf' Finset.univ_nonempty (fun i => x t.1 i) := by
      ext t; rfl
    rw [heq]
    refine Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ => ?_
    exact continuousOn_iff_continuous_domRestrict.mp (htraj.continuousOn_opinion i)
  have hcont : ContinuousOn (fun t => -minOpinion (x t)) (Set.Icc a b) :=
    (hcont_min.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha))).neg
  have hliminf : ∀ t ∈ Set.Ico a b, ∀ r : ℝ, (0 : ℝ) < r →
      ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (-minOpinion (x z) - -minOpinion (x t)) < r := by
    intro t ht r hr
    have ht0 : 0 ≤ t := le_trans ha ht.1
    obtain ⟨u, _, hu_gt, hu_tendsto⟩ := exists_seq_strictAnti_tendsto t
    have h_all : ∀ k : ℕ, ∃ i : Fin N, minOpinion (x (u k)) = x (u k) i := fun k =>
      let ⟨i, hi⟩ := exists_minOpinion (x (u k)); ⟨i, hi.symm⟩
    choose idx hidx using h_all
    obtain ⟨i₀, hi₀⟩ := Finite.exists_infinite_fiber idx
    have hfreq_idx : ∃ᶠ k in atTop, idx k = i₀ :=
      Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hi₀)
    have hu_nhds : Tendsto u atTop (𝓝[>] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
        (Eventually.of_forall hu_gt)
    have hmin_tendsto : Tendsto (fun k => minOpinion (x (u k))) atTop (𝓝 (minOpinion (x t))) :=
      (hcont_min.continuousWithinAt ht0).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
          (Eventually.of_forall fun k => le_trans ht0 (le_of_lt (hu_gt k))))
    have hi₀_tendsto : Tendsto (fun k => x (u k) i₀) atTop (𝓝 (x t i₀)) :=
      (htraj.hasDerivAt_opinion t ht0 i₀).continuousAt.tendsto.comp hu_tendsto
    have hi₀_min : x t i₀ = minOpinion (x t) := by
      refine tendsto_nhds_unique_of_frequently_eq hi₀_tendsto hmin_tendsto ?_
      exact hfreq_idx.mono fun k hk => by rw [hidx k, hk]
    set d₀ := (1 / degree (w t) i₀) *
      ∑ j ∈ Finset.univ.erase i₀, w t i₀ j * φ (x t j - x t i₀) * (x t j - x t i₀)
    have hd₀_nonneg : 0 ≤ d₀ := by
      have hdeg : 0 < degree (w t) i₀ :=
        degree_pos (htraj.weight_mem_box t ht0) (htraj.diag_eq_one t ht0) i₀
      refine mul_nonneg (by positivity) ?_
      refine Finset.sum_nonneg fun j _ => ?_
      have hw_nn : 0 ≤ w t i₀ j := (htraj.weight_mem_box t ht0 i₀ j).1
      have hφ_nn : 0 ≤ φ (x t j - x t i₀) := hφ_nonneg _ (htraj.opinion_diff_mem_Icc ht0 i₀ j)
      have hdiff_nn : 0 ≤ x t j - x t i₀ := by linarith [minOpinion_le (x t) j, hi₀_min]
      exact mul_nonneg (mul_nonneg hw_nn hφ_nn) hdiff_nn
    have hslopes :
        Tendsto (fun k => (u k - t)⁻¹ * (-(x (u k) i₀) - -(x t i₀))) atTop (𝓝 (-d₀)) := by
      have hslope := (htraj.hasDerivAt_opinion t ht0 i₀).neg.tendsto_slope_zero
      have hcomp : Tendsto (fun k => (u k - t)⁻¹ • (-(x (t + (u k - t)) i₀) - -(x t i₀)))
          atTop (𝓝 (-d₀)) :=
        hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          (fun k => u k - t)
          (by simpa using hu_tendsto.sub_const t)
          (Eventually.of_forall fun k => ne_of_gt (sub_pos.mpr (hu_gt k))))
      simpa [smul_eq_mul, add_sub_cancel] using hcomp
    have hev_lt : ∀ᶠ k in atTop, (u k - t)⁻¹ * (-(x (u k) i₀) - -(x t i₀)) < r :=
      hslopes.eventually (Iio_mem_nhds (lt_of_le_of_lt (neg_nonpos.mpr hd₀_nonneg) hr))
    have hfreq_u : ∃ᶠ k in atTop,
        (u k - t)⁻¹ * (-minOpinion (x (u k)) - -minOpinion (x t)) < r := by
      refine (hfreq_idx.and_eventually hev_lt).mono fun k ⟨hk, hlt⟩ => ?_
      rw [hidx k, hk, ← hi₀_min]
      exact hlt
    exact hu_nhds.frequently hfreq_u
  have hgron := le_gronwallBound_of_liminf_deriv_right_le (K := 0) (ε := 0) hcont hliminf le_rfl
    (fun t _ => by simp only [zero_mul, add_zero, le_rfl]) b ⟨hab, le_rfl⟩
  have hzero : gronwallBound (-minOpinion (x a)) 0 0 (b - a) = -minOpinion (x a) := by
    rw [gronwallBound_K0]; dsimp only; ring
  rw [hzero] at hgron
  linarith

theorem reachesConsensus_iff_diameter_tendsto_zero {N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hφ_nonneg : ∀ r ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ φ r) :
    ReachesConsensus x ↔ Tendsto (fun t => opinionDiameter (x t)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨xStar, _, hlim⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    choose T hT using fun i => Metric.tendsto_atTop.mp (hlim i) (ε / 2) (half_pos hε)
    refine ⟨Finset.univ.sup' Finset.univ_nonempty T, fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (opinionDiameter_nonneg (x t))]
    obtain ⟨iMax, hiMax⟩ := exists_maxOpinion (x t)
    obtain ⟨iMin, hiMin⟩ := exists_minOpinion (x t)
    rw [opinionDiameter_def, ← hiMax, ← hiMin]
    have h1 := hT iMax t (le_trans (Finset.le_sup' T (Finset.mem_univ iMax)) ht)
    have h2 := hT iMin t (le_trans (Finset.le_sup' T (Finset.mem_univ iMin)) ht)
    rw [Real.dist_eq] at h1 h2
    linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]
  · intro hdiam
    have hmono := minOpinion_monotoneOn htraj hφ_nonneg
    have hanti := maxOpinion_antitoneOn htraj hφ_nonneg
    have h_le_all : ∀ s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), minOpinion (x s) ≤ maxOpinion (x t) := by
      intro s hs t ht
      calc minOpinion (x s) ≤ minOpinion (x (max s t)) :=
            hmono hs (le_sup_of_le_left hs) (le_max_left s t)
        _ ≤ maxOpinion (x (max s t)) := minOpinion_le_maxOpinion (x (max s t))
        _ ≤ maxOpinion (x t) := hanti ht (le_sup_of_le_right ht) (le_max_right s t)
    set S : Set ℝ := (fun t => minOpinion (x t)) '' Set.Ici 0
    have hS_ne : S.Nonempty := ⟨minOpinion (x 0), 0, le_rfl, rfl⟩
    have hS_bdd : BddAbove S :=
      ⟨maxOpinion (x 0), by rintro _ ⟨t, ht, rfl⟩; exact h_le_all t ht 0 le_rfl⟩
    set xStar := sSup S
    have hxStar_mem : xStar ∈ Set.Icc (-1 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · have hmin0 : (-1 : ℝ) ≤ minOpinion (x 0) :=
          Finset.le_inf' Finset.univ_nonempty _ fun i _ => (htraj.opinion_mem_Icc 0 le_rfl i).1
        exact hmin0.trans (le_csSup hS_bdd ⟨0, le_rfl, rfl⟩)
      · refine csSup_le hS_ne ?_
        rintro _ ⟨t, ht, rfl⟩
        exact (minOpinion_le (x t) 0).trans (htraj.opinion_mem_Icc t ht 0).2
    refine ⟨xStar, hxStar_mem, fun i => ?_⟩
    rw [Metric.tendsto_atTop] at hdiam ⊢
    intro ε hε
    obtain ⟨T, hT⟩ := hdiam ε hε
    refine ⟨max T 0, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := le_trans (le_max_right T 0) ht
    have htT : T ≤ t := le_trans (le_max_left T 0) ht
    have hd := hT t htT
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (opinionDiameter_nonneg (x t)),
      opinionDiameter_def] at hd
    have hmin_le : minOpinion (x t) ≤ xStar := le_csSup hS_bdd ⟨t, ht0, rfl⟩
    have hxStar_le : xStar ≤ maxOpinion (x t) :=
      csSup_le hS_ne (by rintro _ ⟨s, hs, rfl⟩; exact h_le_all s hs t ht0)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [minOpinion_le (x t) i], by linarith [le_maxOpinion (x t) i]⟩

private lemma sSup_phi_Icc_eq {φ : ℝ → ℝ}
    (hφ_max : ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r ≤ φ 0) :
    sSup (φ '' Set.Icc (-2 : ℝ) 2) = φ 0 := by
  refine le_antisymm ?_ (le_csSup ?_ ⟨0, by norm_num, rfl⟩)
  · exact csSup_le ⟨φ 0, 0, by norm_num, rfl⟩ (by rintro _ ⟨r, hr, rfl⟩; exact hφ_max r hr)
  · exact ⟨φ 0, by rintro _ ⟨r, hr, rfl⟩; exact hφ_max r hr⟩

/-- If $\phi$ attains its maximum $M_\phi = \phi(0) > 0$ at $0$, then the order parameter
$Q(x) \le 1$ (`eqn: order parameter`, `main.tex:72-75`). -/
theorem orderParameter_le_one {N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    (hφ_pos0 : 0 < φ 0) (hφ_max : ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r ≤ φ 0)
    {x : Fin N → ℝ} (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) :
    orderParameter N φ x ≤ 1 := by
  have hmPhi : sSup (φ '' Set.Icc (-2 : ℝ) 2) = φ 0 := sSup_phi_Icc_eq hφ_max
  rw [orderParameter_def, hmPhi]
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 * φ 0 :=
    mul_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 2) hφ_pos0
  rw [one_div_mul_eq_div, div_le_one hNpos]
  calc ∑ i : Fin N, ∑ j : Fin N, φ (x j - x i)
      ≤ ∑ _i : Fin N, ∑ _j : Fin N, φ 0 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact hφ_max _ ⟨by linarith [(hx j).1, (hx i).2], by linarith [(hx j).2, (hx i).1]⟩
    _ = (N : ℝ) ^ 2 * φ 0 := by simp; ring

/-- Static consensus characterization via $Q(x) = 1$ when $\phi$ uniquely maximizes at $0$
(`main.tex:75`; see `README.md#formalization-notes` §8 for counterexamples under flat-top
$\phi$). -/
theorem orderParameter_eq_one_iff {N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    (hφ_pos0 : 0 < φ 0) (hφ_max : ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r ≤ φ 0)
    (hφ_uniq : ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r = φ 0 → r = 0)
    {x : Fin N → ℝ} (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) :
    orderParameter N φ x = 1 ↔ ∀ i j : Fin N, x i = x j := by
  have hmPhi : sSup (φ '' Set.Icc (-2 : ℝ) 2) = φ 0 := sSup_phi_Icc_eq hφ_max
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 * φ 0 :=
    mul_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 2) hφ_pos0
  constructor
  · intro hQ
    rw [orderParameter_def, hmPhi, one_div_mul_eq_div, div_eq_one_iff_eq (ne_of_gt hNpos)] at hQ
    have hdiff_zero : ∑ i : Fin N, ∑ j : Fin N, (φ 0 - φ (x j - x i)) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linarith [show (N : ℝ) * ((N : ℝ) * φ 0) = (N : ℝ) ^ 2 * φ 0 by ring]
    have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ ∑ j : Fin N, (φ 0 - φ (x j - x i)) := fun i _ =>
      Finset.sum_nonneg fun j _ => sub_nonneg.mpr
        (hφ_max _ ⟨by linarith [(hx j).1, (hx i).2], by linarith [(hx j).2, (hx i).1]⟩)
    have hrow : ∀ i : Fin N, ∑ j : Fin N, (φ 0 - φ (x j - x i)) = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff_zero i (Finset.mem_univ i)
    intro i j
    have hcol : φ 0 - φ (x i - x j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sub_nonneg.mpr
        (hφ_max _ ⟨by linarith [(hx k).1, (hx j).2], by linarith [(hx k).2, (hx j).1]⟩))).mp
        (hrow j) i (Finset.mem_univ i)
    exact sub_eq_zero.mp (hφ_uniq _
      ⟨by linarith [(hx i).1, (hx j).2], by linarith [(hx i).2, (hx j).1]⟩ (by linarith))
  · intro hcons
    rw [orderParameter_def, hmPhi, one_div_mul_eq_div, div_eq_one_iff_eq (ne_of_gt hNpos)]
    have hsum : ∑ i : Fin N, ∑ j : Fin N, φ (x j - x i) = ∑ _i : Fin N, ∑ _j : Fin N, φ 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hcons j i, sub_self]
    rw [hsum]; simp; ring

/-- Third equivalent characterization of consensus: $Q(x(t)) \to 1$ as $t \to \infty$ when $\phi$
is continuous and attains a unique maximum $\phi(0) > 0$ on $[-2, 2]$ (`main.tex:71-75`;
see `README.md#formalization-notes` §8 for a flat-top trajectory counterexample without unique
maximum at $0$). -/
theorem reachesConsensus_iff_orderParameter_tendsto_one {N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2))
    (hφ_nonneg : ∀ r ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ φ r)
    (hφ_pos0 : 0 < φ 0)
    (hφ_max : ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r ≤ φ 0)
    (hφ_uniq : ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r = φ 0 → r = 0) :
    ReachesConsensus x ↔ Tendsto (fun t => orderParameter N φ (x t)) atTop (𝓝 1) := by
  have hmPhi : sSup (φ '' Set.Icc (-2 : ℝ) 2) = φ 0 := sSup_phi_Icc_eq hφ_max
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 * φ 0 :=
    mul_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 2) hφ_pos0
  rw [reachesConsensus_iff_diameter_tendsto_zero htraj hφ_nonneg]
  constructor
  · intro hdiam
    have heq : (fun t => orderParameter N φ (x t)) =
        fun t => (1 / ((N : ℝ) ^ 2 * φ 0)) * ∑ i : Fin N, ∑ j : Fin N, φ (x t j - x t i) := by
      ext t; rw [orderParameter_def, hmPhi]
    rw [heq]
    have hterm : ∀ i j : Fin N, Tendsto (fun t => φ (x t j - x t i)) atTop (𝓝 (φ 0)) := by
      intro i j
      refine (hφ_cont.continuousWithinAt (by norm_num : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
      · rw [Metric.tendsto_atTop] at hdiam ⊢
        intro ε hε
        obtain ⟨T, hT⟩ := hdiam ε hε
        refine ⟨max T 0, fun t ht => ?_⟩
        have htT : T ≤ t := (le_max_left T 0).trans ht
        have hd := hT t htT
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (opinionDiameter_nonneg (x t))] at hd
        rw [Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt (abs_sub_le_opinionDiameter (x t) i j) hd
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact htraj.opinion_diff_mem_Icc ht i j
    have hsum_row : ∀ i : Fin N,
        Tendsto (fun t => ∑ j : Fin N, φ (x t j - x t i)) atTop (𝓝 ((N : ℝ) * φ 0)) := by
      intro i
      have hgen : ∀ s : Finset (Fin N),
          Tendsto (fun t => ∑ j ∈ s, φ (x t j - x t i)) atTop (𝓝 ((s.card : ℝ) * φ 0)) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have hfn : (fun t => ∑ j ∈ insert a s, φ (x t j - x t i)) =
              fun t => φ (x t a - x t i) + ∑ j ∈ s, φ (x t j - x t i) := by
            ext t; exact Finset.sum_insert ha
          rw [hfn, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          simpa [add_comm] using (hterm i a).add ih
      simpa using hgen Finset.univ
    have hsum : Tendsto (fun t => ∑ i : Fin N, ∑ j : Fin N, φ (x t j - x t i)) atTop
        (𝓝 ((N : ℝ) ^ 2 * φ 0)) := by
      have hgen : ∀ s : Finset (Fin N),
          Tendsto (fun t => ∑ i ∈ s, ∑ j : Fin N, φ (x t j - x t i)) atTop
            (𝓝 ((s.card : ℝ) * ((N : ℝ) * φ 0))) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have hfn : (fun t => ∑ i ∈ insert a s, ∑ j : Fin N, φ (x t j - x t i)) =
              fun t => (∑ j : Fin N, φ (x t j - x t a)) +
                ∑ i ∈ s, ∑ j : Fin N, φ (x t j - x t i) := by
            ext t; exact Finset.sum_insert ha
          rw [hfn, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          simpa [add_comm] using (hsum_row a).add ih
      simpa [sq, mul_assoc] using hgen Finset.univ
    have hlim := hsum.const_mul (1 / ((N : ℝ) ^ 2 * φ 0))
    rwa [one_div_mul_eq_div, div_self (ne_of_gt hNpos)] at hlim
  · intro hQ
    rw [Metric.tendsto_atTop] at hQ ⊢
    intro ε hε
    by_cases hε2 : 2 < ε
    · refine ⟨0, fun t ht => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (opinionDiameter_nonneg (x t))]
      obtain ⟨iMax, hiMax⟩ := exists_maxOpinion (x t)
      obtain ⟨iMin, hiMin⟩ := exists_minOpinion (x t)
      rw [opinionDiameter_def, ← hiMax, ← hiMin]
      have hd := htraj.opinion_diff_mem_Icc ht iMin iMax
      linarith [hd.2]
    · push Not at hε2
      set K : Set ℝ := Set.Icc (-2 : ℝ) (-ε) ∪ Set.Icc ε 2
      have hK_compact : IsCompact K := isCompact_Icc.union isCompact_Icc
      have hK_ne : K.Nonempty := ⟨2, Or.inr ⟨hε2, le_rfl⟩⟩
      have hK_sub : K ⊆ Set.Icc (-2 : ℝ) 2 := by
        rintro r (hr | hr)
        · exact ⟨hr.1, hr.2.trans (by linarith)⟩
        · exact ⟨(by linarith : (-2 : ℝ) ≤ ε).trans hr.1, hr.2⟩
      obtain ⟨r₀, hr₀_mem, hr₀_max⟩ := hK_compact.exists_isMaxOn hK_ne (hφ_cont.mono hK_sub)
      have hr₀_ne : r₀ ≠ 0 := by
        rintro rfl
        rcases hr₀_mem with h | h <;> linarith [h.1, h.2]
      have hφ_r₀_lt : φ r₀ < φ 0 := lt_of_le_of_ne (hφ_max r₀ (hK_sub hr₀_mem))
        (fun heq => hr₀_ne (hφ_uniq r₀ (hK_sub hr₀_mem) heq))
      set δ : ℝ := (φ 0 - φ r₀) / ((N : ℝ) ^ 2 * φ 0)
      have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hφ_r₀_lt) hNpos
      obtain ⟨T, hT⟩ := hQ δ hδ_pos
      refine ⟨max T 0, fun t ht => ?_⟩
      have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
      have htT : T ≤ t := (le_max_left T 0).trans ht
      have hQt := hT t htT
      rw [Real.dist_eq, abs_lt] at hQt
      have hQ_gt : 1 - δ < orderParameter N φ (x t) := by linarith [hQt.1]
      rw [orderParameter_def, hmPhi, one_div_mul_eq_div] at hQ_gt
      have hsum_gt : (N : ℝ) ^ 2 * φ 0 - (φ 0 - φ r₀) <
          ∑ i : Fin N, ∑ j : Fin N, φ (x t j - x t i) := by
        have h1 := (lt_div_iff₀ hNpos).mp hQ_gt
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
        have h2 : (1 - δ) * ((N : ℝ) ^ 2 * φ 0) = (N : ℝ) ^ 2 * φ 0 - (φ 0 - φ r₀) := by
          dsimp only [δ]; field_simp [hN_ne, ne_of_gt hφ_pos0]
        linarith
      have hdiff_lt : ∀ i j : Fin N, |x t j - x t i| < ε := by
        intro i j
        by_contra hge
        have hge' : ε ≤ |x t j - x t i| := not_lt.mp hge
        have hd_mem := htraj.opinion_diff_mem_Icc ht0 i j
        have hd_K : x t j - x t i ∈ K := by
          rcases le_total 0 (x t j - x t i) with hn | hn
          · rw [abs_of_nonneg hn] at hge'; exact Or.inr ⟨hge', hd_mem.2⟩
          · rw [abs_of_nonpos hn] at hge'; exact Or.inl ⟨hd_mem.1, by linarith⟩
        have hφ_le_r₀ : φ (x t j - x t i) ≤ φ r₀ := hr₀_max hd_K
        have hsum_ub : ∑ a : Fin N, ∑ b : Fin N, φ (x t b - x t a) ≤
            (N : ℝ) ^ 2 * φ 0 - (φ 0 - φ r₀) := by
          have hsub_le :
              φ 0 - φ r₀ ≤ ∑ a : Fin N, ∑ b : Fin N, (φ 0 - φ (x t b - x t a)) := by
            have h1 : φ 0 - φ (x t j - x t i) ≤ ∑ b : Fin N, (φ 0 - φ (x t b - x t i)) :=
              Finset.single_le_sum (fun b _ => sub_nonneg.mpr
                (hφ_max _ (htraj.opinion_diff_mem_Icc ht0 i b))) (Finset.mem_univ j)
            have h2 : ∑ b : Fin N, (φ 0 - φ (x t b - x t i)) ≤
                ∑ a : Fin N, ∑ b : Fin N, (φ 0 - φ (x t b - x t a)) :=
              Finset.single_le_sum (f := fun a => ∑ b : Fin N, (φ 0 - φ (x t b - x t a)))
                (fun a _ => Finset.sum_nonneg fun b _ => sub_nonneg.mpr
                  (hφ_max _ (htraj.opinion_diff_mem_Icc ht0 a b))) (Finset.mem_univ i)
            linarith [h1.trans h2]
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul] at hsub_le
          have hN2 : (N : ℝ) * ((N : ℝ) * φ 0) = (N : ℝ) ^ 2 * φ 0 := by ring
          linarith
        linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (opinionDiameter_nonneg (x t))]
      obtain ⟨iMax, hiMax⟩ := exists_maxOpinion (x t)
      obtain ⟨iMin, hiMin⟩ := exists_minOpinion (x t)
      rw [opinionDiameter_def, ← hiMax, ← hiMin]
      have h := hdiff_lt iMin iMax
      have hnn : 0 ≤ x t iMax - x t iMin := by
        linarith [minOpinion_le (x t) iMax, hiMin, hiMax, le_maxOpinion (x t) iMin]
      rwa [abs_of_nonneg hnn] at h

/-- Exact Duhamel / variation-of-constants identity for memory weight dynamics (`main.tex:206`). -/
theorem memory_weight_duhamel {N : ℕ} {φ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsMemoryWeightDynamics N φ x w)
    (hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2))
    {i j : Fin N} (hij : i ≠ j) {t : ℝ} (ht : 0 ≤ t) :
    w t i j = Real.exp (-t) * w 0 i j +
      ∫ s in (0 : ℝ)..t, Real.exp (s - t) * φ (x s j - x s i) := by
  have hcont_g : ContinuousOn (fun s => Real.exp s * φ (x s j - x s i)) (Set.Icc 0 t) := by
    refine Continuous.continuousOn Real.continuous_exp |>.mul ?_
    refine hφ_cont.comp ?_ (fun s hs => htraj.opinion_diff_mem_Icc hs.1 i j)
    exact ((htraj.continuousOn_opinion j).sub (htraj.continuousOn_opinion i)).mono
      Set.Icc_subset_Ici_self
  have hint : IntervalIntegrable (fun s => Real.exp s * φ (x s j - x s i)) volume 0 t :=
    hcont_g.intervalIntegrable_of_Icc ht
  have hftc : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u => Real.exp u * w u i j) (Real.exp s * φ (x s j - x s i)) s := by
    rw [Set.uIcc_of_le ht]
    intro s hs
    have hw_deriv := htraj.hasDerivAt_weight s hs.1 i j hij
    simp only [memoryFPlus_apply, memoryFMinus_apply] at hw_deriv
    have hrew : φ (x s j - x s i) * (1 - w s i j) - (1 - φ (x s j - x s i)) * w s i j =
        φ (x s j - x s i) - w s i j := by ring
    rw [hrew] at hw_deriv
    have hprod := (Real.hasDerivAt_exp s).mul hw_deriv
    convert hprod using 1
    ring
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint
  simp only [Real.exp_zero, one_mul] at heq
  have hpull : (∫ s in (0 : ℝ)..t, Real.exp (s - t) * φ (x s j - x s i)) =
      Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * φ (x s j - x s i) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1 with s
    rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    ring
  rw [hpull, heq]
  have hexp_cancel : Real.exp (-t) * (Real.exp t * w t i j) = w t i j := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  linarith

end

end Papers.arxiv_2602_03738
