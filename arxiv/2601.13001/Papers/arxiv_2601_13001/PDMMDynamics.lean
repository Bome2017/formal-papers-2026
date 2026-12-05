module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenrui Yu, Jaron Skovsted Gundersen,
   Richard Heusdens, Qiongxiu Li, "When Is Distributed Nonlinear Aggregation Private? Optimality
   and Information-Theoretical Bounds", arXiv:2601.13001 (v1), https://arxiv.org/abs/2601.13001.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import PaperLib.Statistics.Nonparametric.SampleMedian
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# PDMM Optimization Formulations, Proximal Subproblems, and Trajectory Dynamics

This module formalizes the Primal-Dual Method of Multipliers (PDMM) distributed optimization
formulations, closed-form proximal subproblem updates, strict subproblem optimality guarantees,
two-step linear dual and threshold recurrences, deterministic Borel-measurable dual reconstruction,
sensitive leakage windows, max/min sign duality, and trimmed mean order-statistic identities from
Wenrui Yu, Jaron Skovsted Gundersen, Richard Heusdens, and Qiongxiu Li,
"When Is Distributed Nonlinear Aggregation Private? Optimality and Information-Theoretical Bounds"
(`arXiv:2601.13001v1`).

## Main declarations

- **Graph & signed edge incidence**:
  `Papers.«arxiv-2601.13001».EdgeIncidence`,
  `Papers.«arxiv-2601.13001».linearOrderIncidence`,
  `Papers.«arxiv-2601.13001».edgeIncidence_linearOrderIncidence`,
  `Papers.«arxiv-2601.13001».sum_neighborFinset_sq_eq_degree`.
- **PDMM subproblem objective, dual update & trajectory**:
  `Papers.«arxiv-2601.13001».pdmmSubproblemObj`,
  `Papers.«arxiv-2601.13001».pdmmDualUpdate`,
  `Papers.«arxiv-2601.13001».pdmmDualStep`,
  `Papers.«arxiv-2601.13001».pdmmTrajectory`.
- **Closed-form updates & trajectories**:
  `Papers.«arxiv-2601.13001».pdmmMaxThreshold`,
  `Papers.«arxiv-2601.13001».pdmmMaxXUpdate`,
  `Papers.«arxiv-2601.13001».pdmmMaxTrajectory`,
  `Papers.«arxiv-2601.13001».pdmmMinThreshold`,
  `Papers.«arxiv-2601.13001».pdmmMinXUpdate`,
  `Papers.«arxiv-2601.13001».pdmmMinTrajectory`,
  `Papers.«arxiv-2601.13001».topKIdentifiedPool`,
  `Papers.«arxiv-2601.13001».pdmmTopKXUpdate`,
  `Papers.«arxiv-2601.13001».pdmmTopK_empty_pool_eq_max`,
  `Papers.«arxiv-2601.13001».pdmmTopKTrajectory`,
  `Papers.«arxiv-2601.13001».pdmmTopKMultiRound`,
  `Papers.«arxiv-2601.13001».pdmmMedLowerThreshold`,
  `Papers.«arxiv-2601.13001».pdmmMedUpperThreshold`,
  `Papers.«arxiv-2601.13001».pdmmMedXUpdate`,
  `Papers.«arxiv-2601.13001».pdmmMedXUpdate_eq_clamp`,
  `Papers.«arxiv-2601.13001».pdmmMedTrajectory`,
  `Papers.«arxiv-2601.13001».quantileLoss`,
  `Papers.«arxiv-2601.13001».pdmmQuantileLowerThreshold`,
  `Papers.«arxiv-2601.13001».pdmmQuantileUpperThreshold`,
  `Papers.«arxiv-2601.13001».pdmmQuantileXUpdate`,
  `Papers.«arxiv-2601.13001».pdmmQuantileTrajectory`,
  `Papers.«arxiv-2601.13001».trimmedMean`,
  `Papers.«arxiv-2601.13001».trimmedMean_eq_middle_sum`.
- **Proximal subproblem optimality**:
  `Papers.«arxiv-2601.13001».pdmmMaxXUpdate_isUniqueMinimizer`,
  `Papers.«arxiv-2601.13001».pdmmMinXUpdate_isUniqueMinimizer`,
  `Papers.«arxiv-2601.13001».pdmmMedXUpdate_isUniqueMinimizer`,
  `Papers.«arxiv-2601.13001».pdmmQuantileXUpdate_isUniqueMinimizer`.
- **Two-step recurrences, dual reconstruction & window/duality/measurability properties**:
  `Papers.«arxiv-2601.13001».pdmmDualUpdate_sub_eq`,
  `Papers.«arxiv-2601.13001».pdmmMaxThreshold_sub_eq`,
  `Papers.«arxiv-2601.13001».dualFromPrimal`,
  `Papers.«arxiv-2601.13001».dualFromPrimal_eq_of_pdmm`,
  `Papers.«arxiv-2601.13001».measurable_dualFromPrimal`,
  `Papers.«arxiv-2601.13001».medWindowWidth_eq`,
  `Papers.«arxiv-2601.13001».quantileWindowWidth_eq`,
  `Papers.«arxiv-2601.13001».pdmmMax_min_sign_duality`,
  `Papers.«arxiv-2601.13001».measurable_pdmmMaxTrajectory`,
  `Papers.«arxiv-2601.13001».measurable_pdmmMedTrajectory`.

## Source correspondence

From `main_with_app.tex` (`arXiv:2601.13001v1`):

- **Section II (Preliminaries, equations (1)–(3) and consensus incidence)**:
  `EdgeIncidence`, `linearOrderIncidence`, `edgeIncidence_linearOrderIncidence`,
  `sum_neighborFinset_sq_eq_degree`, `pdmmSubproblemObj`, `pdmmDualUpdate`.
- **Section IV-A (Maximum consensus, equations (9)–(10) and Algorithm 1)**:
  `pdmmMaxThreshold`, `pdmmMaxXUpdate`, `pdmmMaxTrajectory`,
  `pdmmMaxXUpdate_isUniqueMinimizer`.
- **Section IV-B (Minimum consensus)**:
  `pdmmMinThreshold`, `pdmmMinXUpdate`, `pdmmMinTrajectory`,
  `pdmmMinXUpdate_isUniqueMinimizer`, `pdmmMax_min_sign_duality`.
- **Section IV-C (Top-$K$ aggregation, equation (15) and Algorithm 2)**:
  `topKIdentifiedPool`, `pdmmTopKXUpdate`, `pdmmTopK_empty_pool_eq_max`,
  `pdmmTopKTrajectory`, `pdmmTopKMultiRound`.
- **Section V-A (Median consensus, equation (16), Algorithm 3, and sensitive window)**:
  `pdmmMedLowerThreshold`, `pdmmMedUpperThreshold`, `pdmmMedXUpdate`,
  `pdmmMedXUpdate_eq_clamp`, `pdmmMedTrajectory`, `pdmmMedXUpdate_isUniqueMinimizer`,
  `medWindowWidth_eq`, `medWindowWidth_pos`, `medWindowWidth_strictAnti_c`,
  `medWindowWidth_strictAnti_degree`.
- **Section V-B (Quantile consensus and sensitive window)**:
  `quantileLoss`, `pdmmQuantileLowerThreshold`, `pdmmQuantileUpperThreshold`,
  `pdmmQuantileXUpdate`, `pdmmQuantileTrajectory`, `pdmmQuantileXUpdate_isUniqueMinimizer`,
  `quantileWindowWidth_eq`, `quantileWindowWidth_pos`, `quantileWindowWidth_strictAnti_c`,
  `quantileWindowWidth_strictAnti_degree`.
- **Section V-C (Trimmed mean aggregation)**:
  `trimmedMean`, `trimmedMean_eq_middle_sum`, `trimmedMean_half_odd`, `measurable_trimmedMean`.
- **Appendix C (Two-step linear recurrence and dual reconstruction, equations (18)–(19))**:
  `pdmmDualUpdate_sub_eq`, `pdmmMaxThreshold_sub_eq`, `dualFromPrimal`,
  `dualFromPrimal_eq_of_pdmm`, `measurable_dualFromPrimal`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2601_13001

section GraphIncidence

/-- Signed unit-weight edge incidence matrix `a : V → V → ℝ` for an undirected graph `G`,
encoding pairwise consensus constraints `a i j * x i + a j i * x j = 0` with `a i j = -a j i` and
`a i j ^ 2 = 1` on adjacent vertices. -/
def EdgeIncidence {V : Type*} (G : SimpleGraph V) (a : V → V → ℝ) : Prop :=
  (∀ i j, G.Adj i j → a i j = -a j i) ∧ (∀ i j, G.Adj i j → a i j ^ 2 = 1)

/-- Unfolding lemma for `EdgeIncidence`. -/
lemma edgeIncidence_def {V : Type*} (G : SimpleGraph V) (a : V → V → ℝ) :
    EdgeIncidence G a ↔
      (∀ i j, G.Adj i j → a i j = -a j i) ∧ (∀ i j, G.Adj i j → a i j ^ 2 = 1) :=
  Iff.rfl

/-- Skew-symmetry of a signed edge incidence matrix on adjacent vertices. -/
lemma EdgeIncidence.neg_symm {V : Type*} {G : SimpleGraph V} {a : V → V → ℝ}
    (ha : EdgeIncidence G a) {i j : V} (hadj : G.Adj i j) : a i j = -a j i :=
  ha.1 i j hadj

/-- Unit-square property of a signed edge incidence matrix on adjacent vertices. -/
lemma EdgeIncidence.sq_eq_one {V : Type*} {G : SimpleGraph V} {a : V → V → ℝ}
    (ha : EdgeIncidence G a) {i j : V} (hadj : G.Adj i j) : a i j ^ 2 = 1 :=
  ha.2 i j hadj

/-- On any edge `(i, j)` of `G`, `a i j * a j i = -1` under `EdgeIncidence G a`. -/
lemma EdgeIncidence.mul_symm {V : Type*} {G : SimpleGraph V} {a : V → V → ℝ}
    (ha : EdgeIncidence G a) {i j : V} (hadj : G.Adj i j) : a i j * a j i = -1 := by
  have hsym := ha.1 j i hadj.symm
  have hsq := ha.2 i j hadj
  calc a i j * a j i = a i j * (-a i j) := by rw [hsym]
    _ = -(a i j ^ 2) := by ring
    _ = -1 := by rw [hsq]

/-- Canonical signed edge incidence matrix induced by a linear order on the vertex set `V`:
`a i j = 1` when `G.Adj i j` and `i < j`, `a i j = -1` when `G.Adj i j` and `j < i`, and `0`
otherwise. -/
def linearOrderIncidence {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : V) : ℝ :=
  if G.Adj i j then (if i < j then 1 else -1) else 0

/-- Evaluation of `linearOrderIncidence` on an ascending edge `i < j`. -/
@[simp]
lemma linearOrderIncidence_of_adj_of_lt {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {i j : V} (hadj : G.Adj i j) (hlt : i < j) :
    linearOrderIncidence G i j = 1 := by
  simp [linearOrderIncidence, hadj, hlt]

/-- Evaluation of `linearOrderIncidence` on a descending edge `j < i`. -/
@[simp]
lemma linearOrderIncidence_of_adj_of_gt {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {i j : V} (hadj : G.Adj i j) (hgt : j < i) :
    linearOrderIncidence G i j = -1 := by
  have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
  simp [linearOrderIncidence, hadj, hnot]

/-- Evaluation of `linearOrderIncidence` on a non-edge. -/
@[simp]
lemma linearOrderIncidence_of_not_adj {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {i j : V} (hnadj : ¬ G.Adj i j) :
    linearOrderIncidence G i j = 0 := by
  simp [linearOrderIncidence, hnadj]

/-- The linear-order orientation `linearOrderIncidence G` satisfies `EdgeIncidence G`. -/
theorem edgeIncidence_linearOrderIncidence {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    EdgeIncidence G (linearOrderIncidence G) := by
  refine ⟨fun i j hadj ↦ ?_, fun i j hadj ↦ ?_⟩
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [linearOrderIncidence_of_adj_of_lt G hadj hlt,
        linearOrderIncidence_of_adj_of_gt G hadj.symm hlt]; ring
    · exact (G.ne_of_adj hadj rfl).elim
    · rw [linearOrderIncidence_of_adj_of_gt G hadj hgt,
        linearOrderIncidence_of_adj_of_lt G hadj.symm hgt]
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [linearOrderIncidence_of_adj_of_lt G hadj hlt]; norm_num
    · exact (G.ne_of_adj hadj rfl).elim
    · rw [linearOrderIncidence_of_adj_of_gt G hadj hgt]; norm_num

/-- Under `linearOrderIncidence G`, the edge coupling `a i j * x_i + a j i * x_j = 0` on an
adjacent pair `(i, j)` characterizes consensus `x_i = x_j`. -/
theorem linearOrderIncidence_constraint_iff {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {i j : V} (hadj : G.Adj i j) (x_i x_j : ℝ) :
    linearOrderIncidence G i j * x_i + linearOrderIncidence G j i * x_j = 0 ↔ x_i = x_j := by
  have hsym := (edgeIncidence_linearOrderIncidence G).neg_symm hadj.symm
  have hsq := (edgeIncidence_linearOrderIncidence G).sq_eq_one hadj
  have hne : linearOrderIncidence G i j ≠ 0 := by
    intro h0; rw [h0] at hsq; norm_num at hsq
  rw [hsym]
  constructor
  · intro h
    have hmul : linearOrderIncidence G i j * (x_i - x_j) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | hsub
    · exact absurd h0 hne
    · exact sub_eq_zero.mp hsub
  · rintro rfl; ring

/-- Under `EdgeIncidence G a`, the sum of squared incidence weights over the neighborhood of `i`
equals the vertex degree `G.degree i`. -/
theorem sum_neighborFinset_sq_eq_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : V → V → ℝ}
    (ha : EdgeIncidence G a) (i : V) :
    ∑ j ∈ G.neighborFinset i, a i j ^ 2 = (G.degree i : ℝ) := by
  have hcongr : ∑ j ∈ G.neighborFinset i, a i j ^ 2 = ∑ _j ∈ G.neighborFinset i, (1 : ℝ) :=
    Finset.sum_congr rfl fun j hj ↦ ha.2 i j ((G.mem_neighborFinset i j).mp hj)
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree]

/-- Subtype-indexed version of `sum_neighborFinset_sq_eq_degree`. -/
theorem sum_neighborSubtype_sq_eq_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : V → V → ℝ}
    (ha : EdgeIncidence G a) (i : V) :
    ∑ j : G.neighborFinset i, a i j.1 ^ 2 = (G.degree i : ℝ) := by
  rw [Finset.sum_coe_sort (G.neighborFinset i) (fun j ↦ a i j ^ 2)]
  exact sum_neighborFinset_sq_eq_degree ha i

end GraphIncidence

section PDMMFormulation

/-- Half-averaged (`θ = 1 / 2`) PDMM dual update rule producing the updated dual variable
`z_{j|i}^{(t+1)}` owned by node `j` on edge `(j, i)` from `z_{j|i}^{(t)}`, `z_{i|j}^{(t)}`, and
neighbor `i`'s primal iterate `x_i^{(t)}`. -/
def pdmmDualUpdate {V : Type*} (a : V → V → ℝ) (c : ℝ) (i j : V) (z_ji z_ij x_i : ℝ) : ℝ :=
  (1 / 2) * z_ji + (1 / 2) * (z_ij + 2 * c * a i j * x_i)

/-- Unfolding lemma for `pdmmDualUpdate`. -/
lemma pdmmDualUpdate_def {V : Type*} (a : V → V → ℝ) (c : ℝ) (i j : V) (z_ji z_ij x_i : ℝ) :
    pdmmDualUpdate a c i j z_ji z_ij x_i =
      (1 / 2) * z_ji + (1 / 2) * (z_ij + 2 * c * a i j * x_i) :=
  rfl

/-- Exact quadratic difference identity for `pdmmSubproblemObj` under `EdgeIncidence G a`. -/
private lemma pdmmSubproblemObj_sub_eq_aux {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : V → V → ℝ}
    (ha : EdgeIncidence G a) (c : ℝ) (f : ℝ → ℝ) (i : V)
    (z_in : G.neighborFinset i → ℝ) (x y : ℝ) :
    (f x + ∑ j : G.neighborFinset i, (z_in j * a i j.1 * x + (c / 2) * (a i j.1 * x) ^ 2)) -
      (f y + ∑ j : G.neighborFinset i, (z_in j * a i j.1 * y + (c / 2) * (a i j.1 * y) ^ 2)) =
      (f x - f y) +
        ((∑ j : G.neighborFinset i, a i j.1 * z_in j) + c * (G.degree i : ℝ) * y) * (x - y) +
        (c * (G.degree i : ℝ) / 2) * (x - y) ^ 2 := by
  have hquad : ∀ u : ℝ,
      ∑ j : G.neighborFinset i, (z_in j * a i j.1 * u + (c / 2) * (a i j.1 * u) ^ 2) =
        (∑ j : G.neighborFinset i, a i j.1 * z_in j) * u +
          (c * (G.degree i : ℝ) / 2) * u ^ 2 := by
    intro u
    have hterm : ∀ j : G.neighborFinset i,
        z_in j * a i j.1 * u + (c / 2) * (a i j.1 * u) ^ 2 =
          (a i j.1 * z_in j) * u + (c / 2 * u ^ 2) * a i j.1 ^ 2 := fun j ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_neighborSubtype_sq_eq_degree ha i]
    ring
  rw [hquad x, hquad y]
  ring

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)

/-- Local PDMM primal `x`-subproblem objective at node `i` with penalty parameter `c`, local cost
`f : ℝ → ℝ`, and incoming dual vector `z_in : G.neighborFinset i → ℝ` (for homogeneous consensus
constraints `b_{i,j} = 0`). -/
def pdmmSubproblemObj (f : ℝ → ℝ) (i : V) (z_in : G.neighborFinset i → ℝ) (x : ℝ) : ℝ :=
  f x + ∑ j : G.neighborFinset i, (z_in j * a i j.1 * x + (c / 2) * (a i j.1 * x) ^ 2)

/-- Unfolding lemma for `pdmmSubproblemObj`. -/
lemma pdmmSubproblemObj_def (f : ℝ → ℝ) (i : V) (z_in : G.neighborFinset i → ℝ) (x : ℝ) :
    pdmmSubproblemObj G a c f i z_in x =
      f x + ∑ j : G.neighborFinset i, (z_in j * a i j.1 * x + (c / 2) * (a i j.1 * x) ^ 2) :=
  rfl

/-- Synchronous network-wide PDMM dual update step mapping `(x, z)` to the next dual state. -/
def pdmmDualStep (x : V → ℝ) (z : ∀ i : V, G.neighborFinset i → ℝ) :
    ∀ j : V, G.neighborFinset j → ℝ :=
  fun j i ↦
    let hj : j ∈ G.neighborFinset i.1 :=
      (G.mem_neighborFinset i.1 j).mpr ((G.mem_neighborFinset j i.1).mp i.2).symm
    pdmmDualUpdate a c i.1 j (z j i) (z i.1 ⟨j, hj⟩) (x i.1)

/-- Generic synchronous PDMM trajectory generated by a local primal update operator `xUp`,
private inputs `s`, and initial dual variables `z₀`. -/
def pdmmTrajectory (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    ℕ → (V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ)
  | 0 => (fun i ↦ xUp i (s i) (z₀ i), z₀)
  | t + 1 =>
    let prev := pdmmTrajectory xUp s z₀ t
    let zNext := pdmmDualStep G a c prev.1 prev.2
    (fun i ↦ xUp i (s i) (zNext i), zNext)

/-- Initial state of `pdmmTrajectory`. -/
@[simp]
lemma pdmmTrajectory_zero (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    pdmmTrajectory G a c xUp s z₀ 0 = (fun i ↦ xUp i (s i) (z₀ i), z₀) :=
  rfl

/-- Dual state recurrence of `pdmmTrajectory`. -/
@[simp]
lemma pdmmTrajectory_succ_snd (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (t : ℕ) :
    (pdmmTrajectory G a c xUp s z₀ (t + 1)).2 =
      pdmmDualStep G a c (pdmmTrajectory G a c xUp s z₀ t).1
        (pdmmTrajectory G a c xUp s z₀ t).2 :=
  rfl

/-- Primal state relation of `pdmmTrajectory` at every iteration `t`. -/
@[simp]
lemma pdmmTrajectory_fst (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (t : ℕ) (i : V) :
    (pdmmTrajectory G a c xUp s z₀ t).1 i =
      xUp i (s i) ((pdmmTrajectory G a c xUp s z₀ t).2 i) := by
  cases t <;> rfl

/-- Coordinatewise dual update along an edge `(i, j)` in `pdmmTrajectory`. -/
lemma pdmmTrajectory_succ_dual (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (t : ℕ) {i j : V} (hadj : G.Adj i j) :
    (pdmmTrajectory G a c xUp s z₀ (t + 1)).2 j
        ⟨i, (G.mem_neighborFinset j i).mpr hadj.symm⟩ =
      pdmmDualUpdate a c i j
        ((pdmmTrajectory G a c xUp s z₀ t).2 j ⟨i, (G.mem_neighborFinset j i).mpr hadj.symm⟩)
        ((pdmmTrajectory G a c xUp s z₀ t).2 i ⟨j, (G.mem_neighborFinset i j).mpr hadj⟩)
        ((pdmmTrajectory G a c xUp s z₀ t).1 i) :=
  rfl

end PDMMFormulation

section UpdatesAndTrajectories

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)

/-- Consensus threshold `(-1 - ∑_{j ∈ N_i} a_{ij} z_{i|j}) / (c d_i)` for maximum consensus. -/
def pdmmMaxThreshold (i : V) (z_in : G.neighborFinset i → ℝ) : ℝ :=
  (-1 - ∑ j : G.neighborFinset i, a i j.1 * z_in j) / (c * G.degree i)

/-- Closed-form primal update `max(pdmmMaxThreshold G a c i z_in, s_i)` for maximum consensus. -/
def pdmmMaxXUpdate (i : V) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ) : ℝ :=
  max (pdmmMaxThreshold G a c i z_in) s_i

/-- Feasibility of the maximum-consensus primal update: `s_i ≤ pdmmMaxXUpdate G a c i s_i z_in`. -/
lemma pdmmMaxXUpdate_ge (i : V) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ) :
    s_i ≤ pdmmMaxXUpdate G a c i s_i z_in :=
  le_max_right _ _

/-- The maximum-consensus primal update hits `s_i` iff the consensus threshold is at most `s_i`. -/
@[simp]
lemma pdmmMaxXUpdate_eq_self_iff (i : V) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ) :
    pdmmMaxXUpdate G a c i s_i z_in = s_i ↔ pdmmMaxThreshold G a c i z_in ≤ s_i :=
  max_eq_right_iff

/-- The maximum-consensus primal update avoids `s_i` iff the threshold exceeds `s_i`. -/
lemma pdmmMaxXUpdate_ne_self_iff (i : V) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ) :
    pdmmMaxXUpdate G a c i s_i z_in ≠ s_i ↔ s_i < pdmmMaxThreshold G a c i z_in := by
  rw [ne_eq, pdmmMaxXUpdate_eq_self_iff, not_le]

/-- Multi-step PDMM trajectory for privacy-preserving maximum consensus. -/
def pdmmMaxTrajectory (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    ℕ → (V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ) :=
  pdmmTrajectory G a c (pdmmMaxXUpdate G a c) s z₀

/-- Consensus threshold `(1 - ∑_{j ∈ N_i} a_{ij} z_{i|j}) / (c d_i)` for minimum consensus. -/
def pdmmMinThreshold (i : V) (z_in : G.neighborFinset i → ℝ) : ℝ :=
  (1 - ∑ j : G.neighborFinset i, a i j.1 * z_in j) / (c * G.degree i)

/-- Closed-form primal update `min(pdmmMinThreshold G a c i z_in, s_i)` for minimum consensus. -/
def pdmmMinXUpdate (i : V) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ) : ℝ :=
  min (pdmmMinThreshold G a c i z_in) s_i

/-- Feasibility of the minimum-consensus primal update: `pdmmMinXUpdate G a c i s_i z_in ≤ s_i`. -/
lemma pdmmMinXUpdate_le (i : V) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ) :
    pdmmMinXUpdate G a c i s_i z_in ≤ s_i :=
  min_le_right _ _

/-- Multi-step PDMM trajectory for privacy-preserving minimum consensus. -/
def pdmmMinTrajectory (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    ℕ → (V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ) :=
  pdmmTrajectory G a c (pdmmMinXUpdate G a c) s z₀

/-- Tolerance-expanded pool `S_ε = {s + δ | s ∈ S, δ ∈ [-ε, ε]}` of previously identified top-`K`
values, expressed via `∃ s ∈ S, |y - s| ≤ ε`. -/
def topKIdentifiedPool (S : Finset ℝ) (ε : ℝ) (y : ℝ) : Prop :=
  ∃ s ∈ S, |y - s| ≤ ε

/-- Equivalence of `topKIdentifiedPool S ε y` with `{s + δ | s ∈ S, δ ∈ [-ε, ε]}`. -/
lemma topKIdentifiedPool_iff_exists_add (S : Finset ℝ) (ε y : ℝ) :
    topKIdentifiedPool S ε y ↔ ∃ s ∈ S, ∃ δ ∈ Set.Icc (-ε) ε, y = s + δ := by
  constructor
  · rintro ⟨s, hs, hdist⟩
    exact ⟨s, hs, y - s, abs_le.mp hdist, by ring⟩
  · rintro ⟨s, hs, δ, hδ, rfl⟩
    refine ⟨s, hs, ?_⟩
    rw [add_sub_cancel_left]
    exact abs_le.mpr hδ

/-- No value belongs to the `ε`-neighborhood of the empty identified pool. -/
@[simp]
lemma topKIdentifiedPool_empty (ε : ℝ) (y : ℝ) : ¬ topKIdentifiedPool ∅ ε y := by
  simp [topKIdentifiedPool]

/-- Primal update for top-`K` aggregation: nodes whose private value lies in the `ε`-expanded
identified pool `S` bypass the `max` barrier and evolve freely via the unconstrained threshold. -/
def pdmmTopKXUpdate (S : Finset ℝ) (ε : ℝ) (i : V) (s_i : ℝ)
    (z_in : G.neighborFinset i → ℝ) : ℝ := by
  classical
  exact if ∃ s ∈ S, |s_i - s| ≤ ε then pdmmMaxThreshold G a c i z_in
    else pdmmMaxXUpdate G a c i s_i z_in

/-- Evaluation of `pdmmTopKXUpdate` when `s_i` belongs to `topKIdentifiedPool S ε`. -/
lemma pdmmTopKXUpdate_of_mem_pool {S : Finset ℝ} {ε s_i : ℝ}
    (hmem : topKIdentifiedPool S ε s_i) (i : V) (z_in : G.neighborFinset i → ℝ) :
    pdmmTopKXUpdate G a c S ε i s_i z_in = pdmmMaxThreshold G a c i z_in := by
  classical
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot

/-- Evaluation of `pdmmTopKXUpdate` when `s_i` does not belong to `topKIdentifiedPool S ε`. -/
lemma pdmmTopKXUpdate_of_not_mem_pool {S : Finset ℝ} {ε s_i : ℝ}
    (hnot : ¬ topKIdentifiedPool S ε s_i) (i : V) (z_in : G.neighborFinset i → ℝ) :
    pdmmTopKXUpdate G a c S ε i s_i z_in = pdmmMaxXUpdate G a c i s_i z_in := by
  classical
  exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot

/-- When the identified pool `S` is empty, the top-`K` primal update coincides identically with
the maximum-consensus primal update. -/
@[simp]
theorem pdmmTopK_empty_pool_eq_max (ε : ℝ) (i : V) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ) :
    pdmmTopKXUpdate G a c ∅ ε i s_i z_in = pdmmMaxXUpdate G a c i s_i z_in :=
  pdmmTopKXUpdate_of_not_mem_pool G a c (topKIdentifiedPool_empty ε s_i) i z_in

/-- Within-round PDMM trajectory for top-`K` aggregation given an identified pool `S` and
tolerance `ε`. -/
def pdmmTopKTrajectory (S : Finset ℝ) (ε : ℝ) (s : V → ℝ)
    (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    ℕ → (V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ) :=
  pdmmTrajectory G a c (pdmmTopKXUpdate G a c S ε) s z₀

/-- With an empty identified pool, `pdmmTopKTrajectory` equals `pdmmMaxTrajectory`. -/
@[simp]
theorem pdmmTopKTrajectory_empty_pool_eq_max (ε : ℝ) (s : V → ℝ)
    (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    pdmmTopKTrajectory G a c ∅ ε s z₀ = pdmmMaxTrajectory G a c s z₀ := by
  have hup : pdmmTopKXUpdate G a c ∅ ε = pdmmMaxXUpdate G a c := by
    funext i s_i z_in; exact pdmmTopK_empty_pool_eq_max G a c ε i s_i z_in
  rw [pdmmTopKTrajectory, pdmmMaxTrajectory, hup]

/-- Outer multi-round state update for sequential top-`K` aggregation: runs `t_max` inner PDMM
iterations from `(S, z)`, inserts `readout x^{(t_max)}` into `S`, and carries `z^{(t_max)}` to
the next round. -/
def pdmmTopKMultiRound [DecidableEq V] (t_max : ℕ) (ε : ℝ) (readout : (V → ℝ) → ℝ)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    ℕ → Finset ℝ × (∀ i : V, G.neighborFinset i → ℝ)
  | 0 => (∅, z₀)
  | k + 1 =>
    let state := pdmmTopKMultiRound t_max ε readout s z₀ k
    let final := pdmmTopKTrajectory G a c state.1 ε s state.2 t_max
    (insert (readout final.1) state.1, final.2)

/-- The first outer round of `pdmmTopKMultiRound` executes `t_max` steps of maximum consensus. -/
theorem pdmmTopKMultiRound_one [DecidableEq V] (t_max : ℕ) (ε : ℝ) (readout : (V → ℝ) → ℝ)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    pdmmTopKMultiRound G a c t_max ε readout s z₀ 1 =
      ({readout (pdmmMaxTrajectory G a c s z₀ t_max).1},
        (pdmmMaxTrajectory G a c s z₀ t_max).2) := by
  simp [pdmmTopKMultiRound, pdmmTopKTrajectory_empty_pool_eq_max]

/-- Lower sensitive threshold `(-1 - ∑_{j ∈ N_i} a_{ij} z_{i|j}) / (c d_i)` for median
consensus. -/
def pdmmMedLowerThreshold (i : V) (z_in : G.neighborFinset i → ℝ) : ℝ :=
  pdmmMaxThreshold G a c i z_in

/-- Upper sensitive threshold `(1 - ∑_{j ∈ N_i} a_{ij} z_{i|j}) / (c d_i)` for median
consensus. -/
def pdmmMedUpperThreshold (i : V) (z_in : G.neighborFinset i → ℝ) : ℝ :=
  pdmmMinThreshold G a c i z_in

/-- For `0 < c` and `0 < G.degree i`, the lower median threshold is strictly below the upper
median threshold. -/
lemma pdmmMedLowerThreshold_lt_upper {c : ℝ} (hc : 0 < c) {i : V} (hdeg : 0 < G.degree i)
    (z_in : G.neighborFinset i → ℝ) :
    pdmmMedLowerThreshold G a c i z_in < pdmmMedUpperThreshold G a c i z_in := by
  have hden : 0 < c * G.degree i := mul_pos hc (Nat.cast_pos.mpr hdeg)
  rw [pdmmMedLowerThreshold, pdmmMedUpperThreshold, pdmmMaxThreshold, pdmmMinThreshold,
    div_lt_div_iff_of_pos_right hden]
  linarith

/-- Piecewise primal update for median consensus. -/
def pdmmMedXUpdate (i : V) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ) : ℝ :=
  if pdmmMedLowerThreshold G a c i z_in > s_i then pdmmMedLowerThreshold G a c i z_in
  else if pdmmMedUpperThreshold G a c i z_in < s_i then pdmmMedUpperThreshold G a c i z_in
  else s_i

/-- Unfolding lemma for `pdmmMedXUpdate`. -/
lemma pdmmMedXUpdate_def (i : V) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ) :
    pdmmMedXUpdate G a c i s_i z_in =
      if pdmmMedLowerThreshold G a c i z_in > s_i then pdmmMedLowerThreshold G a c i z_in
      else if pdmmMedUpperThreshold G a c i z_in < s_i then pdmmMedUpperThreshold G a c i z_in
      else s_i :=
  rfl

/-- Whenever `u₁ ≤ u₂`, the piecewise median primal update equals the clamping operator
`max u₁ (min u₂ s_i)`. -/
theorem pdmmMedXUpdate_eq_clamp (i : V) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ)
    (hu : pdmmMedLowerThreshold G a c i z_in ≤ pdmmMedUpperThreshold G a c i z_in) :
    pdmmMedXUpdate G a c i s_i z_in =
      max (pdmmMedLowerThreshold G a c i z_in)
        (min (pdmmMedUpperThreshold G a c i z_in) s_i) := by
  rw [pdmmMedXUpdate_def]
  set u₁ := pdmmMedLowerThreshold G a c i z_in
  set u₂ := pdmmMedUpperThreshold G a c i z_in
  split_ifs with h₁ h₂
  · rw [min_eq_right (le_trans (le_of_lt h₁) hu), max_eq_left (le_of_lt h₁)]
  · rw [min_eq_left (le_of_lt h₂), max_eq_right hu]
  · push Not at h₁ h₂
    rw [min_eq_right h₂, max_eq_right h₁]

/-- When `u₁ ≤ u₂`, `pdmmMedXUpdate` hits `s_i` iff `s_i` lies in `[u₁, u₂]`. -/
theorem pdmmMedXUpdate_eq_self_iff (i : V) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ)
    (hu : pdmmMedLowerThreshold G a c i z_in ≤ pdmmMedUpperThreshold G a c i z_in) :
    pdmmMedXUpdate G a c i s_i z_in = s_i ↔
      pdmmMedLowerThreshold G a c i z_in ≤ s_i ∧ s_i ≤ pdmmMedUpperThreshold G a c i z_in := by
  rw [pdmmMedXUpdate_eq_clamp G a c i s_i z_in hu]
  set u₁ := pdmmMedLowerThreshold G a c i z_in
  set u₂ := pdmmMedUpperThreshold G a c i z_in
  constructor
  · intro h
    have hle1 : u₁ ≤ s_i := by have hmax := le_max_left u₁ (min u₂ s_i); linarith
    have hle2 : s_i ≤ u₂ := by
      have hmax : max u₁ (min u₂ s_i) = min u₂ s_i := max_eq_right (le_min hu hle1)
      rw [hmax] at h; exact h ▸ min_le_left u₂ s_i
    exact ⟨hle1, hle2⟩
  · rintro ⟨h₁, h₂⟩; rw [min_eq_right h₂, max_eq_right h₁]

/-- Disjointness of the two non-matching median regimes `s_i < u₁` and `u₂ < s_i` when
`u₁ ≤ u₂`. -/
theorem pdmmMedXUpdate_disjoint_regimes (i : V) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ)
    (hu : pdmmMedLowerThreshold G a c i z_in ≤ pdmmMedUpperThreshold G a c i z_in) :
    ¬ (s_i < pdmmMedLowerThreshold G a c i z_in ∧ pdmmMedUpperThreshold G a c i z_in < s_i) := by
  rintro ⟨h₁, h₂⟩; linarith

/-- Multi-step PDMM trajectory for privacy-preserving median consensus. -/
def pdmmMedTrajectory (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    ℕ → (V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ) :=
  pdmmTrajectory G a c (pdmmMedXUpdate G a c) s z₀

/-- Asymmetric check/pinball quantile loss `ρ_q(r)` equal to `q * r` for `0 ≤ r` and `(q - 1) * r`
for `r < 0`. -/
def quantileLoss (q r : ℝ) : ℝ :=
  if 0 ≤ r then q * r else (q - 1) * r

/-- Evaluation of `quantileLoss` for nonnegative residuals. -/
@[simp]
lemma quantileLoss_of_nonneg (q : ℝ) {r : ℝ} (hr : 0 ≤ r) : quantileLoss q r = q * r := by
  simp [quantileLoss, hr]

/-- Evaluation of `quantileLoss` for strictly negative residuals. -/
@[simp]
lemma quantileLoss_of_neg (q : ℝ) {r : ℝ} (hr : r < 0) : quantileLoss q r = (q - 1) * r := by
  have hnot : ¬ 0 ≤ r := not_le.mpr hr
  simp [quantileLoss, hnot]

/-- At `r = 0`, `quantileLoss q 0 = 0`. -/
lemma quantileLoss_zero (q : ℝ) : quantileLoss q 0 = 0 := by simp

/-- Nonnegativity of `quantileLoss q r` for `0 ≤ q ≤ 1`. -/
lemma quantileLoss_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (r : ℝ) :
    0 ≤ quantileLoss q r := by
  by_cases hr : 0 ≤ r
  · rw [quantileLoss_of_nonneg q hr]; exact mul_nonneg hq0 hr
  · push Not at hr
    rw [quantileLoss_of_neg q hr]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (le_of_lt hr)

/-- Lower sensitive threshold `(-q - ∑_{j ∈ N_i} a_{ij} z_{i|j}) / (c d_i)` for `q`-quantile
consensus. -/
def pdmmQuantileLowerThreshold (q : ℝ) (i : V) (z_in : G.neighborFinset i → ℝ) : ℝ :=
  (-q - ∑ j : G.neighborFinset i, a i j.1 * z_in j) / (c * G.degree i)

/-- Upper sensitive threshold `(1 - q - ∑_{j ∈ N_i} a_{ij} z_{i|j}) / (c d_i)` for `q`-quantile
consensus. -/
def pdmmQuantileUpperThreshold (q : ℝ) (i : V) (z_in : G.neighborFinset i → ℝ) : ℝ :=
  (1 - q - ∑ j : G.neighborFinset i, a i j.1 * z_in j) / (c * G.degree i)

/-- For `0 < c` and `0 < G.degree i`, the lower quantile threshold is strictly below the upper
quantile threshold. -/
lemma pdmmQuantileLowerThreshold_lt_upper {c : ℝ} (hc : 0 < c) (q : ℝ)
    {i : V} (hdeg : 0 < G.degree i) (z_in : G.neighborFinset i → ℝ) :
    pdmmQuantileLowerThreshold G a c q i z_in < pdmmQuantileUpperThreshold G a c q i z_in := by
  have hden : 0 < c * G.degree i := mul_pos hc (Nat.cast_pos.mpr hdeg)
  rw [pdmmQuantileLowerThreshold, pdmmQuantileUpperThreshold, div_lt_div_iff_of_pos_right hden]
  linarith

/-- Piecewise primal update for `q`-quantile consensus. -/
def pdmmQuantileXUpdate (q : ℝ) (i : V) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ) : ℝ :=
  if pdmmQuantileLowerThreshold G a c q i z_in > s_i then
    pdmmQuantileLowerThreshold G a c q i z_in
  else if pdmmQuantileUpperThreshold G a c q i z_in < s_i then
    pdmmQuantileUpperThreshold G a c q i z_in
  else s_i

/-- Unfolding lemma for `pdmmQuantileXUpdate`. -/
lemma pdmmQuantileXUpdate_def (q : ℝ) (i : V) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ) :
    pdmmQuantileXUpdate G a c q i s_i z_in =
      if pdmmQuantileLowerThreshold G a c q i z_in > s_i then
        pdmmQuantileLowerThreshold G a c q i z_in
      else if pdmmQuantileUpperThreshold G a c q i z_in < s_i then
        pdmmQuantileUpperThreshold G a c q i z_in
      else s_i :=
  rfl

/-- Multi-step PDMM trajectory for privacy-preserving `q`-quantile consensus. -/
def pdmmQuantileTrajectory (q : ℝ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    ℕ → (V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ) :=
  pdmmTrajectory G a c (pdmmQuantileXUpdate G a c q) s z₀

omit [Fintype V] G [DecidableRel G.Adj] a c

/-- `K`-trimmed mean of `s : Fin n → ℝ`, formed by subtracting the `K` smallest and `K` largest
order statistics from the total sum and dividing by `n - 2 * K`. -/
def trimmedMean {n : ℕ} (K : ℕ) (s : Fin n → ℝ) : ℝ :=
  ((∑ i, s i) -
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < K),
      (TauCeti.orderStatistic k s + TauCeti.orderStatistic ⟨n - 1 - k.1, by omega⟩ s)) /
    (n - 2 * K : ℝ)

/-- Unfolding lemma for `trimmedMean`. -/
lemma trimmedMean_def {n : ℕ} (K : ℕ) (s : Fin n → ℝ) :
    trimmedMean K s =
      ((∑ i, s i) -
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < K),
          (TauCeti.orderStatistic k s + TauCeti.orderStatistic ⟨n - 1 - k.1, by omega⟩ s)) /
        (n - 2 * K : ℝ) :=
  rfl

/-- For `2 * K < n`, `trimmedMean K s` equals the average of the central `n - 2 * K` order
statistics `s_{(K)}, …, s_{(n - 1 - K)}`. -/
theorem trimmedMean_eq_middle_sum {n K : ℕ} (hK : 2 * K < n) (s : Fin n → ℝ) :
    trimmedMean K s =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ K ≤ k.1 ∧ k.1 < n - K),
        TauCeti.orderStatistic k s) / (n - 2 * K : ℝ) := by
  rw [trimmedMean_def]
  congr 1
  set g : Fin n → ℝ := fun k ↦ TauCeti.orderStatistic k s
  have hsum_all : ∑ i : Fin n, s i = ∑ k : Fin n, g k := by
    have hsort : ∑ k : Fin n, s (Tuple.sort s k) = ∑ i : Fin n, s i :=
      Equiv.sum_comp (Tuple.sort s) s
    rw [← hsort]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [g, TauCeti.orderStatistic_def]
  let A : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k.1 < K)
  let B : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ K ≤ k.1 ∧ k.1 < n - K)
  let C : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ n - K ≤ k.1)
  have hupper : ∑ k ∈ A, TauCeti.orderStatistic ⟨n - 1 - k.1, by omega⟩ s = ∑ m ∈ C, g m := by
    refine Finset.sum_bij (fun k _ ↦ (⟨n - 1 - k.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [A, C, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
    · intro k₁ _ k₂ _ heq
      have hval := congrArg Fin.val heq; dsimp at hval; ext; omega
    · intro m hm
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      refine ⟨⟨n - 1 - m.1, by omega⟩, ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext; dsimp; omega
    · intro k _; rfl
  have hab : Disjoint A B := Finset.disjoint_left.mpr fun k hkA hkB ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hkA hkB; omega
  have habc : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun k hkAB hkC ↦ by
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hkAB hkC
    omega
  have huniv : A ∪ B ∪ C = Finset.univ := by
    ext k
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hpart : ∑ k : Fin n, g k = ∑ k ∈ A, g k + ∑ k ∈ B, g k + ∑ m ∈ C, g m := by
    calc ∑ k : Fin n, g k = ∑ k ∈ A ∪ B ∪ C, g k := by rw [huniv]
      _ = ∑ k ∈ A ∪ B, g k + ∑ m ∈ C, g m := Finset.sum_union habc
      _ = ∑ k ∈ A, g k + ∑ k ∈ B, g k + ∑ m ∈ C, g m := by rw [Finset.sum_union hab]
  rw [hsum_all, hpart, Finset.sum_add_distrib, hupper]
  change (∑ k ∈ A, g k + ∑ k ∈ B, g k + ∑ m ∈ C, g m) - (∑ k ∈ A, g k + ∑ m ∈ C, g m) =
    ∑ k ∈ B, g k
  ring

/-- When `K = 0` and `0 < n`, `trimmedMean 0 s` equals the sample arithmetic mean. -/
theorem trimmedMean_zero {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) :
    trimmedMean 0 s = (∑ i, s i) / (n : ℝ) := by
  rw [trimmedMean_def]
  have hfilter : (Finset.univ.filter (fun k : Fin n ↦ k.1 < 0)) = ∅ := by ext k; simp
  rw [hfilter, Finset.sum_empty]
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp

/-- For odd sample size `n = 2 * m + 1` with `K = m`, `trimmedMean m s` coincides with
`ProbabilityTheory.centralSampleMedian s`. -/
theorem trimmedMean_half_odd (m : ℕ) (s : Fin (2 * m + 1) → ℝ) :
    trimmedMean m s = ProbabilityTheory.centralSampleMedian s := by
  rw [trimmedMean_eq_middle_sum (by omega), ProbabilityTheory.centralSampleMedian_two_mul_add_one]
  have hfilter :
      (Finset.univ.filter (fun k : Fin (2 * m + 1) ↦ m ≤ k.1 ∧ k.1 < 2 * m + 1 - m)) =
        {⟨m, by omega⟩} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hk ↦ by ext; dsimp; omega, by rintro rfl; dsimp; omega⟩
  rw [hfilter, Finset.sum_singleton]
  have hden : ((2 * m + 1 : ℕ) : ℝ) - 2 * (m : ℝ) = 1 := by push_cast; ring
  rw [hden, div_one]

/-- Permutation invariance of `trimmedMean`. -/
@[simp]
theorem trimmedMean_comp_perm {n : ℕ} (K : ℕ) (s : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    trimmedMean K (s ∘ σ) = trimmedMean K s := by
  have hsum : ∑ i : Fin n, (s ∘ σ) i = ∑ i : Fin n, s i := Equiv.sum_comp σ s
  rw [trimmedMean_def, trimmedMean_def, hsum]
  simp only [TauCeti.orderStatistic_comp_perm]

end UpdatesAndTrajectories

section SubproblemOptimality

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a : V → V → ℝ}

/-- Unified quadratic lower bound for linear local costs `f(x) = σ * x`. -/
private lemma linear_subproblem_diff_ge (ha : EdgeIncidence G a) (c σ : ℝ) (i : V)
    (z_in : G.neighborFinset i → ℝ) {x y : ℝ}
    (hopt : 0 ≤ (σ + (∑ j : G.neighborFinset i, a i j.1 * z_in j) +
      c * (G.degree i : ℝ) * y) * (x - y)) :
    (c * (G.degree i : ℝ) / 2) * (x - y) ^ 2 ≤
      pdmmSubproblemObj G a c (fun u ↦ σ * u) i z_in x -
        pdmmSubproblemObj G a c (fun u ↦ σ * u) i z_in y := by
  rw [pdmmSubproblemObj_def, pdmmSubproblemObj_def, pdmmSubproblemObj_sub_eq_aux ha c]
  have hlin : (σ * x - σ * y) +
      ((∑ j : G.neighborFinset i, a i j.1 * z_in j) + c * (G.degree i : ℝ) * y) * (x - y) =
      (σ + (∑ j : G.neighborFinset i, a i j.1 * z_in j) +
        c * (G.degree i : ℝ) * y) * (x - y) := by ring
  linarith

/-- Strict uniqueness of `pdmmMaxXUpdate` as the minimizer of the maximum-consensus PDMM
subproblem on `{x | s_i ≤ x}` under `EdgeIncidence G a`, `0 < c`, and `0 < G.degree i`. -/
theorem pdmmMaxXUpdate_isUniqueMinimizer (ha : EdgeIncidence G a) {c : ℝ} (hc : 0 < c)
    {i : V} (hdeg : 0 < G.degree i) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ) :
    ∀ x : ℝ, s_i ≤ x → x ≠ pdmmMaxXUpdate G a c i s_i z_in →
      pdmmSubproblemObj G a c (fun u ↦ u) i z_in (pdmmMaxXUpdate G a c i s_i z_in) <
        pdmmSubproblemObj G a c (fun u ↦ u) i z_in x := by
  intro x hx hne
  have hfun : (fun u : ℝ ↦ u) = fun u : ℝ ↦ (1 : ℝ) * u := by funext u; ring
  rw [hfun]
  have hcd : 0 < c * (G.degree i : ℝ) := mul_pos hc (Nat.cast_pos.mpr hdeg)
  set u := pdmmMaxThreshold G a c i z_in
  set B := ∑ j : G.neighborFinset i, a i j.1 * z_in j
  have hu : 1 + B + c * (G.degree i : ℝ) * u = 0 := by
    have hmul : c * (G.degree i : ℝ) * u = -1 - B := mul_div_cancel₀ _ (ne_of_gt hcd)
    linarith
  have hopt : 0 ≤ (1 + B + c * (G.degree i : ℝ) * pdmmMaxXUpdate G a c i s_i z_in) *
      (x - pdmmMaxXUpdate G a c i s_i z_in) := by
    rw [pdmmMaxXUpdate]
    by_cases hus : u ≤ s_i
    · rw [max_eq_right hus]
      have hcoef : 0 ≤ 1 + B + c * (G.degree i : ℝ) * s_i := by
        have hmul := mul_le_mul_of_nonneg_left hus (le_of_lt hcd); linarith
      exact mul_nonneg hcoef (sub_nonneg.mpr hx)
    · push Not at hus; rw [max_eq_left (le_of_lt hus), hu, zero_mul]
  have hdiff := linear_subproblem_diff_ge ha c 1 i z_in hopt
  have hsq : 0 < (c * (G.degree i : ℝ) / 2) * (x - pdmmMaxXUpdate G a c i s_i z_in) ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith

/-- Exact non-strict optimality of `pdmmMaxXUpdate` on `{x | s_i ≤ x}` for `f(x) = x`. -/
theorem pdmmSubproblemObj_pdmmMaxXUpdate_le (ha : EdgeIncidence G a) {c : ℝ} (hc : 0 < c)
    {i : V} (hdeg : 0 < G.degree i) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ)
    {x : ℝ} (hx : s_i ≤ x) :
    pdmmSubproblemObj G a c (fun u ↦ u) i z_in (pdmmMaxXUpdate G a c i s_i z_in) ≤
      pdmmSubproblemObj G a c (fun u ↦ u) i z_in x := by
  by_cases h : x = pdmmMaxXUpdate G a c i s_i z_in
  · subst h; exact le_rfl
  · exact le_of_lt (pdmmMaxXUpdate_isUniqueMinimizer ha hc hdeg s_i z_in x hx h)

/-- Strict uniqueness of `pdmmMinXUpdate` as the minimizer of the minimum-consensus PDMM
subproblem on `{x | x ≤ s_i}` under `EdgeIncidence G a`, `0 < c`, and `0 < G.degree i`. -/
theorem pdmmMinXUpdate_isUniqueMinimizer (ha : EdgeIncidence G a) {c : ℝ} (hc : 0 < c)
    {i : V} (hdeg : 0 < G.degree i) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ) :
    ∀ x : ℝ, x ≤ s_i → x ≠ pdmmMinXUpdate G a c i s_i z_in →
      pdmmSubproblemObj G a c (fun u ↦ -u) i z_in (pdmmMinXUpdate G a c i s_i z_in) <
        pdmmSubproblemObj G a c (fun u ↦ -u) i z_in x := by
  intro x hx hne
  have hfun : (fun u : ℝ ↦ -u) = fun u : ℝ ↦ (-1 : ℝ) * u := by funext u; ring
  rw [hfun]
  have hcd : 0 < c * (G.degree i : ℝ) := mul_pos hc (Nat.cast_pos.mpr hdeg)
  set u := pdmmMinThreshold G a c i z_in
  set B := ∑ j : G.neighborFinset i, a i j.1 * z_in j
  have hu : -1 + B + c * (G.degree i : ℝ) * u = 0 := by
    have hmul : c * (G.degree i : ℝ) * u = 1 - B := mul_div_cancel₀ _ (ne_of_gt hcd)
    linarith
  have hopt : 0 ≤ (-1 + B + c * (G.degree i : ℝ) * pdmmMinXUpdate G a c i s_i z_in) *
      (x - pdmmMinXUpdate G a c i s_i z_in) := by
    rw [pdmmMinXUpdate]
    by_cases hsu : s_i ≤ u
    · rw [min_eq_right hsu]
      have hcoef : -1 + B + c * (G.degree i : ℝ) * s_i ≤ 0 := by
        have hmul := mul_le_mul_of_nonneg_left hsu (le_of_lt hcd); linarith
      exact mul_nonneg_of_nonpos_of_nonpos hcoef (sub_nonpos.mpr hx)
    · push Not at hsu; rw [min_eq_left (le_of_lt hsu), hu, zero_mul]
  have hdiff := linear_subproblem_diff_ge ha c (-1) i z_in hopt
  have hsq : 0 < (c * (G.degree i : ℝ) / 2) * (x - pdmmMinXUpdate G a c i s_i z_in) ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith

/-- Exact non-strict optimality of `pdmmMinXUpdate` on `{x | x ≤ s_i}` for `f(x) = -x`. -/
theorem pdmmSubproblemObj_pdmmMinXUpdate_le (ha : EdgeIncidence G a) {c : ℝ} (hc : 0 < c)
    {i : V} (hdeg : 0 < G.degree i) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ)
    {x : ℝ} (hx : x ≤ s_i) :
    pdmmSubproblemObj G a c (fun u ↦ -u) i z_in (pdmmMinXUpdate G a c i s_i z_in) ≤
      pdmmSubproblemObj G a c (fun u ↦ -u) i z_in x := by
  by_cases h : x = pdmmMinXUpdate G a c i s_i z_in
  · subst h; exact le_rfl
  · exact le_of_lt (pdmmMinXUpdate_isUniqueMinimizer ha hc hdeg s_i z_in x hx h)

/-- Unconstrained strict global optimality of `pdmmMaxThreshold` on all of `ℝ` for `f(x) = x`,
corresponding to an already-identified node in top-`K` aggregation. -/
theorem pdmmMaxThreshold_isUniqueMinimizer (ha : EdgeIncidence G a) {c : ℝ} (hc : 0 < c)
    {i : V} (hdeg : 0 < G.degree i) (z_in : G.neighborFinset i → ℝ) :
    ∀ x : ℝ, x ≠ pdmmMaxThreshold G a c i z_in →
      pdmmSubproblemObj G a c (fun u ↦ u) i z_in (pdmmMaxThreshold G a c i z_in) <
        pdmmSubproblemObj G a c (fun u ↦ u) i z_in x := by
  intro x hne
  have hfun : (fun u : ℝ ↦ u) = fun u : ℝ ↦ (1 : ℝ) * u := by funext u; ring
  rw [hfun]
  have hcd : 0 < c * (G.degree i : ℝ) := mul_pos hc (Nat.cast_pos.mpr hdeg)
  set B := ∑ j : G.neighborFinset i, a i j.1 * z_in j
  have hu : 1 + B + c * (G.degree i : ℝ) * pdmmMaxThreshold G a c i z_in = 0 := by
    have hmul : c * (G.degree i : ℝ) * pdmmMaxThreshold G a c i z_in = -1 - B :=
      mul_div_cancel₀ _ (ne_of_gt hcd)
    linarith
  have hdiff := linear_subproblem_diff_ge ha c 1 i z_in (x := x)
    (y := pdmmMaxThreshold G a c i z_in) (by rw [hu, zero_mul])
  have hsq : 0 < (c * (G.degree i : ℝ) / 2) * (x - pdmmMaxThreshold G a c i z_in) ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith

/-- Unified strict global optimality for two-slope piecewise linear costs
`g(r) = if 0 ≤ r then β * r else α * r` with `α ≤ β`. -/
private lemma twoSlope_isUniqueMinimizer (ha : EdgeIncidence G a) {c : ℝ} (hc : 0 < c)
    {i : V} (hdeg : 0 < G.degree i) {α β : ℝ} (hαβ : α ≤ β)
    (s_i : ℝ) (z_in : G.neighborFinset i → ℝ) :
    let g : ℝ → ℝ := fun r ↦ if 0 ≤ r then β * r else α * r
    let B : ℝ := ∑ j : G.neighborFinset i, a i j.1 * z_in j
    let u₁ : ℝ := (-β - B) / (c * G.degree i)
    let u₂ : ℝ := (-α - B) / (c * G.degree i)
    let y : ℝ := if u₁ > s_i then u₁ else if u₂ < s_i then u₂ else s_i
    ∀ x : ℝ, x ≠ y →
      pdmmSubproblemObj G a c (fun u ↦ g (u - s_i)) i z_in y <
        pdmmSubproblemObj G a c (fun u ↦ g (u - s_i)) i z_in x := by
  intro g B u₁ u₂ y x hne
  have hcd : 0 < c * (G.degree i : ℝ) := mul_pos hc (Nat.cast_pos.mpr hdeg)
  have hu₁ : B + c * (G.degree i : ℝ) * u₁ = -β := by
    have hmul : c * (G.degree i : ℝ) * u₁ = -β - B := mul_div_cancel₀ _ (ne_of_gt hcd)
    linarith
  have hu₂ : B + c * (G.degree i : ℝ) * u₂ = -α := by
    have hmul : c * (G.degree i : ℝ) * u₂ = -α - B := mul_div_cancel₀ _ (ne_of_gt hcd)
    linarith
  rw [← sub_pos, pdmmSubproblemObj_def, pdmmSubproblemObj_def,
    pdmmSubproblemObj_sub_eq_aux ha c (fun u ↦ g (u - s_i))]
  have hsq : 0 < (c * (G.degree i : ℝ) / 2) * (x - y) ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  suffices hsub : 0 ≤ (g (x - s_i) - g (y - s_i)) + (B + c * (G.degree i : ℝ) * y) * (x - y) by
    linarith
  dsimp only [y]
  split_ifs with h₁ h₂
  · have hy_pos : 0 ≤ u₁ - s_i := sub_nonneg.mpr (le_of_lt h₁)
    dsimp only [g]
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hy_pos hnot, hu₁]
    have hsimp : ((if 0 ≤ x - s_i then β * (x - s_i) else α * (x - s_i)) - β * (u₁ - s_i)) +
        (-β) * (x - u₁) =
        (if 0 ≤ x - s_i then β * (x - s_i) else α * (x - s_i)) - β * (x - s_i) := by ring
    rw [hsimp]; split_ifs with hx
    · linarith
    · push Not at hx; exact sub_nonneg.mpr (mul_le_mul_of_nonpos_right hαβ (le_of_lt hx))
  · have hy_neg : ¬ 0 ≤ u₂ - s_i := not_le.mpr (sub_neg.mpr h₂)
    dsimp only [g]
    rw [ite_eq_right_iff.mpr fun hpos ↦ absurd hpos hy_neg, hu₂]
    have hsimp : ((if 0 ≤ x - s_i then β * (x - s_i) else α * (x - s_i)) - α * (u₂ - s_i)) +
        (-α) * (x - u₂) =
        (if 0 ≤ x - s_i then β * (x - s_i) else α * (x - s_i)) - α * (x - s_i) := by ring
    rw [hsimp]; split_ifs with hx
    · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hαβ hx)
    · linarith
  · push Not at h₁ h₂
    dsimp only [g]
    have hgs : (if 0 ≤ s_i - s_i then β * (s_i - s_i) else α * (s_i - s_i)) = 0 := by simp
    rw [hgs, sub_zero]
    have hlow : -β ≤ B + c * (G.degree i : ℝ) * s_i := by
      have hmul := mul_le_mul_of_nonneg_left h₁ (le_of_lt hcd); linarith
    have hhigh : B + c * (G.degree i : ℝ) * s_i ≤ -α := by
      have hmul := mul_le_mul_of_nonneg_left h₂ (le_of_lt hcd); linarith
    split_ifs with hx
    · have hcoef : 0 ≤ β + (B + c * (G.degree i : ℝ) * s_i) := by linarith
      calc 0 ≤ (β + (B + c * (G.degree i : ℝ) * s_i)) * (x - s_i) := mul_nonneg hcoef hx
        _ = β * (x - s_i) + (B + c * (G.degree i : ℝ) * s_i) * (x - s_i) := by ring
    · push Not at hx
      have hcoef : α + (B + c * (G.degree i : ℝ) * s_i) ≤ 0 := by linarith
      calc 0 ≤ (α + (B + c * (G.degree i : ℝ) * s_i)) * (x - s_i) :=
          mul_nonneg_of_nonpos_of_nonpos hcoef (le_of_lt hx)
        _ = α * (x - s_i) + (B + c * (G.degree i : ℝ) * s_i) * (x - s_i) := by ring

/-- Strict uniqueness of `pdmmMedXUpdate` as the global minimizer of the median-consensus PDMM
subproblem on all of `ℝ` for `f(x) = |x - s_i|` under `EdgeIncidence G a`, `0 < c`, and
`0 < G.degree i`. -/
theorem pdmmMedXUpdate_isUniqueMinimizer (ha : EdgeIncidence G a) {c : ℝ} (hc : 0 < c)
    {i : V} (hdeg : 0 < G.degree i) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ) :
    ∀ x : ℝ, x ≠ pdmmMedXUpdate G a c i s_i z_in →
      pdmmSubproblemObj G a c (fun u ↦ |u - s_i|) i z_in (pdmmMedXUpdate G a c i s_i z_in) <
        pdmmSubproblemObj G a c (fun u ↦ |u - s_i|) i z_in x := by
  have hfun : (fun u : ℝ ↦ |u - s_i|) =
      fun u ↦ if 0 ≤ u - s_i then (1 : ℝ) * (u - s_i) else (-1 : ℝ) * (u - s_i) := by
    funext u; split_ifs with hr
    · rw [abs_of_nonneg hr, one_mul]
    · push Not at hr; rw [abs_of_neg hr]; ring
  have hy_eq :
      (if (-1 - ∑ j : G.neighborFinset i, a i j.1 * z_in j) / (c * G.degree i) > s_i then
        (-1 - ∑ j : G.neighborFinset i, a i j.1 * z_in j) / (c * G.degree i)
      else if (-(-1) - ∑ j : G.neighborFinset i, a i j.1 * z_in j) / (c * G.degree i) < s_i then
        (-(-1) - ∑ j : G.neighborFinset i, a i j.1 * z_in j) / (c * G.degree i)
      else s_i) = pdmmMedXUpdate G a c i s_i z_in := by
    norm_num [pdmmMedXUpdate_def, pdmmMedLowerThreshold, pdmmMedUpperThreshold,
      pdmmMaxThreshold, pdmmMinThreshold]
    rfl
  have h := twoSlope_isUniqueMinimizer ha hc hdeg (α := -1) (β := 1) (by norm_num) s_i z_in
  dsimp only at h
  rw [hy_eq, ← hfun] at h
  exact h

/-- Exact non-strict global optimality of `pdmmMedXUpdate` on all of `ℝ` for `f(x) = |x - s_i|`. -/
theorem pdmmSubproblemObj_pdmmMedXUpdate_le (ha : EdgeIncidence G a) {c : ℝ} (hc : 0 < c)
    {i : V} (hdeg : 0 < G.degree i) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ) (x : ℝ) :
    pdmmSubproblemObj G a c (fun u ↦ |u - s_i|) i z_in (pdmmMedXUpdate G a c i s_i z_in) ≤
      pdmmSubproblemObj G a c (fun u ↦ |u - s_i|) i z_in x := by
  by_cases h : x = pdmmMedXUpdate G a c i s_i z_in
  · subst h; exact le_rfl
  · exact le_of_lt (pdmmMedXUpdate_isUniqueMinimizer ha hc hdeg s_i z_in x h)

/-- Strict uniqueness of `pdmmQuantileXUpdate` as the global minimizer of the `q`-quantile
consensus PDMM subproblem on all of `ℝ` for `f(x) = quantileLoss q (x - s_i)` when `0 < q ∧ q < 1`,
under `EdgeIncidence G a`, `0 < c`, and `0 < G.degree i`. -/
theorem pdmmQuantileXUpdate_isUniqueMinimizer (ha : EdgeIncidence G a) {c : ℝ} (hc : 0 < c)
    {q : ℝ} (hq : 0 < q ∧ q < 1) {i : V} (hdeg : 0 < G.degree i)
    (s_i : ℝ) (z_in : G.neighborFinset i → ℝ) :
    ∀ x : ℝ, x ≠ pdmmQuantileXUpdate G a c q i s_i z_in →
      pdmmSubproblemObj G a c (fun u ↦ quantileLoss q (u - s_i)) i z_in
          (pdmmQuantileXUpdate G a c q i s_i z_in) <
        pdmmSubproblemObj G a c (fun u ↦ quantileLoss q (u - s_i)) i z_in x := by
  have hy_eq :
      (if (-q - ∑ j : G.neighborFinset i, a i j.1 * z_in j) / (c * G.degree i) > s_i then
        (-q - ∑ j : G.neighborFinset i, a i j.1 * z_in j) / (c * G.degree i)
      else if (-(q - 1) - ∑ j : G.neighborFinset i, a i j.1 * z_in j) / (c * G.degree i) < s_i then
        (-(q - 1) - ∑ j : G.neighborFinset i, a i j.1 * z_in j) / (c * G.degree i)
      else s_i) = pdmmQuantileXUpdate G a c q i s_i z_in := by
    have hneg : -(q - 1) = 1 - q := by ring
    rw [hneg]; rfl
  have h := twoSlope_isUniqueMinimizer ha hc hdeg (α := q - 1) (β := q)
    (by linarith [hq.1, hq.2]) s_i z_in
  dsimp only at h
  rw [hy_eq] at h
  exact h

/-- Exact non-strict global optimality of `pdmmQuantileXUpdate` on all of `ℝ` for
`f(x) = quantileLoss q (x - s_i)` when `0 < q ∧ q < 1`. -/
theorem pdmmSubproblemObj_pdmmQuantileXUpdate_le (ha : EdgeIncidence G a) {c : ℝ} (hc : 0 < c)
    {q : ℝ} (hq : 0 < q ∧ q < 1) {i : V} (hdeg : 0 < G.degree i)
    (s_i : ℝ) (z_in : G.neighborFinset i → ℝ) (x : ℝ) :
    pdmmSubproblemObj G a c (fun u ↦ quantileLoss q (u - s_i)) i z_in
        (pdmmQuantileXUpdate G a c q i s_i z_in) ≤
      pdmmSubproblemObj G a c (fun u ↦ quantileLoss q (u - s_i)) i z_in x := by
  by_cases h : x = pdmmQuantileXUpdate G a c q i s_i z_in
  · subst h; exact le_rfl
  · exact le_of_lt (pdmmQuantileXUpdate_isUniqueMinimizer ha hc hq hdeg s_i z_in x h)

end SubproblemOptimality

section RecurrenceAndReconstruction

/-- Two-step algebraic identity for `pdmmDualUpdate` when `a j i = -a i j`. -/
lemma pdmmDualUpdate_sub_pdmmDualUpdate {V : Type*} {a : V → V → ℝ} {i j : V}
    (hsym : a j i = -a i j) (c z_ji z_ij x₀_i x₀_j x₁_i : ℝ) :
    pdmmDualUpdate a c i j
        (pdmmDualUpdate a c i j z_ji z_ij x₀_i)
        (pdmmDualUpdate a c j i z_ij z_ji x₀_j)
        x₁_i -
      pdmmDualUpdate a c i j z_ji z_ij x₀_i =
      c * a i j * (x₁_i - (1 / 2) * x₀_i - (1 / 2) * x₀_j) := by
  rw [pdmmDualUpdate_def, pdmmDualUpdate_def, pdmmDualUpdate_def, hsym]; ring

/-- Matrix-indexed variant of `pdmmDualUpdate_sub_eq` for `z : ℕ → V → V → ℝ`. -/
theorem pdmmDualUpdate_sub_eq_matrix {V : Type*} {G : SimpleGraph V} {a : V → V → ℝ}
    (ha : EdgeIncidence G a) (c : ℝ) (x : ℕ → V → ℝ) (z : ℕ → V → V → ℝ)
    (hz : ∀ t : ℕ, ∀ i j : V, G.Adj i j →
      z (t + 1) j i = pdmmDualUpdate a c i j (z t j i) (z t i j) (x t i))
    (t : ℕ) {i j : V} (hadj : G.Adj i j) :
    z (t + 2) j i - z (t + 1) j i =
      c * a i j * (x (t + 1) i - (1 / 2) * x t i - (1 / 2) * x t j) := by
  rw [hz (t + 1) i j hadj, hz t i j hadj, hz t j i hadj.symm]
  exact pdmmDualUpdate_sub_pdmmDualUpdate (ha.neg_symm hadj.symm) c
    (z t j i) (z t i j) (x t i) (x t j) (x (t + 1) i)

/-- Two-step linear dual recurrence for any primal sequence `x : ℕ → V → ℝ` and neighbor-indexed
dual sequence `z` satisfying `pdmmDualUpdate` along an edge `G.Adj i j`. -/
theorem pdmmDualUpdate_sub_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : V → V → ℝ}
    (ha : EdgeIncidence G a) (c : ℝ)
    (x : ℕ → V → ℝ) (z : ℕ → ∀ u : V, G.neighborFinset u → ℝ)
    (hz : ∀ t : ℕ, ∀ (u : V) (v : G.neighborFinset u),
      z (t + 1) u v = pdmmDualUpdate a c v.1 u (z t u v)
        (z t v.1 ⟨u, (G.mem_neighborFinset v.1 u).mpr
          ((G.mem_neighborFinset u v.1).mp v.2).symm⟩)
        (x t v.1))
    (t : ℕ) {i j : V} (hadj : G.Adj i j) :
    z (t + 2) j ⟨i, (G.mem_neighborFinset j i).mpr hadj.symm⟩ -
      z (t + 1) j ⟨i, (G.mem_neighborFinset j i).mpr hadj.symm⟩ =
      c * a i j * (x (t + 1) i - (1 / 2) * x t i - (1 / 2) * x t j) := by
  let hi : i ∈ G.neighborFinset j := (G.mem_neighborFinset j i).mpr hadj.symm
  let hj : j ∈ G.neighborFinset i := (G.mem_neighborFinset i j).mpr hadj
  rw [hz (t + 1) j ⟨i, hi⟩, hz t j ⟨i, hi⟩, hz t i ⟨j, hj⟩]
  exact pdmmDualUpdate_sub_pdmmDualUpdate (ha.neg_symm hadj.symm) c
    (z t j ⟨i, hi⟩) (z t i ⟨j, hj⟩) (x t i) (x t j) (x (t + 1) i)

/-- One-step difference of `pdmmMaxThreshold` in terms of dual increments. -/
theorem pdmmMaxThreshold_succ_sub {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (z : ℕ → ∀ u : V, G.neighborFinset u → ℝ) (t : ℕ) (j : V) :
    pdmmMaxThreshold G a c j (z (t + 1) j) - pdmmMaxThreshold G a c j (z t j) =
      -(∑ k : G.neighborFinset j, a j k.1 * (z (t + 1) j k - z t j k)) / (c * G.degree j) := by
  rw [pdmmMaxThreshold, pdmmMaxThreshold, ← sub_div]
  congr 1
  have hsum :
      (∑ k : G.neighborFinset j, a j k.1 * z (t + 1) j k) -
        (∑ k : G.neighborFinset j, a j k.1 * z t j k) =
        ∑ k : G.neighborFinset j, a j k.1 * (z (t + 1) j k - z t j k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Two-step linear recurrence for the maximum-consensus threshold `u_j^{(t)}`: `u_j^{(t+2)} -
u_j^{(t+1)}` depends purely on `x^{(t+1)}` and `x^{(t)}` of `j` and its neighbors, with `c`
canceling out when `c ≠ 0`. -/
theorem pdmmMaxThreshold_sub_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : V → V → ℝ}
    (ha : EdgeIncidence G a) {c : ℝ} (hc : c ≠ 0)
    (x : ℕ → V → ℝ) (z : ℕ → ∀ u : V, G.neighborFinset u → ℝ)
    (hz : ∀ t : ℕ, ∀ (u : V) (v : G.neighborFinset u),
      z (t + 1) u v = pdmmDualUpdate a c v.1 u (z t u v)
        (z t v.1 ⟨u, (G.mem_neighborFinset v.1 u).mpr
          ((G.mem_neighborFinset u v.1).mp v.2).symm⟩)
        (x t v.1))
    (t : ℕ) (j : V) :
    pdmmMaxThreshold G a c j (z (t + 2) j) - pdmmMaxThreshold G a c j (z (t + 1) j) =
      (∑ k ∈ G.neighborFinset j, (x (t + 1) k - (1 / 2) * x t k - (1 / 2) * x t j)) /
        (G.degree j : ℝ) := by
  rw [pdmmMaxThreshold_succ_sub G a c z (t + 1) j]
  have hterm : ∀ k : G.neighborFinset j,
      a j k.1 * (z (t + 2) j k - z (t + 1) j k) =
        -c * (x (t + 1) k.1 - (1 / 2) * x t k.1 - (1 / 2) * x t j) := by
    intro k
    have hadj : G.Adj k.1 j := ((G.mem_neighborFinset j k.1).mp k.2).symm
    have hdz : z (t + 2) j k - z (t + 1) j k =
        c * a k.1 j * (x (t + 1) k.1 - (1 / 2) * x t k.1 - (1 / 2) * x t j) :=
      pdmmDualUpdate_sub_eq ha c x z hz t hadj
    rw [hdz]
    have hmul : a j k.1 * a k.1 j = -1 := ha.mul_symm hadj.symm
    calc a j k.1 * (c * a k.1 j * (x (t + 1) k.1 - (1 / 2) * x t k.1 - (1 / 2) * x t j)) =
          c * (a j k.1 * a k.1 j) * (x (t + 1) k.1 - (1 / 2) * x t k.1 - (1 / 2) * x t j) := by
          ring
      _ = -c * (x (t + 1) k.1 - (1 / 2) * x t k.1 - (1 / 2) * x t j) := by rw [hmul]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum,
    Finset.sum_coe_sort (G.neighborFinset j)
      (fun k ↦ x (t + 1) k - (1 / 2) * x t k - (1 / 2) * x t j)]
  have hneg : -(-c * ∑ k ∈ G.neighborFinset j,
      (x (t + 1) k - (1 / 2) * x t k - (1 / 2) * x t j)) =
      c * ∑ k ∈ G.neighborFinset j, (x (t + 1) k - (1 / 2) * x t k - (1 / 2) * x t j) := by ring
  rw [hneg]
  exact mul_div_mul_left _ _ hc

/-- When node `j` remains in the active regime `s j ≤ pdmmMaxThreshold` at steps `t + 1` and
`t + 2` of `pdmmMaxTrajectory`, its primal increment `x^{(t+2)}_j - x^{(t+1)}_j` satisfies the
exact linear two-step recurrence in terms of `x^{(t+1)}` and `x^{(t)}`. -/
theorem pdmmMaxTrajectory_active_sub_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : V → V → ℝ}
    (ha : EdgeIncidence G a) {c : ℝ} (hc : c ≠ 0)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (t : ℕ) (j : V)
    (h1 : s j ≤ pdmmMaxThreshold G a c j ((pdmmMaxTrajectory G a c s z₀ (t + 1)).2 j))
    (h2 : s j ≤ pdmmMaxThreshold G a c j ((pdmmMaxTrajectory G a c s z₀ (t + 2)).2 j)) :
    (pdmmMaxTrajectory G a c s z₀ (t + 2)).1 j -
      (pdmmMaxTrajectory G a c s z₀ (t + 1)).1 j =
      (∑ k ∈ G.neighborFinset j,
        ((pdmmMaxTrajectory G a c s z₀ (t + 1)).1 k -
          (1 / 2) * (pdmmMaxTrajectory G a c s z₀ t).1 k -
          (1 / 2) * (pdmmMaxTrajectory G a c s z₀ t).1 j)) / (G.degree j : ℝ) := by
  have hx1 : (pdmmMaxTrajectory G a c s z₀ (t + 1)).1 j =
      pdmmMaxThreshold G a c j ((pdmmMaxTrajectory G a c s z₀ (t + 1)).2 j) := max_eq_left h1
  have hx2 : (pdmmMaxTrajectory G a c s z₀ (t + 2)).1 j =
      pdmmMaxThreshold G a c j ((pdmmMaxTrajectory G a c s z₀ (t + 2)).2 j) := max_eq_left h2
  rw [hx2, hx1]
  exact pdmmMaxThreshold_sub_eq ha hc
    (fun τ ↦ (pdmmMaxTrajectory G a c s z₀ τ).1)
    (fun τ ↦ (pdmmMaxTrajectory G a c s z₀ τ).2) (fun _ _ _ ↦ rfl) t j

/-- Deterministic dual reconstruction function mapping `(z₀, (x^{(0)}, …, x^{(t-1)}))` to the
dual state `z^{(t)}` via the `pdmmDualStep` recurrence. -/
def dualFromPrimal {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) :
    (t : ℕ) → (∀ i : V, G.neighborFinset i → ℝ) × (Fin t → V → ℝ) →
      (∀ i : V, G.neighborFinset i → ℝ)
  | 0, p => p.1
  | t + 1, p =>
    let zPrev := dualFromPrimal G a c t (p.1, fun τ : Fin t ↦ p.2 τ.castSucc)
    pdmmDualStep G a c (p.2 (Fin.last t)) zPrev

/-- Exact dual reconstruction theorem: for ANY primal sequence `x` and dual sequence `z`
satisfying the `pdmmDualUpdate` recurrence, `z t` is identically equal to
`dualFromPrimal G a c t (z 0, fun τ : Fin t ↦ x τ.1)`. -/
theorem dualFromPrimal_eq_of_pdmm {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (x : ℕ → V → ℝ) (z : ℕ → ∀ i : V, G.neighborFinset i → ℝ)
    (hz : ∀ t : ℕ, ∀ (u : V) (v : G.neighborFinset u),
      z (t + 1) u v = pdmmDualUpdate a c v.1 u (z t u v)
        (z t v.1 ⟨u, (G.mem_neighborFinset v.1 u).mpr
          ((G.mem_neighborFinset u v.1).mp v.2).symm⟩)
        (x t v.1))
    (t : ℕ) :
    dualFromPrimal G a c t (z 0, fun τ : Fin t ↦ x τ.1) = z t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change pdmmDualStep G a c (x t)
      (dualFromPrimal G a c t (z 0, fun τ : Fin t ↦ x τ.1)) = z (t + 1)
    rw [ih]
    funext u v
    exact (hz t u v).symm

/-- Specialization of `dualFromPrimal_eq_of_pdmm` to any `pdmmTrajectory` (including
`pdmmMaxTrajectory`, `pdmmMinTrajectory`, `pdmmTopKTrajectory`, `pdmmMedTrajectory`, and
`pdmmQuantileTrajectory`). -/
theorem dualFromPrimal_eq_pdmmTrajectory {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (t : ℕ) :
    dualFromPrimal G a c t
        (z₀, fun τ : Fin t ↦ (pdmmTrajectory G a c xUp s z₀ τ.1).1) =
      (pdmmTrajectory G a c xUp s z₀ t).2 :=
  dualFromPrimal_eq_of_pdmm G a c
    (fun τ ↦ (pdmmTrajectory G a c xUp s z₀ τ).1)
    (fun τ ↦ (pdmmTrajectory G a c xUp s z₀ τ).2) (fun _ _ _ ↦ rfl) t

/-- Borel measurability of `pdmmDualStep` as a function of `(x, z)`. -/
private lemma measurable_pdmmDualStep {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ) :
    Measurable (fun p : (V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ) ↦
      pdmmDualStep G a c p.1 p.2) := by
  refine Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ ?_
  let hj : G.neighborFinset i.1 :=
    ⟨j, (G.mem_neighborFinset i.1 j).mpr ((G.mem_neighborFinset j i.1).mp i.2).symm⟩
  have hz_ji : Measurable (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦ p.2 j i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)
  have hz_ij :
      Measurable (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦ p.2 i.1 hj) :=
    (measurable_pi_apply hj).comp ((measurable_pi_apply i.1).comp measurable_snd)
  have hx_i : Measurable (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦ p.1 i.1) :=
    (measurable_pi_apply i.1).comp measurable_fst
  change Measurable fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦
    (1 / 2) * p.2 j i + (1 / 2) * (p.2 i.1 hj + 2 * c * a i.1 j * p.1 i.1)
  exact (measurable_const.mul hz_ji).add
    (measurable_const.mul (hz_ij.add (measurable_const.mul hx_i)))

/-- Borel measurability of `dualFromPrimal G a c t` for every `t : ℕ`. -/
theorem measurable_dualFromPrimal {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ) (t : ℕ) :
    Measurable (dualFromPrimal G a c t) := by
  induction t with
  | zero => exact measurable_fst
  | succ t ih =>
    have hsub : Measurable
        (fun p : (∀ i : V, G.neighborFinset i → ℝ) × (Fin (t + 1) → V → ℝ) ↦
          (p.1, fun τ : Fin t ↦ p.2 (Fin.castSucc τ))) :=
      measurable_fst.prodMk
        (Measurable.of_eval fun τ ↦ (measurable_pi_apply (Fin.castSucc τ)).comp measurable_snd)
    have hzPrev : Measurable
        (fun p : (∀ i : V, G.neighborFinset i → ℝ) × (Fin (t + 1) → V → ℝ) ↦
          dualFromPrimal G a c t (p.1, fun τ : Fin t ↦ p.2 (Fin.castSucc τ))) :=
      ih.comp hsub
    have hxLast : Measurable
        (fun p : (∀ i : V, G.neighborFinset i → ℝ) × (Fin (t + 1) → V → ℝ) ↦
          p.2 (Fin.last t)) :=
      (measurable_pi_apply (Fin.last t)).comp measurable_snd
    exact (measurable_pdmmDualStep G a c).comp (hxLast.prodMk hzPrev)

end RecurrenceAndReconstruction

section WindowsDualityAndMeasurability

private lemma pos_div_mul_degree_strictAnti_c {κ c₁ c₂ : ℝ} {d : ℕ}
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hd : 0 < d) :
    κ / (c₂ * d) < κ / (c₁ * d) :=
  div_lt_div_of_pos_left hκ (mul_pos hc₁ (Nat.cast_pos.mpr hd))
    (mul_lt_mul_of_pos_right hc₁₂ (Nat.cast_pos.mpr hd))

private lemma pos_div_mul_degree_strictAnti_degree {κ c : ℝ} {d₁ d₂ : ℕ}
    (hκ : 0 < κ) (hc : 0 < c) (hd₁ : 1 ≤ d₁) (hd₁₂ : d₁ < d₂) :
    κ / (c * d₂) < κ / (c * d₁) :=
  div_lt_div_of_pos_left hκ (mul_pos hc (Nat.cast_pos.mpr (by omega)))
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hd₁₂) hc)

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)

/-- Exact formula `2 / (c * G.degree i)` for the width of the median sensitive interval. -/
theorem medWindowWidth_eq (i : V) (z_in : G.neighborFinset i → ℝ) :
    pdmmMedUpperThreshold G a c i z_in - pdmmMedLowerThreshold G a c i z_in =
      2 / (c * G.degree i) := by
  rw [pdmmMedUpperThreshold, pdmmMedLowerThreshold, pdmmMaxThreshold, pdmmMinThreshold,
    ← sub_div]
  congr 1; ring

/-- Positivity of the median sensitive window width when `0 < c` and `0 < G.degree i`. -/
theorem medWindowWidth_pos {c : ℝ} (hc : 0 < c) {i : V} (hdeg : 0 < G.degree i)
    (z_in : G.neighborFinset i → ℝ) :
    0 < pdmmMedUpperThreshold G a c i z_in - pdmmMedLowerThreshold G a c i z_in := by
  rw [medWindowWidth_eq]; exact div_pos (by norm_num) (mul_pos hc (Nat.cast_pos.mpr hdeg))

/-- Strict decrease of the median sensitive window width with respect to `c > 0`. -/
theorem medWindowWidth_strictAnti_c {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    {i : V} (hdeg : 0 < G.degree i) (z_in : G.neighborFinset i → ℝ) :
    pdmmMedUpperThreshold G a c₂ i z_in - pdmmMedLowerThreshold G a c₂ i z_in <
      pdmmMedUpperThreshold G a c₁ i z_in - pdmmMedLowerThreshold G a c₁ i z_in := by
  rw [medWindowWidth_eq, medWindowWidth_eq]
  exact pos_div_mul_degree_strictAnti_c (by norm_num) hc₁ hc₁₂ hdeg

omit [Fintype V] G [DecidableRel G.Adj] a c in
/-- Strict decrease of the median sensitive window width with respect to vertex degree
`G.degree i ≥ 1`. -/
theorem medWindowWidth_strictAnti_degree {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (a₁ : V₁ → V₁ → ℝ)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (a₂ : V₂ → V₂ → ℝ)
    {c : ℝ} (hc : 0 < c) {i₁ : V₁} {i₂ : V₂}
    (hdeg₁ : 1 ≤ G₁.degree i₁) (hdeg₁₂ : G₁.degree i₁ < G₂.degree i₂)
    (z₁ : G₁.neighborFinset i₁ → ℝ) (z₂ : G₂.neighborFinset i₂ → ℝ) :
    pdmmMedUpperThreshold G₂ a₂ c i₂ z₂ - pdmmMedLowerThreshold G₂ a₂ c i₂ z₂ <
      pdmmMedUpperThreshold G₁ a₁ c i₁ z₁ - pdmmMedLowerThreshold G₁ a₁ c i₁ z₁ := by
  rw [medWindowWidth_eq, medWindowWidth_eq]
  exact pos_div_mul_degree_strictAnti_degree (by norm_num) hc hdeg₁ hdeg₁₂

/-- Exact formula `1 / (c * G.degree i)` for the width of the `q`-quantile sensitive interval. -/
theorem quantileWindowWidth_eq (q : ℝ) (i : V) (z_in : G.neighborFinset i → ℝ) :
    pdmmQuantileUpperThreshold G a c q i z_in - pdmmQuantileLowerThreshold G a c q i z_in =
      1 / (c * G.degree i) := by
  rw [pdmmQuantileUpperThreshold, pdmmQuantileLowerThreshold, ← sub_div]; congr 1; ring

/-- Positivity of the `q`-quantile sensitive window width when `0 < c` and `0 < G.degree i`. -/
theorem quantileWindowWidth_pos {c : ℝ} (hc : 0 < c) (q : ℝ) {i : V} (hdeg : 0 < G.degree i)
    (z_in : G.neighborFinset i → ℝ) :
    0 < pdmmQuantileUpperThreshold G a c q i z_in - pdmmQuantileLowerThreshold G a c q i z_in := by
  rw [quantileWindowWidth_eq]; exact div_pos zero_lt_one (mul_pos hc (Nat.cast_pos.mpr hdeg))

/-- Strict decrease of the `q`-quantile sensitive window width with respect to `c > 0`. -/
theorem quantileWindowWidth_strictAnti_c {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (q : ℝ)
    {i : V} (hdeg : 0 < G.degree i) (z_in : G.neighborFinset i → ℝ) :
    pdmmQuantileUpperThreshold G a c₂ q i z_in - pdmmQuantileLowerThreshold G a c₂ q i z_in <
      pdmmQuantileUpperThreshold G a c₁ q i z_in - pdmmQuantileLowerThreshold G a c₁ q i z_in := by
  rw [quantileWindowWidth_eq, quantileWindowWidth_eq]
  exact pos_div_mul_degree_strictAnti_c zero_lt_one hc₁ hc₁₂ hdeg

omit [Fintype V] G [DecidableRel G.Adj] a c in
/-- Strict decrease of the `q`-quantile sensitive window width with respect to vertex degree
`G.degree i ≥ 1`. -/
theorem quantileWindowWidth_strictAnti_degree {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (a₁ : V₁ → V₁ → ℝ)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (a₂ : V₂ → V₂ → ℝ)
    {c : ℝ} (hc : 0 < c) (q : ℝ) {i₁ : V₁} {i₂ : V₂}
    (hdeg₁ : 1 ≤ G₁.degree i₁) (hdeg₁₂ : G₁.degree i₁ < G₂.degree i₂)
    (z₁ : G₁.neighborFinset i₁ → ℝ) (z₂ : G₂.neighborFinset i₂ → ℝ) :
    pdmmQuantileUpperThreshold G₂ a₂ c q i₂ z₂ - pdmmQuantileLowerThreshold G₂ a₂ c q i₂ z₂ <
      pdmmQuantileUpperThreshold G₁ a₁ c q i₁ z₁ - pdmmQuantileLowerThreshold G₁ a₁ c q i₁ z₁ := by
  rw [quantileWindowWidth_eq, quantileWindowWidth_eq]
  exact pos_div_mul_degree_strictAnti_degree zero_lt_one hc hdeg₁ hdeg₁₂

/-- Sign duality between maximum and minimum consensus thresholds: negating `z_in` negates and
exchanges `pdmmMaxThreshold` and `pdmmMinThreshold`. -/
lemma pdmmMaxThreshold_neg (i : V) (z_in : G.neighborFinset i → ℝ) :
    pdmmMaxThreshold G a c i (-z_in) = -pdmmMinThreshold G a c i z_in := by
  have hsum : ∑ j : G.neighborFinset i, a i j.1 * (-z_in) j =
      -(∑ j : G.neighborFinset i, a i j.1 * z_in j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Pi.neg_apply]
  rw [pdmmMaxThreshold, pdmmMinThreshold, hsum, ← neg_div]
  congr 1; ring

/-- Sign duality between maximum and minimum primal updates. -/
lemma pdmmMaxXUpdate_neg (i : V) (s_i : ℝ) (z_in : G.neighborFinset i → ℝ) :
    pdmmMaxXUpdate G a c i (-s_i) (-z_in) = -pdmmMinXUpdate G a c i s_i z_in := by
  rw [pdmmMaxXUpdate, pdmmMinXUpdate, pdmmMaxThreshold_neg]
  cases le_total (pdmmMinThreshold G a c i z_in) s_i with
  | inl hle => rw [min_eq_left hle, max_eq_left (neg_le_neg hle)]
  | inr hle => rw [min_eq_right hle, max_eq_right (neg_le_neg hle)]

/-- Exact trajectory-level sign duality between maximum and minimum PDMM consensus under
simultaneous negation of inputs `s` and initial dual variables `z₀`. -/
theorem pdmmMax_min_sign_duality (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (t : ℕ) :
    pdmmMaxTrajectory G a c (-s) (-z₀) t =
      (-(pdmmMinTrajectory G a c s z₀ t).1, -(pdmmMinTrajectory G a c s z₀ t).2) := by
  induction t with
  | zero =>
    rw [pdmmMaxTrajectory, pdmmMinTrajectory, pdmmTrajectory_zero, pdmmTrajectory_zero]
    refine Prod.ext (funext fun i ↦ ?_) rfl
    simp only [Pi.neg_apply]; exact pdmmMaxXUpdate_neg G a c i (s i) (z₀ i)
  | succ t ih =>
    have ih₁ : (pdmmMaxTrajectory G a c (-s) (-z₀) t).1 = -(pdmmMinTrajectory G a c s z₀ t).1 :=
      congrArg Prod.fst ih
    have ih₂ : (pdmmMaxTrajectory G a c (-s) (-z₀) t).2 = -(pdmmMinTrajectory G a c s z₀ t).2 :=
      congrArg Prod.snd ih
    have hz_succ : (pdmmMaxTrajectory G a c (-s) (-z₀) (t + 1)).2 =
        -(pdmmMinTrajectory G a c s z₀ (t + 1)).2 := by
      funext j i
      let hj : j ∈ G.neighborFinset i.1 :=
        (G.mem_neighborFinset i.1 j).mpr ((G.mem_neighborFinset j i.1).mp i.2).symm
      change pdmmDualUpdate a c i.1 j ((pdmmMaxTrajectory G a c (-s) (-z₀) t).2 j i)
          ((pdmmMaxTrajectory G a c (-s) (-z₀) t).2 i.1 ⟨j, hj⟩)
          ((pdmmMaxTrajectory G a c (-s) (-z₀) t).1 i.1) =
        -(pdmmDualUpdate a c i.1 j ((pdmmMinTrajectory G a c s z₀ t).2 j i)
          ((pdmmMinTrajectory G a c s z₀ t).2 i.1 ⟨j, hj⟩)
          ((pdmmMinTrajectory G a c s z₀ t).1 i.1))
      rw [ih₁, ih₂]; simp only [Pi.neg_apply, pdmmDualUpdate_def]; ring
    refine Prod.ext (funext fun i ↦ ?_) hz_succ
    change pdmmMaxXUpdate G a c i (-s i) ((pdmmMaxTrajectory G a c (-s) (-z₀) (t + 1)).2 i) =
      -(pdmmMinXUpdate G a c i (s i) ((pdmmMinTrajectory G a c s z₀ (t + 1)).2 i))
    rw [hz_succ]
    exact pdmmMaxXUpdate_neg G a c i (s i) ((pdmmMinTrajectory G a c s z₀ (t + 1)).2 i)

/-- Symmetric sign duality expressing `pdmmMinTrajectory` via negated `pdmmMaxTrajectory`. -/
theorem pdmmMin_max_sign_duality (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (t : ℕ) :
    pdmmMinTrajectory G a c (-s) (-z₀) t =
      (-(pdmmMaxTrajectory G a c s z₀ t).1, -(pdmmMaxTrajectory G a c s z₀ t).2) := by
  have h := pdmmMax_min_sign_duality G a c (-s) (-z₀) t
  rw [neg_neg, neg_neg] at h
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun k ↦ ?_)
  · have h₁ := congrFun (congrArg Prod.fst h) i
    dsimp only at h₁; simp only [Pi.neg_apply] at h₁ ⊢; linarith
  · have h₂ := congrFun (congrFun (congrArg Prod.snd h) i) k
    dsimp only at h₂; simp only [Pi.neg_apply] at h₂ ⊢; linarith

/-- Helper lifting joint measurability of local primal updates to vertex-indexed functions. -/
private lemma measurable_coordUpdate (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (hxUp : ∀ i : V, Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦ xUp i q.1 q.2))
    {α : Type*} [MeasurableSpace α] {f : α → V → ℝ} (hf : Measurable f)
    {g : α → ∀ i : V, G.neighborFinset i → ℝ} (hg : Measurable g) :
    Measurable (fun p : α ↦ fun i : V ↦ xUp i (f p i) (g p i)) :=
  Measurable.of_eval fun i ↦ (hxUp i).comp
    (((measurable_pi_apply i).comp hf).prodMk ((measurable_pi_apply i).comp hg))

/-- Generic Borel measurability of `pdmmTrajectory` at time `t` whenever each local primal update
`xUp i` is jointly Borel measurable in `(s_i, z_in)`. -/
theorem measurable_pdmmTrajectory_at (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (hxUp : ∀ i : V, Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦ xUp i q.1 q.2))
    (t : ℕ) :
    Measurable (fun p : (V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ) ↦
      pdmmTrajectory G a c xUp p.1 p.2 t) := by
  induction t with
  | zero =>
    exact (measurable_coordUpdate G xUp hxUp measurable_fst measurable_snd).prodMk measurable_snd
  | succ t ih =>
    have hzNext : Measurable (fun p : (V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ) ↦
        (pdmmTrajectory G a c xUp p.1 p.2 (t + 1)).2) :=
      (measurable_pdmmDualStep G a c).comp ih
    exact (measurable_coordUpdate G xUp hxUp measurable_fst hzNext).prodMk hzNext

/-- Generic Borel measurability of the full trajectory map `(s, z₀) ↦ pdmmTrajectory G a c xUp s z₀`
across all iterations. -/
theorem measurable_pdmmTrajectory (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (hxUp : ∀ i : V, Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦ xUp i q.1 q.2)) :
    Measurable (fun p : (V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ) ↦
      pdmmTrajectory G a c xUp p.1 p.2) :=
  Measurable.of_eval fun t ↦ measurable_pdmmTrajectory_at G a c xUp hxUp t

/-- Borel measurability of affine threshold functions `(κ - ∑ j, a i j * z_in j) / (c * d_i)`. -/
private lemma measurable_affineThreshold (κ : ℝ) (i : V) :
    Measurable (fun z_in : G.neighborFinset i → ℝ ↦
      (κ - ∑ j : G.neighborFinset i, a i j.1 * z_in j) / (c * G.degree i)) :=
  (measurable_const.sub (Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (measurable_pi_apply j))).div_const (c * G.degree i)

/-- Borel measurability of a two-threshold piecewise primal update. -/
private lemma measurable_twoThresholdUpdate (i : V)
    (u₁ u₂ : (G.neighborFinset i → ℝ) → ℝ) (hu₁ : Measurable u₁) (hu₂ : Measurable u₂) :
    Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦
      if u₁ q.2 > q.1 then u₁ q.2 else if u₂ q.2 < q.1 then u₂ q.2 else q.1) :=
  Measurable.ite (measurableSet_lt measurable_fst (hu₁.comp measurable_snd))
    (hu₁.comp measurable_snd)
    (Measurable.ite (measurableSet_lt (hu₂.comp measurable_snd) measurable_fst)
      (hu₂.comp measurable_snd) measurable_fst)

/-- Borel measurability of the full maximum-consensus trajectory map. -/
theorem measurable_pdmmMaxTrajectory :
    Measurable (fun p : (V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ) ↦
      pdmmMaxTrajectory G a c p.1 p.2) :=
  Measurable.of_eval fun t ↦ measurable_pdmmTrajectory_at G a c (pdmmMaxXUpdate G a c)
    (fun i ↦ ((measurable_affineThreshold G a c (-1) i).comp measurable_snd).max measurable_fst) t

/-- Borel measurability of the full minimum-consensus trajectory map. -/
theorem measurable_pdmmMinTrajectory :
    Measurable (fun p : (V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ) ↦
      pdmmMinTrajectory G a c p.1 p.2) :=
  Measurable.of_eval fun t ↦ measurable_pdmmTrajectory_at G a c (pdmmMinXUpdate G a c)
    (fun i ↦ ((measurable_affineThreshold G a c 1 i).comp measurable_snd).min measurable_fst) t

/-- Borel measurability of the full top-`K` consensus trajectory map. -/
theorem measurable_pdmmTopKTrajectory (S : Finset ℝ) (ε : ℝ) :
    Measurable (fun p : (V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ) ↦
      pdmmTopKTrajectory G a c S ε p.1 p.2) := by
  classical
  refine Measurable.of_eval fun t ↦
    measurable_pdmmTrajectory_at G a c (pdmmTopKXUpdate G a c S ε) (fun i ↦ ?_) t
  have hu : Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦
      pdmmMaxThreshold G a c i q.2) :=
    (measurable_affineThreshold G a c (-1) i).comp measurable_snd
  have hset : MeasurableSet {q : ℝ × (G.neighborFinset i → ℝ) | ∃ s ∈ S, |q.1 - s| ≤ ε} := by
    have heq : {q : ℝ × (G.neighborFinset i → ℝ) | ∃ s ∈ S, |q.1 - s| ≤ ε} =
        ⋃ s ∈ S, {q : ℝ × (G.neighborFinset i → ℝ) | |q.1 - s| ≤ ε} := by ext q; simp
    rw [heq]
    exact Finset.measurableSet_biUnion S fun s _ ↦
      measurableSet_le (measurable_fst.sub measurable_const).norm measurable_const
  exact Measurable.ite hset hu (hu.max measurable_fst)

/-- Borel measurability of the full median-consensus trajectory map. -/
theorem measurable_pdmmMedTrajectory :
    Measurable (fun p : (V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ) ↦
      pdmmMedTrajectory G a c p.1 p.2) :=
  Measurable.of_eval fun t ↦ measurable_pdmmTrajectory_at G a c (pdmmMedXUpdate G a c)
    (fun i ↦ measurable_twoThresholdUpdate G i
      (pdmmMedLowerThreshold G a c i) (pdmmMedUpperThreshold G a c i)
      (measurable_affineThreshold G a c (-1) i) (measurable_affineThreshold G a c 1 i)) t

/-- Borel measurability of the full `q`-quantile consensus trajectory map. -/
theorem measurable_pdmmQuantileTrajectory (q : ℝ) :
    Measurable (fun p : (V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ) ↦
      pdmmQuantileTrajectory G a c q p.1 p.2) :=
  Measurable.of_eval fun t ↦ measurable_pdmmTrajectory_at G a c (pdmmQuantileXUpdate G a c q)
    (fun i ↦ measurable_twoThresholdUpdate G i
      (pdmmQuantileLowerThreshold G a c q i) (pdmmQuantileUpperThreshold G a c q i)
      (measurable_affineThreshold G a c (-q) i) (measurable_affineThreshold G a c (1 - q) i)) t

omit [Fintype V] G [DecidableRel G.Adj] a c

/-- Borel measurability of `trimmedMean K` on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_trimmedMean {n : ℕ} (K : ℕ) :
    Measurable (trimmedMean K : (Fin n → ℝ) → ℝ) :=
  ((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).sub
    (Finset.measurable_sum _ fun k _ ↦
      (TauCeti.measurable_orderStatistic k).add
        (TauCeti.measurable_orderStatistic ⟨n - 1 - k.1, by omega⟩))).div_const
    (n - 2 * K : ℝ)

end WindowsDualityAndMeasurability

end Papers.arxiv_2601_13001
