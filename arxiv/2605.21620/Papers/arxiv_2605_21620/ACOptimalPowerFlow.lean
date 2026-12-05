module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhant Misra, Marc Vuffray, Anatoly
   Zlotnik, Aleksandr M. Rudkevich, "General Revenue Adequacy Conditions for Energy Transport
   Networks", arXiv:2605.21620, https://arxiv.org/abs/2605.21620. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Papers.arxiv_2605_21620.GeneralModel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# AC Optimal Power Flow Revenue Adequacy

Formalization of the AC optimal power flow (AC OPF) feasible sets, embedding into the general
transport market model, lifted local star-shapedness under non-binding lower voltage bounds,
revenue adequacy of local optima under MFCQ, and a concrete 2-bus witness from Section 4 of
Misra, Vuffray, Zlotnik, and Rudkevich (`arXiv:2605.21620`).

## Main declarations

1. **AC network carrier**: `ACPowerGrid` over `SimpleGraph (Fin N)` and `SimpleGraph.Dart`.
2. **AC OPF feasible sets**: `acMarketSet`, `acSystemSet`, and `acProjectedSet`, with `_def` and
   `mem_*_iff` simp/grind lemmas.
3. **General model embedding**: `packNodalPair`, `unpackNodalFst`, `unpackNodalSnd`,
   `ACPowerGrid.packState`, `ACPowerGrid.unpackV`, `ACPowerGrid.unpackTheta`,
   `ACPowerGrid.unpackPLine`, `ACPowerGrid.unpackQLine`, `ACPowerGrid.toTransportMarket`, and
   feasible-set correspondence lemmas.
4. **Local star-shapedness and revenue adequacy**: `acSystemSet_scale_equations_and_upper`,
   `acSystemSet_scale_mem`, `acSystemSet_isLiftedLocallyStarShaped`,
   `acSystemSet_isLocallyStarShaped`, and `acOptimal_isRevenueAdequate`.
5. **Concrete 2-bus witness**: `twoBusACGrid` and `twoBusACSystem_witness`.

## Source correspondence

Anchored to `main.tex` (`\label{sec:acopf}`):
- `\eqref{eq:acopf_feasible_set}`:
  `\eqref{eq:total_nodal_injection_p}`–`\eqref{eq:nodal_injection_limits_q}` (`acMarketSet`),
  `\eqref{eq:flow_conservation_p}`–`\eqref{eq:ac_voltage_bounds}` (`acSystemSet`), and projected
  active/reactive injection set (`acProjectedSet`).
- `\eqref{eq:acopf}`: AC OPF problem cast as a `TransportMarket` (`ACPowerGrid.toTransportMarket`).
- `\label{thm:ac_shrinkage}`: scaling invariance of AC power flow equations
  (`acSystemSet_scale_equations_and_upper`, `acSystemSet_scale_mem`), lifted and projected local
  star-shapedness (`acSystemSet_isLiftedLocallyStarShaped`, `acSystemSet_isLocallyStarShaped`),
  and revenue adequacy of AC OPF local optima (`acOptimal_isRevenueAdequate`), illustrated by a
  non-degenerate 2-bus network (`twoBusACGrid`, `twoBusACSystem_witness`).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace Real

namespace Papers.arxiv_2605_21620

private lemma addCases_castAdd {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (i : Fin m) :
    Fin.addCases (motive := fun _ ↦ ℝ) a b (Fin.castAdd n i) = a i :=
  Fin.addCases_left i

private lemma addCases_natAdd {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (j : Fin n) :
    Fin.addCases (motive := fun _ ↦ ℝ) a b (Fin.natAdd m j) = b j :=
  Fin.addCases_right j

@[simp]
private lemma addCases_addNat {n : ℕ} (a b : Fin n → ℝ) (j : Fin n) :
    Fin.addCases (motive := fun _ ↦ ℝ) a b (j.addNat n) = b j := by
  rw [← Fin.natAdd_eq_addNat]
  exact Fin.addCases_right j

/-! ### 1. AC Power Grid Carrier -/

section NetworkCarrier

/-- AC power transmission network with `N` buses (`Fin N`), undirected graph `graph`, branch
parameters on oriented darts `graph.Dart`, nodal voltage bounds, generation limits, fixed loads,
and active/reactive generation cost functions. -/
@[ext]
structure ACPowerGrid (N : ℕ) where
  /-- Underlying undirected network graph on `N` buses. -/
  graph : SimpleGraph (Fin N)
  /-- Decidability of adjacency on `graph`. -/
  [adjDecidable : DecidableRel graph.Adj]
  /-- Branch series conductance `g_{ij}` on each dart. -/
  conductance : graph.Dart → ℝ
  /-- Branch series susceptance `b_{ij}` on each dart. -/
  susceptance : graph.Dart → ℝ
  /-- Branch shunt susceptance `b_{ij}^{sh}` on each dart. -/
  shuntSusceptance : graph.Dart → ℝ
  /-- Branch apparent power flow limit `\overline{s}_{ij}` on each dart. -/
  apparentLimit : graph.Dart → ℝ
  /-- Minimum nodal voltage magnitude `\underline{v}_i`. -/
  vMin : Fin N → ℝ
  /-- Maximum nodal voltage magnitude `\overline{v}_i`. -/
  vMax : Fin N → ℝ
  /-- Maximum active power generation `\overline{p}_i^g`. -/
  pGenMax : Fin N → ℝ
  /-- Maximum reactive power generation `\overline{q}_i^g`. -/
  qGenMax : Fin N → ℝ
  /-- Fixed nodal active power load `p_i^d`. -/
  pLoad : Fin N → ℝ
  /-- Fixed nodal reactive power load `q_i^d`. -/
  qLoad : Fin N → ℝ
  /-- Nodal active power generation cost function `c_i^p`. -/
  costP : Fin N → ℝ → ℝ
  /-- Nodal reactive power generation cost function `c_i^q`. -/
  costQ : Fin N → ℝ → ℝ

/-- Scoped decidability instance for adjacency in an `ACPowerGrid`. -/
scoped instance instDecidableRelACPowerGridAdj {N : ℕ} (grid : ACPowerGrid N) :
    DecidableRel grid.graph.Adj :=
  grid.adjDecidable

end NetworkCarrier

/-! ### 2. AC OPF Feasible Sets -/

section ACFeasibleSets

/-- Allowable market outcome set `\mathcal{M}_{ACP}` for AC OPF: `(pGen, qGen, p, q)` satisfying
nodal active/reactive power balances and non-negative generation box bounds. -/
def acMarketSet {N : ℕ} (grid : ACPowerGrid N) :
    Set ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
  {t | (∀ i : Fin N, t.2.2.1 i = t.1 i - grid.pLoad i) ∧
       (∀ i : Fin N, t.2.2.2 i = t.2.1 i - grid.qLoad i) ∧
       (∀ i : Fin N, 0 ≤ t.1 i ∧ t.1 i ≤ grid.pGenMax i) ∧
       (∀ i : Fin N, 0 ≤ t.2.1 i ∧ t.2.1 i ≤ grid.qGenMax i)}

/-- Definitional unfolding of `acMarketSet`. -/
theorem acMarketSet_def {N : ℕ} (grid : ACPowerGrid N) :
    acMarketSet grid =
      {t | (∀ i : Fin N, t.2.2.1 i = t.1 i - grid.pLoad i) ∧
           (∀ i : Fin N, t.2.2.2 i = t.2.1 i - grid.qLoad i) ∧
           (∀ i : Fin N, 0 ≤ t.1 i ∧ t.1 i ≤ grid.pGenMax i) ∧
           (∀ i : Fin N, 0 ≤ t.2.1 i ∧ t.2.1 i ≤ grid.qGenMax i)} := rfl

@[simp, grind =]
theorem mem_acMarketSet_iff {N : ℕ} (grid : ACPowerGrid N)
    {pGen qGen p q : Fin N → ℝ} :
    (pGen, qGen, p, q) ∈ acMarketSet grid ↔
      (∀ i : Fin N, p i = pGen i - grid.pLoad i) ∧
      (∀ i : Fin N, q i = qGen i - grid.qLoad i) ∧
      (∀ i : Fin N, 0 ≤ pGen i ∧ pGen i ≤ grid.pGenMax i) ∧
      (∀ i : Fin N, 0 ≤ qGen i ∧ qGen i ≤ grid.qGenMax i) := Iff.rfl

/-- Physical system feasible set `\mathcal{S}_{ACP}` for AC OPF:
`(p, q, v, theta, pLine, qLine)` satisfying nodal active/reactive flow conservation, AC branch
power flow equations, thermal apparent-power limits, and nodal voltage magnitude bounds. -/
def acSystemSet {N : ℕ} (grid : ACPowerGrid N) :
    Set ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ×
      (grid.graph.Dart → ℝ) × (grid.graph.Dart → ℝ)) :=
  {s | (∀ i : Fin N,
          (∑ d ∈ Finset.univ.filter (fun d : grid.graph.Dart ↦ d.fst = i), s.2.2.2.2.1 d) =
            s.1 i) ∧
       (∀ i : Fin N,
          (∑ d ∈ Finset.univ.filter (fun d : grid.graph.Dart ↦ d.fst = i), s.2.2.2.2.2 d) =
            s.2.1 i) ∧
       (∀ d : grid.graph.Dart, s.2.2.2.2.1 d =
          grid.conductance d * (s.2.2.1 d.fst) ^ 2 -
          grid.conductance d * s.2.2.1 d.fst * s.2.2.1 d.snd *
            Real.cos (s.2.2.2.1 d.fst - s.2.2.2.1 d.snd) -
          grid.susceptance d * s.2.2.1 d.fst * s.2.2.1 d.snd *
            Real.sin (s.2.2.2.1 d.fst - s.2.2.2.1 d.snd)) ∧
       (∀ d : grid.graph.Dart, s.2.2.2.2.2 d =
          -(grid.susceptance d + grid.shuntSusceptance d / 2) * (s.2.2.1 d.fst) ^ 2 +
          grid.susceptance d * s.2.2.1 d.fst * s.2.2.1 d.snd *
            Real.cos (s.2.2.2.1 d.fst - s.2.2.2.1 d.snd) -
          grid.conductance d * s.2.2.1 d.fst * s.2.2.1 d.snd *
            Real.sin (s.2.2.2.1 d.fst - s.2.2.2.1 d.snd)) ∧
       (∀ d : grid.graph.Dart,
          (s.2.2.2.2.1 d) ^ 2 + (s.2.2.2.2.2 d) ^ 2 ≤ (grid.apparentLimit d) ^ 2) ∧
       (∀ i : Fin N, grid.vMin i ≤ s.2.2.1 i ∧ s.2.2.1 i ≤ grid.vMax i)}

/-- Definitional unfolding of `acSystemSet`. -/
theorem acSystemSet_def {N : ℕ} (grid : ACPowerGrid N) :
    acSystemSet grid =
      {s | (∀ i : Fin N,
              (∑ d ∈ Finset.univ.filter (fun d : grid.graph.Dart ↦ d.fst = i), s.2.2.2.2.1 d) =
                s.1 i) ∧
           (∀ i : Fin N,
              (∑ d ∈ Finset.univ.filter (fun d : grid.graph.Dart ↦ d.fst = i), s.2.2.2.2.2 d) =
                s.2.1 i) ∧
           (∀ d : grid.graph.Dart, s.2.2.2.2.1 d =
              grid.conductance d * (s.2.2.1 d.fst) ^ 2 -
              grid.conductance d * s.2.2.1 d.fst * s.2.2.1 d.snd *
                Real.cos (s.2.2.2.1 d.fst - s.2.2.2.1 d.snd) -
              grid.susceptance d * s.2.2.1 d.fst * s.2.2.1 d.snd *
                Real.sin (s.2.2.2.1 d.fst - s.2.2.2.1 d.snd)) ∧
           (∀ d : grid.graph.Dart, s.2.2.2.2.2 d =
              -(grid.susceptance d + grid.shuntSusceptance d / 2) * (s.2.2.1 d.fst) ^ 2 +
              grid.susceptance d * s.2.2.1 d.fst * s.2.2.1 d.snd *
                Real.cos (s.2.2.2.1 d.fst - s.2.2.2.1 d.snd) -
              grid.conductance d * s.2.2.1 d.fst * s.2.2.1 d.snd *
                Real.sin (s.2.2.2.1 d.fst - s.2.2.2.1 d.snd)) ∧
           (∀ d : grid.graph.Dart,
              (s.2.2.2.2.1 d) ^ 2 + (s.2.2.2.2.2 d) ^ 2 ≤ (grid.apparentLimit d) ^ 2) ∧
           (∀ i : Fin N, grid.vMin i ≤ s.2.2.1 i ∧ s.2.2.1 i ≤ grid.vMax i)} := rfl

@[simp, grind =]
theorem mem_acSystemSet_iff {N : ℕ} (grid : ACPowerGrid N)
    {p q v theta : Fin N → ℝ} {pLine qLine : grid.graph.Dart → ℝ} :
    (p, q, v, theta, pLine, qLine) ∈ acSystemSet grid ↔
      (∀ i : Fin N,
        (∑ d ∈ Finset.univ.filter (fun d : grid.graph.Dart ↦ d.fst = i), pLine d) = p i) ∧
      (∀ i : Fin N,
        (∑ d ∈ Finset.univ.filter (fun d : grid.graph.Dart ↦ d.fst = i), qLine d) = q i) ∧
      (∀ d : grid.graph.Dart,
        pLine d =
          grid.conductance d * (v d.fst) ^ 2 -
          grid.conductance d * v d.fst * v d.snd * Real.cos (theta d.fst - theta d.snd) -
          grid.susceptance d * v d.fst * v d.snd * Real.sin (theta d.fst - theta d.snd)) ∧
      (∀ d : grid.graph.Dart,
        qLine d =
          -(grid.susceptance d + grid.shuntSusceptance d / 2) * (v d.fst) ^ 2 +
          grid.susceptance d * v d.fst * v d.snd * Real.cos (theta d.fst - theta d.snd) -
          grid.conductance d * v d.fst * v d.snd * Real.sin (theta d.fst - theta d.snd)) ∧
      (∀ d : grid.graph.Dart, (pLine d) ^ 2 + (qLine d) ^ 2 ≤ (grid.apparentLimit d) ^ 2) ∧
      (∀ i : Fin N, grid.vMin i ≤ v i ∧ v i ≤ grid.vMax i) := Iff.rfl

/-- Projection `\mathcal{S}_{ACP, x}` of `acSystemSet grid` onto the net nodal active and
reactive power injection vectors `(p, q)`. -/
def acProjectedSet {N : ℕ} (grid : ACPowerGrid N) :
    Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  (fun s ↦ (s.1, s.2.1)) '' acSystemSet grid

/-- Definitional unfolding of `acProjectedSet`. -/
theorem acProjectedSet_def {N : ℕ} (grid : ACPowerGrid N) :
    acProjectedSet grid = (fun s ↦ (s.1, s.2.1)) '' acSystemSet grid := rfl

@[simp, grind =]
theorem mem_acProjectedSet_iff {N : ℕ} (grid : ACPowerGrid N)
    {pq : (Fin N → ℝ) × (Fin N → ℝ)} :
    pq ∈ acProjectedSet grid ↔
      ∃ (v theta : Fin N → ℝ) (pLine qLine : grid.graph.Dart → ℝ),
        (pq.1, pq.2, v, theta, pLine, qLine) ∈ acSystemSet grid := by
  simp only [acProjectedSet, Set.mem_image, Prod.exists]
  constructor
  · rintro ⟨p, q, v, theta, pLine, qLine, hmem, rfl⟩
    exact ⟨v, theta, pLine, qLine, hmem⟩
  · rintro ⟨v, theta, pLine, qLine, hmem⟩
    exact ⟨pq.1, pq.2, v, theta, pLine, qLine, hmem, rfl⟩

end ACFeasibleSets

/-! ### 3. Bridge to the General Transport Market Model -/

section TransportMarketBridge

/-- Pack a pair of nodal vectors `(a, b)` into `EuclideanSpace ℝ (Fin (N + N))`. -/
noncomputable def packNodalPair {N : ℕ} (a b : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin (N + N)) :=
  WithLp.toLp 2 (Fin.addCases a b)

/-- Extract the first nodal component from `EuclideanSpace ℝ (Fin (N + N))`. -/
def unpackNodalFst {N : ℕ} (x : EuclideanSpace ℝ (Fin (N + N))) : Fin N → ℝ :=
  fun i ↦ x (Fin.castAdd N i)

/-- Extract the second nodal component from `EuclideanSpace ℝ (Fin (N + N))`. -/
def unpackNodalSnd {N : ℕ} (x : EuclideanSpace ℝ (Fin (N + N))) : Fin N → ℝ :=
  fun i ↦ x (Fin.natAdd N i)

@[simp]
theorem unpackNodalFst_packNodalPair {N : ℕ} (a b : Fin N → ℝ) :
    unpackNodalFst (packNodalPair a b) = a :=
  funext fun i ↦ addCases_castAdd a b i

@[simp]
theorem unpackNodalSnd_packNodalPair {N : ℕ} (a b : Fin N → ℝ) :
    unpackNodalSnd (packNodalPair a b) = b :=
  funext fun i ↦ addCases_natAdd a b i

@[simp]
theorem packNodalPair_unpack {N : ℕ} (x : EuclideanSpace ℝ (Fin (N + N))) :
    packNodalPair (unpackNodalFst x) (unpackNodalSnd x) = x := by
  ext k
  induction k using Fin.addCases with
  | left i => exact addCases_castAdd _ _ i
  | right i => exact addCases_natAdd _ _ i

@[simp]
theorem smul_packNodalPair {N : ℕ} (s : ℝ) (a b : Fin N → ℝ) :
    s • packNodalPair a b = packNodalPair (s • a) (s • b) := by
  ext k
  induction k using Fin.addCases with
  | left i =>
    change s * packNodalPair a b (Fin.castAdd N i) = packNodalPair (s • a) (s • b) (Fin.castAdd N i)
    simp [packNodalPair]
  | right i =>
    change s * packNodalPair a b (Fin.natAdd N i) = packNodalPair (s • a) (s • b) (Fin.natAdd N i)
    simp [packNodalPair]

/-- Pack internal AC system state `(v, theta, pLine, qLine)` into the `TransportMarket` state space
`EuclideanSpace ℝ (Fin ((N + N) + (Fintype.card grid.graph.Dart + Fintype.card grid.graph.Dart)))`.
-/
noncomputable def ACPowerGrid.packState {N : ℕ} (grid : ACPowerGrid N)
    (v theta : Fin N → ℝ) (pLine qLine : grid.graph.Dart → ℝ) :
    EuclideanSpace ℝ
      (Fin ((N + N) + (Fintype.card grid.graph.Dart + Fintype.card grid.graph.Dart))) :=
  let e := (Fintype.equivFin grid.graph.Dart).symm
  WithLp.toLp 2 (Fin.addCases (Fin.addCases v theta) (Fin.addCases (pLine ∘ e) (qLine ∘ e)))

/-- Extract nodal voltage magnitudes `v` from a packed `TransportMarket` state vector. -/
def ACPowerGrid.unpackV {N : ℕ} (grid : ACPowerGrid N)
    (y : EuclideanSpace ℝ
      (Fin ((N + N) + (Fintype.card grid.graph.Dart + Fintype.card grid.graph.Dart)))) :
    Fin N → ℝ := fun i ↦ y (Fin.castAdd _ (Fin.castAdd N i))

/-- Extract nodal voltage phase angles `theta` from a packed `TransportMarket` state vector. -/
def ACPowerGrid.unpackTheta {N : ℕ} (grid : ACPowerGrid N)
    (y : EuclideanSpace ℝ
      (Fin ((N + N) + (Fintype.card grid.graph.Dart + Fintype.card grid.graph.Dart)))) :
    Fin N → ℝ := fun i ↦ y (Fin.castAdd _ (Fin.natAdd N i))

/-- Extract branch active power flows `pLine` from a packed `TransportMarket` state vector. -/
noncomputable def ACPowerGrid.unpackPLine {N : ℕ} (grid : ACPowerGrid N)
    (y : EuclideanSpace ℝ
      (Fin ((N + N) + (Fintype.card grid.graph.Dart + Fintype.card grid.graph.Dart)))) :
    grid.graph.Dart → ℝ :=
  fun d ↦ y (Fin.natAdd (N + N) (Fin.castAdd _ (Fintype.equivFin grid.graph.Dart d)))

/-- Extract branch reactive power flows `qLine` from a packed `TransportMarket` state vector. -/
noncomputable def ACPowerGrid.unpackQLine {N : ℕ} (grid : ACPowerGrid N)
    (y : EuclideanSpace ℝ
      (Fin ((N + N) + (Fintype.card grid.graph.Dart + Fintype.card grid.graph.Dart)))) :
    grid.graph.Dart → ℝ :=
  fun d ↦ y (Fin.natAdd (N + N) (Fin.natAdd _ (Fintype.equivFin grid.graph.Dart d)))

@[simp]
theorem ACPowerGrid.unpackV_packState {N : ℕ} (grid : ACPowerGrid N)
    (v theta : Fin N → ℝ) (pLine qLine : grid.graph.Dart → ℝ) :
    grid.unpackV (grid.packState v theta pLine qLine) = v := by
  ext i; simp [ACPowerGrid.unpackV, ACPowerGrid.packState]

@[simp]
theorem ACPowerGrid.unpackTheta_packState {N : ℕ} (grid : ACPowerGrid N)
    (v theta : Fin N → ℝ) (pLine qLine : grid.graph.Dart → ℝ) :
    grid.unpackTheta (grid.packState v theta pLine qLine) = theta := by
  ext i; simp [ACPowerGrid.unpackTheta, ACPowerGrid.packState]

@[simp]
theorem ACPowerGrid.unpackPLine_packState {N : ℕ} (grid : ACPowerGrid N)
    (v theta : Fin N → ℝ) (pLine qLine : grid.graph.Dart → ℝ) :
    grid.unpackPLine (grid.packState v theta pLine qLine) = pLine := by
  ext d; simp [ACPowerGrid.unpackPLine, ACPowerGrid.packState]

@[simp]
theorem ACPowerGrid.unpackQLine_packState {N : ℕ} (grid : ACPowerGrid N)
    (v theta : Fin N → ℝ) (pLine qLine : grid.graph.Dart → ℝ) :
    grid.unpackQLine (grid.packState v theta pLine qLine) = qLine := by
  ext d; simp [ACPowerGrid.unpackQLine, ACPowerGrid.packState]

@[simp]
theorem ACPowerGrid.packState_unpack {N : ℕ} (grid : ACPowerGrid N)
    (y : EuclideanSpace ℝ
      (Fin ((N + N) + (Fintype.card grid.graph.Dart + Fintype.card grid.graph.Dart)))) :
    grid.packState (grid.unpackV y) (grid.unpackTheta y)
      (grid.unpackPLine y) (grid.unpackQLine y) = y := by
  ext k
  induction k using Fin.addCases with
  | left i => induction i using Fin.addCases with
    | left j => simp [ACPowerGrid.packState, ACPowerGrid.unpackV]
    | right j => simp [ACPowerGrid.packState, ACPowerGrid.unpackTheta]
  | right i => induction i using Fin.addCases with
    | left j => simp [ACPowerGrid.packState, ACPowerGrid.unpackPLine]
    | right j => simp [ACPowerGrid.packState, ACPowerGrid.unpackQLine]

/-- Embedding of an `ACPowerGrid N` into `TransportMarket` with decision variables
`q = (pGen, qGen)`, exposed net injections `x = (p, q)`, and internal state variables
`y = (v, theta, pLine, qLine)`. -/
noncomputable def ACPowerGrid.toTransportMarket {N : ℕ} (grid : ACPowerGrid N) :
    TransportMarket (N + N)
      ((N + N) + (Fintype.card grid.graph.Dart + Fintype.card grid.graph.Dart))
      ((N + N) + (Fintype.card grid.graph.Dart + Fintype.card grid.graph.Dart))
      (Fintype.card grid.graph.Dart + (N + N)) where
  cost qVar :=
    ∑ i : Fin N, (grid.costP i (unpackNodalFst qVar i) + grid.costQ i (unpackNodalSnd qVar i))
  demand := packNodalPair grid.pLoad grid.qLoad
  qMin := 0
  qMax := packNodalPair grid.pGenMax grid.qGenMax
  eqCon x y :=
    let e := (Fintype.equivFin grid.graph.Dart).symm
    Fin.addCases
      (Fin.addCases
        (fun i ↦
          (∑ d ∈ Finset.univ.filter (fun d : grid.graph.Dart ↦ d.fst = i), grid.unpackPLine y d) -
            unpackNodalFst x i)
        (fun i ↦
          (∑ d ∈ Finset.univ.filter (fun d : grid.graph.Dart ↦ d.fst = i), grid.unpackQLine y d) -
            unpackNodalSnd x i))
      (Fin.addCases
        (fun k ↦
          let d := e k
          grid.unpackPLine y d -
            (grid.conductance d * (grid.unpackV y d.fst) ^ 2 -
             grid.conductance d * grid.unpackV y d.fst * grid.unpackV y d.snd *
               Real.cos (grid.unpackTheta y d.fst - grid.unpackTheta y d.snd) -
             grid.susceptance d * grid.unpackV y d.fst * grid.unpackV y d.snd *
               Real.sin (grid.unpackTheta y d.fst - grid.unpackTheta y d.snd)))
        (fun k ↦
          let d := e k
          grid.unpackQLine y d -
            (-(grid.susceptance d + grid.shuntSusceptance d / 2) * (grid.unpackV y d.fst) ^ 2 +
             grid.susceptance d * grid.unpackV y d.fst * grid.unpackV y d.snd *
               Real.cos (grid.unpackTheta y d.fst - grid.unpackTheta y d.snd) -
             grid.conductance d * grid.unpackV y d.fst * grid.unpackV y d.snd *
               Real.sin (grid.unpackTheta y d.fst - grid.unpackTheta y d.snd))))
  ineqCon _ y :=
    let e := (Fintype.equivFin grid.graph.Dart).symm
    Fin.addCases
      (fun k ↦
        let d := e k
        (grid.unpackPLine y d) ^ 2 + (grid.unpackQLine y d) ^ 2 - (grid.apparentLimit d) ^ 2)
      (Fin.addCases
        (fun i ↦ grid.vMin i - grid.unpackV y i)
        (fun i ↦ grid.unpackV y i - grid.vMax i))

/-- Equivalence between membership in `marketFeasibleSet` of `grid.toTransportMarket` and
membership in `acMarketSet grid`. -/
theorem pack_mem_marketFeasibleSet_toTransportMarket_iff {N : ℕ} (grid : ACPowerGrid N)
    {pGen qGen p q : Fin N → ℝ} :
    (packNodalPair pGen qGen, packNodalPair p q) ∈
        marketFeasibleSet grid.toTransportMarket.demand
          grid.toTransportMarket.qMin grid.toTransportMarket.qMax ↔
      (pGen, qGen, p, q) ∈ acMarketSet grid := by
  simp only [mem_marketFeasibleSet_iff, mem_acMarketSet_iff, ACPowerGrid.toTransportMarket]
  constructor
  · rintro ⟨hbal, hbox⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · have h := congr_arg (fun v ↦ v (Fin.castAdd N i)) hbal
      change p i = pGen i - grid.pLoad i; simpa [packNodalPair] using h
    · have h := congr_arg (fun v ↦ v (Fin.natAdd N i)) hbal
      change q i = qGen i - grid.qLoad i; simpa [packNodalPair] using h
    · simpa [packNodalPair] using hbox (Fin.castAdd N i)
    · simpa [packNodalPair] using hbox (Fin.natAdd N i)
  · rintro ⟨hp, hq, hpGen, hqGen⟩
    refine ⟨?_, ?_⟩
    · ext k
      induction k using Fin.addCases with
      | left i => simp [packNodalPair, hp i]
      | right i => simp [packNodalPair, hq i]
    · intro k
      induction k using Fin.addCases with
      | left i => simpa [packNodalPair] using hpGen i
      | right i => simpa [packNodalPair] using hqGen i

/-- Equivalence between `systemFeasibleSet` of `grid.toTransportMarket` on unpacked variables and
`acSystemSet grid`. -/
theorem ACPowerGrid.mem_systemFeasibleSet_toTransportMarket_iff {N : ℕ} (grid : ACPowerGrid N)
    {x : EuclideanSpace ℝ (Fin (N + N))}
    {y : EuclideanSpace ℝ
      (Fin ((N + N) + (Fintype.card grid.graph.Dart + Fintype.card grid.graph.Dart)))} :
    (x, y) ∈ systemFeasibleSet grid.toTransportMarket.eqCon grid.toTransportMarket.ineqCon ↔
      (unpackNodalFst x, unpackNodalSnd x, grid.unpackV y, grid.unpackTheta y,
        grid.unpackPLine y, grid.unpackQLine y) ∈ acSystemSet grid := by
  simp only [mem_systemFeasibleSet_iff, mem_acSystemSet_iff, ACPowerGrid.toTransportMarket]
  let e := (Fintype.equivFin grid.graph.Dart).symm
  have hDart_iff : ∀ P : grid.graph.Dart → Prop, (∀ k, P (e k)) ↔ ∀ d, P d :=
    fun P ↦ ⟨fun h d ↦ by simpa [e] using h (Fintype.equivFin grid.graph.Dart d), fun h k ↦ h (e k)⟩
  constructor
  · rintro ⟨heq, hineq⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, (hDart_iff _).1 fun k ↦ ?_, (hDart_iff _).1 fun k ↦ ?_,
      (hDart_iff _).1 fun k ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
    · have h := heq (Fin.castAdd _ (Fin.castAdd N i)); simp only [addCases_castAdd] at h; linarith
    · have h := heq (Fin.castAdd _ (Fin.natAdd N i))
      simp only [addCases_castAdd, addCases_natAdd] at h; linarith
    · have h := heq (Fin.natAdd (N + N) (Fin.castAdd _ k))
      simp only [addCases_natAdd, addCases_castAdd] at h; linarith
    · have h := heq (Fin.natAdd (N + N) (Fin.natAdd _ k))
      simp only [addCases_natAdd] at h; linarith
    · have h := hineq (Fin.castAdd (N + N) k); simp only [addCases_castAdd] at h; linarith
    · have h := hineq (Fin.natAdd _ (Fin.castAdd N i))
      simp only [addCases_natAdd, addCases_castAdd] at h; linarith
    · have h := hineq (Fin.natAdd _ (Fin.natAdd N i)); simp only [addCases_natAdd] at h; linarith
  · rintro ⟨hfp, hfq, hop, hoq, hlim, hv⟩
    refine ⟨?_, ?_⟩
    · intro j
      induction j using Fin.addCases with
      | left i => induction i using Fin.addCases with
        | left m => simp only [addCases_castAdd]; linarith [hfp m]
        | right m => simp only [addCases_castAdd, addCases_natAdd]; linarith [hfq m]
      | right i => induction i using Fin.addCases with
        | left k => simp only [addCases_natAdd, addCases_castAdd]; linarith [hop (e k)]
        | right k => simp only [addCases_natAdd]; linarith [hoq (e k)]
    · intro i
      induction i using Fin.addCases with
      | left k => simp only [addCases_castAdd]; linarith [hlim (e k)]
      | right m => induction m using Fin.addCases with
        | left n => simp only [addCases_natAdd, addCases_castAdd]; linarith [(hv n).1]
        | right n => simp only [addCases_natAdd]; linarith [(hv n).2]

/-- Equivalence between `systemFeasibleSet` of `grid.toTransportMarket` on packed variables and
`acSystemSet grid`. -/
theorem pack_mem_systemFeasibleSet_toTransportMarket_iff {N : ℕ} (grid : ACPowerGrid N)
    {p q v theta : Fin N → ℝ} {pLine qLine : grid.graph.Dart → ℝ} :
    (packNodalPair p q, grid.packState v theta pLine qLine) ∈
        systemFeasibleSet grid.toTransportMarket.eqCon grid.toTransportMarket.ineqCon ↔
      (p, q, v, theta, pLine, qLine) ∈ acSystemSet grid := by
  rw [ACPowerGrid.mem_systemFeasibleSet_toTransportMarket_iff]
  simp

/-- Equivalence between `projectedFeasibleSet` of `grid.toTransportMarket` and
`acProjectedSet grid`. -/
theorem pack_mem_projectedFeasibleSet_toTransportMarket_iff {N : ℕ} (grid : ACPowerGrid N)
    {p q : Fin N → ℝ} :
    packNodalPair p q ∈
        projectedFeasibleSet grid.toTransportMarket.eqCon grid.toTransportMarket.ineqCon ↔
      (p, q) ∈ acProjectedSet grid := by
  rw [mem_projectedFeasibleSet_iff, mem_acProjectedSet_iff]
  constructor
  · rintro ⟨y, hy⟩
    rw [ACPowerGrid.mem_systemFeasibleSet_toTransportMarket_iff] at hy
    simp only [unpackNodalFst_packNodalPair, unpackNodalSnd_packNodalPair] at hy
    exact ⟨grid.unpackV y, grid.unpackTheta y, grid.unpackPLine y, grid.unpackQLine y, hy⟩
  · rintro ⟨v, theta, pLine, qLine, hmem⟩
    exact ⟨grid.packState v theta pLine qLine,
      (pack_mem_systemFeasibleSet_toTransportMarket_iff grid).2 hmem⟩

/-- Expansion of `netRevenue` for `grid.toTransportMarket` in terms of active and reactive nodal
locational prices and net load imbalances. -/
theorem acNetRevenue_eq {N : ℕ} (grid : ACPowerGrid N)
    (lam : Fin (N + N) → ℝ) (pGen qGen : Fin N → ℝ) :
    netRevenue (WithLp.toLp 2 lam) grid.toTransportMarket.demand (packNodalPair pGen qGen) =
      ∑ i : Fin N,
        (lam (Fin.castAdd N i) * (grid.pLoad i - pGen i) +
          lam (Fin.natAdd N i) * (grid.qLoad i - qGen i)) := by
  rw [netRevenue_def, PiLp.inner_apply, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [ACPowerGrid.toTransportMarket, packNodalPair, RCLike.inner_apply, mul_comm]

end TransportMarketBridge

/-! ### 4. Local Star-Shapedness and Revenue Adequacy for AC OPF -/

section ACShrinkageAndRevenueAdequacy

/-- Scaling a feasible AC system state `(p, q, v, theta, pLine, qLine)` by `s ∈ [0, 1]` via
`(s • p, s • q, √s • v, theta, s • pLine, s • qLine)` preserves nodal flow conservation, AC branch
power flow equations, thermal apparent-power limits, and (when `0 ≤ v`) upper voltage bounds. -/
theorem acSystemSet_scale_equations_and_upper {N : ℕ} (grid : ACPowerGrid N)
    {p q v theta : Fin N → ℝ} {pLine qLine : grid.graph.Dart → ℝ}
    (hfeas : (p, q, v, theta, pLine, qLine) ∈ acSystemSet grid)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∀ i : Fin N,
      (∑ d ∈ Finset.univ.filter (fun d : grid.graph.Dart ↦ d.fst = i), (s • pLine) d) =
        (s • p) i) ∧
    (∀ i : Fin N,
      (∑ d ∈ Finset.univ.filter (fun d : grid.graph.Dart ↦ d.fst = i), (s • qLine) d) =
        (s • q) i) ∧
    (∀ d : grid.graph.Dart,
      (s • pLine) d =
        grid.conductance d * (√s * v d.fst) ^ 2 -
        grid.conductance d * (√s * v d.fst) * (√s * v d.snd) *
          Real.cos (theta d.fst - theta d.snd) -
        grid.susceptance d * (√s * v d.fst) * (√s * v d.snd) *
          Real.sin (theta d.fst - theta d.snd)) ∧
    (∀ d : grid.graph.Dart,
      (s • qLine) d =
        -(grid.susceptance d + grid.shuntSusceptance d / 2) * (√s * v d.fst) ^ 2 +
        grid.susceptance d * (√s * v d.fst) * (√s * v d.snd) *
          Real.cos (theta d.fst - theta d.snd) -
        grid.conductance d * (√s * v d.fst) * (√s * v d.snd) *
          Real.sin (theta d.fst - theta d.snd)) ∧
    (∀ d : grid.graph.Dart,
      ((s • pLine) d) ^ 2 + ((s • qLine) d) ^ 2 ≤ (grid.apparentLimit d) ^ 2) ∧
    (∀ i : Fin N, 0 ≤ v i → √s * v i ≤ grid.vMax i) := by
  rcases (mem_acSystemSet_iff grid).1 hfeas with ⟨hfp, hfq, hop, hoq, hlim, hv⟩
  have hsqrt_sq : √s ^ 2 = s := Real.sq_sqrt hs0
  have hsqrt_le : √s ≤ 1 := Real.sqrt_le_one.2 hs1
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun d ↦ ?_, fun d ↦ ?_, fun d ↦ ?_, fun i hvi ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hfp i]
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hfq i]
  · simp only [Pi.smul_apply, smul_eq_mul, hop d]; ring_nf; rw [hsqrt_sq]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, hoq d]; ring_nf; rw [hsqrt_sq]; ring
  · simp only [Pi.smul_apply, smul_eq_mul]
    have hs_sq_le : s ^ 2 ≤ 1 := by nlinarith
    have hsum_nn : 0 ≤ (pLine d) ^ 2 + (qLine d) ^ 2 := by positivity
    nlinarith [hlim d]
  · exact (mul_le_of_le_one_left hvi hsqrt_le).trans (hv i).2

/-- When voltage lower bounds are strictly non-binding (`∀ i, grid.vMin i < v i`) and voltages
are non-negative (`∀ i, 0 ≤ v i`), scaling a feasible AC system state by
`(s • p, s • q, √s • v, theta, s • pLine, s • qLine)` remains in `acSystemSet grid` for all
`s ∈ [1 - ε, 1]` for some `ε ∈ (0, 1)`. -/
theorem acSystemSet_scale_mem {N : ℕ} (grid : ACPowerGrid N)
    {p q v theta : Fin N → ℝ} {pLine qLine : grid.graph.Dart → ℝ}
    (hfeas : (p, q, v, theta, pLine, qLine) ∈ acSystemSet grid)
    (hvMin : ∀ i : Fin N, grid.vMin i < v i) (hvNonneg : ∀ i : Fin N, 0 ≤ v i) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ s : ℝ, 1 - ε ≤ s → s ≤ 1 →
        (s • p, s • q, (fun i ↦ √s * v i), theta, s • pLine, s • qLine) ∈ acSystemSet grid := by
  have hev : ∀ᶠ s : ℝ in 𝓝 (1 : ℝ), ∀ i : Fin N, grid.vMin i < √s * v i :=
    Filter.eventually_all.2 fun i ↦
      (Real.continuous_sqrt.continuousAt.mul continuousAt_const).eventually
        (Ioi_mem_nhds (by simpa using hvMin i))
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.1 hev
  refine ⟨min (1 / 2) (δ / 2), lt_min (by norm_num) (half_pos hδ0),
    (min_le_left _ _).trans_lt (by norm_num), fun s hs0 hs1 ↦ ?_⟩
  have hε_half : min (1 / 2) (δ / 2) ≤ 1 / 2 := min_le_left _ _
  have hε_delta : min (1 / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
  obtain ⟨hfp, hfq, hop, hoq, hlim, hvMax⟩ :=
    acSystemSet_scale_equations_and_upper grid hfeas (by linarith) hs1
  have hs_ball : s ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hs1)]; linarith
  exact (mem_acSystemSet_iff grid).2
    ⟨hfp, hfq, hop, hoq, hlim, fun i ↦ ⟨(hδ hs_ball i).le, hvMax i (hvNonneg i)⟩⟩

/-- Any feasible point of `acSystemSet grid` with non-binding voltage lower bounds and non-negative
voltages satisfies `IsLiftedLocallyStarShaped` on `grid.toTransportMarket`, via the
left-differentiable lift `s ↦ (√s • v, theta, s • pLine, s • qLine)`. -/
theorem acSystemSet_isLiftedLocallyStarShaped {N : ℕ} (grid : ACPowerGrid N)
    {p q v theta : Fin N → ℝ} {pLine qLine : grid.graph.Dart → ℝ}
    (hfeas : (p, q, v, theta, pLine, qLine) ∈ acSystemSet grid)
    (hvMin : ∀ i : Fin N, grid.vMin i < v i) (hvNonneg : ∀ i : Fin N, 0 ≤ v i) :
    IsLiftedLocallyStarShaped grid.toTransportMarket.eqCon grid.toTransportMarket.ineqCon
      (packNodalPair p q) (grid.packState v theta pLine qLine) := by
  obtain ⟨ε, hε0, hε1, hscale⟩ := acSystemSet_scale_mem grid hfeas hvMin hvNonneg
  let M := (N + N) + (Fintype.card grid.graph.Dart + Fintype.card grid.graph.Dart)
  let γ : ℝ → EuclideanSpace ℝ (Fin M) :=
    fun s ↦ grid.packState (fun i ↦ √s * v i) theta (s • pLine) (s • qLine)
  refine ⟨(pack_mem_systemFeasibleSet_toTransportMarket_iff grid).2 hfeas, ε, γ, hε0, hε1, ?_,
    fun s hs0 hs1 ↦ ?_, ?_⟩
  · simp [γ]
  · rw [smul_packNodalPair]
    exact (pack_mem_systemFeasibleSet_toTransportMarket_iff grid).2 (hscale s hs0 hs1)
  · let eLp : (Fin M → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
      ((EuclideanSpace.equiv (Fin M) ℝ).symm : (Fin M → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin M))
    let f : ℝ → Fin M → ℝ :=
      fun s ↦ Fin.addCases (Fin.addCases (fun i ↦ √s * v i) theta)
        (Fin.addCases ((s • pLine) ∘ (Fintype.equivFin grid.graph.Dart).symm)
          ((s • qLine) ∘ (Fintype.equivFin grid.graph.Dart).symm))
    have hγ_eq : γ = eLp ∘ f := rfl
    rw [hγ_eq]
    refine eLp.differentiableWithinAt.comp 1 (differentiableWithinAt_pi.2 fun k ↦ ?_)
      (Set.mapsTo_univ f (Set.Iic 1))
    induction k using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left m =>
        have hcoord : (fun s ↦ f s (Fin.castAdd _ (Fin.castAdd N m))) =
            fun s ↦ s ^ (1 / 2 : ℝ) * v m := funext fun s ↦ by simp [f, Real.sqrt_eq_rpow]
        rw [hcoord]
        exact (((hasDerivAt_id (1 : ℝ)).rpow_const
          (Or.inl one_ne_zero)).differentiableAt.mul_const (v m)).differentiableWithinAt
      | right m =>
        have hcoord : (fun s ↦ f s (Fin.castAdd _ (Fin.natAdd N m))) = fun _ ↦ theta m :=
          funext fun s ↦ by simp [f]
        rw [hcoord]; exact differentiableWithinAt_const (theta m)
    | right i =>
      induction i using Fin.addCases with
      | left m =>
        have hcoord : (fun s ↦ f s (Fin.natAdd (N + N) (Fin.castAdd _ m))) =
            fun s ↦ s * pLine ((Fintype.equivFin grid.graph.Dart).symm m) :=
          funext fun s ↦ by simp [f]
        rw [hcoord]; exact differentiableWithinAt_id.mul_const _
      | right m =>
        have hcoord : (fun s ↦ f s (Fin.natAdd (N + N) (Fin.natAdd _ m))) =
            fun s ↦ s * qLine ((Fintype.equivFin grid.graph.Dart).symm m) :=
          funext fun s ↦ by simp [f]
        rw [hcoord]; exact differentiableWithinAt_id.mul_const _

/-- Any feasible point of `acSystemSet grid` with non-binding voltage lower bounds and non-negative
voltages satisfies `IsLocallyStarShaped` on `grid.toTransportMarket`. -/
theorem acSystemSet_isLocallyStarShaped {N : ℕ} (grid : ACPowerGrid N)
    {p q v theta : Fin N → ℝ} {pLine qLine : grid.graph.Dart → ℝ}
    (hfeas : (p, q, v, theta, pLine, qLine) ∈ acSystemSet grid)
    (hvMin : ∀ i : Fin N, grid.vMin i < v i) (hvNonneg : ∀ i : Fin N, 0 ≤ v i) :
    IsLocallyStarShaped grid.toTransportMarket.eqCon grid.toTransportMarket.ineqCon
      (packNodalPair p q) (grid.packState v theta pLine qLine) := by
  obtain ⟨hxy, ε, γ, hε0, hε1, _, hscale, _⟩ :=
    acSystemSet_isLiftedLocallyStarShaped grid hfeas hvMin hvNonneg
  exact ⟨hxy, ε, hε0, hε1, fun s hs0 hs1 ↦
    (mem_projectedFeasibleSet_iff _ _).2 ⟨γ s, hscale s hs0 hs1⟩⟩

private lemma contDiffAt_fst_coord {N₁ N₂ : ℕ} (k : Fin N₁)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦ p.1 k) z :=
  ((EuclideanSpace.proj (𝕜 := ℝ) k).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N₁))
      (EuclideanSpace ℝ (Fin N₂)))).contDiff.contDiffAt

private lemma contDiffAt_snd_coord {N₁ N₂ : ℕ} (k : Fin N₂)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦ p.2 k) z :=
  ((EuclideanSpace.proj (𝕜 := ℝ) k).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N₁))
      (EuclideanSpace ℝ (Fin N₂)))).contDiff.contDiffAt

private lemma contDiffAt_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (z : E)
    (hf : ∀ i ∈ s, ContDiffAt ℝ 1 (f i) z) :
    ContDiffAt ℝ 1 (fun x ↦ ∑ i ∈ s, f i x) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_acBranch {N : ℕ} (grid : ACPowerGrid N) (d : grid.graph.Dart)
    (c₁ c₂ c₃ : ℝ)
    (z : EuclideanSpace ℝ (Fin (N + N)) × EuclideanSpace ℝ
      (Fin ((N + N) + (Fintype.card grid.graph.Dart + Fintype.card grid.graph.Dart)))) :
    ContDiffAt ℝ 1
      (fun p : EuclideanSpace ℝ (Fin (N + N)) × EuclideanSpace ℝ
        (Fin ((N + N) + (Fintype.card grid.graph.Dart + Fintype.card grid.graph.Dart))) ↦
        c₁ * (grid.unpackV p.2 d.fst) ^ 2 +
        c₂ * grid.unpackV p.2 d.fst * grid.unpackV p.2 d.snd *
          Real.cos (grid.unpackTheta p.2 d.fst - grid.unpackTheta p.2 d.snd) +
        c₃ * grid.unpackV p.2 d.fst * grid.unpackV p.2 d.snd *
          Real.sin (grid.unpackTheta p.2 d.fst - grid.unpackTheta p.2 d.snd)) z := by
  have hv1 : ContDiffAt ℝ 1 (fun p : _ ↦ grid.unpackV p.2 d.fst) z := contDiffAt_snd_coord _ z
  have hv2 : ContDiffAt ℝ 1 (fun p : _ ↦ grid.unpackV p.2 d.snd) z := contDiffAt_snd_coord _ z
  have ht : ContDiffAt ℝ 1
      (fun p : _ ↦ grid.unpackTheta p.2 d.fst - grid.unpackTheta p.2 d.snd) z :=
    (contDiffAt_snd_coord _ z).sub (contDiffAt_snd_coord _ z)
  exact ((contDiffAt_const.mul (hv1.pow 2)).add
    (((contDiffAt_const.mul hv1).mul hv2).mul (Real.contDiff_cos.contDiffAt.comp z ht))).add
    (((contDiffAt_const.mul hv1).mul hv2).mul (Real.contDiff_sin.contDiffAt.comp z ht))

private lemma contDiffAt_acEqCon {N : ℕ} (grid : ACPowerGrid N)
    (j : Fin ((N + N) + (Fintype.card grid.graph.Dart + Fintype.card grid.graph.Dart)))
    (z : EuclideanSpace ℝ (Fin (N + N)) × EuclideanSpace ℝ
      (Fin ((N + N) + (Fintype.card grid.graph.Dart + Fintype.card grid.graph.Dart)))) :
    ContDiffAt ℝ 1 (fun p ↦ grid.toTransportMarket.eqCon p.1 p.2 j) z := by
  let P := EuclideanSpace ℝ (Fin (N + N)) × EuclideanSpace ℝ
    (Fin ((N + N) + (Fintype.card grid.graph.Dart + Fintype.card grid.graph.Dart)))
  induction j using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left m =>
      have heq : (fun p : P ↦ grid.toTransportMarket.eqCon p.1 p.2
          (Fin.castAdd _ (Fin.castAdd N m))) =
          fun p : P ↦ (∑ d ∈ Finset.univ.filter (fun d : grid.graph.Dart ↦ d.fst = m),
            grid.unpackPLine p.2 d) - unpackNodalFst p.1 m :=
        funext fun p ↦ by simp [ACPowerGrid.toTransportMarket]
      rw [heq]
      exact (contDiffAt_finset_sum _ (fun d (p : P) ↦ grid.unpackPLine p.2 d) z
        fun d _ ↦ contDiffAt_snd_coord _ z).sub (contDiffAt_fst_coord _ z)
    | right m =>
      have heq : (fun p : P ↦ grid.toTransportMarket.eqCon p.1 p.2
          (Fin.castAdd _ (Fin.natAdd N m))) =
          fun p : P ↦ (∑ d ∈ Finset.univ.filter (fun d : grid.graph.Dart ↦ d.fst = m),
            grid.unpackQLine p.2 d) - unpackNodalSnd p.1 m :=
        funext fun p ↦ by simp [ACPowerGrid.toTransportMarket]
      rw [heq]
      exact (contDiffAt_finset_sum _ (fun d (p : P) ↦ grid.unpackQLine p.2 d) z
        fun d _ ↦ contDiffAt_snd_coord _ z).sub (contDiffAt_fst_coord _ z)
  | right i =>
    induction i using Fin.addCases with
    | left k =>
      let d := (Fintype.equivFin grid.graph.Dart).symm k
      have heq : (fun p : P ↦ grid.toTransportMarket.eqCon p.1 p.2
          (Fin.natAdd (N + N) (Fin.castAdd _ k))) =
          fun p : P ↦ grid.unpackPLine p.2 d -
            (grid.conductance d * (grid.unpackV p.2 d.fst) ^ 2 +
             (-grid.conductance d) * grid.unpackV p.2 d.fst * grid.unpackV p.2 d.snd *
               Real.cos (grid.unpackTheta p.2 d.fst - grid.unpackTheta p.2 d.snd) +
             (-grid.susceptance d) * grid.unpackV p.2 d.fst * grid.unpackV p.2 d.snd *
               Real.sin (grid.unpackTheta p.2 d.fst - grid.unpackTheta p.2 d.snd)) :=
        funext fun p ↦ by simp [ACPowerGrid.toTransportMarket, d]; ring
      rw [heq]; exact (contDiffAt_snd_coord _ z).sub (contDiffAt_acBranch grid d _ _ _ z)
    | right k =>
      let d := (Fintype.equivFin grid.graph.Dart).symm k
      have heq : (fun p : P ↦ grid.toTransportMarket.eqCon p.1 p.2
          (Fin.natAdd (N + N) (Fin.natAdd _ k))) =
          fun p : P ↦ grid.unpackQLine p.2 d -
            (-(grid.susceptance d + grid.shuntSusceptance d / 2) * (grid.unpackV p.2 d.fst) ^ 2 +
             grid.susceptance d * grid.unpackV p.2 d.fst * grid.unpackV p.2 d.snd *
               Real.cos (grid.unpackTheta p.2 d.fst - grid.unpackTheta p.2 d.snd) +
             (-grid.conductance d) * grid.unpackV p.2 d.fst * grid.unpackV p.2 d.snd *
               Real.sin (grid.unpackTheta p.2 d.fst - grid.unpackTheta p.2 d.snd)) :=
        funext fun p ↦ by simp [ACPowerGrid.toTransportMarket, d]; ring
      rw [heq]; exact (contDiffAt_snd_coord _ z).sub (contDiffAt_acBranch grid d _ _ _ z)

private lemma contDiffAt_acIneqCon {N : ℕ} (grid : ACPowerGrid N)
    (i : Fin (Fintype.card grid.graph.Dart + (N + N)))
    (z : EuclideanSpace ℝ (Fin (N + N)) × EuclideanSpace ℝ
      (Fin ((N + N) + (Fintype.card grid.graph.Dart + Fintype.card grid.graph.Dart)))) :
    ContDiffAt ℝ 1 (fun p ↦ grid.toTransportMarket.ineqCon p.1 p.2 i) z := by
  let P := EuclideanSpace ℝ (Fin (N + N)) × EuclideanSpace ℝ
    (Fin ((N + N) + (Fintype.card grid.graph.Dart + Fintype.card grid.graph.Dart)))
  induction i using Fin.addCases with
  | left k =>
    let d := (Fintype.equivFin grid.graph.Dart).symm k
    have heq : (fun p : P ↦ grid.toTransportMarket.ineqCon p.1 p.2 (Fin.castAdd (N + N) k)) =
        fun p : P ↦ (grid.unpackPLine p.2 d) ^ 2 + (grid.unpackQLine p.2 d) ^ 2 -
          (grid.apparentLimit d) ^ 2 := funext fun p ↦ by simp [ACPowerGrid.toTransportMarket, d]
    rw [heq]
    exact (((contDiffAt_snd_coord _ z).pow 2).add ((contDiffAt_snd_coord _ z).pow 2)).sub
      contDiffAt_const
  | right m =>
    induction m using Fin.addCases with
    | left n =>
      have heq : (fun p : P ↦ grid.toTransportMarket.ineqCon p.1 p.2
          (Fin.natAdd _ (Fin.castAdd N n))) = fun p : P ↦ grid.vMin n - grid.unpackV p.2 n :=
        funext fun p ↦ by simp [ACPowerGrid.toTransportMarket]
      rw [heq]; exact contDiffAt_const.sub (contDiffAt_snd_coord _ z)
    | right n =>
      have heq : (fun p : P ↦ grid.toTransportMarket.ineqCon p.1 p.2
          (Fin.natAdd _ (Fin.natAdd N n))) = fun p : P ↦ grid.unpackV p.2 n - grid.vMax n :=
        funext fun p ↦ by simp [ACPowerGrid.toTransportMarket]
      rw [heq]; exact (contDiffAt_snd_coord _ z).sub contDiffAt_const

/-- **AC OPF Revenue Adequacy**: at any local optimum of the AC OPF problem where voltage lower
bounds are strictly non-binding (`∀ i, grid.vMin i < v i`), voltages are non-negative
(`∀ i, 0 ≤ v i`), MFCQ holds, and nodal generation costs are `C¹`, there exist KKT multipliers
whose locational prices `lam` satisfy `IsRevenueAdequate` (`0 ≤ netRevenue`). -/
theorem acOptimal_isRevenueAdequate {N : ℕ} (grid : ACPowerGrid N)
    {pGen qGen p q v theta : Fin N → ℝ} {pLine qLine : grid.graph.Dart → ℝ}
    (hopt : grid.toTransportMarket.IsLocalOptimal (packNodalPair pGen qGen)
      (packNodalPair p q) (grid.packState v theta pLine qLine))
    (hvMin : ∀ i : Fin N, grid.vMin i < v i) (hvNonneg : ∀ i : Fin N, 0 ≤ v i)
    (hmfcq : grid.toTransportMarket.toNonlinearProgram.HasMFCQ
      (packNodalPair pGen qGen, packNodalPair p q, grid.packState v theta pLine qLine))
    (hcost : ∀ i : Fin N, ContDiffAt ℝ 1 (grid.costP i) (pGen i) ∧
      ContDiffAt ℝ 1 (grid.costQ i) (qGen i)) :
    ∃ (μLow μHigh lam : Fin (N + N) → ℝ)
      (νIneq : Fin (Fintype.card grid.graph.Dart + (N + N)) → ℝ)
      (νEq : Fin ((N + N) + (Fintype.card grid.graph.Dart + Fintype.card grid.graph.Dart)) → ℝ),
      grid.toTransportMarket.IsKKTPoint (packNodalPair pGen qGen)
        (packNodalPair p q) (grid.packState v theta pLine qLine)
        μLow μHigh lam νIneq νEq ∧
      IsRevenueAdequate (WithLp.toLp 2 lam)
        grid.toTransportMarket.demand (packNodalPair pGen qGen) := by
  have hfeas : (p, q, v, theta, pLine, qLine) ∈ acSystemSet grid :=
    (pack_mem_systemFeasibleSet_toTransportMarket_iff grid).1 hopt.1.2
  have hlss : IsLiftedLocallyStarShaped grid.toTransportMarket.eqCon
      grid.toTransportMarket.ineqCon (packNodalPair p q) (grid.packState v theta pLine qLine) :=
    acSystemSet_isLiftedLocallyStarShaped grid hfeas hvMin hvNonneg
  have hCostContDiff : ContDiffAt ℝ 1 grid.toTransportMarket.cost (packNodalPair pGen qGen) := by
    refine contDiffAt_finset_sum Finset.univ
      (fun i qVar ↦ grid.costP i (unpackNodalFst qVar i) + grid.costQ i (unpackNodalSnd qVar i))
      (packNodalPair pGen qGen) fun i _ ↦ ContDiffAt.add ?_ ?_
    · exact ContDiffAt.comp (packNodalPair pGen qGen)
        (by simpa [unpackNodalFst, packNodalPair] using (hcost i).1)
        (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd N i)).contDiff.contDiffAt
    · exact ContDiffAt.comp (packNodalPair pGen qGen)
        (by simpa [unpackNodalSnd, packNodalPair] using (hcost i).2)
        (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd N i)).contDiff.contDiffAt
  exact revenueAdequate_of_isLocalOptimal_hasMFCQ_isLiftedLocallyStarShaped
    grid.toTransportMarket hopt (hCostContDiff.differentiableAt one_ne_zero)
    (fun j ↦ (contDiffAt_acEqCon grid j _).hasStrictFDerivAt_fderiv one_ne_zero)
    (fun i ↦ (contDiffAt_acIneqCon grid i _).differentiableAt one_ne_zero)
    hmfcq hlss

end ACShrinkageAndRevenueAdequacy

/-! ### 5. Concrete 2-Bus Non-Degenerate Witness -/

section TwoBusWitness

/-- Concrete non-degenerate 2-bus AC power grid with positive series conductance `g = 1`,
inductive series susceptance `b = -2`, positive shunt susceptance `b^{sh} = 1/2`, thermal limit
`\overline{s} = 10`, and voltage bounds `[1/2, 2]`. -/
noncomputable def twoBusACGrid : ACPowerGrid 2 where
  graph := ⊤
  conductance := fun _ ↦ 1
  susceptance := fun _ ↦ -2
  shuntSusceptance := fun _ ↦ 1 / 2
  apparentLimit := fun _ ↦ 10
  vMin := fun _ ↦ 1 / 2
  vMax := fun _ ↦ 2
  pGenMax := fun _ ↦ 10
  qGenMax := fun _ ↦ 10
  pLoad := ![0, 1]
  qLoad := ![1, 1]
  costP := fun _ x ↦ x
  costQ := fun _ x ↦ x

/-- Concrete 2-bus (`Fin 2`) non-degenerate AC OPF witness instantiating `ACPowerGrid 2` with
nonzero conductance `g > 0`, nonzero susceptance `b < 0`, shunt susceptance `b^{sh} > 0`, nonzero
phase angle difference `\theta_0 \neq \theta_1`, and strictly non-binding voltage bounds, verifying
both `IsLocallyStarShaped` and `IsLiftedLocallyStarShaped`. -/
theorem twoBusACSystem_witness :
    ∃ (grid : ACPowerGrid 2) (p q v theta : Fin 2 → ℝ) (pLine qLine : grid.graph.Dart → ℝ),
      (∀ d : grid.graph.Dart,
        0 < grid.conductance d ∧ grid.susceptance d < 0 ∧ 0 < grid.shuntSusceptance d) ∧
      theta 0 ≠ theta 1 ∧
      (∀ i : Fin 2, grid.vMin i < v i ∧ v i < grid.vMax i) ∧
      (p, q, v, theta, pLine, qLine) ∈ acSystemSet grid ∧
      IsLocallyStarShaped grid.toTransportMarket.eqCon grid.toTransportMarket.ineqCon
        (packNodalPair p q) (grid.packState v theta pLine qLine) ∧
      IsLiftedLocallyStarShaped grid.toTransportMarket.eqCon grid.toTransportMarket.ineqCon
        (packNodalPair p q) (grid.packState v theta pLine qLine) := by
  let grid := twoBusACGrid
  let v : Fin 2 → ℝ := fun _ ↦ 1
  let theta : Fin 2 → ℝ := ![π / 6, 0]
  let pLine : grid.graph.Dart → ℝ := fun d ↦
    grid.conductance d * (v d.fst) ^ 2 -
    grid.conductance d * v d.fst * v d.snd * Real.cos (theta d.fst - theta d.snd) -
    grid.susceptance d * v d.fst * v d.snd * Real.sin (theta d.fst - theta d.snd)
  let qLine : grid.graph.Dart → ℝ := fun d ↦
    -(grid.susceptance d + grid.shuntSusceptance d / 2) * (v d.fst) ^ 2 +
    grid.susceptance d * v d.fst * v d.snd * Real.cos (theta d.fst - theta d.snd) -
    grid.conductance d * v d.fst * v d.snd * Real.sin (theta d.fst - theta d.snd)
  let p : Fin 2 → ℝ :=
    fun i ↦ ∑ d ∈ Finset.univ.filter (fun d : grid.graph.Dart ↦ d.fst = i), pLine d
  let q : Fin 2 → ℝ :=
    fun i ↦ ∑ d ∈ Finset.univ.filter (fun d : grid.graph.Dart ↦ d.fst = i), qLine d
  have hparams : ∀ d : grid.graph.Dart,
      0 < grid.conductance d ∧ grid.susceptance d < 0 ∧ 0 < grid.shuntSusceptance d :=
    fun _ ↦ by dsimp only [grid, twoBusACGrid]; norm_num
  have htheta : theta 0 ≠ theta 1 := by
    simp only [theta, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq]
    exact div_ne_zero Real.pi_pos.ne' (by norm_num)
  have hv : ∀ i : Fin 2, grid.vMin i < v i ∧ v i < grid.vMax i :=
    fun _ ↦ by dsimp only [grid, twoBusACGrid, v]; norm_num
  have hvNonneg : ∀ i : Fin 2, 0 ≤ v i := fun _ ↦ by norm_num [v]
  have hlim : ∀ d : grid.graph.Dart,
      (pLine d) ^ 2 + (qLine d) ^ 2 ≤ (grid.apparentLimit d) ^ 2 := by
    intro d
    rcases abs_le.1 (Real.abs_cos_le_one (theta d.fst - theta d.snd)) with ⟨hc1, hc2⟩
    rcases abs_le.1 (Real.abs_sin_le_one (theta d.fst - theta d.snd)) with ⟨hs1, hs2⟩
    have hp_abs : |pLine d| ≤ 4 := by
      rw [abs_le]; dsimp only [pLine, grid, twoBusACGrid, v]; constructor <;> linarith
    have hq_abs : |qLine d| ≤ 5 := by
      rw [abs_le]; dsimp only [qLine, grid, twoBusACGrid, v]; constructor <;> linarith
    have happ : (grid.apparentLimit d) ^ 2 = 100 := by dsimp only [grid, twoBusACGrid]; norm_num
    nlinarith [abs_le.1 hp_abs, abs_le.1 hq_abs]
  have hfeas : (p, q, v, theta, pLine, qLine) ∈ acSystemSet grid := (mem_acSystemSet_iff grid).2
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, hlim, fun i ↦ ⟨(hv i).1.le, (hv i).2.le⟩⟩
  have hlss := acSystemSet_isLiftedLocallyStarShaped grid hfeas (fun i ↦ (hv i).1) hvNonneg
  have hloc := acSystemSet_isLocallyStarShaped grid hfeas (fun i ↦ (hv i).1) hvNonneg
  exact ⟨grid, p, q, v, theta, pLine, qLine, hparams, htheta, hv, hfeas, hloc, hlss⟩

end TwoBusWitness

end Papers.arxiv_2605_21620
