module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashrab Akramov, Carsten Trunk, Davron
   Matrasulov, "Discrete Dirac equation on quantum graphs: A model of a Dirac particle in a
   branched lattice", arXiv:2609.07539 (v1), https://arxiv.org/abs/2609.07539v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Star
public import PaperLib.Analysis.MetricGraph.Defs
public import PaperLib.Analysis.Sobolev.ComplexInterval.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Definitions for Continuous and Discrete Dirac Equations on Quantum Graphs

Core dispersion parameters, finite-difference lattice parameters, continuous and discrete 1D Dirac
equation predicates, $H^1((0, L), \mathbb{C})$ operator domain, simple-graph edge count, star-graph
topology, and metric-graph bridge for `arXiv:2609.07539v1`.

## Main declarations

- `diracEnergy`, `diracGamma`, `latticePoint`, `discreteShift`, `discreteWaveNumber`
- `tendsto_discreteShift`, `tendsto_discreteWaveNumber`
- `IsContDiracSolOn`, `HasContDirichletBC`, `IsH1DiracEigenpair`
- `IsDiscreteDiracEqAt`, `IsDiscreteDiracSol`, `HasDiscreteDirichletBC`
- `half_sum_adjMatrix_eq_card_edgeSet`, `starGraph4`, `starGraph4_adjMatrix_eq`
- `toDiracMetricGraph`

## Source correspondence

- `main.tex` (`arXiv:2609.07539v1`):
  - `\label{section1}`: `IsContDiracSolOn`,
    `HasContDirichletBC`, `IsH1DiracEigenpair`, `diracEnergy`, `diracGamma`.
  - `\label{dse_on_aline}`:
    `latticePoint`, `discreteShift`, `discreteWaveNumber`, `IsDiscreteDiracEqAt`,
    `IsDiscreteDiracSol`, `HasDiscreteDirichletBC`, `tendsto_discreteShift`,
    `tendsto_discreteWaveNumber`.
  - `\label{sec_qg_theory}`: `half_sum_adjMatrix_eq_card_edgeSet`,
    `starGraph4`, `starGraph4_adjMatrix_eq`, `toDiracMetricGraph`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_07539

open Filter Function Set
open scoped Topology

public section

/-! ### 1. Relativistic Dispersion and Coupling Parameters -/

/-- Relativistic energy $\varepsilon = \sqrt{k^2 + m^2}$ for mass $m$ and momentum $k$. -/
noncomputable def diracEnergy (m k : ℝ) : ℝ := Real.sqrt (k ^ 2 + m ^ 2)

/-- Definitional unfolding of `diracEnergy`. -/
lemma diracEnergy_def (m k : ℝ) : diracEnergy m k = Real.sqrt (k ^ 2 + m ^ 2) := by
  rw [diracEnergy]

/-- Squaring `diracEnergy m k` recovers the relativistic dispersion relation $k^2 + m^2$. -/
@[simp, grind =] lemma diracEnergy_sq (m k : ℝ) : diracEnergy m k ^ 2 = k ^ 2 + m ^ 2 := by
  rw [diracEnergy_def]
  exact Real.sq_sqrt (by positivity)

/-- `diracEnergy m k` is always nonnegative. -/
lemma diracEnergy_nonneg (m k : ℝ) : 0 ≤ diracEnergy m k := by
  rw [diracEnergy_def]
  exact Real.sqrt_nonneg _

/-- Whenever `k ≠ 0`, `diracEnergy m k` is strictly positive. -/
lemma diracEnergy_pos_of_ne_zero (m : ℝ) {k : ℝ} (hk : k ≠ 0) : 0 < diracEnergy m k := by
  rw [diracEnergy_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Whenever `k ≠ 0`, `|m| < diracEnergy m k`. -/
lemma abs_mass_lt_diracEnergy (m : ℝ) {k : ℝ} (hk : k ≠ 0) : |m| < diracEnergy m k := by
  have h1 : |m| ^ 2 < k ^ 2 + m ^ 2 := by
    rw [sq_abs]
    have : 0 < k ^ 2 := sq_pos_of_ne_zero hk
    linarith
  rw [diracEnergy_def, ← Real.sqrt_sq (abs_nonneg m)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) h1

/-- Whenever `k ≠ 0`, `0 < diracEnergy m k - m`. -/
lemma diracEnergy_sub_mass_pos (m : ℝ) {k : ℝ} (hk : k ≠ 0) : 0 < diracEnergy m k - m := by
  have h := abs_mass_lt_diracEnergy m hk
  linarith [le_abs_self m]

/-- Whenever `k ≠ 0`, `0 < diracEnergy m k + m`. -/
lemma diracEnergy_add_mass_pos (m : ℝ) {k : ℝ} (hk : k ≠ 0) : 0 < diracEnergy m k + m := by
  have h := abs_mass_lt_diracEnergy m hk
  linarith [neg_le_abs m]

/-- Amplitude ratio $\gamma = (\varepsilon - m) / k$ between spinor components. -/
noncomputable def diracGamma (m k ε : ℝ) : ℝ := (ε - m) / k

/-- Definitional unfolding of `diracGamma`. -/
lemma diracGamma_def (m k ε : ℝ) : diracGamma m k ε = (ε - m) / k := by
  rw [diracGamma]

/-- When `k ≠ 0` and `ε = diracEnergy m k`, `diracGamma m k ε ≠ 0`. -/
lemma diracGamma_ne_zero (m : ℝ) {k : ℝ} (hk : k ≠ 0) :
    diracGamma m k (diracEnergy m k) ≠ 0 := by
  rw [diracGamma_def]
  exact div_ne_zero (diracEnergy_sub_mass_pos m hk).ne' hk

/-- First-component coupling identity $m + k \gamma = \varepsilon$ for $k \neq 0$. -/
lemma mass_add_mul_diracGamma (m : ℝ) {k ε : ℝ} (hk : k ≠ 0) :
    m + k * diracGamma m k ε = ε := by
  rw [diracGamma_def, mul_div_cancel₀ _ hk]
  ring

/-- Second-component coupling identity $k - m \gamma = \varepsilon \gamma$ when
$\varepsilon^2 = k^2 + m^2$ and $k \neq 0$. -/
lemma sub_mass_mul_diracGamma (m : ℝ) {k ε : ℝ} (hk : k ≠ 0) (hε : ε ^ 2 = k ^ 2 + m ^ 2) :
    k - m * diracGamma m k ε = ε * diracGamma m k ε := by
  rw [diracGamma_def]
  field_simp
  nlinarith

/-- Product identity $\gamma (\varepsilon + m) = k$ when $\varepsilon^2 = k^2 + m^2$ and $k \neq 0$.
-/
lemma diracGamma_mul_add_mass (m : ℝ) {k ε : ℝ} (hk : k ≠ 0) (hε : ε ^ 2 = k ^ 2 + m ^ 2) :
    diracGamma m k ε * (ε + m) = k := by
  rw [diracGamma_def]
  field_simp
  linarith

/-! ### 2. Lattice Grid and Discrete Dispersion Parameters -/

/-- Lattice coordinate $x_n^{(a)} = n a$ for step size $a$ and index $n$. -/
def latticePoint (a : ℝ) (n : ℕ) : ℝ := (n : ℝ) * a

/-- Definitional unfolding of `latticePoint`. -/
lemma latticePoint_def (a : ℝ) (n : ℕ) : latticePoint a n = (n : ℝ) * a := by
  rw [latticePoint]

/-- At index `0`, `latticePoint a 0 = 0`. -/
@[simp, grind =] lemma latticePoint_zero (a : ℝ) : latticePoint a 0 = 0 := by
  simp [latticePoint_def]

/-- Advancing the lattice index by `1` increases `latticePoint` by `a`. -/
lemma latticePoint_succ (a : ℝ) (n : ℕ) :
    latticePoint a (n + 1) = latticePoint a n + a := by
  simp only [latticePoint_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Subtracting one lattice index from another (`m ≤ n`) shifts by `(n - m) * a`. -/
lemma latticePoint_sub (a : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    latticePoint a n - latticePoint a m = ((n - m : ℕ) : ℝ) * a := by
  simp only [latticePoint_def, Nat.cast_sub hmn]
  ring

/-- Discrete phase shift $r(a) = \arcsin(k a / 2)$. -/
noncomputable def discreteShift (k a : ℝ) : ℝ := Real.arcsin (k * a / 2)

/-- Definitional unfolding of `discreteShift`. -/
lemma discreteShift_def (k a : ℝ) : discreteShift k a = Real.arcsin (k * a / 2) := by
  rw [discreteShift]

/-- At `a = 0`, `discreteShift k 0 = 0`. -/
@[simp, grind =] lemma discreteShift_zero (k : ℝ) : discreteShift k 0 = 0 := by
  simp [discreteShift_def]

/-- Under the stability bound `|k * a| ≤ 2`, `sin (discreteShift k a) = k * a / 2`. -/
lemma sin_discreteShift {k a : ℝ} (hka : |k * a| ≤ 2) :
    Real.sin (discreteShift k a) = k * a / 2 := by
  rw [discreteShift_def]
  have hmem : k * a / 2 ∈ Set.Icc (-1 : ℝ) 1 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hka
    exact ⟨by linarith, by linarith⟩
  exact Real.sin_arcsin hmem.1 hmem.2

/-- Discrete effective wave number $g(a) = \frac{2}{a} \arcsin(k a / 2)$. -/
noncomputable def discreteWaveNumber (k a : ℝ) : ℝ := (2 / a) * Real.arcsin (k * a / 2)

/-- Definitional unfolding of `discreteWaveNumber`. -/
lemma discreteWaveNumber_def (k a : ℝ) :
    discreteWaveNumber k a = (2 / a) * Real.arcsin (k * a / 2) := by
  rw [discreteWaveNumber]

/-- For `a ≠ 0`, `discreteWaveNumber k a * a = 2 * discreteShift k a`. -/
lemma discreteWaveNumber_mul_step {k a : ℝ} (ha : a ≠ 0) :
    discreteWaveNumber k a * a = 2 * discreteShift k a := by
  rw [discreteWaveNumber_def, discreteShift_def]
  field_simp

/-- Continuum limit $\lim_{a \to 0} r(a) = 0$. -/
theorem tendsto_discreteShift (k : ℝ) :
    Tendsto (discreteShift k) (𝓝 0) (𝓝 0) := by
  have harg : Tendsto (fun a : ℝ ↦ k * a / 2) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun a : ℝ ↦ k * a / 2) :=
      (continuous_const.mul continuous_id).div_const 2
    simpa using hcont.tendsto 0
  rw [show discreteShift k = fun a : ℝ ↦ Real.arcsin (k * a / 2) from
    funext (discreteShift_def k)]
  have hcomp : Tendsto (Real.arcsin ∘ fun a : ℝ ↦ k * a / 2) (𝓝 0) (𝓝 0) := by
    simpa using Real.continuous_arcsin.continuousAt.tendsto.comp harg
  exact hcomp

/-- Continuum limit $\lim_{a \to 0} g(a) = k$. -/
theorem tendsto_discreteWaveNumber (k : ℝ) :
    Tendsto (discreteWaveNumber k) (𝓝[≠] 0) (𝓝 k) := by
  by_cases hk : k = 0
  · subst hk
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun a ↦ ?_)
    simp [discreteWaveNumber_def]
  · have hderiv : HasDerivAt Real.arcsin 1 (0 : ℝ) := by
      simpa using Real.hasDerivAt_arcsin (x := (0 : ℝ)) (by norm_num) (by norm_num)
    have hslope : Tendsto (fun y : ℝ ↦ Real.arcsin y / y) (𝓝[≠] 0) (𝓝 1) := by
      have hs := hderiv.tendsto_slope_zero
      simpa [slope, div_eq_inv_mul] using hs
    have harg : Tendsto (fun a : ℝ ↦ k * a / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        have hcont : Continuous (fun a : ℝ ↦ k * a / 2) :=
          (continuous_const.mul continuous_id).div_const 2
        simpa using hcont.tendsto 0
      · filter_upwards [self_mem_nhdsWithin] with a ha
        exact div_ne_zero (mul_ne_zero hk ha) two_ne_zero
    have hratio : Tendsto (fun a : ℝ ↦ Real.arcsin (k * a / 2) / (k * a / 2))
        (𝓝[≠] 0) (𝓝 1) := hslope.comp harg
    have hscaled : Tendsto (fun a : ℝ ↦ k * (Real.arcsin (k * a / 2) / (k * a / 2)))
        (𝓝[≠] 0) (𝓝 k) := by
      simpa using tendsto_const_nhds.mul hratio
    refine hscaled.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [discreteWaveNumber_def]
    field_simp

/-! ### 3. Continuous and Discrete 1D Dirac Systems on an Interval -/

/-- The 1D time-independent Dirac system $m \phi - \partial_x \chi = \varepsilon \phi$,
$\partial_x \phi - m \chi = \varepsilon \chi$ satisfied on `[0, L]` via `HasDerivWithinAt`. -/
def IsContDiracSolOn (m ε : ℝ) (L : ℝ) (φ χ : ℝ → ℂ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) L, ∃ φ' χ' : ℂ,
    HasDerivWithinAt φ φ' (Set.Icc 0 L) x ∧
    HasDerivWithinAt χ χ' (Set.Icc 0 L) x ∧
    (m : ℂ) * φ x - χ' = (ε : ℂ) * φ x ∧
    φ' - (m : ℂ) * χ x = (ε : ℂ) * χ x

/-- Definitional unfolding of `IsContDiracSolOn`. -/
lemma isContDiracSolOn_def (m ε L : ℝ) (φ χ : ℝ → ℂ) :
    IsContDiracSolOn m ε L φ χ =
      (∀ x ∈ Set.Icc (0 : ℝ) L, ∃ φ' χ' : ℂ,
        HasDerivWithinAt φ φ' (Set.Icc 0 L) x ∧
        HasDerivWithinAt χ χ' (Set.Icc 0 L) x ∧
        (m : ℂ) * φ x - χ' = (ε : ℂ) * φ x ∧
        φ' - (m : ℂ) * χ x = (ε : ℂ) * χ x) := by
  rw [IsContDiracSolOn]

/-- Continuous Dirichlet boundary condition $\phi(0) = 0$ and $\phi(L) = 0$. -/
def HasContDirichletBC (L : ℝ) (φ : ℝ → ℂ) : Prop := φ 0 = 0 ∧ φ L = 0

/-- Definitional unfolding of `HasContDirichletBC`. -/
lemma hasContDirichletBC_def (L : ℝ) (φ : ℝ → ℂ) :
    HasContDirichletBC L φ = (φ 0 = 0 ∧ φ L = 0) := by
  rw [HasContDirichletBC]

/-- Membership characterization for `HasContDirichletBC`. -/
@[simp, grind =] lemma hasContDirichletBC_iff {L : ℝ} {φ : ℝ → ℂ} :
    HasContDirichletBC L φ ↔ φ 0 = 0 ∧ φ L = 0 := by
  rw [hasContDirichletBC_def]

/-- Sobolev $H^1((0, L), \mathbb{C})^2$ Dirac eigenpair with Dirichlet boundary traces
$\phi(0) = \phi(L) = 0$. -/
def IsH1DiracEigenpair {L : ℝ} (hL : 0 < L) (m ε : ℝ)
    (φ χ : TauCeti.W12Complex MeasureTheory.volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩) : Prop :=
  (∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo 0 L),
    (m : ℂ) * TauCeti.W12Complex.value φ x - TauCeti.W12Complex.grad χ x =
      (ε : ℂ) * TauCeti.W12Complex.value φ x ∧
    TauCeti.W12Complex.grad φ x - (m : ℂ) * TauCeti.W12Complex.value χ x =
      (ε : ℂ) * TauCeti.W12Complex.value χ x) ∧
  TauCeti.W12Complex.intervalTraceL hL φ = (0, 0)

/-- Definitional unfolding of `IsH1DiracEigenpair`. -/
lemma isH1DiracEigenpair_def {L : ℝ} (hL : 0 < L) (m ε : ℝ)
    (φ χ : TauCeti.W12Complex MeasureTheory.volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩) :
    IsH1DiracEigenpair hL m ε φ χ =
      ((∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo 0 L),
        (m : ℂ) * TauCeti.W12Complex.value φ x - TauCeti.W12Complex.grad χ x =
          (ε : ℂ) * TauCeti.W12Complex.value φ x ∧
        TauCeti.W12Complex.grad φ x - (m : ℂ) * TauCeti.W12Complex.value χ x =
          (ε : ℂ) * TauCeti.W12Complex.value χ x) ∧
      TauCeti.W12Complex.intervalTraceL hL φ = (0, 0)) := by
  rw [IsH1DiracEigenpair]

/-- Discrete Dirac difference equations at interior site `n ≥ 1` with step size `a`. -/
def IsDiscreteDiracEqAt (m ε a : ℝ) (φ χ : ℕ → ℂ) (n : ℕ) : Prop :=
  1 ≤ n ∧
  (m : ℂ) * φ n - (1 / (a : ℂ)) * (χ (n + 1) - χ n) = (ε : ℂ) * φ n ∧
  (1 / (a : ℂ)) * (φ n - φ (n - 1)) - (m : ℂ) * χ n = (ε : ℂ) * χ n

/-- Definitional unfolding of `IsDiscreteDiracEqAt`. -/
lemma isDiscreteDiracEqAt_def (m ε a : ℝ) (φ χ : ℕ → ℂ) (n : ℕ) :
    IsDiscreteDiracEqAt m ε a φ χ n =
      (1 ≤ n ∧
      (m : ℂ) * φ n - (1 / (a : ℂ)) * (χ (n + 1) - χ n) = (ε : ℂ) * φ n ∧
      (1 / (a : ℂ)) * (φ n - φ (n - 1)) - (m : ℂ) * χ n = (ε : ℂ) * χ n) := by
  rw [IsDiscreteDiracEqAt]

/-- Discrete Dirac equation on a finite chain for indices `n = 1, ..., N - 1`. -/
def IsDiscreteDiracSol (m ε a : ℝ) (N : ℕ) (φ χ : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ N - 1 → IsDiscreteDiracEqAt m ε a φ χ n

/-- Definitional unfolding of `IsDiscreteDiracSol`. -/
lemma isDiscreteDiracSol_def (m ε a : ℝ) (N : ℕ) (φ χ : ℕ → ℂ) :
    IsDiscreteDiracSol m ε a N φ χ =
      (∀ n : ℕ, 1 ≤ n → n ≤ N - 1 → IsDiscreteDiracEqAt m ε a φ χ n) := by
  rw [IsDiscreteDiracSol]

/-- Discrete Dirichlet boundary condition $\phi_0 = 0$ and $\phi_{N - 1} = 0$. -/
def HasDiscreteDirichletBC (N : ℕ) (φ : ℕ → ℂ) : Prop :=
  φ 0 = 0 ∧ φ (N - 1) = 0

/-- Definitional unfolding of `HasDiscreteDirichletBC`. -/
lemma hasDiscreteDirichletBC_def (N : ℕ) (φ : ℕ → ℂ) :
    HasDiscreteDirichletBC N φ = (φ 0 = 0 ∧ φ (N - 1) = 0) := by
  rw [HasDiscreteDirichletBC]

/-- Membership characterization for `HasDiscreteDirichletBC`. -/
@[simp, grind =] lemma hasDiscreteDirichletBC_iff {N : ℕ} {φ : ℕ → ℂ} :
    HasDiscreteDirichletBC N φ ↔ φ 0 = 0 ∧ φ (N - 1) = 0 := by
  rw [hasDiscreteDirichletBC_def]

/-! ### 4. Quantum Graph Topology, Edge Count, Star Graph, and MetricGraph Bridge -/

/-- Number of edges $E = \frac{1}{2} \sum_{i, j} C_{i, j}$ expressed via `G.adjMatrix ℝ`. -/
theorem half_sum_adjMatrix_eq_card_edgeSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j = (Fintype.card G.edgeSet : ℝ) := by
  classical
  have hrow (i : V) : ∑ j : V, G.adjMatrix ℝ i j = (G.degree i : ℝ) := by
    simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole]
    have hsub : Finset.univ.filter (fun j : V ↦ G.Adj i j) = G.neighborFinset i := by
      ext j
      simp [SimpleGraph.mem_neighborFinset]
    rw [hsub, G.card_neighborFinset_eq_degree]
  simp_rw [hrow]
  have hdeg : (∑ i : V, (G.degree i : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    have hnat : ∑ i : V, G.degree i = 2 * G.edgeFinset.card :=
      G.sum_degrees_eq_twice_card_edges
    exact_mod_cast hnat
  rw [hdeg, show G.edgeFinset.card = Fintype.card G.edgeSet from by
    simp [SimpleGraph.edgeFinset]]
  ring

/-- Canonical 4-vertex, 3-edge quantum star graph centered at vertex `0 : Fin 4`. -/
@[expose] def starGraph4 : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0

/-- Definitional unfolding of `starGraph4`. -/
lemma starGraph4_def : starGraph4 = SimpleGraph.starGraph (0 : Fin 4) := rfl

/-- Adjacency characterization in `starGraph4`. -/
@[simp, grind =] lemma starGraph4_adj_iff {i j : Fin 4} :
    starGraph4.Adj i j ↔ i ≠ j ∧ (i = 0 ∨ j = 0) := by
  rw [starGraph4_def]
  exact SimpleGraph.starGraph_adj

/-- Decidability of adjacency in `starGraph4`. -/
instance instDecidableRelStarGraph4Adj : DecidableRel starGraph4.Adj :=
  fun _ _ ↦ decidable_of_iff' _ starGraph4_adj_iff

/-- Explicit adjacency matrix `C` of `starGraph4` matching the paper's 4x4 star matrix. -/
theorem starGraph4_adjMatrix_eq :
    starGraph4.adjMatrix ℝ =
      Matrix.of (fun i j : Fin 4 ↦
        if (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) then (1 : ℝ) else 0) := by
  ext i j
  simp only [SimpleGraph.adjMatrix_apply, Matrix.of_apply, starGraph4_adj_iff]
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise evaluation of `starGraph4.adjMatrix ℝ` at every coordinate pair. -/
lemma starGraph4_adjMatrix_apply (i j : Fin 4) :
    starGraph4.adjMatrix ℝ i j =
      if (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) then 1 else 0 := by
  rw [starGraph4_adjMatrix_eq, Matrix.of_apply]

/-- Canonical rayless `MetricGraph` realization of a simple graph with ordered edge orientations
`min i j → max i j` and positive symmetric edge lengths `L i j`. -/
noncomputable def toDiracMetricGraph {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) (L : V → V → ℝ) (hL_pos : ∀ {i j : V}, G.Adj i j → 0 < L i j) :
    MetricGraph V G.edgeSet Empty where
  src e := e.1.lift ⟨fun u v ↦ min u v, fun u v ↦ min_comm u v⟩
  tgt e := e.1.lift ⟨fun u v ↦ max u v, fun u v ↦ max_comm u v⟩
  edgeLenPos e := ⟨L
    (e.1.lift ⟨fun u v ↦ min u v, fun u v ↦ min_comm u v⟩)
    (e.1.lift ⟨fun u v ↦ max u v, fun u v ↦ max_comm u v⟩), by
    rcases e with ⟨p, hp⟩
    induction p using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp hp
      simp only [Sym2.lift_mk]
      rcases le_total u v with h | h
      · simpa [min_eq_left h, max_eq_right h] using hL_pos huv
      · simpa [min_eq_right h, max_eq_left h] using hL_pos huv.symm⟩
  rayOrigin := Empty.elim

/-- On every edge `e` of `toDiracMetricGraph`, `src e < tgt e`. -/
theorem toDiracMetricGraph_src_lt_tgt {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) (L : V → V → ℝ) (hL_pos : ∀ {i j : V}, G.Adj i j → 0 < L i j)
    (e : G.edgeSet) :
    (toDiracMetricGraph G L hL_pos).src e < (toDiracMetricGraph G L hL_pos).tgt e := by
  rcases e with ⟨p, hp⟩
  induction p using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := (G.mem_edgeSet.mp hp).ne
    simp only [toDiracMetricGraph, Sym2.lift_mk]
    rcases lt_trichotomy u v with h | rfl | h
    · simpa [min_eq_left h.le, max_eq_right h.le] using h
    · exact absurd rfl hne
    · simpa [min_eq_right h.le, max_eq_left h.le] using h

/-- The edge length of `e = s(i, j)` with `i < j` in `toDiracMetricGraph` equals `L i j`. -/
@[simp, grind =] theorem toDiracMetricGraph_edgeLen {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) (L : V → V → ℝ) (hL_pos : ∀ {i j : V}, G.Adj i j → 0 < L i j)
    {i j : V} (hij : i < j) (hadj : G.Adj i j) :
    (toDiracMetricGraph G L hL_pos).edgeLen ⟨s(i, j), G.mem_edgeSet.mpr hadj⟩ = L i j := by
  simp [MetricGraph.edgeLen_def, toDiracMetricGraph, min_eq_left hij.le, max_eq_right hij.le]

/-- On `e = s(i, j)` with `i < j`, `(toDiracMetricGraph G L hL_pos).src e = i`. -/
@[simp, grind =] theorem toDiracMetricGraph_src {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) (L : V → V → ℝ) (hL_pos : ∀ {i j : V}, G.Adj i j → 0 < L i j)
    {i j : V} (hij : i < j) (hadj : G.Adj i j) :
    (toDiracMetricGraph G L hL_pos).src ⟨s(i, j), G.mem_edgeSet.mpr hadj⟩ = i := by
  simp [toDiracMetricGraph, min_eq_left hij.le]

/-- On `e = s(i, j)` with `i < j`, `(toDiracMetricGraph G L hL_pos).tgt e = j`. -/
@[simp, grind =] theorem toDiracMetricGraph_tgt {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) (L : V → V → ℝ) (hL_pos : ∀ {i j : V}, G.Adj i j → 0 < L i j)
    {i j : V} (hij : i < j) (hadj : G.Adj i j) :
    (toDiracMetricGraph G L hL_pos).tgt ⟨s(i, j), G.mem_edgeSet.mpr hadj⟩ = j := by
  simp [toDiracMetricGraph, max_eq_right hij.le]

end

end Papers.arxiv_2609_07539
