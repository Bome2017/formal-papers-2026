module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abu Safyan Ali, Elisa Calzola, Giacomo
   Dimarco, Lorenzo Pareschi, Thomas Rey, "How opinions shape epidemics: a graphon-based kinetic
   approach", arXiv:2605.14139 (v1), https://arxiv.org/abs/2605.14139. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DenseGraphLimits.Quasirandom
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Distance
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic
public import TauCeti.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Probability.Distributions.GeneralizedGamma.Basic
public import TauCeti.Probability.Distributions.GeneralizedGamma.Moments
public import TauCeti.Probability.Distributions.GeneralizedGamma.PDF

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.AlmostSure.CutDistance
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Infinite
import TauCeti.Probability.Density

/-!
# Graphon Connectivity and Social Contact Dynamics

This module formalizes the epidemiological compartments, graphon social connectivity structure,
microscopic binary contact dynamics, and stationary contact Fokker--Planck equilibrium from
`arXiv:2605.14139v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_14139.Compartment`: the four SEIR epidemiological compartments (`S`, `E`,
  `I`, `R`) and `Compartment.card_eq_four`.
- `Papers.arxiv_2605_14139.GraphonI`, `graphonCutDist`, `inDegree`, `outDegree`,
  `normalizedInDegree`: graphons on the unit interval `(I, volume)`, cut distance, degree profiles,
  and normalized in-degree.
- `Papers.arxiv_2605_14139.uniformIntervalPartition`, `pixelGraphon`, `pixelGraphon_apply_adj`,
  `exists_finiteGraph_tendsto_graphonCutDist`: pixel step-graphon discretization of an unweighted
  finite graph on `Fin n` and cut-distance density of finite graphs in `GraphonI`.
- `Papers.arxiv_2605_14139.contactValueFun`, `contactUpdate`, `contactInteractionKernel`,
  `weakContactCollision`, `weakContactCollision_const_eq_zero`, `tendsto_contactGenerator_drift`,
  `tendsto_contactGenerator_diff`: prospect-theory value function, microscopic contact update,
  power-law interaction frequency, weak kinetic collision operator, and grazing-limit drift and
  diffusion generator coefficients as `ε → 0`.
- `Papers.arxiv_2605_14139.contactFPOp`, `contactShape`, `contactScale`,
  `contactEquilibriumPDF`, `contactEquilibriumPDF_pos`: contact Fokker--Planck operator and
  generalized Gamma stationary density, including strict positivity on `(0, ∞)`, exact
  normalization, the stationary Fokker--Planck theorem `contactFPOp_contactEquilibriumPDF_eq_zero`,
  the Gamma specialization at `δ = 1`, and `empiricalContactWitness`.

## Source correspondence

- Section 2.1, SEIR compartments, graphon connectivity, pixel discretization, and cut-distance
  density of finite graphs (`arXiv:2605.14139v1`, lines 371--395): `Compartment`, `GraphonI`,
  `graphonCutDist`, `inDegree`, `outDegree`, `normalizedInDegree`, `uniformIntervalPartition`,
  `pixelGraphon`, `pixelGraphon_eq_finiteGraphGraphon`, and
  `exists_finiteGraph_tendsto_graphonCutDist`.
- Section 2.2, prospect-theory contact update, power-law interaction kernel, weak kinetic collision
  equation, and small-interaction Fokker--Planck scaling (`arXiv:2605.14139v1`, lines 401--465):
  `contactValueFun`, `contactUpdate`, `contactInteractionKernel`, `weakContactCollision`,
  `weakContactCollision_const_eq_zero`, `tendsto_contactGenerator_drift`, and
  `tendsto_contactGenerator_diff`.
- Section 2.2, Section 4.2, and Appendix, stationary contact Fokker--Planck equation, generalized
  Gamma equilibrium, Gamma specialization at `δ = 1`, and empirical contact calibration
  (`arXiv:2605.14139v1`, lines 449--493 and Appendix): `contactFPOp`, `contactShape`,
  `contactScale`, `contactEquilibriumPDF`, `contactEquilibriumPDF_pos`,
  `lintegral_contactEquilibriumPDF_eq_one`, `integral_contactEquilibriumPDF_eq_one`,
  `contactFPOp_contactEquilibriumPDF_eq_zero`, `contactEquilibriumPDF_delta_one`,
  `integral_mul_contactEquilibriumPDF_delta_one`, `empiricalContactWitness`, and
  `contactGrazing_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped unitInterval Topology ENNReal

namespace Papers.arxiv_2605_14139

/-! ### 1. Epidemiological compartments and graphon connectivity -/

/-- The four epidemiological compartments of the SEIR model: Susceptible (`S`), Exposed (`E`),
Infected (`I`), and Recovered (`R`). -/
inductive Compartment
  | S
  | E
  | I
  | R
  deriving DecidableEq, Repr

instance : Fintype Compartment where
  elems := {.S, .E, .I, .R}
  complete x := by cases x <;> simp

/-- There are four epidemiological compartments in the SEIR model. -/
@[simp]
theorem Compartment.card_eq_four : Fintype.card Compartment = 4 := rfl

/-- Canonical graphon carrier on the unit interval `I = [0, 1]` equipped with Lebesgue probability
measure `volume`. -/
abbrev GraphonI := TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)

/-- Cut distance between two graphons on the unit interval `(I, volume)`. -/
noncomputable def graphonCutDist (B C : GraphonI) : ℝ :=
  TauCeti.DenseGraphLimits.cutDist B C

/-- Defining expression of `graphonCutDist`. -/
theorem graphonCutDist_def (B C : GraphonI) :
    graphonCutDist B C = TauCeti.DenseGraphLimits.cutDist B C := rfl

/-- The cut distance between two graphons is nonnegative. -/
theorem graphonCutDist_nonneg (B C : GraphonI) : 0 ≤ graphonCutDist B C :=
  TauCeti.DenseGraphLimits.cutDist_nonneg B C

/-- The cut distance between two graphons is symmetric. -/
theorem graphonCutDist_comm (B C : GraphonI) : graphonCutDist B C = graphonCutDist C B :=
  TauCeti.DenseGraphLimits.cutDist_comm B C

/-- The cut distance between two graphons on `(I, volume)` is at most `1`. -/
theorem graphonCutDist_le_one (B C : GraphonI) : graphonCutDist B C ≤ 1 :=
  TauCeti.DenseGraphLimits.cutDist_le_one B C

/-- The cut distance from a graphon to itself is zero. -/
@[simp]
theorem graphonCutDist_self (B : GraphonI) : graphonCutDist B B = 0 :=
  TauCeti.DenseGraphLimits.cutDist_self B

/-- In-degree `d_i(x) = ∫ y, B(x, y) dy` of a graphon `B` at position `x ∈ [0, 1]`. -/
noncomputable def inDegree (B : GraphonI) (x : I) : ℝ :=
  TauCeti.DenseGraphLimits.Graphon.degree B x

/-- Defining integral of `inDegree`. -/
theorem inDegree_def (B : GraphonI) (x : I) : inDegree B x = ∫ y : I, B x y :=
  TauCeti.DenseGraphLimits.Graphon.degree_def B x

/-- Out-degree `∫ x, B(x, y) dx` of a graphon `B` at position `y ∈ [0, 1]`. -/
noncomputable def outDegree (B : GraphonI) (y : I) : ℝ := ∫ x : I, B x y

/-- Defining integral of `outDegree`. -/
theorem outDegree_def (B : GraphonI) (y : I) : outDegree B y = ∫ x : I, B x y := rfl

/-- Normalized in-degree `d_i(x) / ∫ u, d_i(u) du` of a graphon `B` at position `x ∈ [0, 1]`. -/
noncomputable def normalizedInDegree (B : GraphonI) (x : I) : ℝ :=
  inDegree B x / ∫ u : I, inDegree B u

/-- Defining quotient of `normalizedInDegree`. -/
theorem normalizedInDegree_def (B : GraphonI) (x : I) :
    normalizedInDegree B x = inDegree B x / ∫ u : I, inDegree B u := rfl

/-- The in-degree of a graphon is nonnegative at every point. -/
theorem inDegree_nonneg (B : GraphonI) (x : I) : 0 ≤ inDegree B x :=
  TauCeti.DenseGraphLimits.Graphon.degree_nonneg B x

/-- The in-degree of a graphon is at most `1` at every point. -/
theorem inDegree_le_one (B : GraphonI) (x : I) : inDegree B x ≤ 1 :=
  TauCeti.DenseGraphLimits.Graphon.degree_le_one B x

/-- By symmetry of a graphon kernel, its in-degree and out-degree agree everywhere. -/
theorem inDegree_eq_outDegree (B : GraphonI) (x : I) : inDegree B x = outDegree B x := by
  rw [inDegree_def, outDegree_def]
  congr 1
  funext y
  exact B.symm x y

/-- Whenever the total degree `∫ u, inDegree B u` is positive, the normalized in-degree integrates
to `1` over `[0, 1]`. -/
theorem integral_normalizedInDegree_eq_one (B : GraphonI)
    (hpos : 0 < ∫ u : I, inDegree B u) :
    ∫ x : I, normalizedInDegree B x = 1 := by
  simp_rw [normalizedInDegree_def]
  rw [integral_div, div_self hpos.ne']

/-- Uniform `n`-subinterval partition of `Set.univ : Set I` into the `n` equal cells
`[0, 1/n), [1/n, 2/n), …, [(n-1)/n, 1]`. -/
noncomputable def uniformIntervalPartition (n : ℕ) (hn : 0 < n) :
    Finpartition (Set.univ : Set I) :=
  let _ : NeZero n := ⟨hn.ne'⟩
  Finpartition.ofFibers (TauCeti.unitInterval.cellFin n)

/-- Every part of the uniform `n`-subinterval partition is measurable. -/
theorem measurableSet_uniformIntervalPartition (n : ℕ) (hn : 0 < n) {p : Set I}
    (hp : p ∈ (uniformIntervalPartition n hn).parts) : MeasurableSet p := by
  let _ : NeZero n := ⟨hn.ne'⟩
  exact Finpartition.measurableSet_of_mem_ofFibers TauCeti.unitInterval.measurable_cellFin hp

private theorem cellIdx_eq_of_mem_Ico {n : ℕ} (hn : 0 < n) (i : Fin n) {x : I}
    (hx : (i : ℝ) / n ≤ (x : ℝ) ∧ (x : ℝ) < ((i : ℝ) + 1) / n) :
    TauCeti.unitInterval.cellIdx n x = i := by
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with hi | hi
  · exact (TauCeti.unitInterval.cellIdx_eq_iff_of_succ_lt hi x).2 hx
  · have hitop : (i : ℕ) = n - 1 := by omega
    rw [hitop]
    refine (TauCeti.unitInterval.cellIdx_eq_sub_one_iff hn x).2 ?_
    simpa [hitop] using hx.1

/-- Pixel step-graphon discretization of an unweighted finite simple graph `G` on `Fin n` (`0 < n`),
constructed via `TauCeti.DenseGraphLimits.stepGraphon` on `uniformIntervalPartition n hn`. -/
noncomputable def pixelGraphon {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) : GraphonI :=
  let _ : NeZero n := ⟨hn.ne'⟩
  let P := uniformIntervalPartition n hn
  let idx : P.parts → Fin n := fun p ↦
    TauCeti.unitInterval.cellFin n (P.indexedPartition.some p)
  TauCeti.DenseGraphLimits.stepGraphon (μ := volume) P
    (fun _ hp ↦ measurableSet_uniformIntervalPartition n hn hp)
    (fun p q ↦ ⟨if G.Adj (idx p) (idx q) then 1 else 0, by split_ifs <;> norm_num⟩)
    (fun p q ↦ Subtype.ext (by simp only [G.adj_comm]))

private theorem pixelGraphon_apply_cellFin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (x y : I) :
    let _ : NeZero n := ⟨hn.ne'⟩
    pixelGraphon G hn x y =
      if G.Adj (TauCeti.unitInterval.cellFin n x) (TauCeti.unitInterval.cellFin n y)
      then 1 else 0 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  set P := uniformIntervalPartition n hn
  set p := P.indexedPartition.index x
  set q := P.indexedPartition.index y
  have hxp : x ∈ (p : Set I) := P.indexedPartition.mem_index x
  have hyq : y ∈ (q : Set I) := P.indexedPartition.mem_index y
  have hp_idx : TauCeti.unitInterval.cellFin n (P.indexedPartition.some p) =
      TauCeti.unitInterval.cellFin n x :=
    Finpartition.apply_eq_of_mem_ofFibers_parts p.property (P.indexedPartition.some_mem p) hxp
  have hq_idx : TauCeti.unitInterval.cellFin n (P.indexedPartition.some q) =
      TauCeti.unitInterval.cellFin n y :=
    Finpartition.apply_eq_of_mem_ofFibers_parts q.property (P.indexedPartition.some_mem q) hyq
  change (TauCeti.DenseGraphLimits.stepGraphon (μ := volume) P _ _ _ x y) = _
  rw [TauCeti.DenseGraphLimits.stepGraphon_apply _ _ _ _ hxp hyq]
  dsimp only
  by_cases h : G.Adj (TauCeti.unitInterval.cellFin n (P.indexedPartition.some p))
      (TauCeti.unitInterval.cellFin n (P.indexedPartition.some q))
  · have h' : G.Adj (TauCeti.unitInterval.cellFin n x) (TauCeti.unitInterval.cellFin n y) := by
      rwa [← hp_idx, ← hq_idx]
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ G.Adj (TauCeti.unitInterval.cellFin n x) (TauCeti.unitInterval.cellFin n y) := by
      rwa [← hp_idx, ← hq_idx]
    rw [ite_eq_right h, ite_eq_right h']

/-- On each pixel `[i/n, (i+1)/n) × [j/n, (j+1)/n)`, `pixelGraphon G hn` evaluates to `1` if
`G.Adj i j` and `0` otherwise. -/
theorem pixelGraphon_apply_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (i j : Fin n) {x y : I}
    (hx : (i : ℝ) / n ≤ (x : ℝ) ∧ (x : ℝ) < ((i : ℝ) + 1) / n)
    (hy : (j : ℝ) / n ≤ (y : ℝ) ∧ (y : ℝ) < ((j : ℝ) + 1) / n) :
    pixelGraphon G hn x y = if G.Adj i j then 1 else 0 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [pixelGraphon_apply_cellFin G hn x y]
  have hx_idx : TauCeti.unitInterval.cellFin n x = i :=
    Fin.ext ((TauCeti.unitInterval.coe_cellFin x).trans (cellIdx_eq_of_mem_Ico hn i hx))
  have hy_idx : TauCeti.unitInterval.cellFin n y = j :=
    Fin.ext ((TauCeti.unitInterval.coe_cellFin y).trans (cellIdx_eq_of_mem_Ico hn j hy))
  by_cases h : G.Adj (TauCeti.unitInterval.cellFin n x) (TauCeti.unitInterval.cellFin n y)
  · have h' : G.Adj i j := by rwa [← hx_idx, ← hy_idx]
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ G.Adj i j := by rwa [← hx_idx, ← hy_idx]
    rw [ite_eq_right h, ite_eq_right h']

/-- On a pixel `[i/n, (i+1)/n) × [j/n, (j+1)/n)` corresponding to an edge `G.Adj i j`,
`pixelGraphon G hn` evaluates to `1`. -/
theorem pixelGraphon_apply_of_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) {i j : Fin n} (hij : G.Adj i j) {x y : I}
    (hx : (i : ℝ) / n ≤ (x : ℝ) ∧ (x : ℝ) < ((i : ℝ) + 1) / n)
    (hy : (j : ℝ) / n ≤ (y : ℝ) ∧ (y : ℝ) < ((j : ℝ) + 1) / n) :
    pixelGraphon G hn x y = 1 := by
  rw [pixelGraphon_apply_adj G hn i j hx hy, ite_eq_left hij]

/-- On a pixel `[i/n, (i+1)/n) × [j/n, (j+1)/n)` corresponding to a non-edge `¬ G.Adj i j`,
`pixelGraphon G hn` evaluates to `0`. -/
theorem pixelGraphon_apply_of_not_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) {i j : Fin n} (hij : ¬ G.Adj i j) {x y : I}
    (hx : (i : ℝ) / n ≤ (x : ℝ) ∧ (x : ℝ) < ((i : ℝ) + 1) / n)
    (hy : (j : ℝ) / n ≤ (y : ℝ) ∧ (y : ℝ) < ((j : ℝ) + 1) / n) :
    pixelGraphon G hn x y = 0 := by
  rw [pixelGraphon_apply_adj G hn i j hx hy, ite_eq_right hij]

/-- The pixel step graphon coincides everywhere on `I × I` with `finiteGraphGraphon G`. -/
theorem pixelGraphon_eq_finiteGraphGraphon {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) :
    pixelGraphon G hn = TauCeti.DenseGraphLimits.finiteGraphGraphon G := by
  let _ : NeZero n := ⟨hn.ne'⟩
  ext x y
  rw [pixelGraphon_apply_cellFin G hn x y,
    TauCeti.DenseGraphLimits.finiteGraphGraphon_apply_fin G hn x y]
  have hx_eq : TauCeti.unitInterval.cellFin n x =
      ⟨TauCeti.unitInterval.cellIdx n x, TauCeti.unitInterval.cellIdx_lt hn x⟩ :=
    Fin.ext (TauCeti.unitInterval.coe_cellFin x)
  have hy_eq : TauCeti.unitInterval.cellFin n y =
      ⟨TauCeti.unitInterval.cellIdx n y, TauCeti.unitInterval.cellIdx_lt hn y⟩ :=
    Fin.ext (TauCeti.unitInterval.coe_cellFin y)
  by_cases h : G.Adj (TauCeti.unitInterval.cellFin n x) (TauCeti.unitInterval.cellFin n y)
  · have h' : G.Adj ⟨TauCeti.unitInterval.cellIdx n x, TauCeti.unitInterval.cellIdx_lt hn x⟩
        ⟨TauCeti.unitInterval.cellIdx n y, TauCeti.unitInterval.cellIdx_lt hn y⟩ := by
      rwa [← hx_eq, ← hy_eq]
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ G.Adj ⟨TauCeti.unitInterval.cellIdx n x, TauCeti.unitInterval.cellIdx_lt hn x⟩
        ⟨TauCeti.unitInterval.cellIdx n y, TauCeti.unitInterval.cellIdx_lt hn y⟩ := by
      rwa [← hx_eq, ← hy_eq]
    rw [ite_eq_right h, ite_eq_right h']

/-- Every unit-interval graphon arises as the cut-distance limit of a sequence of finite simple
graphs; for each positive vertex count `0 < n`, `pixelGraphon_eq_finiteGraphGraphon` identifies
`finiteGraphGraphon (G n)` with the pixel step graphon `pixelGraphon (G n)`. -/
theorem exists_finiteGraph_tendsto_graphonCutDist (B : GraphonI) :
    ∃ G : ∀ n : ℕ, SimpleGraph (Fin n),
      Tendsto (fun n ↦ graphonCutDist (TauCeti.DenseGraphLimits.finiteGraphGraphon (G n)) B)
        atTop (𝓝 0) := by
  obtain ⟨G, hG⟩ := (TauCeti.DenseGraphLimits.infiniteSampleLaw_ae_tendsto_cutDist B).exists
  exact ⟨fun n ↦ G.restrictFin n, hG⟩

/-! ### 2. Microscopic contact dynamics and value function -/

/-- Kahneman--Tversky-inspired behavioral value function
`Φ_δ^ε(s) = μ * (exp(ε * (s ^ δ - 1) / δ) - 1) / (exp(ε * (s ^ δ - 1) / δ) + 1)`. -/
noncomputable def contactValueFun (μ δ ε s : ℝ) : ℝ :=
  μ * (Real.exp (ε * (s ^ δ - 1) / δ) - 1) / (Real.exp (ε * (s ^ δ - 1) / δ) + 1)

/-- Defining formula of `contactValueFun`. -/
theorem contactValueFun_def (μ δ ε s : ℝ) :
    contactValueFun μ δ ε s =
      μ * (Real.exp (ε * (s ^ δ - 1) / δ) - 1) / (Real.exp (ε * (s ^ δ - 1) / δ) + 1) :=
  rfl

/-- At the normalized reference contact level `s = 1`, the value function vanishes. -/
@[simp]
theorem contactValueFun_one (μ δ ε : ℝ) : contactValueFun μ δ ε 1 = 0 := by
  simp [contactValueFun]

/-- For `μ > 0`, the value function is strictly bounded in magnitude by `μ`. -/
theorem abs_contactValueFun_lt {μ : ℝ} (hμ : 0 < μ) (δ ε s : ℝ) :
    |contactValueFun μ δ ε s| < μ := by
  set E : ℝ := Real.exp (ε * (s ^ δ - 1) / δ)
  have hE : 0 < E := Real.exp_pos _
  have hE1 : 0 < E + 1 := by linarith
  have habs : |E - 1| < E + 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  rw [contactValueFun_def, abs_div, abs_mul, abs_of_pos hμ, abs_of_pos hE1, div_lt_iff₀ hE1]
  exact mul_lt_mul_of_pos_left habs hμ

private theorem tendsto_exp_mul_sub_one_div (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ (Real.exp (c * ε) - 1) / ε) (𝓝[≠] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun ε : ℝ ↦ Real.exp (c * ε)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).exp
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero

/-- Small-interaction scaling limit: as `ε → 0` (`ε ≠ 0`), `contactValueFun μ δ ε s / ε`
converges to `(μ / (2 * δ)) * (s ^ δ - 1)` for `δ ≠ 0` and `0 ≤ s`. -/
theorem tendsto_contactValueFun_div_eps {μ δ s : ℝ} (hδ : δ ≠ 0) (hs : 0 ≤ s) :
    Tendsto (fun ε : ℝ ↦ contactValueFun μ δ ε s / ε)
      (𝓝[≠] 0) (𝓝 ((μ / (2 * δ)) * (s ^ δ - 1))) := by
  have hrpow : s ^ δ = if s = 0 then 0 else Real.exp (Real.log s * δ) := by
    rw [Real.rpow_def_of_nonneg hs, ite_eq_right hδ]
  set c : ℝ := ((if s = 0 then (0 : ℝ) else Real.exp (Real.log s * δ)) - 1) / δ
  have hnum : Tendsto (fun ε : ℝ ↦ μ * ((Real.exp (c * ε) - 1) / ε)) (𝓝[≠] 0) (𝓝 (μ * c)) :=
    (tendsto_exp_mul_sub_one_div c).const_mul μ
  have hden : Tendsto (fun ε : ℝ ↦ Real.exp (c * ε) + 1) (𝓝[≠] 0) (𝓝 2) := by
    have hcont : Continuous (fun ε : ℝ ↦ Real.exp (c * ε) + 1) := by fun_prop
    simpa [one_add_one_eq_two] using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  have hlim : μ * c / 2 = (μ / (2 * δ)) * (s ^ δ - 1) := by
    rw [hrpow]
    dsimp only [c]
    field_simp [hδ]
  rw [← hlim]
  refine (hnum.div hden two_ne_zero).congr fun ε ↦ ?_
  rw [Pi.div_apply, contactValueFun_def, hrpow]
  have hexp :
      ε * ((if s = 0 then (0 : ℝ) else Real.exp (Real.log s * δ)) - 1) / δ = c * ε := by
    dsimp only [c]
    ring
  rw [hexp]
  ring

/-- Microscopic contact update rule `z* = z - Φ_δ^ε(z / zBar) * z + η * z`. -/
noncomputable def contactUpdate (μ δ ε zBar η z : ℝ) : ℝ :=
  z - contactValueFun μ δ ε (z / zBar) * z + η * z

/-- Defining formula of `contactUpdate`. -/
theorem contactUpdate_def (μ δ ε zBar η z : ℝ) :
    contactUpdate μ δ ε zBar η z = z - contactValueFun μ δ ε (z / zBar) * z + η * z :=
  rfl

/-- Expected single-interaction change in contact number:
`∫ ω, (contactUpdate μ δ ε zBar (η ω) z - z) ∂P = -contactValueFun μ δ ε (z / zBar) * z`. -/
theorem integral_contactUpdate_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Ω → ℝ}
    (hInt1 : Integrable η P) (hMean : ∫ ω, η ω ∂P = 0)
    (μ δ ε zBar z : ℝ) :
    ∫ ω, (contactUpdate μ δ ε zBar (η ω) z - z) ∂P =
      -contactValueFun μ δ ε (z / zBar) * z := by
  set a : ℝ := -contactValueFun μ δ ε (z / zBar) * z
  have hfun : (fun ω ↦ contactUpdate μ δ ε zBar (η ω) z - z) = fun ω ↦ a + z * η ω := by
    ext ω
    simp only [contactUpdate_def, a]
    ring
  rw [hfun, integral_add (integrable_const a) (hInt1.const_mul z), integral_const,
    probReal_univ, one_smul, integral_const_mul, hMean, mul_zero, add_zero]

/-- Small-interaction drift limit: as `ε → 0⁺`,
`(∫ ω, (contactUpdate μ δ ε zBar (η ε ω) z - z) ∂P) / ε` converges to
`-(μ / (2 * δ)) * z * ((z / zBar) ^ δ - 1)`. -/
theorem tendsto_integral_contactUpdate_sub_div_eps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : ℝ → Ω → ℝ}
    (hInt1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (η ε) P)
    (hMean : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ ω, η ε ω ∂P = 0)
    {μ δ zBar z : ℝ} (hδ : δ ≠ 0) (hz : 0 ≤ z) (hzBar : 0 < zBar) :
    Tendsto (fun ε : ℝ ↦ (∫ ω, (contactUpdate μ δ ε zBar (η ε ω) z - z) ∂P) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(μ / (2 * δ)) * z * ((z / zBar) ^ δ - 1))) := by
  have hval :=
    ((tendsto_contactValueFun_div_eps (μ := μ) hδ (div_nonneg hz hzBar.le)).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))).const_mul (-z)
  have hlim : -z * ((μ / (2 * δ)) * ((z / zBar) ^ δ - 1)) =
      -(μ / (2 * δ)) * z * ((z / zBar) ^ δ - 1) := by ring
  rw [← hlim]
  refine hval.congr' ?_
  filter_upwards [hInt1, hMean] with ε hI1 hMn
  rw [integral_contactUpdate_sub hI1 hMn]
  ring

/-- Expected squared change in contact number in a single interaction:
`∫ ω, (contactUpdate μ δ ε zBar (η ω) z - z) ^ 2 ∂P` equals
`(contactValueFun μ δ ε (z / zBar)) ^ 2 * z ^ 2 + ε * lam * z ^ 2`. -/
theorem integral_contactUpdate_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Ω → ℝ} {ε lam : ℝ}
    (hInt1 : Integrable η P)
    (hInt2 : Integrable (fun ω ↦ (η ω) ^ 2) P)
    (hMean : ∫ ω, η ω ∂P = 0)
    (hVar : ∫ ω, (η ω) ^ 2 ∂P = ε * lam)
    (μ δ zBar z : ℝ) :
    ∫ ω, (contactUpdate μ δ ε zBar (η ω) z - z) ^ 2 ∂P =
      (contactValueFun μ δ ε (z / zBar)) ^ 2 * z ^ 2 + ε * lam * z ^ 2 := by
  set a : ℝ := -contactValueFun μ δ ε (z / zBar) * z
  have hfun : (fun ω ↦ (contactUpdate μ δ ε zBar (η ω) z - z) ^ 2) =
      fun ω ↦ (a ^ 2 + (2 * a * z) * η ω) + z ^ 2 * (η ω) ^ 2 := by
    ext ω
    simp only [contactUpdate_def, a]
    ring
  have h1 : Integrable (fun ω ↦ a ^ 2 + (2 * a * z) * η ω) P :=
    (integrable_const (a ^ 2)).add (hInt1.const_mul (2 * a * z))
  have h2 : Integrable (fun ω ↦ z ^ 2 * (η ω) ^ 2) P :=
    hInt2.const_mul (z ^ 2)
  rw [hfun, integral_add h1 h2,
    integral_add (integrable_const (a ^ 2)) (hInt1.const_mul (2 * a * z)),
    integral_const, probReal_univ, one_smul, integral_const_mul, hMean, mul_zero,
    add_zero, integral_const_mul, hVar]
  simp only [a]
  ring

/-- Small-interaction diffusion limit: as `ε → 0⁺`,
`(∫ ω, (contactUpdate μ δ ε zBar (η ε ω) z - z) ^ 2 ∂P) / ε → lam * z ^ 2`. -/
theorem tendsto_integral_contactUpdate_sub_sq_div_eps {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ → Ω → ℝ} {lam : ℝ}
    (hInt1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (η ε) P)
    (hInt2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun ω ↦ (η ε ω) ^ 2) P)
    (hMean : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ ω, η ε ω ∂P = 0)
    (hVar : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ ω, (η ε ω) ^ 2 ∂P = ε * lam)
    (μ δ zBar z : ℝ) :
    Tendsto (fun ε : ℝ ↦ (∫ ω, (contactUpdate μ δ ε zBar (η ε ω) z - z) ^ 2 ∂P) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (lam * z ^ 2)) := by
  set c : ℝ := ((z / zBar) ^ δ - 1) / δ
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx)
  have hslope : Tendsto (fun ε : ℝ ↦ (Real.exp (c * ε) - 1) / ε) (𝓝[>] (0 : ℝ)) (𝓝 c) :=
    (tendsto_exp_mul_sub_one_div c).mono_left hmono
  have hsub : Tendsto (fun ε : ℝ ↦ Real.exp (c * ε) - 1) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun ε : ℝ ↦ Real.exp (c * ε) - 1) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  have hden : Tendsto (fun ε : ℝ ↦ (Real.exp (c * ε) + 1) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 4) := by
    have hcont : Continuous (fun ε : ℝ ↦ (Real.exp (c * ε) + 1) ^ 2) := by fun_prop
    have h4 : (Real.exp (c * 0) + 1) ^ 2 = (4 : ℝ) := by norm_num
    simpa [← h4] using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  have hfirst : Tendsto (fun ε : ℝ ↦
      (μ ^ 2 * z ^ 2) * ((Real.exp (c * ε) - 1) / ε) * (Real.exp (c * ε) - 1) /
        (Real.exp (c * ε) + 1) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hdiv := ((hslope.const_mul (μ ^ 2 * z ^ 2)).mul hsub).div hden (by norm_num)
    simpa only [zero_mul, mul_zero, zero_div] using hdiv.congr fun ε ↦ Pi.div_apply _ _ ε
  have hsum : Tendsto (fun ε : ℝ ↦
      (μ ^ 2 * z ^ 2) * ((Real.exp (c * ε) - 1) / ε) * (Real.exp (c * ε) - 1) /
        (Real.exp (c * ε) + 1) ^ 2 + lam * z ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (lam * z ^ 2)) := by
    simpa using hfirst.add_const (lam * z ^ 2)
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hInt1, hInt2, hMean, hVar] with ε hε hI1 hI2 hMn hVr
  have hε0 : ε ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hε)
  rw [integral_contactUpdate_sub_sq hI1 hI2 hMn hVr, contactValueFun_def]
  have hexp : ε * ((z / zBar) ^ δ - 1) / δ = c * ε := by
    dsimp only [c]
    ring
  rw [hexp]
  field_simp [hε0]

/-- Power-law social contact interaction frequency kernel `B(z) = z ^ (-b)`. -/
noncomputable def contactInteractionKernel (b z : ℝ) : ℝ :=
  z ^ (-b)

/-- Defining formula of `contactInteractionKernel`. -/
theorem contactInteractionKernel_def (b z : ℝ) :
    contactInteractionKernel b z = z ^ (-b) :=
  rfl

/-- Weak kinetic collision operator for the time evolution of the contact distribution `fJ` tested
against an observable `φ`:
`∫ z in Ioi 0, contactInteractionKernel b z * (∫ ω, (φ (z*) - φ z) ∂P) * fJ z`. -/
noncomputable def weakContactCollision {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (b μ δ ε zBar : ℝ) (η : Ω → ℝ) (fJ φ : ℝ → ℝ) : ℝ :=
  ∫ z in Ioi (0 : ℝ),
    contactInteractionKernel b z *
      (∫ ω, (φ (contactUpdate μ δ ε zBar (η ω) z) - φ z) ∂P) * fJ z

/-- Defining integral of `weakContactCollision`. -/
theorem weakContactCollision_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (b μ δ ε zBar : ℝ) (η : Ω → ℝ) (fJ φ : ℝ → ℝ) :
    weakContactCollision P b μ δ ε zBar η fJ φ =
      ∫ z in Ioi (0 : ℝ),
        contactInteractionKernel b z *
          (∫ ω, (φ (contactUpdate μ δ ε zBar (η ω) z) - φ z) ∂P) * fJ z :=
  rfl

/-- Mass conservation for the weak contact collision operator: for any constant test function
`fun _ ↦ c`, the weak collision integral vanishes identically. -/
@[simp]
theorem weakContactCollision_const_eq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (b μ δ ε zBar : ℝ) (η : Ω → ℝ) (fJ : ℝ → ℝ) (c : ℝ) :
    weakContactCollision P b μ δ ε zBar η fJ (fun _ ↦ c) = 0 := by
  simp [weakContactCollision_def]

/-- Grazing-limit drift generator coefficient for `b = δ`: as `ε → 0⁺`,
`contactInteractionKernel δ z * (∫ ω, (contactUpdate μ δ ε zBar (η ε ω) z - z) ∂P) / ε`
converges to `-(μ / (2 * δ)) * z ^ (1 - δ) * ((z / zBar) ^ δ - 1)`. -/
theorem tendsto_contactGenerator_drift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : ℝ → Ω → ℝ}
    (hInt1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (η ε) P)
    (hMean : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ ω, η ε ω ∂P = 0)
    {μ δ zBar z : ℝ} (hδ : δ ≠ 0) (hz : 0 < z) (hzBar : 0 < zBar) :
    Tendsto (fun ε : ℝ ↦
      contactInteractionKernel δ z *
        (∫ ω, (contactUpdate μ δ ε zBar (η ε ω) z - z) ∂P) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(μ / (2 * δ)) * z ^ (1 - δ) * ((z / zBar) ^ δ - 1))) := by
  have hval :=
    (tendsto_integral_contactUpdate_sub_div_eps hInt1 hMean (μ := μ) hδ hz.le hzBar).const_mul
      (contactInteractionKernel δ z)
  have hpow : z ^ (-δ) * z = z ^ (1 - δ) := by
    nth_rw 2 [← Real.rpow_one z]
    rw [← Real.rpow_add hz]
    ring_nf
  have hlim : contactInteractionKernel δ z * (-(μ / (2 * δ)) * z * ((z / zBar) ^ δ - 1)) =
      -(μ / (2 * δ)) * z ^ (1 - δ) * ((z / zBar) ^ δ - 1) := by
    rw [contactInteractionKernel_def]
    calc
      z ^ (-δ) * (-(μ / (2 * δ)) * z * ((z / zBar) ^ δ - 1))
        = -(μ / (2 * δ)) * (z ^ (-δ) * z) * ((z / zBar) ^ δ - 1) := by ring
      _ = -(μ / (2 * δ)) * z ^ (1 - δ) * ((z / zBar) ^ δ - 1) := by rw [hpow]
  rw [← hlim]
  exact hval.congr fun ε ↦ mul_div_assoc' _ _ _

/-- Grazing-limit diffusion generator coefficient for `b = δ`: as `ε → 0⁺`,
`(1 / 2) * contactInteractionKernel δ z *
(∫ ω, (contactUpdate μ δ ε zBar (η ε ω) z - z) ^ 2 ∂P) / ε` converges to
`(lam / 2) * z ^ (2 - δ)`. -/
theorem tendsto_contactGenerator_diff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ → Ω → ℝ} {lam : ℝ}
    (hInt1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (η ε) P)
    (hInt2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun ω ↦ (η ε ω) ^ 2) P)
    (hMean : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ ω, η ε ω ∂P = 0)
    (hVar : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ ω, (η ε ω) ^ 2 ∂P = ε * lam)
    (μ δ zBar : ℝ) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun ε : ℝ ↦
      (1 / 2 : ℝ) * contactInteractionKernel δ z *
        (∫ ω, (contactUpdate μ δ ε zBar (η ε ω) z - z) ^ 2 ∂P) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 ((lam / 2) * z ^ (2 - δ))) := by
  have hval :=
    (tendsto_integral_contactUpdate_sub_sq_div_eps hInt1 hInt2 hMean hVar μ δ zBar z).const_mul
      ((1 / 2 : ℝ) * contactInteractionKernel δ z)
  have hpow : z ^ (-δ) * z ^ 2 = z ^ (2 - δ) := by
    rw [← Real.rpow_natCast z 2, ← Real.rpow_add hz]
    ring_nf
  have hlim : (1 / 2 : ℝ) * contactInteractionKernel δ z * (lam * z ^ 2) =
      (lam / 2) * z ^ (2 - δ) := by
    rw [contactInteractionKernel_def]
    calc
      (1 / 2 : ℝ) * z ^ (-δ) * (lam * z ^ 2)
        = (lam / 2) * (z ^ (-δ) * z ^ 2) := by ring
      _ = (lam / 2) * z ^ (2 - δ) := by rw [hpow]
  rw [← hlim]
  exact hval.congr fun ε ↦ mul_div_assoc' _ _ _

/-! ### 3. Contact Fokker--Planck equation and generalized Gamma equilibrium -/

/-- Surrogate Fokker--Planck differential operator for social contact evolution:
`(μ / (2 * δ)) * ∂_z [z ^ (1 - δ) * ((z / zBar) ^ δ - 1) * f z] +
(lam / 2) * ∂_z^2 [z ^ (2 - δ) * f z]`. -/
noncomputable def contactFPOp (μ lam δ zBar : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  (μ / (2 * δ)) * deriv (fun u ↦ u ^ (1 - δ) * ((u / zBar) ^ δ - 1) * f u) z +
    (lam / 2) * deriv (deriv (fun u ↦ u ^ (2 - δ) * f u)) z

/-- Defining formula of `contactFPOp`. -/
theorem contactFPOp_def (μ lam δ zBar : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    contactFPOp μ lam δ zBar f z =
      (μ / (2 * δ)) * deriv (fun u ↦ u ^ (1 - δ) * ((u / zBar) ^ δ - 1) * f u) z +
        (lam / 2) * deriv (deriv (fun u ↦ u ^ (2 - δ) * f u)) z :=
  rfl

/-- Generalized Gamma shape parameter `χ = ν / δ + δ - 1` (with `ν = μ / lam`). -/
noncomputable def contactShape (ν δ : ℝ) : ℝ := ν / δ + δ - 1

/-- Defining formula of `contactShape`. -/
theorem contactShape_def (ν δ : ℝ) : contactShape ν δ = ν / δ + δ - 1 := rfl

/-- Generalized Gamma scale parameter `θ = zBar * (δ ^ 2 / ν) ^ (1 / δ)` (with `ν = μ / lam`). -/
noncomputable def contactScale (zBar ν δ : ℝ) : ℝ := zBar * (δ ^ 2 / ν) ^ (1 / δ)

/-- Defining formula of `contactScale`. -/
theorem contactScale_def (zBar ν δ : ℝ) :
    contactScale zBar ν δ = zBar * (δ ^ 2 / ν) ^ (1 / δ) := rfl

/-- Stationary contact probability density `f_∞(z)` expressed via
`TauCeti.Probability.generalizedGammaPDFReal` with Gamma-shape `contactShape (μ / lam) δ / δ`,
exponent `δ`, and scale `contactScale zBar (μ / lam) δ`. -/
noncomputable def contactEquilibriumPDF (zBar μ lam δ z : ℝ) : ℝ :=
  TauCeti.Probability.generalizedGammaPDFReal
    (contactShape (μ / lam) δ / δ) δ (contactScale zBar (μ / lam) δ) z

/-- Defining formula of `contactEquilibriumPDF`. -/
theorem contactEquilibriumPDF_def (zBar μ lam δ z : ℝ) :
    contactEquilibriumPDF zBar μ lam δ z =
      TauCeti.Probability.generalizedGammaPDFReal
        (contactShape (μ / lam) δ / δ) δ (contactScale zBar (μ / lam) δ) z :=
  rfl

/-- The stationary contact density is nonnegative everywhere. -/
theorem contactEquilibriumPDF_nonneg (zBar μ lam δ z : ℝ) :
    0 ≤ contactEquilibriumPDF zBar μ lam δ z :=
  TauCeti.Probability.generalizedGammaPDFReal_nonneg _ _ _ _

/-- The stationary contact density vanishes on `(-∞, 0]`. -/
@[simp]
theorem contactEquilibriumPDF_of_nonpos {zBar μ lam δ z : ℝ} (hz : z ≤ 0) :
    contactEquilibriumPDF zBar μ lam δ z = 0 :=
  TauCeti.Probability.generalizedGammaPDFReal_of_nonpos hz

private theorem neg_div_contactScale_rpow {zBar ν δ z : ℝ}
    (hν : 0 < ν) (hδ : 0 < δ) (hzBar : 0 < zBar) (hz : 0 < z) :
    -(z / contactScale zBar ν δ) ^ δ = -ν / δ ^ 2 * (z / zBar) ^ δ := by
  have hbase : 0 < δ ^ 2 / ν := div_pos (sq_pos_of_pos hδ) hν
  have hθ : 0 < contactScale zBar ν δ := mul_pos hzBar (Real.rpow_pos_of_pos hbase _)
  have hexp_θ : contactScale zBar ν δ ^ δ = zBar ^ δ * (δ ^ 2 / ν) := by
    simp only [contactScale_def]
    rw [Real.mul_rpow hzBar.le (Real.rpow_nonneg hbase.le _),
      show (1 / δ : ℝ) = δ⁻¹ from one_div δ, Real.rpow_inv_rpow hbase.le hδ.ne']
  rw [Real.div_rpow hz.le hθ.le δ, hexp_θ, Real.div_rpow hz.le hzBar.le δ]
  field_simp [hδ.ne', hν.ne', (Real.rpow_pos_of_pos hzBar δ).ne']

/-- Algebraic equivalence between the generalized Gamma parameterization and the explicit
power-exponential stationary density on `(0, ∞)`. -/
theorem contactEquilibriumPDF_eq_unnormalized {zBar μ lam δ z : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hδ : 0 < δ) (hzBar : 0 < zBar) (hz : 0 < z)
    (hshape : 0 < contactShape (μ / lam) δ) :
    contactEquilibriumPDF zBar μ lam δ z =
      (δ / ((contactScale zBar (μ / lam) δ) ^ (contactShape (μ / lam) δ) *
        Real.Gamma (contactShape (μ / lam) δ / δ))) *
        z ^ ((μ / lam) / δ + δ - 2) * Real.exp (-(μ / lam) / δ ^ 2 * (z / zBar) ^ δ) := by
  set ν : ℝ := μ / lam
  set χ : ℝ := contactShape ν δ
  set θ : ℝ := contactScale zBar ν δ
  have hν : 0 < ν := div_pos hμ hlam
  have ha : 0 < χ / δ := div_pos hshape hδ
  have hθ : 0 < θ :=
    mul_pos hzBar (Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hδ) hν) _)
  rw [contactEquilibriumPDF_def, TauCeti.Probability.generalizedGammaPDFReal_of_pos ha hδ.ne' hθ hz,
    abs_of_pos hδ, div_mul_cancel₀ χ hδ.ne']
  have hpow_z : (z / θ) ^ (χ - 1) = z ^ (χ - 1) / θ ^ (χ - 1) :=
    Real.div_rpow hz.le hθ.le (χ - 1)
  have hpow_θ : θ * θ ^ (χ - 1) = θ ^ χ := by
    nth_rw 1 [← Real.rpow_one θ]
    rw [← Real.rpow_add hθ]
    ring_nf
  have hchi_sub : χ - 1 = ν / δ + δ - 2 := by
    simp only [χ, contactShape_def]
    ring
  rw [hpow_z, neg_div_contactScale_rpow hν hδ hzBar hz]
  calc
    δ / (θ * Real.Gamma (χ / δ)) * (z ^ (χ - 1) / θ ^ (χ - 1)) *
        Real.exp (-ν / δ ^ 2 * (z / zBar) ^ δ)
      = (δ / ((θ * θ ^ (χ - 1)) * Real.Gamma (χ / δ))) * z ^ (χ - 1) *
          Real.exp (-ν / δ ^ 2 * (z / zBar) ^ δ) := by ring
    _ = (δ / (θ ^ χ * Real.Gamma (χ / δ))) * z ^ (ν / δ + δ - 2) *
          Real.exp (-ν / δ ^ 2 * (z / zBar) ^ δ) := by rw [hpow_θ, hchi_sub]

/-- Explicit generalized Gamma density representation in terms of `contactShape` and
`contactScale` on `(0, ∞)`. -/
theorem contactEquilibriumPDF_eq_generalizedGamma {zBar μ lam δ z : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hδ : 0 < δ) (hzBar : 0 < zBar) (hz : 0 < z)
    (hshape : 0 < contactShape (μ / lam) δ) :
    contactEquilibriumPDF zBar μ lam δ z =
      (δ / ((contactScale zBar (μ / lam) δ) ^ (contactShape (μ / lam) δ) *
        Real.Gamma (contactShape (μ / lam) δ / δ))) *
        z ^ (contactShape (μ / lam) δ - 1) *
        Real.exp (-(z / contactScale zBar (μ / lam) δ) ^ δ) := by
  rw [contactEquilibriumPDF_eq_unnormalized hμ hlam hδ hzBar hz hshape,
    neg_div_contactScale_rpow (div_pos hμ hlam) hδ hzBar hz]
  have hchi_sub : contactShape (μ / lam) δ - 1 = (μ / lam) / δ + δ - 2 := by
    simp only [contactShape_def]
    ring
  rw [hchi_sub]

/-- Under positive model parameters and positive shape `contactShape (μ / lam) δ`, the stationary
contact density `contactEquilibriumPDF` is strictly positive at every `z > 0`. -/
theorem contactEquilibriumPDF_pos {zBar μ lam δ z : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hδ : 0 < δ) (hzBar : 0 < zBar) (hz : 0 < z)
    (hshape : 0 < contactShape (μ / lam) δ) :
    0 < contactEquilibriumPDF zBar μ lam δ z := by
  rw [contactEquilibriumPDF_eq_generalizedGamma hμ hlam hδ hzBar hz hshape]
  have hθ : 0 < contactScale zBar (μ / lam) δ :=
    mul_pos hzBar (Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hδ) (div_pos hμ hlam)) _)
  exact mul_pos
    (mul_pos
      (div_pos hδ (mul_pos (Real.rpow_pos_of_pos hθ _)
        (Real.Gamma_pos_of_pos (div_pos hshape hδ))))
      (Real.rpow_pos_of_pos hz _))
    (Real.exp_pos _)

/-- Lebesgue integral normalization:
`∫⁻ z, ENNReal.ofReal (contactEquilibriumPDF zBar μ lam δ z) = 1`. -/
theorem lintegral_contactEquilibriumPDF_eq_one {zBar μ lam δ : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hδ : 0 < δ) (hzBar : 0 < zBar)
    (hshape : 0 < contactShape (μ / lam) δ) :
    ∫⁻ z, ENNReal.ofReal (contactEquilibriumPDF zBar μ lam δ z) = 1 := by
  set a : ℝ := contactShape (μ / lam) δ / δ
  set s : ℝ := contactScale zBar (μ / lam) δ
  have ha : 0 < a := div_pos hshape hδ
  have hs : 0 < s :=
    mul_pos hzBar (Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hδ) (div_pos hμ hlam)) _)
  let _ : IsProbabilityMeasure (TauCeti.Probability.generalizedGammaMeasure a δ s) :=
    TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure ha hδ.ne' hs
  have huniv := measure_univ (μ := TauCeti.Probability.generalizedGammaMeasure a δ s)
  rw [TauCeti.Probability.generalizedGammaMeasure_eq_withDensity,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  simpa [contactEquilibriumPDF_def, TauCeti.Probability.generalizedGammaPDF_eq_ofReal] using huniv

/-- Bochner integral normalization on `(0, ∞)`:
`∫ z in Ioi 0, contactEquilibriumPDF zBar μ lam δ z = 1`. -/
theorem integral_contactEquilibriumPDF_eq_one {zBar μ lam δ : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hδ : 0 < δ) (hzBar : 0 < zBar)
    (hshape : 0 < contactShape (μ / lam) δ) :
    ∫ z in Ioi (0 : ℝ), contactEquilibriumPDF zBar μ lam δ z = 1 := by
  set a : ℝ := contactShape (μ / lam) δ / δ
  set s : ℝ := contactScale zBar (μ / lam) δ
  have ha : 0 < a := div_pos hshape hδ
  have hs : 0 < s :=
    mul_pos hzBar (Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hδ) (div_pos hμ hlam)) _)
  let _ : IsProbabilityMeasure (TauCeti.Probability.generalizedGammaMeasure a δ s) :=
    TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure ha hδ.ne' hs
  have hwith : TauCeti.Probability.generalizedGammaMeasure a δ s =
      volume.withDensity (fun x ↦ ENNReal.ofReal (contactEquilibriumPDF zBar μ lam δ x)) := by
    rw [TauCeti.Probability.generalizedGammaMeasure_eq_withDensity]
    congr 1
    ext x
    exact TauCeti.Probability.generalizedGammaPDF_eq_ofReal a δ s x
  have hint : Integrable (contactEquilibriumPDF zBar μ lam δ) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hwith
      (TauCeti.Probability.measurable_generalizedGammaPDFReal a δ s).aemeasurable
      (ae_of_all _ (contactEquilibriumPDF_nonneg zBar μ lam δ))
  have hcompl : ∀ z ∉ Ioi (0 : ℝ), contactEquilibriumPDF zBar μ lam δ z = 0 := fun z hz ↦
    contactEquilibriumPDF_of_nonpos (not_lt.1 hz)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (contactEquilibriumPDF_nonneg zBar μ lam δ))
      hint.aestronglyMeasurable,
    lintegral_contactEquilibriumPDF_eq_one hμ hlam hδ hzBar hshape, ENNReal.toReal_one]

/-- Exact stationary Fokker--Planck theorem: under positive model parameters and positive shape
`0 < contactShape (μ / lam) δ`, `contactEquilibriumPDF zBar μ lam δ` is a strictly positive
stationary solution of `contactFPOp μ lam δ zBar` on `(0, ∞)`. -/
theorem contactFPOp_contactEquilibriumPDF_eq_zero {μ lam δ zBar z : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hδ : 0 < δ) (hzBar : 0 < zBar) (hz : 0 < z)
    (hshape : 0 < contactShape (μ / lam) δ) :
    contactFPOp μ lam δ zBar (contactEquilibriumPDF zBar μ lam δ) z = 0 := by
  rw [contactFPOp_def]
  set ν : ℝ := μ / lam
  set χ : ℝ := contactShape ν δ
  set θ : ℝ := contactScale zBar ν δ
  set C : ℝ := δ / (θ ^ χ * Real.Gamma (χ / δ))
  set β : ℝ := ν / (δ ^ 2 * zBar ^ δ)
  let G₂ : ℝ → ℝ := fun u ↦ C * (u ^ (ν / δ) * Real.exp (-(β * u ^ δ)))
  let H₂ : ℝ → ℝ := fun u ↦
    C * u ^ (ν / δ - 1) * Real.exp (-(β * u ^ δ)) * (ν / δ - β * δ * u ^ δ)
  have hpdf_eq : ∀ u ∈ Ioi (0 : ℝ),
      contactEquilibriumPDF zBar μ lam δ u =
        C * u ^ (ν / δ + δ - 2) * Real.exp (-(β * u ^ δ)) := by
    intro u hu
    rw [contactEquilibriumPDF_eq_unnormalized hμ hlam hδ hzBar hu hshape]
    have hexp : -ν / δ ^ 2 * (u / zBar) ^ δ = -(β * u ^ δ) := by
      rw [Real.div_rpow hu.le hzBar.le δ]
      dsimp only [β]
      ring
    dsimp only [ν, χ, θ, C]
    rw [hexp]
  have hF₂_eq :
      Set.EqOn (fun u ↦ u ^ (2 - δ) * contactEquilibriumPDF zBar μ lam δ u) G₂ (Ioi 0) := by
    intro u hu
    dsimp only [G₂]
    rw [hpdf_eq u hu]
    have hpow : u ^ (2 - δ) * u ^ (ν / δ + δ - 2) = u ^ (ν / δ) := by
      rw [← Real.rpow_add hu]
      ring_nf
    calc
      u ^ (2 - δ) * (C * u ^ (ν / δ + δ - 2) * Real.exp (-(β * u ^ δ)))
        = C * ((u ^ (2 - δ) * u ^ (ν / δ + δ - 2)) * Real.exp (-(β * u ^ δ))) := by ring
      _ = C * (u ^ (ν / δ) * Real.exp (-(β * u ^ δ))) := by rw [hpow]
  have hG₂_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt G₂ (H₂ u) u := by
    intro u hu
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (ν / δ)) ((ν / δ) * u ^ (ν / δ - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu.ne')
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ δ) (δ * u ^ (δ - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu.ne')
    have hd3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(β * x ^ δ)))
        (Real.exp (-(β * u ^ δ)) * (-(β * (δ * u ^ (δ - 1))))) u :=
      (hd2.const_mul β).neg.exp
    have hmul := (hd1.mul hd3).const_mul C
    refine hmul.congr_deriv ?_
    have hpow : u ^ (ν / δ) * u ^ (δ - 1) = u ^ (ν / δ - 1) * u ^ δ := by
      rw [← Real.rpow_add hu, ← Real.rpow_add hu]
      ring_nf
    dsimp only [H₂]
    calc
      C * ((ν / δ) * u ^ (ν / δ - 1) * Real.exp (-(β * u ^ δ)) +
          u ^ (ν / δ) * (Real.exp (-(β * u ^ δ)) * (-(β * (δ * u ^ (δ - 1))))))
        = C * Real.exp (-(β * u ^ δ)) *
            ((ν / δ) * u ^ (ν / δ - 1) - β * δ * (u ^ (ν / δ) * u ^ (δ - 1))) := by ring
      _ = C * Real.exp (-(β * u ^ δ)) *
            ((ν / δ) * u ^ (ν / δ - 1) - β * δ * (u ^ (ν / δ - 1) * u ^ δ)) := by rw [hpow]
      _ = C * u ^ (ν / δ - 1) * Real.exp (-(β * u ^ δ)) * (ν / δ - β * δ * u ^ δ) := by ring
  have hdF₂_eq : Set.EqOn (deriv (fun u ↦ u ^ (2 - δ) * contactEquilibriumPDF zBar μ lam δ u))
      H₂ (Ioi 0) := by
    intro u hu
    have hev : (fun x ↦ x ^ (2 - δ) * contactEquilibriumPDF zBar μ lam δ x) =ᶠ[𝓝 u] G₂ :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu) hF₂_eq
    rw [hev.deriv_eq, (hG₂_deriv u hu).deriv]
  have hF₁_eq :
      Set.EqOn
        (fun u ↦ u ^ (1 - δ) * ((u / zBar) ^ δ - 1) * contactEquilibriumPDF zBar μ lam δ u)
        (fun u ↦ -((lam * δ) / μ) * H₂ u) (Ioi 0) := by
    intro u hu
    dsimp only
    rw [hpdf_eq u hu]
    have hpow : u ^ (1 - δ) * u ^ (ν / δ + δ - 2) = u ^ (ν / δ - 1) := by
      rw [← Real.rpow_add hu]
      ring_nf
    have hdiv : (u / zBar) ^ δ = u ^ δ / zBar ^ δ := Real.div_rpow hu.le hzBar.le δ
    dsimp only [H₂]
    have halg : -((lam * δ) / μ) * (ν / δ - β * δ * u ^ δ) = (u / zBar) ^ δ - 1 := by
      rw [hdiv]
      dsimp only [ν, β]
      field_simp [hμ.ne', hlam.ne', hδ.ne', (Real.rpow_pos_of_pos hzBar δ).ne']
      ring
    calc
      u ^ (1 - δ) * ((u / zBar) ^ δ - 1) *
          (C * u ^ (ν / δ + δ - 2) * Real.exp (-(β * u ^ δ)))
        = C * (u ^ (1 - δ) * u ^ (ν / δ + δ - 2)) * Real.exp (-(β * u ^ δ)) *
            ((u / zBar) ^ δ - 1) := by ring
      _ = C * u ^ (ν / δ - 1) * Real.exp (-(β * u ^ δ)) *
            (-((lam * δ) / μ) * (ν / δ - β * δ * u ^ δ)) := by rw [hpow, halg]
      _ = -((lam * δ) / μ) *
            (C * u ^ (ν / δ - 1) * Real.exp (-(β * u ^ δ)) * (ν / δ - β * δ * u ^ δ)) := by
          ring
  have hdH₂ : DifferentiableAt ℝ H₂ z := by
    have hp1 : DifferentiableAt ℝ (fun x : ℝ ↦ x ^ (ν / δ - 1)) z :=
      (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).differentiableAt
    have hp2 : DifferentiableAt ℝ (fun x : ℝ ↦ x ^ δ) z :=
      (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).differentiableAt
    have hexp : DifferentiableAt ℝ (fun x : ℝ ↦ Real.exp (-(β * x ^ δ))) z :=
      (hp2.const_mul β).neg.exp
    exact (((hp1.const_mul C).mul hexp).mul
      ((differentiableAt_const (ν / δ)).sub (hp2.const_mul (β * δ))))
  have hdF₂_diff :
      DifferentiableAt ℝ
        (deriv (fun u ↦ u ^ (2 - δ) * contactEquilibriumPDF zBar μ lam δ u)) z :=
    hdH₂.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hz) hdF₂_eq)
  have hevF₁ :
      (fun u ↦ u ^ (1 - δ) * ((u / zBar) ^ δ - 1) * contactEquilibriumPDF zBar μ lam δ u) =ᶠ[𝓝 z]
        (fun u ↦ -((lam * δ) / μ) *
          deriv (fun v ↦ v ^ (2 - δ) * contactEquilibriumPDF zBar μ lam δ v) u) := by
    filter_upwards [Ioi_mem_nhds hz] with u hu
    have h1 := hF₁_eq hu
    dsimp only at h1
    rw [h1, hdF₂_eq hu]
  rw [hevF₁.deriv_eq, deriv_const_mul (-((lam * δ) / μ)) hdF₂_diff]
  field_simp [hμ.ne', hδ.ne']
  ring

/-- For `δ = 1`, the stationary contact density reduces to the Gamma density
`(ν / zBar) ^ ν / Γ(ν) * z ^ (ν - 1) * exp(-(ν / zBar) * z)` where `ν = μ / lam`. -/
theorem contactEquilibriumPDF_delta_one {zBar ν lam z : ℝ}
    (hzBar : 0 < zBar) (hν : 0 < ν) (hlam : 0 < lam) (hz : 0 < z) :
    contactEquilibriumPDF zBar (ν * lam) lam 1 z =
      (ν / zBar) ^ ν / Real.Gamma ν * z ^ (ν - 1) * Real.exp (-(ν / zBar) * z) := by
  have hμ : 0 < ν * lam := mul_pos hν hlam
  have hratio : (ν * lam) / lam = ν := mul_div_cancel_right₀ ν hlam.ne'
  have hshape_eq : contactShape ν 1 = ν := by
    simp only [contactShape_def]
    ring
  have hshape : 0 < contactShape ((ν * lam) / lam) 1 := by
    rw [hratio, hshape_eq]
    exact hν
  rw [contactEquilibriumPDF_eq_unnormalized hμ hlam one_pos hzBar hz hshape, hratio, hshape_eq,
    div_one]
  have hscale : contactScale zBar ν 1 = zBar / ν := by
    simp only [contactScale_def]
    rw [one_div_one, Real.rpow_one, one_pow, one_div, ← div_eq_mul_inv]
  rw [hscale, Real.div_rpow hzBar.le hν.le ν]
  have hcoef : (1 : ℝ) / ((zBar ^ ν / ν ^ ν) * Real.Gamma ν) = (ν / zBar) ^ ν / Real.Gamma ν := by
    rw [Real.div_rpow hν.le hzBar.le ν]
    field_simp [(Real.rpow_pos_of_pos hzBar ν).ne', (Real.rpow_pos_of_pos hν ν).ne',
      (Real.Gamma_pos_of_pos hν).ne']
  rw [hcoef]
  have hzpow : ν + 1 - 2 = ν - 1 := by ring
  have hexp : -ν / 1 ^ 2 * (z / zBar) ^ (1 : ℝ) = -(ν / zBar) * z := by
    rw [Real.rpow_one]
    ring
  rw [hzpow, hexp]

/-- For `δ = 1`, the first moment (mean contact number) of the stationary Gamma equilibrium is
`zBar`. -/
theorem integral_mul_contactEquilibriumPDF_delta_one {zBar ν lam : ℝ}
    (hzBar : 0 < zBar) (hν : 0 < ν) (hlam : 0 < lam) :
    ∫ z in Ioi (0 : ℝ), z * contactEquilibriumPDF zBar (ν * lam) lam 1 z = zBar := by
  have hratio : (ν * lam) / lam = ν := mul_div_cancel_right₀ ν hlam.ne'
  have hshape_eq : contactShape ((ν * lam) / lam) 1 / 1 = ν := by
    rw [hratio, contactShape_def]
    ring
  have hscale_eq : contactScale zBar ((ν * lam) / lam) 1 = zBar / ν := by
    rw [hratio, contactScale_def, one_div_one, Real.rpow_one, one_pow, one_div, ← div_eq_mul_inv]
  have hpdf_eq : contactEquilibriumPDF zBar (ν * lam) lam 1 =
      TauCeti.Probability.generalizedGammaPDFReal ν 1 (zBar / ν) := by
    ext z
    rw [contactEquilibriumPDF_def, hshape_eq, hscale_eq]
  have hcompl : ∀ z ∉ Ioi (0 : ℝ), z * contactEquilibriumPDF zBar (ν * lam) lam 1 z = 0 := by
    intro z hz
    rw [contactEquilibriumPDF_of_nonpos (not_lt.1 hz), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hmean := TauCeti.Probability.integral_id_generalizedGammaMeasure
    (a := ν) (c := 1) (s := zBar / ν) hν one_ne_zero (div_pos hzBar hν) (by linarith)
  rw [TauCeti.Probability.generalizedGammaMeasure_eq_withDensity] at hmean
  have hint_eq : ∫ z, z ∂(volume.withDensity
      (TauCeti.Probability.generalizedGammaPDF ν 1 (zBar / ν))) =
      ∫ z, z * contactEquilibriumPDF zBar (ν * lam) lam 1 z := by
    have hpdf_eq' : TauCeti.Probability.generalizedGammaPDF ν 1 (zBar / ν) =
        fun z ↦ ENNReal.ofReal (contactEquilibriumPDF zBar (ν * lam) lam 1 z) := by
      ext z
      rw [TauCeti.Probability.generalizedGammaPDF_eq_ofReal, hpdf_eq]
    have hmeas : AEMeasurable (contactEquilibriumPDF zBar (ν * lam) lam 1) volume :=
      (hpdf_eq ▸ TauCeti.Probability.measurable_generalizedGammaPDFReal ν 1 (zBar / ν)).aemeasurable
    rw [hpdf_eq', TauCeti.Probability.integral_withDensity_ofReal hmeas
      (ae_of_all _ (contactEquilibriumPDF_nonneg zBar (ν * lam) lam 1)) (fun z : ℝ ↦ z)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [smul_eq_mul, mul_comm]
  rw [← hint_eq, hmean, inv_one, Real.Gamma_add_one hν.ne']
  field_simp [hν.ne', (Real.Gamma_pos_of_pos hν).ne']

/-- Empirical contact equilibrium witness at `ν = 165 / 100`, `δ = 1`, and `zBar = 1025 / 100`
(with `μ = (165 / 100) * lam` for `lam > 0`), verifying probability normalization to `1` and mean
contact number equal to `1025 / 100`. -/
theorem empiricalContactWitness {lam : ℝ} (hlam : 0 < lam) :
    (∫ z in Ioi (0 : ℝ), contactEquilibriumPDF (1025 / 100) ((165 / 100) * lam) lam 1 z = 1) ∧
      (∫ z in Ioi (0 : ℝ), z * contactEquilibriumPDF (1025 / 100) ((165 / 100) * lam) lam 1 z =
        1025 / 100) := by
  refine ⟨integral_contactEquilibriumPDF_eq_one (by positivity) hlam one_pos (by norm_num) ?_,
    integral_mul_contactEquilibriumPDF_delta_one (by norm_num) (by norm_num) hlam⟩
  rw [contactShape_def, mul_div_cancel_right₀ _ hlam.ne']
  norm_num

/-- Unit-variance specialization (`lam = 1`, `μ = 165 / 100`, `δ = 1`, `zBar = 1025 / 100`) of the
empirical contact equilibrium witness. -/
theorem empiricalContactWitness_unit :
    (∫ z in Ioi (0 : ℝ), contactEquilibriumPDF (1025 / 100) (165 / 100) 1 1 z = 1) ∧
      (∫ z in Ioi (0 : ℝ), z * contactEquilibriumPDF (1025 / 100) (165 / 100) 1 1 z =
        1025 / 100) := by
  simpa using empiricalContactWitness zero_lt_one

/-- Joint non-vacuity witness for `tendsto_contactGenerator_drift` and
`tendsto_contactGenerator_diff` on `Bool` with symmetric Rademacher noise `η ε b = √(ε * lam) *
(if b then 1 else -1)` and strictly positive `lam > 0`. -/
theorem contactGrazing_witness {μ δ lam zBar z : ℝ}
    (hlam : 0 < lam) (hδ : δ ≠ 0) (hz : 0 < z) (hzBar : 0 < zBar) :
    let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
    let η : ℝ → Bool → ℝ := fun ε b ↦ √(ε * lam) * (if b then 1 else -1)
    Tendsto (fun ε : ℝ ↦
      contactInteractionKernel δ z *
        (∫ b, (contactUpdate μ δ ε zBar (η ε b) z - z) ∂P) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(μ / (2 * δ)) * z ^ (1 - δ) * ((z / zBar) ^ δ - 1))) ∧
    Tendsto (fun ε : ℝ ↦
      (1 / 2 : ℝ) * contactInteractionKernel δ z *
        (∫ b, (contactUpdate μ δ ε zBar (η ε b) z - z) ^ 2 ∂P) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 ((lam / 2) * z ^ (2 - δ))) := by
  intro P η
  have : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool, Nat.cast_ofNat, one_div]
    exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofNat_ne_top
  have hInt1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (η ε) P :=
    Eventually.of_forall fun _ ↦ Integrable.of_finite
  have hInt2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun b ↦ (η ε b) ^ 2) P :=
    Eventually.of_forall fun _ ↦ Integrable.of_finite
  have hMean : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ b, η ε b ∂P = 0 := by
    filter_upwards with ε
    simp [P, integral_smul_measure, integral_count, η]
  have hVar : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ b, (η ε b) ^ 2 ∂P = ε * lam := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hnonneg : 0 ≤ ε * lam := mul_nonneg (le_of_lt (Set.mem_Ioi.mp hε)) hlam.le
    simp only [P, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul, integral_count, Fintype.univ_bool,
      Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, Bool.false_eq_true, ↓reduceIte, η]
    have hsq : √(ε * lam) ^ 2 = ε * lam := Real.sq_sqrt hnonneg
    nlinarith [hsq]
  exact ⟨tendsto_contactGenerator_drift hInt1 hMean hδ hz hzBar,
    tendsto_contactGenerator_diff hInt1 hInt2 hMean hVar μ δ zBar hz⟩

end Papers.arxiv_2605_14139
