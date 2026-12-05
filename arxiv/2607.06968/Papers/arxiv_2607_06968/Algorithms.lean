module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvin Chiu, David Eppstein, Michael T.
   Goodrich, Songyu Liu, "Layer-Respecting Linear Graph Layouts", arXiv:2607.06968,
   https://arxiv.org/abs/2607.06968. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2607_06968.BFSAlgorithm
public import Papers.arxiv_2607_06968.CylindricDrawings
public import Papers.arxiv_2607_06968.Drawings
public import Papers.arxiv_2607_06968.Geometry
public import Papers.arxiv_2607_06968.LayeredDrawings
public import Papers.arxiv_2607_06968.Layering

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_06968.StyleSolvers

/-!
# Crossing-Minimization Algorithms and Main Theorems (Theorems 1–4)

This module instantiates the generic dynamic programming solvers of `StyleSolvers` for all five
layer-respecting linear graph layout styles (Styles 1–5) and proves the four main algorithmic
theorems of Chiu, Eppstein, Goodrich, and Liu, *Layer-Respecting Linear Graph Layouts*
(`arXiv:2607.06968`, `main.tex`), together with an unconditional
non-degenerate joint-hypothesis witness.

## Main definitions

- `solveStyle1M`, `solveStyle2M`, `solveStyle3M`, `solveStyle4M`, `solveStyle5M`: exact
  minimum-crossing solvers in `Cslib.Algorithms.Lean.TimeM ℕ` for a given layering `L` in
  Styles 1–5, returning genuine geometric drawings (`Style1Drawing`–`Style5Drawing`).
- `solveBfsStyle1M`, `solveBfsStyle2M`, `solveBfsStyle3M`, `solveBfsStyle4M`, `solveBfsStyle5M`:
  root-enumerating BFS layering solvers in `TimeM ℕ` returning an optimal pair
  `(r, D)` over all starting vertices `r : Fin n`.
- `witnessGraph`, `witnessLayering`: concrete connected 5-vertex graph (`K₄` plus a pendant edge)
  and its BFS layering of height `3` and width `3`.

## Main results

- `theorem_arc_diagrams` (Section 3.1, Theorem 1, `main.tex:406-413`):
  minimum-crossing layer-respecting arc diagrams in time `O(w^4 (w!)^2 n)` (Style 2) and
  `O(w^4 (w!)^2 2^(3 w^2) n)` (Style 4).
- `theorem_layered_drawings` (Section 3.2, Theorem 2, `main.tex:477-483`):
  minimum-crossing layered drawings in time `O(w^4 (w!)^2 n)` (Style 1) and
  `O(w^4 (w!)^2 2^(3 w^2) n)` (Style 3).
- `theorem_cylindric_drawings` (Section 3.3, Theorem 3,
  `main.tex:491-493`): minimum-crossing linear cylindric drawings in time
  `O(w^4 (w!)^2 4^(3 w^2) n)` (Style 5).
- `theorem_bfs_layering` (Section 3.4, Theorem 4, `main.tex:506-513`):
  minimum-crossing BFS layer-respecting drawings over all starting vertices in time
  `O(b^4 (b!)^2 n^2)` (Styles 1 and 2), `O(b^4 (b!)^2 2^(3 b^2) n^2)` (Styles 3 and 4), and
  `O(b^4 (b!)^2 4^(3 b^2) n^2)` (Style 5).
- `joint_nonvacuity_witness`: unconditional joint inhabitation of all theorem hypotheses and
  strict separation between Style 2 (`crossings ≥ 1`) and Style 4 (`crossings = 0`).
-/

public section

namespace Papers.arxiv_2607_06968

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

/-! ### Empty-graph helper and per-layering Style 1–5 solvers -/

section PerLayeringSolvers

private def emptyLayerOrdering {n : ℕ} (h0 : ¬ 0 < n) {G : SimpleGraph (Fin n)} (L : Layering G) :
    LayerOrdering L :=
  fun i ↦ False.elim (by
    obtain ⟨v, _⟩ := L.surjective i
    exact h0 v.pos)

private lemma empty_fun_eq {n : ℕ} (h0 : ¬ 0 < n) {α : Type*} (f g : Fin n → α) : f = g :=
  funext (fun v ↦ False.elim (h0 v.pos))

private lemma empty_edgeFun_eq {n : ℕ} (h0 : ¬ 0 < n) {G : SimpleGraph (Fin n)} {α : Type*}
    (f g : G.edgeSet → α) : f = g := by
  funext ⟨e, _⟩
  induction e using Sym2.ind with
  | _ u _ => exact False.elim (h0 u.pos)

/-- Internal cost-carrying Style 1 solver for nonempty graphs (`0 < n`). -/
noncomputable def solveStyle1WithCostM {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)}
    (L : Layering G) (adj : Fin n → List (Fin n)) : TimeM ℕ (ℕ × Style1Drawing G L) :=
  let m := dpSolvePermOnlyM hn L adj (fun pos ↦ layeredCrossBool L pos (fun _ ↦ .above))
  ⟨(m.ret.1, mkStyle1Drawing m.ret.2), m.time⟩

/-- Internal cost-carrying Style 2 solver for nonempty graphs (`0 < n`). -/
noncomputable def solveStyle2WithCostM {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)}
    (L : Layering G) (adj : Fin n → List (Fin n)) : TimeM ℕ (ℕ × Style2Drawing G L) :=
  let m := dpSolvePermOnlyM hn L adj (fun pos ↦ arcCrossBool pos (fun _ ↦ .above))
  ⟨(m.ret.1, mkStyle2Drawing m.ret.2), m.time⟩

/-- Internal cost-carrying Style 3 solver for nonempty graphs (`0 < n`). -/
noncomputable def solveStyle3WithCostM {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)}
    (L : Layering G) (adj : Fin n → List (Fin n)) : TimeM ℕ (ℕ × Style3Drawing G L) :=
  let m := dpSolvePermAndLabelM hn L adj [ArcSide.above, ArcSide.below] (by decide) .above
    (layeredCrossBool L)
  ⟨(m.ret.1, mkStyle3Drawing m.ret.2.1 m.ret.2.2), m.time⟩

/-- Internal cost-carrying Style 4 solver for nonempty graphs (`0 < n`). -/
noncomputable def solveStyle4WithCostM {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)}
    (L : Layering G) (adj : Fin n → List (Fin n)) : TimeM ℕ (ℕ × Style4Drawing G L) :=
  let m := dpSolvePermAndLabelM hn L adj [ArcSide.above, ArcSide.below] (by decide) .above
    arcCrossBool
  ⟨(m.ret.1, mkStyle4Drawing m.ret.2.1 m.ret.2.2), m.time⟩

/-- Internal cost-carrying Style 5 solver for nonempty graphs (`0 < n`). -/
noncomputable def solveStyle5WithCostM {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)}
    (L : Layering G) (adj : Fin n → List (Fin n)) : TimeM ℕ (ℕ × Style5Drawing G L) :=
  let m := dpSolvePermAndLabelM hn L adj
    [CylindricEdgeMode.arcBelowTop, .arcAboveBot, .straightUp, .straightDown] (by decide)
    .arcBelowTop cylindricCrossBool
  ⟨(m.ret.1, mkStyle5Drawing m.ret.2.1 m.ret.2.2), m.time⟩

theorem solveStyle1WithCostM_spec {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)} (L : Layering G)
    {adj : Fin n → List (Fin n)} (hadj : AdjListSpec G adj) :
    let res := (solveStyle1WithCostM hn L adj).ret
    res.1 = res.2.crossings ∧
    (∀ D : Style1Drawing G L, res.2.crossings ≤ D.crossings) ∧
    (solveStyle1WithCostM hn L adj).time ≤ 120 * (L.width ^ 4 * (L.width.factorial) ^ 2 * n) := by
  classical
  have hcor := dpSolvePermOnlyM_correct hn L hadj
    (fun pos ↦ layeredCrossBool L pos (fun _ ↦ .above))
    (fun pos ↦ layeredCombCrosses L pos (fun _ ↦ .above))
    (fun pos ↦ layeredCombCrosses_symm L pos (fun _ ↦ .above))
    (fun pos ↦ layeredCombCrosses_irrefl L pos (fun _ ↦ .above))
    (fun _ _ _ h ↦ layeredCombCrosses_layer_dist_le_one _ _ h)
    (fun pos p₁ p₂ h₁ h₂ ↦
      layeredCrossBool_iff L pos (fun _ ↦ .above) (fun _ ↦ .above) p₁ p₂ h₁ h₂ rfl rfl)
    (fun f g _ _ _ _ h₁ h₂ hagree ↦
      layeredCombCrosses_congr_on_endpoints L f g (fun _ ↦ .above) h₁ h₂ hagree)
  have htime := dpSolvePermOnlyM_time_le hn L hadj
    (fun pos ↦ layeredCrossBool L pos (fun _ ↦ .above))
  dsimp only [solveStyle1WithCostM]
  set m := dpSolvePermOnlyM hn L adj (fun pos ↦ layeredCrossBool L pos (fun _ ↦ .above))
  have hcost : m.ret.1 = (mkStyle1Drawing m.ret.2).crossings := by
    rw [mkStyle1Drawing_crossings, layeredCombCrossings_eq_unorderedPairCount]
    exact hcor.1
  refine ⟨hcost, fun D ↦ ?_, htime⟩
  rw [← hcost, D.crossings_eq_comb, layeredCombCrossings_eq_unorderedPairCount]
  exact hcor.2 (inducedLayerOrdering L D.xCoord D.xCoord_injOn_layer)

theorem solveStyle2WithCostM_spec {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)} (L : Layering G)
    {adj : Fin n → List (Fin n)} (hadj : AdjListSpec G adj) :
    let res := (solveStyle2WithCostM hn L adj).ret
    res.1 = res.2.crossings ∧
    (∀ D : Style2Drawing G L, res.2.crossings ≤ D.crossings) ∧
    (solveStyle2WithCostM hn L adj).time ≤ 120 * (L.width ^ 4 * (L.width.factorial) ^ 2 * n) := by
  classical
  have hcor := dpSolvePermOnlyM_correct hn L hadj
    (fun pos ↦ arcCrossBool pos (fun _ ↦ .above))
    (fun pos ↦ arcCombCrosses pos (fun _ ↦ .above))
    (fun pos ↦ arcCombCrosses_symm pos (fun _ ↦ .above))
    (fun pos ↦ arcCombCrosses_irrefl pos (fun _ ↦ .above))
    (fun π _ _ h ↦
      arcCombCrosses_layer_dist_le_one (isLayerRespecting_linearLayoutOfLayerOrdering L π) _ h)
    (fun pos p₁ p₂ h₁ h₂ ↦
      arcCrossBool_iff pos (fun _ ↦ .above) (fun _ ↦ .above) p₁ p₂ h₁ h₂ rfl rfl)
    (fun f g _ _ _ _ h₁ h₂ hagree ↦
      arcCombCrosses_congr_on_endpoints f g (fun _ ↦ .above) h₁ h₂ hagree)
  have htime := dpSolvePermOnlyM_time_le hn L hadj (fun pos ↦ arcCrossBool pos (fun _ ↦ .above))
  dsimp only [solveStyle2WithCostM]
  set m := dpSolvePermOnlyM hn L adj (fun pos ↦ arcCrossBool pos (fun _ ↦ .above))
  have hcost : m.ret.1 = (mkStyle2Drawing m.ret.2).crossings := by
    rw [mkStyle2Drawing_crossings, arcCombCrossings_eq_unorderedPairCount]
    exact hcor.1
  refine ⟨hcost, fun D ↦ ?_, htime⟩
  let πD := inducedLayerOrdering L (fun v ↦ ((D.layout v).val : ℝ))
    (fun _ _ _ heq ↦ D.layout.injective (Fin.ext (Nat.cast_injective heq)))
  have hlay : linearLayoutOfLayerOrdering L πD = D.layout :=
    linearLayoutOfLayerOrdering_induced_eq L D.layout D.layerRespecting
  rw [← hcost, D.crossings_eq_comb, arcCombCrossings_eq_unorderedPairCount]
  simpa only [hlay] using hcor.2 πD

theorem solveStyle3WithCostM_spec {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)} (L : Layering G)
    {adj : Fin n → List (Fin n)} (hadj : AdjListSpec G adj) :
    let res := (solveStyle3WithCostM hn L adj).ret
    res.1 = res.2.crossings ∧
    (∀ D : Style3Drawing G L, res.2.crossings ≤ D.crossings) ∧
    (solveStyle3WithCostM hn L adj).time ≤
      150 * (L.width ^ 4 * (L.width.factorial) ^ 2 * 2 ^ (3 * L.width ^ 2) * n) := by
  classical
  have hcor := dpSolvePermAndLabelM_correct hn L hadj
    [ArcSide.above, ArcSide.below] (by decide) (fun b ↦ by cases b <;> simp) .above
    (layeredCrossBool L) (layeredCombCrosses L)
    (fun pos side ↦ layeredCombCrosses_symm L pos side)
    (fun pos side ↦ layeredCombCrosses_irrefl L pos side)
    (fun _ _ _ _ h ↦ layeredCombCrosses_layer_dist_le_one _ _ h)
    (fun pos side sideG p₁ p₂ h₁ h₂ hs₁ hs₂ ↦
      layeredCrossBool_iff L pos side sideG p₁ p₂ h₁ h₂ hs₁ hs₂)
    (fun f g side _ _ _ _ h₁ h₂ hagree ↦
      layeredCombCrosses_congr_on_endpoints L f g side h₁ h₂ hagree)
  have htime := dpSolvePermAndLabelM_time_le hn L hadj
    [ArcSide.above, ArcSide.below] (by decide) .above (layeredCrossBool L)
  dsimp only [solveStyle3WithCostM]
  have hcost : (dpSolvePermAndLabelM hn L adj [ArcSide.above, ArcSide.below] (by decide) .above
        (layeredCrossBool L)).ret.1 =
      (mkStyle3Drawing
        (dpSolvePermAndLabelM hn L adj [ArcSide.above, ArcSide.below] (by decide) .above
          (layeredCrossBool L)).ret.2.1
        (dpSolvePermAndLabelM hn L adj [ArcSide.above, ArcSide.below] (by decide) .above
          (layeredCrossBool L)).ret.2.2).crossings := by
    rw [mkStyle3Drawing_crossings, layeredCombCrossings_eq_unorderedPairCount]
    exact hcor.1
  refine ⟨hcost, fun D ↦ ?_, by simpa using htime⟩
  rw [← hcost, D.crossings_eq_comb, layeredCombCrossings_eq_unorderedPairCount]
  exact hcor.2 (inducedLayerOrdering L D.xCoord D.xCoord_injOn_layer) D.edgeSide

theorem solveStyle4WithCostM_spec {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)} (L : Layering G)
    {adj : Fin n → List (Fin n)} (hadj : AdjListSpec G adj) :
    let res := (solveStyle4WithCostM hn L adj).ret
    res.1 = res.2.crossings ∧
    (∀ D : Style4Drawing G L, res.2.crossings ≤ D.crossings) ∧
    (solveStyle4WithCostM hn L adj).time ≤
      150 * (L.width ^ 4 * (L.width.factorial) ^ 2 * 2 ^ (3 * L.width ^ 2) * n) := by
  classical
  have hcor := dpSolvePermAndLabelM_correct hn L hadj
    [ArcSide.above, ArcSide.below] (by decide) (fun b ↦ by cases b <;> simp) .above
    arcCrossBool arcCombCrosses
    (fun pos side ↦ arcCombCrosses_symm pos side)
    (fun pos side ↦ arcCombCrosses_irrefl pos side)
    (fun π side _ _ h ↦
      arcCombCrosses_layer_dist_le_one (isLayerRespecting_linearLayoutOfLayerOrdering L π) side h)
    (fun pos side sideG p₁ p₂ h₁ h₂ hs₁ hs₂ ↦
      arcCrossBool_iff pos side sideG p₁ p₂ h₁ h₂ hs₁ hs₂)
    (fun f g side _ _ _ _ h₁ h₂ hagree ↦
      arcCombCrosses_congr_on_endpoints f g side h₁ h₂ hagree)
  have htime := dpSolvePermAndLabelM_time_le hn L hadj
    [ArcSide.above, ArcSide.below] (by decide) .above arcCrossBool
  dsimp only [solveStyle4WithCostM]
  have hcost : (dpSolvePermAndLabelM hn L adj [ArcSide.above, ArcSide.below] (by decide) .above
        arcCrossBool).ret.1 =
      (mkStyle4Drawing
        (dpSolvePermAndLabelM hn L adj [ArcSide.above, ArcSide.below] (by decide) .above
          arcCrossBool).ret.2.1
        (dpSolvePermAndLabelM hn L adj [ArcSide.above, ArcSide.below] (by decide) .above
          arcCrossBool).ret.2.2).crossings := by
    rw [mkStyle4Drawing_crossings, arcCombCrossings_eq_unorderedPairCount]
    exact hcor.1
  refine ⟨hcost, fun D ↦ ?_, by simpa using htime⟩
  let πD := inducedLayerOrdering L (fun v ↦ ((D.layout v).val : ℝ))
    (fun _ _ _ heq ↦ D.layout.injective (Fin.ext (Nat.cast_injective heq)))
  have hlay : linearLayoutOfLayerOrdering L πD = D.layout :=
    linearLayoutOfLayerOrdering_induced_eq L D.layout D.layerRespecting
  rw [← hcost, D.crossings_eq_comb, arcCombCrossings_eq_unorderedPairCount]
  simpa only [hlay] using hcor.2 πD D.edgeSide

theorem solveStyle5WithCostM_spec {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)} (L : Layering G)
    {adj : Fin n → List (Fin n)} (hadj : AdjListSpec G adj) :
    let res := (solveStyle5WithCostM hn L adj).ret
    res.1 = res.2.crossings ∧
    (∀ D : Style5Drawing G L, res.2.crossings ≤ D.crossings) ∧
    (solveStyle5WithCostM hn L adj).time ≤
      150 * (L.width ^ 4 * (L.width.factorial) ^ 2 * 4 ^ (3 * L.width ^ 2) * n) := by
  classical
  have hcor := dpSolvePermAndLabelM_correct hn L hadj
    [CylindricEdgeMode.arcBelowTop, .arcAboveBot, .straightUp, .straightDown] (by decide)
    (fun b ↦ by cases b <;> simp) .arcBelowTop
    cylindricCrossBool cylindricCombCrosses
    (fun pos mode ↦ cylindricCombCrosses_symm pos mode)
    (fun pos mode ↦ cylindricCombCrosses_irrefl pos mode)
    (fun π mode _ _ h ↦
      cylindricCombCrosses_layer_dist_le_one
        (isLayerRespecting_linearLayoutOfLayerOrdering L π) mode h)
    (fun pos mode modeG p₁ p₂ h₁ h₂ hm₁ hm₂ ↦
      cylindricCrossBool_iff pos mode modeG p₁ p₂ h₁ h₂ hm₁ hm₂)
    (fun f g mode _ _ _ _ h₁ h₂ hagree ↦
      cylindricCombCrosses_congr_on_endpoints f g mode h₁ h₂ hagree)
  have htime := dpSolvePermAndLabelM_time_le hn L hadj
    [CylindricEdgeMode.arcBelowTop, .arcAboveBot, .straightUp, .straightDown] (by decide)
    .arcBelowTop cylindricCrossBool
  dsimp only [solveStyle5WithCostM]
  have hcost : (dpSolvePermAndLabelM hn L adj
        [CylindricEdgeMode.arcBelowTop, .arcAboveBot, .straightUp, .straightDown] (by decide)
        .arcBelowTop cylindricCrossBool).ret.1 =
      (mkStyle5Drawing
        (dpSolvePermAndLabelM hn L adj
          [CylindricEdgeMode.arcBelowTop, .arcAboveBot, .straightUp, .straightDown] (by decide)
          .arcBelowTop cylindricCrossBool).ret.2.1
        (dpSolvePermAndLabelM hn L adj
          [CylindricEdgeMode.arcBelowTop, .arcAboveBot, .straightUp, .straightDown] (by decide)
          .arcBelowTop cylindricCrossBool).ret.2.2).crossings := by
    rw [mkStyle5Drawing_crossings, cylindricCombCrossings_eq_unorderedPairCount]
    exact hcor.1
  refine ⟨hcost, fun D ↦ ?_, by simpa using htime⟩
  let πD := inducedLayerOrdering L (fun v ↦ ((D.layout v).val : ℝ))
    (fun _ _ _ heq ↦ D.layout.injective (Fin.ext (Nat.cast_injective heq)))
  have hlay : linearLayoutOfLayerOrdering L πD = D.layout :=
    linearLayoutOfLayerOrdering_induced_eq L D.layout D.layerRespecting
  rw [← hcost, D.crossings_eq_comb, cylindricCombCrossings_eq_unorderedPairCount]
  simpa only [hlay] using hcor.2 πD D.edgeMode

/-- Exact minimum-crossing Style 1 solver for any layering `L` (`main.tex:477-483`). -/
noncomputable def solveStyle1M {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (adj : Fin n → List (Fin n)) : TimeM ℕ (Style1Drawing G L) :=
  if hn : 0 < n then
    let m := solveStyle1WithCostM hn L adj
    ⟨m.ret.2, m.time⟩
  else
    pure (mkStyle1Drawing (emptyLayerOrdering hn L))

/-- Exact minimum-crossing Style 2 solver for any layering `L` (`main.tex:406-413`). -/
noncomputable def solveStyle2M {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (adj : Fin n → List (Fin n)) : TimeM ℕ (Style2Drawing G L) :=
  if hn : 0 < n then
    let m := solveStyle2WithCostM hn L adj
    ⟨m.ret.2, m.time⟩
  else
    pure (mkStyle2Drawing (emptyLayerOrdering hn L))

/-- Exact minimum-crossing Style 3 solver for any layering `L` (`main.tex:477-483`). -/
noncomputable def solveStyle3M {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (adj : Fin n → List (Fin n)) : TimeM ℕ (Style3Drawing G L) :=
  if hn : 0 < n then
    let m := solveStyle3WithCostM hn L adj
    ⟨m.ret.2, m.time⟩
  else
    pure (mkStyle3Drawing (emptyLayerOrdering hn L) (fun _ ↦ .above))

/-- Exact minimum-crossing Style 4 solver for any layering `L` (`main.tex:406-413`). -/
noncomputable def solveStyle4M {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (adj : Fin n → List (Fin n)) : TimeM ℕ (Style4Drawing G L) :=
  if hn : 0 < n then
    let m := solveStyle4WithCostM hn L adj
    ⟨m.ret.2, m.time⟩
  else
    pure (mkStyle4Drawing (emptyLayerOrdering hn L) (fun _ ↦ .above))

/-- Exact minimum-crossing Style 5 solver for any layering `L` (`main.tex:491-493`). -/
noncomputable def solveStyle5M {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (adj : Fin n → List (Fin n)) : TimeM ℕ (Style5Drawing G L) :=
  if hn : 0 < n then
    let m := solveStyle5WithCostM hn L adj
    ⟨m.ret.2, m.time⟩
  else
    pure (mkStyle5Drawing (emptyLayerOrdering hn L) (fun _ ↦ .arcBelowTop))

/-- **Theorem 1** (`\label{thm:arc}`, `main.tex:406-413`): Given a graph on `Fin n` with a layering
`L` of width `w` (represented via adjacency lists), we can compute a minimum-crossing
layer-respecting arc diagram in time:
1. `O(w^4 (w!)^2 n)` using Style 2 (`solveStyle2M`);
2. `O(w^4 (w!)^2 2^(3 w^2) n)` using Style 4 (`solveStyle4M`). -/
theorem theorem_arc_diagrams :
    ∃ C₂ C₄ : ℕ,
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (L : Layering G)
        (adj : Fin n → List (Fin n)), AdjListSpec G adj →
        let m₂ := solveStyle2M L adj
        let m₄ := solveStyle4M L adj
        (∀ D : Style2Drawing G L, m₂.ret.crossings ≤ D.crossings) ∧
        m₂.time ≤ C₂ * (L.width ^ 4 * (L.width.factorial) ^ 2 * n) ∧
        (∀ D : Style4Drawing G L, m₄.ret.crossings ≤ D.crossings) ∧
        m₄.time ≤ C₄ * (L.width ^ 4 * (L.width.factorial) ^ 2 * 2 ^ (3 * L.width ^ 2) * n) := by
  refine ⟨120, 150, ?_⟩
  intro n G L adj hadj
  by_cases hn : 0 < n
  · have h2 := solveStyle2WithCostM_spec hn L hadj
    have h4 := solveStyle4WithCostM_spec hn L hadj
    simp only [solveStyle2M, solveStyle4M, hn, ↓reduceDIte]
    exact ⟨h2.2.1, h2.2.2, h4.2.1, h4.2.2⟩
  · simp only [solveStyle2M, solveStyle4M, hn, ↓reduceDIte, ret_pure, time_pure, Nat.zero_le,
      true_and, and_true]
    refine ⟨fun D ↦ ?_, fun D ↦ ?_⟩
    · rw [mkStyle2Drawing_crossings, D.crossings_eq_comb]
      exact le_of_eq (congrArg (fun f ↦ arcCombCrossings G f (fun _ ↦ .above))
        (empty_fun_eq hn _ _))
    · rw [mkStyle4Drawing_crossings, D.crossings_eq_comb]
      exact le_of_eq (congrArg₂ (arcCombCrossings G) (empty_fun_eq hn _ _)
        (empty_edgeFun_eq hn _ _))

/-- **Theorem 2** (`\label{thm:layered}`, `main.tex:477-483`): Given a graph on `Fin n` with a
layering `L` of width `w` (represented via adjacency lists), we can compute a minimum-crossing
layered drawing in time:
1. `O(w^4 (w!)^2 n)` using Style 1 (`solveStyle1M`);
2. `O(w^4 (w!)^2 2^(3 w^2) n)` using Style 3 (`solveStyle3M`). -/
theorem theorem_layered_drawings :
    ∃ C₁ C₃ : ℕ,
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (L : Layering G)
        (adj : Fin n → List (Fin n)), AdjListSpec G adj →
        let m₁ := solveStyle1M L adj
        let m₃ := solveStyle3M L adj
        (∀ D : Style1Drawing G L, m₁.ret.crossings ≤ D.crossings) ∧
        m₁.time ≤ C₁ * (L.width ^ 4 * (L.width.factorial) ^ 2 * n) ∧
        (∀ D : Style3Drawing G L, m₃.ret.crossings ≤ D.crossings) ∧
        m₃.time ≤ C₃ * (L.width ^ 4 * (L.width.factorial) ^ 2 * 2 ^ (3 * L.width ^ 2) * n) := by
  refine ⟨120, 150, ?_⟩
  intro n G L adj hadj
  by_cases hn : 0 < n
  · have h1 := solveStyle1WithCostM_spec hn L hadj
    have h3 := solveStyle3WithCostM_spec hn L hadj
    simp only [solveStyle1M, solveStyle3M, hn, ↓reduceDIte]
    exact ⟨h1.2.1, h1.2.2, h3.2.1, h3.2.2⟩
  · simp only [solveStyle1M, solveStyle3M, hn, ↓reduceDIte, ret_pure, time_pure, Nat.zero_le,
      true_and, and_true]
    refine ⟨fun D ↦ ?_, fun D ↦ ?_⟩
    · rw [mkStyle1Drawing_crossings, D.crossings_eq_comb]
      exact le_of_eq (congrArg (fun f ↦ layeredCombCrossings G L f (fun _ ↦ .above))
        (empty_fun_eq hn _ _))
    · rw [mkStyle3Drawing_crossings, D.crossings_eq_comb]
      exact le_of_eq (congrArg₂ (layeredCombCrossings G L) (empty_fun_eq hn _ _)
        (empty_edgeFun_eq hn _ _))

/-- **Theorem 3** (`\label{thm:cylindric}`, `main.tex:491-493`): Given a graph on `Fin n` with a
layering `L` of width `w` (represented via adjacency lists), we can compute a minimum-crossing
layer-respecting linear cylindric drawing (Style 5) in time
`O(w^4 (w!)^2 4^(3 w^2) n)`. -/
theorem theorem_cylindric_drawings :
    ∃ C₅ : ℕ,
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (L : Layering G)
        (adj : Fin n → List (Fin n)), AdjListSpec G adj →
        let m₅ := solveStyle5M L adj
        (∀ D : Style5Drawing G L, m₅.ret.crossings ≤ D.crossings) ∧
        m₅.time ≤ C₅ * (L.width ^ 4 * (L.width.factorial) ^ 2 * 4 ^ (3 * L.width ^ 2) * n) := by
  refine ⟨150, ?_⟩
  intro n G L adj hadj
  by_cases hn : 0 < n
  · have h5 := solveStyle5WithCostM_spec hn L hadj
    simp only [solveStyle5M, hn, ↓reduceDIte]
    exact ⟨h5.2.1, h5.2.2⟩
  · simp only [solveStyle5M, hn, ↓reduceDIte, ret_pure, time_pure, Nat.zero_le, and_true]
    intro D
    rw [mkStyle5Drawing_crossings, D.crossings_eq_comb]
    exact le_of_eq (congrArg₂ (cylindricCombCrossings G) (empty_fun_eq hn _ _)
      (empty_edgeFun_eq hn _ _))

end PerLayeringSolvers

/-! ### BFS root-enumeration solvers and Theorem 4 -/

section BFSRouting

/-- Scan a vertex list to compute the maximum BFS distance in `vs.length + 1` ticks. -/
def maxDistM {n : ℕ} (dist : Fin n → Option ℕ) : List (Fin n) → TimeM ℕ ℕ
  | [] => do ✓ (pure 0)
  | v :: vs => do
      let rest ← maxDistM dist vs
      ✓ (pure (max ((dist v).getD 0) rest))

theorem maxDistM_time {n : ℕ} (dist : Fin n → Option ℕ) (vs : List (Fin n)) :
    (maxDistM dist vs).time = vs.length + 1 := by
  induction vs with
  | nil => simp [maxDistM]
  | cons v vs ih => simp [maxDistM, ih]

/-- Evaluate a per-root solver `runRoot` across a nonempty list of candidate roots and select one
with minimum first-component cost. -/
def bestOfRootsM {n : ℕ} {α : Fin n → Type*}
    (runRoot : (r : Fin n) → TimeM ℕ (ℕ × α r)) :
    (rs : List (Fin n)) → rs ≠ [] → TimeM ℕ (Σ r : Fin n, ℕ × α r)
  | [], h => absurd rfl h
  | [r], _ => do
      let res ← runRoot r
      ✓ (pure ⟨r, res⟩)
  | r :: r' :: rs, _ => do
      let res ← runRoot r
      let rest ← bestOfRootsM runRoot (r' :: rs) (List.cons_ne_nil _ _)
      ✓ (pure (if res.1 ≤ rest.2.1 then ⟨r, res⟩ else rest))

theorem bestOfRootsM_spec {n : ℕ} {α : Fin n → Type*}
    (runRoot : (r : Fin n) → TimeM ℕ (ℕ × α r)) :
    ∀ (rs : List (Fin n)) (hne : rs ≠ []),
      let res := (bestOfRootsM runRoot rs hne).ret
      res.2 = (runRoot res.1).ret ∧
      (∀ r ∈ rs, res.2.1 ≤ (runRoot r).ret.1) ∧
      (bestOfRootsM runRoot rs hne).time = (rs.map (fun r ↦ (runRoot r).time)).sum + rs.length
  | [], h => absurd rfl h
  | [r], _ => by
      simp [bestOfRootsM]
  | r :: r' :: rs, _ => by
      have ih := bestOfRootsM_spec runRoot (r' :: rs) (List.cons_ne_nil _ _)
      have htime : (bestOfRootsM runRoot (r :: r' :: rs) (List.cons_ne_nil _ _)).time =
          ((r :: r' :: rs).map (fun r ↦ (runRoot r).time)).sum + (r :: r' :: rs).length := by
        simp only [bestOfRootsM, time_bind, time_tick, time_pure, add_zero]
        rw [ih.2.2]
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
      have hret : (bestOfRootsM runRoot (r :: r' :: rs) (List.cons_ne_nil _ _)).ret =
          if (runRoot r).ret.1 ≤
              (bestOfRootsM runRoot (r' :: rs) (List.cons_ne_nil r' rs)).ret.2.1
          then ⟨r, (runRoot r).ret⟩
          else (bestOfRootsM runRoot (r' :: rs) (List.cons_ne_nil r' rs)).ret := by
        simp only [bestOfRootsM, ret_bind, ret_pure]
      dsimp only
      split_ifs at hret with hle
      · rw [hret]
        refine ⟨rfl, fun x hx ↦ ?_, htime⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact le_rfl
        · exact hle.trans (ih.2.1 x hmem)
      · rw [hret]
        refine ⟨ih.1, fun x hx ↦ ?_, htime⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · omega
        · exact ih.2.1 x hmem

/-- Generic BFS root-enumeration solver: for every vertex `r : Fin n`, runs `bfsDistancesM adj r`,
computes the BFS depth via `maxDistM`, solves the crossing-minimization problem on
`bfsLayering G hconn r`, and returns the best `(r, D)` pair. -/
noncomputable def bfsRootSolveM {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (adj : Fin n → List (Fin n)) {α : (r : Fin n) → Type}
    (solveL : ∀ r : Fin n, TimeM ℕ (ℕ × α r)) : TimeM ℕ (Σ r : Fin n, α r) :=
  have hne : List.finRange n ≠ [] := by
    intro h
    obtain ⟨v⟩ := hconn.nonempty
    have hlen := congrArg List.length h
    simp only [List.length_finRange, List.length_nil] at hlen
    exact absurd hlen (Nat.ne_of_gt v.pos)
  let runRoot : (r : Fin n) → TimeM ℕ (ℕ × α r) := fun r ↦ do
    let dist ← bfsDistancesM adj r
    let _ ← maxDistM dist (List.finRange n)
    solveL r
  let m := bestOfRootsM runRoot (List.finRange n) hne
  ⟨⟨m.ret.1, m.ret.2.2⟩, m.time⟩

theorem bfsRootSolveM_spec {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {adj : Fin n → List (Fin n)} (hadj : AdjListSpec G adj)
    {α : (r : Fin n) → Type} (cost : ∀ r, α r → ℕ)
    (solveL : ∀ r : Fin n, TimeM ℕ (ℕ × α r))
    (hsolve_cost : ∀ r, (solveL r).ret.1 = cost r (solveL r).ret.2)
    (hsolve_opt : ∀ r (D : α r), cost r (solveL r).ret.2 ≤ cost r D)
    {B : ℕ} (hsolve_time : ∀ r, (solveL r).time ≤ B) :
    let res := (bfsRootSolveM hconn adj solveL).ret
    (∀ (r : Fin n) (D : α r), cost res.1 res.2 ≤ cost r D) ∧
    (bfsRootSolveM hconn adj solveL).time ≤ n * (14 * (bfsWidth G * n) + n + 2 + B) := by
  classical
  have hne : List.finRange n ≠ [] := by
    intro h
    obtain ⟨v⟩ := hconn.nonempty
    have hlen := congrArg List.length h
    simp only [List.length_finRange, List.length_nil] at hlen
    exact absurd hlen (Nat.ne_of_gt v.pos)
  let runRoot : (r : Fin n) → TimeM ℕ (ℕ × α r) := fun r ↦ do
    let dist ← bfsDistancesM adj r
    let _ ← maxDistM dist (List.finRange n)
    solveL r
  have hbest := bestOfRootsM_spec runRoot (List.finRange n) hne
  have hbfs_bound : ∀ r : Fin n, (bfsDistancesM adj r).time ≤ 14 * (bfsWidth G * n) := by
    intro r
    have hn : 1 ≤ n := Nat.succ_le_of_lt r.pos
    have : Nonempty (Fin n) := ⟨r⟩
    have hb : 1 ≤ bfsWidth G := one_le_bfsWidth G
    have ht := bfsDistancesM_time_le hadj r
    have hedge := (lemma_maxDegree_and_edgeCount_bfsWidth G).2.1
    rw [Fintype.card_fin] at hedge
    have h4e : 4 * G.edgeFinset.card ≤ 6 * (bfsWidth G * n) := by
      have h1 : 2 * (2 * G.edgeFinset.card) ≤ 2 * ((3 * bfsWidth G - 1) * n) :=
        Nat.mul_le_mul_left 2 hedge
      have h2 : (3 * bfsWidth G - 1) * n ≤ 3 * bfsWidth G * n :=
        Nat.mul_le_mul_right n (Nat.sub_le _ _)
      calc 4 * G.edgeFinset.card = 2 * (2 * G.edgeFinset.card) := by ring
        _ ≤ 2 * ((3 * bfsWidth G - 1) * n) := h1
        _ ≤ 2 * (3 * bfsWidth G * n) := Nat.mul_le_mul_left 2 h2
        _ = 6 * (bfsWidth G * n) := by ring
    have hbn : n ≤ bfsWidth G * n := Nat.le_mul_of_pos_left n (by omega)
    have h2 : 2 ≤ 2 * (bfsWidth G * n) := by
      have : 1 ≤ bfsWidth G * n := by omega
      omega
    omega
  dsimp only [bfsRootSolveM]
  set m := bestOfRootsM runRoot (List.finRange n) hne
  refine ⟨?_, ?_⟩
  · intro r D
    have hret_eq : m.ret.2 = (solveL m.ret.1).ret := by
      have h1 := hbest.1
      simpa only [runRoot, ret_bind] using h1
    have hcost_eq : cost m.ret.1 m.ret.2.2 = m.ret.2.1 := by
      rw [hret_eq, ← hsolve_cost m.ret.1]
    have hle1 : m.ret.2.1 ≤ (solveL r).ret.1 := by
      have h2 := hbest.2.1 r (List.mem_finRange r)
      simpa only [runRoot, ret_bind] using h2
    calc cost m.ret.1 m.ret.2.2 = m.ret.2.1 := hcost_eq
      _ ≤ (solveL r).ret.1 := hle1
      _ = cost r (solveL r).ret.2 := hsolve_cost r
      _ ≤ cost r D := hsolve_opt r D
  · rw [hbest.2.2, List.length_finRange]
    have hsum : ((List.finRange n).map (fun r ↦ (runRoot r).time)).sum ≤
        n * (14 * (bfsWidth G * n) + n + 1 + B) := by
      have hle_each : ∀ x ∈ (List.finRange n).map (fun r ↦ (runRoot r).time),
          x ≤ 14 * (bfsWidth G * n) + n + 1 + B := by
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨r, _, rfl⟩
        simp only [runRoot, time_bind, maxDistM_time, List.length_finRange]
        have := hbfs_bound r
        have := hsolve_time r
        omega
      calc ((List.finRange n).map (fun r ↦ (runRoot r).time)).sum
          ≤ ((List.finRange n).map (fun r ↦ (runRoot r).time)).length •
              (14 * (bfsWidth G * n) + n + 1 + B) := List.sum_le_length_nsmul _ _ hle_each
        _ = n * (14 * (bfsWidth G * n) + n + 1 + B) := by
              rw [smul_eq_mul, List.length_map, List.length_finRange]
    have hring : n * (14 * (bfsWidth G * n) + n + 1 + B) + n =
        n * (14 * (bfsWidth G * n) + n + 2 + B) := by ring
    omega

private lemma width_monotone_poly {w b : ℕ} (hwb : w ≤ b) :
    w ^ 4 * (w.factorial) ^ 2 ≤ b ^ 4 * (b.factorial) ^ 2 :=
  Nat.mul_le_mul (Nat.pow_le_pow_left hwb 4) (Nat.pow_le_pow_left (Nat.factorial_le hwb) 2)

private lemma width_monotone_exp {w b d : ℕ} (hd : 1 ≤ d) (hwb : w ≤ b) :
    w ^ 4 * (w.factorial) ^ 2 * d ^ (3 * w ^ 2) ≤
      b ^ 4 * (b.factorial) ^ 2 * d ^ (3 * b ^ 2) :=
  Nat.mul_le_mul (width_monotone_poly hwb)
    (Nat.pow_le_pow_right hd (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hwb 2)))

private lemma bfs_overhead_le_poly {b n : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) :
    14 * (b * n) + n + 2 ≤ 17 * (b ^ 4 * (b.factorial) ^ 2 * n) := by
  have hb4 : b ≤ b ^ 4 := by
    calc b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ 4 := Nat.pow_le_pow_right hb (by decide)
  have h1b4 : 1 ≤ b ^ 4 := Nat.one_le_pow 4 b hb
  have h1F2 : 1 ≤ (b.factorial) ^ 2 := Nat.one_le_pow 2 b.factorial (Nat.factorial_pos b)
  have h1bF : 1 ≤ b ^ 4 * (b.factorial) ^ 2 := Nat.mul_pos h1b4 h1F2
  have hbF : b ≤ b ^ 4 * (b.factorial) ^ 2 := hb4.trans (Nat.le_mul_of_pos_right _ h1F2)
  have hbn : b * n ≤ b ^ 4 * (b.factorial) ^ 2 * n := Nat.mul_le_mul_right n hbF
  have h1n : n ≤ b ^ 4 * (b.factorial) ^ 2 * n := Nat.le_mul_of_pos_left n h1bF
  have h2 : 2 ≤ 2 * (b ^ 4 * (b.factorial) ^ 2 * n) := by
    have : 1 ≤ b ^ 4 * (b.factorial) ^ 2 * n := Nat.mul_pos h1bF hn
    omega
  omega

/-- Minimum-crossing BFS layer-respecting Style 1 solver over all starting vertices
(`main.tex:506-513`). -/
noncomputable def solveBfsStyle1M {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (adj : Fin n → List (Fin n)) :
    TimeM ℕ (Σ r : Fin n, Style1Drawing G (bfsLayering G hconn r)) :=
  have hn : 0 < n := by obtain ⟨v⟩ := hconn.nonempty; exact v.pos
  bfsRootSolveM hconn adj (fun r ↦ solveStyle1WithCostM hn (bfsLayering G hconn r) adj)

/-- Minimum-crossing BFS layer-respecting Style 2 solver over all starting vertices
(`main.tex:506-513`). -/
noncomputable def solveBfsStyle2M {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (adj : Fin n → List (Fin n)) :
    TimeM ℕ (Σ r : Fin n, Style2Drawing G (bfsLayering G hconn r)) :=
  have hn : 0 < n := by obtain ⟨v⟩ := hconn.nonempty; exact v.pos
  bfsRootSolveM hconn adj (fun r ↦ solveStyle2WithCostM hn (bfsLayering G hconn r) adj)

/-- Minimum-crossing BFS layer-respecting Style 3 solver over all starting vertices
(`main.tex:506-513`). -/
noncomputable def solveBfsStyle3M {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (adj : Fin n → List (Fin n)) :
    TimeM ℕ (Σ r : Fin n, Style3Drawing G (bfsLayering G hconn r)) :=
  have hn : 0 < n := by obtain ⟨v⟩ := hconn.nonempty; exact v.pos
  bfsRootSolveM hconn adj (fun r ↦ solveStyle3WithCostM hn (bfsLayering G hconn r) adj)

/-- Minimum-crossing BFS layer-respecting Style 4 solver over all starting vertices
(`main.tex:506-513`). -/
noncomputable def solveBfsStyle4M {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (adj : Fin n → List (Fin n)) :
    TimeM ℕ (Σ r : Fin n, Style4Drawing G (bfsLayering G hconn r)) :=
  have hn : 0 < n := by obtain ⟨v⟩ := hconn.nonempty; exact v.pos
  bfsRootSolveM hconn adj (fun r ↦ solveStyle4WithCostM hn (bfsLayering G hconn r) adj)

/-- Minimum-crossing BFS layer-respecting Style 5 solver over all starting vertices
(`main.tex:506-513`). -/
noncomputable def solveBfsStyle5M {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (adj : Fin n → List (Fin n)) :
    TimeM ℕ (Σ r : Fin n, Style5Drawing G (bfsLayering G hconn r)) :=
  have hn : 0 < n := by obtain ⟨v⟩ := hconn.nonempty; exact v.pos
  bfsRootSolveM hconn adj (fun r ↦ solveStyle5WithCostM hn (bfsLayering G hconn r) adj)

/-- **Theorem 4** (`\label{cor:time}`, `main.tex:506-513`): Given a connected graph `G` on `Fin n`
with BFS width `b = bfsWidth G` (represented via adjacency lists), among all its BFS
layer-respecting drawings (over all starting vertices `r : Fin n`), we can find one with the
minimum number of crossings in time:
1. `O(b^4 (b!)^2 n^2)` using Style 1 (`solveBfsStyle1M`) or Style 2 (`solveBfsStyle2M`);
2. `O(b^4 (b!)^2 2^(3 b^2) n^2)` using Style 3 (`solveBfsStyle3M`) or Style 4 (`solveBfsStyle4M`);
3. `O(b^4 (b!)^2 4^(3 b^2) n^2)` using Style 5 (`solveBfsStyle5M`). -/
theorem theorem_bfs_layering :
    ∃ C₁₂ C₃₄ C₅ : ℕ,
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
        (adj : Fin n → List (Fin n)), AdjListSpec G adj →
        let b := bfsWidth G
        let m₁ := solveBfsStyle1M hconn adj
        let m₂ := solveBfsStyle2M hconn adj
        let m₃ := solveBfsStyle3M hconn adj
        let m₄ := solveBfsStyle4M hconn adj
        let m₅ := solveBfsStyle5M hconn adj
        (∀ (r : Fin n) (D : Style1Drawing G (bfsLayering G hconn r)),
          m₁.ret.2.crossings ≤ D.crossings) ∧
        m₁.time ≤ C₁₂ * (b ^ 4 * (b.factorial) ^ 2 * n ^ 2) ∧
        (∀ (r : Fin n) (D : Style2Drawing G (bfsLayering G hconn r)),
          m₂.ret.2.crossings ≤ D.crossings) ∧
        m₂.time ≤ C₁₂ * (b ^ 4 * (b.factorial) ^ 2 * n ^ 2) ∧
        (∀ (r : Fin n) (D : Style3Drawing G (bfsLayering G hconn r)),
          m₃.ret.2.crossings ≤ D.crossings) ∧
        m₃.time ≤ C₃₄ * (b ^ 4 * (b.factorial) ^ 2 * 2 ^ (3 * b ^ 2) * n ^ 2) ∧
        (∀ (r : Fin n) (D : Style4Drawing G (bfsLayering G hconn r)),
          m₄.ret.2.crossings ≤ D.crossings) ∧
        m₄.time ≤ C₃₄ * (b ^ 4 * (b.factorial) ^ 2 * 2 ^ (3 * b ^ 2) * n ^ 2) ∧
        (∀ (r : Fin n) (D : Style5Drawing G (bfsLayering G hconn r)),
          m₅.ret.2.crossings ≤ D.crossings) ∧
        m₅.time ≤ C₅ * (b ^ 4 * (b.factorial) ^ 2 * 4 ^ (3 * b ^ 2) * n ^ 2) := by
  refine ⟨140, 170, 170, ?_⟩
  intro n G hconn adj hadj
  have : Nonempty (Fin n) := hconn.nonempty
  obtain ⟨v₀⟩ := hconn.nonempty
  have hn : 0 < n := v₀.pos
  set b := bfsWidth G
  have hb : 1 ≤ b := one_le_bfsWidth G
  have hov := bfs_overhead_le_poly hb hn
  have h1d2 : 1 ≤ 2 ^ (3 * b ^ 2) := Nat.one_le_pow _ 2 (by decide)
  have h1d4 : 1 ≤ 4 ^ (3 * b ^ 2) := Nat.one_le_pow _ 4 (by decide)
  have hov2 : 14 * (b * n) + n + 2 ≤ 17 * (b ^ 4 * (b.factorial) ^ 2 * 2 ^ (3 * b ^ 2) * n) := by
    have hmul : b ^ 4 * (b.factorial) ^ 2 * n ≤
        b ^ 4 * (b.factorial) ^ 2 * 2 ^ (3 * b ^ 2) * n := by
      exact Nat.mul_le_mul_right n (Nat.le_mul_of_pos_right _ h1d2)
    omega
  have hov4 : 14 * (b * n) + n + 2 ≤ 17 * (b ^ 4 * (b.factorial) ^ 2 * 4 ^ (3 * b ^ 2) * n) := by
    have hmul : b ^ 4 * (b.factorial) ^ 2 * n ≤
        b ^ 4 * (b.factorial) ^ 2 * 4 ^ (3 * b ^ 2) * n := by
      exact Nat.mul_le_mul_right n (Nat.le_mul_of_pos_right _ h1d4)
    omega
  have hs1 := bfsRootSolveM_spec hconn hadj (fun _ D ↦ D.crossings)
    (fun r ↦ solveStyle1WithCostM hn (bfsLayering G hconn r) adj)
    (fun r ↦ (solveStyle1WithCostM_spec hn (bfsLayering G hconn r) hadj).1)
    (fun r ↦ (solveStyle1WithCostM_spec hn (bfsLayering G hconn r) hadj).2.1)
    (B := 120 * (b ^ 4 * (b.factorial) ^ 2 * n))
    (fun r ↦ (solveStyle1WithCostM_spec hn (bfsLayering G hconn r) hadj).2.2.trans
      (Nat.mul_le_mul_left 120 (Nat.mul_le_mul_right n
        (width_monotone_poly (bfsLayering_width_le_bfsWidth G hconn r)))))
  have hs2 := bfsRootSolveM_spec hconn hadj (fun _ D ↦ D.crossings)
    (fun r ↦ solveStyle2WithCostM hn (bfsLayering G hconn r) adj)
    (fun r ↦ (solveStyle2WithCostM_spec hn (bfsLayering G hconn r) hadj).1)
    (fun r ↦ (solveStyle2WithCostM_spec hn (bfsLayering G hconn r) hadj).2.1)
    (B := 120 * (b ^ 4 * (b.factorial) ^ 2 * n))
    (fun r ↦ (solveStyle2WithCostM_spec hn (bfsLayering G hconn r) hadj).2.2.trans
      (Nat.mul_le_mul_left 120 (Nat.mul_le_mul_right n
        (width_monotone_poly (bfsLayering_width_le_bfsWidth G hconn r)))))
  have hs3 := bfsRootSolveM_spec hconn hadj (fun _ D ↦ D.crossings)
    (fun r ↦ solveStyle3WithCostM hn (bfsLayering G hconn r) adj)
    (fun r ↦ (solveStyle3WithCostM_spec hn (bfsLayering G hconn r) hadj).1)
    (fun r ↦ (solveStyle3WithCostM_spec hn (bfsLayering G hconn r) hadj).2.1)
    (B := 150 * (b ^ 4 * (b.factorial) ^ 2 * 2 ^ (3 * b ^ 2) * n))
    (fun r ↦ (solveStyle3WithCostM_spec hn (bfsLayering G hconn r) hadj).2.2.trans
      (Nat.mul_le_mul_left 150 (Nat.mul_le_mul_right n
        (width_monotone_exp (by decide) (bfsLayering_width_le_bfsWidth G hconn r)))))
  have hs4 := bfsRootSolveM_spec hconn hadj (fun _ D ↦ D.crossings)
    (fun r ↦ solveStyle4WithCostM hn (bfsLayering G hconn r) adj)
    (fun r ↦ (solveStyle4WithCostM_spec hn (bfsLayering G hconn r) hadj).1)
    (fun r ↦ (solveStyle4WithCostM_spec hn (bfsLayering G hconn r) hadj).2.1)
    (B := 150 * (b ^ 4 * (b.factorial) ^ 2 * 2 ^ (3 * b ^ 2) * n))
    (fun r ↦ (solveStyle4WithCostM_spec hn (bfsLayering G hconn r) hadj).2.2.trans
      (Nat.mul_le_mul_left 150 (Nat.mul_le_mul_right n
        (width_monotone_exp (by decide) (bfsLayering_width_le_bfsWidth G hconn r)))))
  have hs5 := bfsRootSolveM_spec hconn hadj (fun _ D ↦ D.crossings)
    (fun r ↦ solveStyle5WithCostM hn (bfsLayering G hconn r) adj)
    (fun r ↦ (solveStyle5WithCostM_spec hn (bfsLayering G hconn r) hadj).1)
    (fun r ↦ (solveStyle5WithCostM_spec hn (bfsLayering G hconn r) hadj).2.1)
    (B := 150 * (b ^ 4 * (b.factorial) ^ 2 * 4 ^ (3 * b ^ 2) * n))
    (fun r ↦ (solveStyle5WithCostM_spec hn (bfsLayering G hconn r) hadj).2.2.trans
      (Nat.mul_le_mul_left 150 (Nat.mul_le_mul_right n
        (width_monotone_exp (by decide) (bfsLayering_width_le_bfsWidth G hconn r)))))
  have hbound12 : n * (14 * (b * n) + n + 2 + 120 * (b ^ 4 * (b.factorial) ^ 2 * n)) ≤
      140 * (b ^ 4 * (b.factorial) ^ 2 * n ^ 2) := by
    calc n * (14 * (b * n) + n + 2 + 120 * (b ^ 4 * (b.factorial) ^ 2 * n))
        ≤ n * (140 * (b ^ 4 * (b.factorial) ^ 2 * n)) := Nat.mul_le_mul_left n (by omega)
      _ = 140 * (b ^ 4 * (b.factorial) ^ 2 * n ^ 2) := by ring
  have hbound34 : n * (14 * (b * n) + n + 2 +
        150 * (b ^ 4 * (b.factorial) ^ 2 * 2 ^ (3 * b ^ 2) * n)) ≤
      170 * (b ^ 4 * (b.factorial) ^ 2 * 2 ^ (3 * b ^ 2) * n ^ 2) := by
    calc n * (14 * (b * n) + n + 2 +
            150 * (b ^ 4 * (b.factorial) ^ 2 * 2 ^ (3 * b ^ 2) * n))
        ≤ n * (170 * (b ^ 4 * (b.factorial) ^ 2 * 2 ^ (3 * b ^ 2) * n)) :=
          Nat.mul_le_mul_left n (by omega)
      _ = 170 * (b ^ 4 * (b.factorial) ^ 2 * 2 ^ (3 * b ^ 2) * n ^ 2) := by ring
  have hbound5 : n * (14 * (b * n) + n + 2 +
        150 * (b ^ 4 * (b.factorial) ^ 2 * 4 ^ (3 * b ^ 2) * n)) ≤
      170 * (b ^ 4 * (b.factorial) ^ 2 * 4 ^ (3 * b ^ 2) * n ^ 2) := by
    calc n * (14 * (b * n) + n + 2 +
            150 * (b ^ 4 * (b.factorial) ^ 2 * 4 ^ (3 * b ^ 2) * n))
        ≤ n * (170 * (b ^ 4 * (b.factorial) ^ 2 * 4 ^ (3 * b ^ 2) * n)) :=
          Nat.mul_le_mul_left n (by omega)
      _ = 170 * (b ^ 4 * (b.factorial) ^ 2 * 4 ^ (3 * b ^ 2) * n ^ 2) := by ring
  refine ⟨hs1.1, hs1.2.trans hbound12, hs2.1, hs2.2.trans hbound12,
    hs3.1, hs3.2.trans hbound34, hs4.1, hs4.2.trans hbound34, hs5.1, hs5.2.trans hbound5⟩

end BFSRouting

/-! ### Unconditional non-degenerate joint-hypothesis witness -/

section JointWitness

/-- Concrete connected 5-vertex graph `K₄` on `{0, 1, 2, 3}` with a pendant edge `(3, 4)`.
Neither empty (`⊥`) nor complete (`⊤`), with both intralayer and interlayer edges under its
root-`0` BFS layering. -/
def witnessGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ((u.val < 4 ∧ v.val < 4) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, ⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hne.symm, Or.inl ⟨h2, h1⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelWitnessGraph : DecidableRel witnessGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val < 4 ∧ v.val < 4) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3))))

theorem witnessGraph_connected : witnessGraph.Connected := by
  refine SimpleGraph.Connected.mk (fun u v ↦ ?_)
  have hreach0 : ∀ x : Fin 5, witnessGraph.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact (show witnessGraph.Adj 0 1 by decide).reachable
    · exact (show witnessGraph.Adj 0 2 by decide).reachable
    · exact (show witnessGraph.Adj 0 3 by decide).reachable
    · exact (show witnessGraph.Adj 0 3 by decide).reachable.trans
        (show witnessGraph.Adj 3 4 by decide).reachable
  exact (hreach0 u).symm.trans (hreach0 v)

/-- BFS layering of `witnessGraph` rooted at vertex `0` (layers `{0}`, `{1, 2, 3}`, `{4}`). -/
noncomputable def witnessLayering : Layering witnessGraph :=
  bfsLayering witnessGraph witnessGraph_connected 0

private lemma witnessGraph_dist_zero :
    witnessGraph.dist 0 0 = 0 ∧
    witnessGraph.dist 0 1 = 1 ∧
    witnessGraph.dist 0 2 = 1 ∧
    witnessGraph.dist 0 3 = 1 ∧
    witnessGraph.dist 0 4 = 2 := by
  refine ⟨SimpleGraph.dist_self,
    SimpleGraph.dist_eq_one_iff_adj.mpr (by decide),
    SimpleGraph.dist_eq_one_iff_adj.mpr (by decide),
    SimpleGraph.dist_eq_one_iff_adj.mpr (by decide), ?_⟩
  have hle : witnessGraph.dist 0 4 ≤ 2 := by
    let w : witnessGraph.Walk 0 4 :=
      SimpleGraph.Walk.cons (show witnessGraph.Adj 0 3 by decide)
        (SimpleGraph.Walk.cons (show witnessGraph.Adj 3 4 by decide) SimpleGraph.Walk.nil)
    simpa [w] using SimpleGraph.dist_le w
  have hne0 : witnessGraph.dist 0 4 ≠ 0 := by
    intro h0
    have := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
      (not_not.mpr (witnessGraph_connected 0 4))
    exact (by decide : (0 : Fin 5) ≠ 4) this
  have hne1 : witnessGraph.dist 0 4 ≠ 1 := by
    intro h1
    exact (by decide : ¬ witnessGraph.Adj 0 4) (SimpleGraph.dist_eq_one_iff_adj.mp h1)
  omega

/-- Every Style 2 drawing of `witnessLayering` has at least `1` geometric crossing (the `K₄`
subgraph forced into layers `0` and `1` always contains a crossing pair of upper semicircles). -/
theorem witnessLayering_style2_crossings_pos (D : Style2Drawing witnessGraph witnessLayering) :
    1 ≤ D.crossings := by
  classical
  have hd := witnessGraph_dist_zero
  have hlay : ∀ x : Fin 5, (witnessLayering.layer x).val = witnessGraph.dist 0 x :=
    fun x ↦ bfsLayering_layer_val witnessGraph witnessGraph_connected 0 x
  have h0lt : ∀ x : Fin 5, x = 1 ∨ x = 2 ∨ x = 3 → (D.layout 0).val < (D.layout x).val := by
    intro x hx
    have hlt : witnessLayering.layer 0 < witnessLayering.layer x := by
      change (witnessLayering.layer 0).val < (witnessLayering.layer x).val
      rw [hlay 0, hlay x]
      rcases hx with rfl | rfl | rfl <;> omega
    exact D.layerRespecting.lt_of_layer_lt hlt
  have hcross_triple : ∀ a b c : Fin 5,
      (a = 1 ∨ a = 2 ∨ a = 3) → (b = 1 ∨ b = 2 ∨ b = 3) → (c = 1 ∨ c = 2 ∨ c = 3) →
      (D.layout a).val < (D.layout b).val → (D.layout b).val < (D.layout c).val →
      1 ≤ D.crossings := by
    intro a b c ha hb hc hab hbc
    have h0a := h0lt a ha
    have hab_ne : a ≠ b := fun h ↦ by subst h; omega
    have hbc_ne : b ≠ c := fun h ↦ by subst h; omega
    have hac_ne : a ≠ c := fun h ↦ by subst h; omega
    have h0b_adj : witnessGraph.Adj 0 b := by rcases hb with rfl | rfl | rfl <;> decide
    have hac_adj : witnessGraph.Adj a c := by
      rcases ha with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
        first | exact absurd rfl hac_ne | decide
    let e₁ : witnessGraph.edgeSet := ⟨s(0, b), h0b_adj⟩
    let e₂ : witnessGraph.edgeSet := ⟨s(a, c), hac_adj⟩
    let R : witnessGraph.edgeSet → witnessGraph.edgeSet → Prop :=
      arcCombCrosses (G := witnessGraph) (fun v ↦ (D.layout v).val) (fun _ ↦ .above)
    have hRs : Std.Symm R := arcCombCrosses_symm _ _
    have hRi : Std.Irrefl R := arcCombCrosses_irrefl _ _
    have hcr : R e₁ e₂ := by
      dsimp only [R]
      rw [arcCombCrosses_iff]
      refine ⟨rfl, ?_⟩
      rw [isChordCrossing_iff]
      simp only [e₁, e₂, chordLo_mk, chordHi_mk]
      left
      omega
    rw [D.crossings_eq_comb, arcCombCrossings_eq_unorderedPairCount]
    have hne : e₁ ≠ e₂ := fun heq ↦ by
      rw [heq] at hcr
      exact hRi.irrefl e₂ hcr
    have hmem : (e₁, e₂) ∈ Finset.univ.filter
        (fun p : witnessGraph.edgeSet × witnessGraph.edgeSet ↦ R p.1 p.2) := by
      simp [hcr]
    have hmem2 : (e₂, e₁) ∈ Finset.univ.filter
        (fun p : witnessGraph.edgeSet × witnessGraph.edgeSet ↦ R p.1 p.2) := by
      simp [hRs.symm _ _ hcr]
    have hpair_ne : (e₁, e₂) ≠ (e₂, e₁) := fun h ↦ hne (Prod.mk.inj h).1
    have hcard2 : 2 ≤ (Finset.univ.filter
        (fun p : witnessGraph.edgeSet × witnessGraph.edgeSet ↦ R p.1 p.2)).card := by
      have hsub : ({(e₁, e₂), (e₂, e₁)} : Finset _) ⊆
          Finset.univ.filter
            (fun p : witnessGraph.edgeSet × witnessGraph.edgeSet ↦ R p.1 p.2) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact (Finset.card_pair hpair_ne) ▸ Finset.card_le_card hsub
    have hrel := two_mul_unorderedPairCount R hRs hRi
    change 1 ≤ unorderedPairCount R hRs
    omega
  have hne12 : (D.layout 1).val ≠ (D.layout 2).val :=
    fun h ↦ (by decide : (1 : Fin 5) ≠ 2) (D.layout.injective (Fin.ext h))
  have hne13 : (D.layout 1).val ≠ (D.layout 3).val :=
    fun h ↦ (by decide : (1 : Fin 5) ≠ 3) (D.layout.injective (Fin.ext h))
  have hne23 : (D.layout 2).val ≠ (D.layout 3).val :=
    fun h ↦ (by decide : (2 : Fin 5) ≠ 3) (D.layout.injective (Fin.ext h))
  rcases lt_or_gt_of_ne hne12 with h12 | h21
  · rcases lt_or_gt_of_ne hne23 with h23 | h32
    · exact hcross_triple 1 2 3 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) h12 h23
    · rcases lt_or_gt_of_ne hne13 with h13 | h31
      · exact hcross_triple 1 3 2 (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) h13 h32
      · exact hcross_triple 3 1 2 (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) h31 h12
  · rcases lt_or_gt_of_ne hne13 with h13 | h31
    · exact hcross_triple 2 1 3 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) h21 h13
    · rcases lt_or_gt_of_ne hne23 with h23 | h32
      · exact hcross_triple 2 3 1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) h23 h31
      · exact hcross_triple 3 2 1 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) h32 h21

private noncomputable def witnessOrdering : LayerOrdering witnessLayering :=
  inducedLayerOrdering witnessLayering (fun v : Fin 5 ↦ (v.val : ℝ))
    (fun _ _ _ heq ↦ Fin.ext (Nat.cast_injective heq))

/-- Explicit crossing-free Style 4 drawing of `witnessLayering` (placing edge `(0, 2)` below the
horizontal line and all other 6 edges above). -/
noncomputable def witnessStyle4Zero : Style4Drawing witnessGraph witnessLayering :=
  mkStyle4Drawing witnessOrdering (fun e ↦ if e.1 = s(0, 2) then .below else .above)

private lemma witnessGraph_dist_zero_eq (x : Fin 5) :
    witnessGraph.dist 0 x = if x.val = 0 then 0 else if x.val = 4 then 2 else 1 := by
  have hd := witnessGraph_dist_zero
  match x with
  | ⟨0, _⟩ => exact hd.1
  | ⟨1, _⟩ => exact hd.2.1
  | ⟨2, _⟩ => exact hd.2.2.1
  | ⟨3, _⟩ => exact hd.2.2.2.1
  | ⟨4, _⟩ => exact hd.2.2.2.2

private lemma witnessOrdering_lt_iff (u v : Fin 5) :
    (linearLayoutOfLayerOrdering witnessLayering witnessOrdering u).val <
      (linearLayoutOfLayerOrdering witnessLayering witnessOrdering v).val ↔ u.val < v.val := by
  have hlay : ∀ x : Fin 5, (witnessLayering.layer x).val = witnessGraph.dist 0 x :=
    fun x ↦ bfsLayering_layer_val witnessGraph witnessGraph_connected 0 x
  have hresp := isLayerRespecting_linearLayoutOfLayerOrdering witnessLayering witnessOrdering
  rcases lt_trichotomy (witnessLayering.layer u) (witnessLayering.layer v) with huv | huv | hvu
  · have hlt : (witnessLayering.layer u).val < (witnessLayering.layer v).val := huv
    rw [hlay u, hlay v, witnessGraph_dist_zero_eq u, witnessGraph_dist_zero_eq v] at hlt
    have huv_nat : u.val < v.val := by split_ifs at hlt <;> omega
    exact iff_of_true (hresp.lt_of_layer_lt huv) huv_nat
  · have hsame := linearLayoutOfLayerOrdering_lt_iff_same_layer witnessLayering witnessOrdering huv
    have hc := layerOrdering_apply_val_eq witnessOrdering huv
    have hind := inducedLayerOrdering_lt_iff witnessLayering (fun x : Fin 5 ↦ (x.val : ℝ))
      (fun _ _ _ heq ↦ Fin.ext (Nat.cast_injective heq))
      (witnessLayering.layer v) ⟨u, huv⟩ ⟨v, rfl⟩
    change linearLayoutOfLayerOrdering witnessLayering witnessOrdering u <
      linearLayoutOfLayerOrdering witnessLayering witnessOrdering v ↔ u.val < v.val
    rw [hsame]
    have hval : (witnessOrdering (witnessLayering.layer u) ⟨u, rfl⟩).val <
        (witnessOrdering (witnessLayering.layer v) ⟨v, rfl⟩).val ↔
        witnessOrdering (witnessLayering.layer v) ⟨u, huv⟩ <
          witnessOrdering (witnessLayering.layer v) ⟨v, rfl⟩ := by
      change _ ↔ (witnessOrdering (witnessLayering.layer v) ⟨u, huv⟩).val <
        (witnessOrdering (witnessLayering.layer v) ⟨v, rfl⟩).val
      rw [hc]
    rw [hval]
    exact hind.trans Nat.cast_lt
  · have hlt : (witnessLayering.layer v).val < (witnessLayering.layer u).val := hvu
    rw [hlay u, hlay v, witnessGraph_dist_zero_eq u, witnessGraph_dist_zero_eq v] at hlt
    have hvu_nat : v.val < u.val := by split_ifs at hlt <;> omega
    exact iff_of_false (lt_asymm (hresp.lt_of_layer_lt hvu)) (by omega)

theorem witnessStyle4Zero_crossings : witnessStyle4Zero.crossings = 0 := by
  classical
  let side : witnessGraph.edgeSet → ArcSide := fun e ↦ if e.1 = s(0, 2) then .below else .above
  let R : witnessGraph.edgeSet → witnessGraph.edgeSet → Prop :=
    arcCombCrosses (G := witnessGraph)
      (fun v ↦ (linearLayoutOfLayerOrdering witnessLayering witnessOrdering v).val) side
  have hRs : Std.Symm R := arcCombCrosses_symm _ _
  have hRi : Std.Irrefl R := arcCombCrosses_irrefl _ _
  have hnone : ∀ e₁ e₂ : witnessGraph.edgeSet, ¬ R e₁ e₂ := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hcr
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hcr' : arcCombCrosses (fun v : Fin 5 ↦ v.val) side
            ⟨s(u₁, v₁), he₁⟩ ⟨s(u₂, v₂), he₂⟩ :=
          (arcCombCrosses_congr_on_endpoints
            (fun v ↦ (linearLayoutOfLayerOrdering witnessLayering witnessOrdering v).val)
            (fun v : Fin 5 ↦ v.val) side he₁ he₂
            (fun a _ b _ ↦ witnessOrdering_lt_iff a b)).mp hcr
        rw [arcCombCrosses_iff] at hcr'
        rcases hcr' with ⟨hside, hch⟩
        rw [isChordCrossing_iff] at hch
        simp only [chordLo_mk, chordHi_mk, side] at hside hch
        fin_cases u₁ <;> fin_cases v₁ <;>
          first
          | exact (by decide : ¬ witnessGraph.Adj _ _) he₁
          | (fin_cases u₂ <;> fin_cases v₂ <;>
              first
              | exact (by decide : ¬ witnessGraph.Adj _ _) he₂
              | simp_all)
  unfold witnessStyle4Zero
  rw [mkStyle4Drawing_crossings, arcCombCrossings_eq_unorderedPairCount]
  have hrel := two_mul_unorderedPairCount R hRs hRi
  have hempty : (Finset.univ.filter
      (fun p : witnessGraph.edgeSet × witnessGraph.edgeSet ↦ R p.1 p.2)) = ∅ := by
    ext ⟨e₁, e₂⟩
    simp [hnone e₁ e₂]
  rw [hempty, Finset.card_empty] at hrel
  change unorderedPairCount R hRs = 0
  omega

/-- **Unconditional non-degenerate joint-hypothesis witness**: simultaneously inhabits all
hypotheses of Lemmas 1–5 and Theorems 1–4 on a connected, non-empty, non-complete 5-vertex graph
with height `3`, width `3`, `bfsWidth ≥ 3`, all five geometric drawing styles, and a strict
crossing-number separation between Style 2 (`≥ 1`) and Style 4 (`= 0`). -/
theorem joint_nonvacuity_witness :
    witnessGraph.Connected ∧
    witnessGraph.Adj 0 1 ∧
    ¬ witnessGraph.Adj 0 4 ∧
    AdjListSpec witnessGraph (canonicalAdjList witnessGraph) ∧
    3 ≤ witnessLayering.height ∧
    3 ≤ witnessLayering.width ∧
    3 ≤ bfsWidth witnessGraph ∧
    Nonempty (Style1Drawing witnessGraph witnessLayering) ∧
    Nonempty (Style2Drawing witnessGraph witnessLayering) ∧
    Nonempty (Style3Drawing witnessGraph witnessLayering) ∧
    Nonempty (Style4Drawing witnessGraph witnessLayering) ∧
    Nonempty (Style5Drawing witnessGraph witnessLayering) ∧
    1 ≤ (solveStyle2M witnessLayering (canonicalAdjList witnessGraph)).ret.crossings ∧
    (solveStyle4M witnessLayering (canonicalAdjList witnessGraph)).ret.crossings = 0 := by
  have hadj : AdjListSpec witnessGraph (canonicalAdjList witnessGraph) :=
    adjListSpec_canonicalAdjList witnessGraph
  have hd := witnessGraph_dist_zero
  have hheight : 3 ≤ witnessLayering.height := by
    have hlt := (witnessLayering.layer 4).isLt
    have hval : (witnessLayering.layer 4).val = witnessGraph.dist 0 4 :=
      bfsLayering_layer_val witnessGraph witnessGraph_connected 0 4
    omega
  have hwidth : 3 ≤ witnessLayering.width := by
    have hsub : ({1, 2, 3} : Finset (Fin 5)) ⊆
        witnessLayering.layerFinset ⟨1, by omega⟩ := by
      intro x hx
      rw [Layering.mem_layerFinset_iff]
      apply Fin.ext
      dsimp only
      have hval : (witnessLayering.layer x).val = witnessGraph.dist 0 x :=
        bfsLayering_layer_val witnessGraph witnessGraph_connected 0 x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> omega
    have hcard : 3 ≤ (witnessLayering.layerFinset ⟨1, by omega⟩).card :=
      (by decide : 3 = ({1, 2, 3} : Finset (Fin 5)).card).le.trans (Finset.card_le_card hsub)
    exact hcard.trans (witnessLayering.card_layerFinset_le_width ⟨1, by omega⟩)
  have hbfsw : 3 ≤ bfsWidth witnessGraph :=
    hwidth.trans (bfsLayering_width_le_bfsWidth witnessGraph witnessGraph_connected 0)
  have hopt4 : (solveStyle4M witnessLayering (canonicalAdjList witnessGraph)).ret.crossings ≤
      witnessStyle4Zero.crossings := by
    have h4 := (solveStyle4WithCostM_spec (by decide : 0 < 5) witnessLayering hadj).2.1
      witnessStyle4Zero
    simpa only [solveStyle4M, show (0 : ℕ) < 5 by decide, ↓reduceDIte] using h4
  refine ⟨witnessGraph_connected, by decide, by decide, hadj, hheight, hwidth, hbfsw,
    ⟨(solveStyle1M witnessLayering (canonicalAdjList witnessGraph)).ret⟩,
    ⟨(solveStyle2M witnessLayering (canonicalAdjList witnessGraph)).ret⟩,
    ⟨(solveStyle3M witnessLayering (canonicalAdjList witnessGraph)).ret⟩,
    ⟨witnessStyle4Zero⟩,
    ⟨(solveStyle5M witnessLayering (canonicalAdjList witnessGraph)).ret⟩,
    witnessLayering_style2_crossings_pos _, ?_⟩
  rw [witnessStyle4Zero_crossings] at hopt4
  omega

end JointWitness

end Papers.arxiv_2607_06968
