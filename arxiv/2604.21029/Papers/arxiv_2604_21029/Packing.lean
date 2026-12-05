module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Emil Korladinov, Antonin Novak,
   Zdeněk Hanzálek, Erik Sonntag, František Štěpánek, "Integrated packing, placement,
   scheduling, and routing of personalized production: a pharmaceutical Industry 4.0 use-case
   with a planar transport system", arXiv:2604.21029 (v1), https://arxiv.org/abs/2604.21029.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tactical Packing MIQP and Pairwise Correlation Optimization

Formalizes the two-stage tactical **Packing** Mixed-Integer Quadratic Programming (MIQP) models
from Section 4 (, Eqs. (4.1)–(4.11)) and Appendix B
(, Eqs. (B.1)–(B.5)) of Korladinov, Novák, Hanzálek, Sonntag,
and Štěpánek (`arXiv:2604.21029v1`).

## Main declarations

- **Phase-1 Packing MIQP**: `PackingProblem`, `PackingSolution`, `PackingFeasible`,
  `PackingFeasible.sum_tileLoad_eq_sum_demand`, `PackingFeasible.avg_demand_le_maxTileLoad`,
  `PackingFeasible.dispenserCount_pos_of_demand_pos`,
  `PackingFeasible.dispenserLoad_eq_div_of_demand_pos`, `PackingFeasible.card_bounds`,
  `PackingFeasible.mono_numDispensers`.
- **Phase-2 Pairwise Correlation MIQP**: `correlationObj`, `CorrelationFeasible`,
  `PackingFeasible.toCorrelationFeasible`, `CorrelationFeasible.toPackingFeasible`,
  `CorrelationFeasibleLiteralB4`, and the discrepancy witness
  `exists_literalB4_exceeds_hatMaxLoad`.
- **Non-vacuity & sharpness witness**: `exists_packing_correlation_improvement`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2604.21029v1`): Section 4
  (, –, lines 313–532) and
  Appendix B (,
  –, lines 1249–1343).

## Formalization Notes

- Appendix B Eq. (B.4) (`main_arxiv.tex:1330`, `arXiv:2604.21029v1`) indexes the tile-load
  upper bound over `k ∈ {1, ..., n_tiles - n_inter}` instead of `k ∈ {1, ..., n_tiles}` (even
  though `n_tiles` already denotes the number of dispensing tiles excluding interfaces, as in
  Eqs. (4.2)–(4.10) and (B.1)–(B.3), (B.5)). Theorem `exists_literalB4_exceeds_hatMaxLoad`
  exhibits a concrete Phase-2 assignment satisfying the literal (B.4) range whose tile load on
  the last tile strictly exceeds `\hat{\mu}_{\max}`; `CorrelationFeasible` formalizes the
  repaired constraint over all `k : Fin n_tiles` and proves exact Phase-1 optimality
  preservation in `CorrelationFeasible.toPackingFeasible`.
-/

@[expose] public section

namespace Papers.arxiv_2604_21029

/-! ### Section 1: Phase-1 Packing MIQP (Section 4, Eqs. 4.1–4.11) -/

/-- Input parameters for the Phase-1 tactical packing MIQP: finite drug set `G`, number of
dispensing tiles `numTiles`, total available dispensers `numDispensers`, maximum dispensers per
tile `dMax`, maximum movers `maxMovers`, and estimated total dispensing demand `drugUtil g ≥ 0`
for each drug `g : G`. -/
@[ext] structure PackingProblem (G : Type*) where
  /-- Number of unplaced dispensing tiles $n_{\text{tiles}}$. -/
  numTiles : ℕ
  /-- Total dispenser budget $n_{\text{disp}}$. -/
  numDispensers : ℕ
  /-- Maximum number of dispensers per tile $d_{\max}$. -/
  dMax : ℕ
  /-- Maximum number of movers $m_{\max}$. -/
  maxMovers : ℕ
  /-- Estimated total cumulative dispensing demand $u_g \ge 0$ for each drug $g$. -/
  drugUtil : G → ℝ
  /-- Nonnegativity of estimated demands. -/
  drugUtil_nonneg : ∀ g, 0 ≤ drugUtil g

/-- Decision variables of the Phase-1 packing MIQP: binary tile-drug assignment `assign`,
dispenser multiplicities `dispenserCount`, per-dispenser loads `dispenserLoad`, tile loads
`tileLoad`, and maximum tile load `maxTileLoad`. -/
@[ext] structure PackingSolution (G : Type*) (nTiles : ℕ) where
  /-- Indicator $y_{k,g} \in \{0,1\}$ (encoded as `Bool`) that drug $g$ is placed on tile $k$. -/
  assign : Fin nTiles → G → Bool
  /-- Number of dispensers $z_g \in \mathbb{N}_0$ allocated to drug $g$. -/
  dispenserCount : G → ℕ
  /-- Estimated load $\pi_g \in \mathbb{R}_{\ge 0}$ per dispenser of drug $g$. -/
  dispenserLoad : G → ℝ
  /-- Total load $\mu_k \in \mathbb{R}_{\ge 0}$ on dispensing tile $k$. -/
  tileLoad : Fin nTiles → ℝ
  /-- Upper bound $\mu_{\max} \ge 0$ on maximum tile load (objective to minimize). -/
  maxTileLoad : ℝ

/-- Numeric `{0, 1}` indicator for a `Bool` assignment entry. -/
def boolInd (b : Bool) : ℕ := if b then 1 else 0

lemma boolInd_def (b : Bool) : boolInd b = if b then 1 else 0 := rfl

@[simp] lemma boolInd_true : boolInd true = 1 := rfl
@[simp] lemma boolInd_false : boolInd false = 0 := rfl

/-- Feasibility predicate for the Phase-1 packing MIQP enforcing tile load bounds, bilinear
demand-splitting, per-drug dispenser counts, tile capacities, dispenser budget, and
nonnegativity. -/
def PackingFeasible {G : Type*} [Fintype G] (P : PackingProblem G)
    (sol : PackingSolution G P.numTiles) : Prop :=
  (∀ k, sol.tileLoad k ≤ sol.maxTileLoad) ∧
  (∀ g, sol.dispenserLoad g * (sol.dispenserCount g : ℝ) = P.drugUtil g) ∧
  (∀ g, ∑ k : Fin P.numTiles, boolInd (sol.assign k g) = sol.dispenserCount g) ∧
  (∀ k, 1 ≤ ∑ g : G, boolInd (sol.assign k g) ∧
        ∑ g : G, boolInd (sol.assign k g) ≤ P.dMax) ∧
  (∀ k, ∑ g : G, sol.dispenserLoad g * (boolInd (sol.assign k g) : ℝ) = sol.tileLoad k) ∧
  (∑ k : Fin P.numTiles, ∑ g : G, boolInd (sol.assign k g) ≤ P.numDispensers) ∧
  (∀ g, sol.dispenserCount g ≤ P.maxMovers) ∧
  (∀ g, 0 ≤ sol.dispenserLoad g) ∧
  (∀ k, 0 ≤ sol.tileLoad k) ∧
  0 ≤ sol.maxTileLoad

lemma packingFeasible_def {G : Type*} [Fintype G] (P : PackingProblem G)
    (sol : PackingSolution G P.numTiles) :
    PackingFeasible P sol = (
      (∀ k, sol.tileLoad k ≤ sol.maxTileLoad) ∧
      (∀ g, sol.dispenserLoad g * (sol.dispenserCount g : ℝ) = P.drugUtil g) ∧
      (∀ g, ∑ k : Fin P.numTiles, boolInd (sol.assign k g) = sol.dispenserCount g) ∧
      (∀ k, 1 ≤ ∑ g : G, boolInd (sol.assign k g) ∧
            ∑ g : G, boolInd (sol.assign k g) ≤ P.dMax) ∧
      (∀ k, ∑ g : G, sol.dispenserLoad g * (boolInd (sol.assign k g) : ℝ) = sol.tileLoad k) ∧
      (∑ k : Fin P.numTiles, ∑ g : G, boolInd (sol.assign k g) ≤ P.numDispensers) ∧
      (∀ g, sol.dispenserCount g ≤ P.maxMovers) ∧
      (∀ g, 0 ≤ sol.dispenserLoad g) ∧
      (∀ k, 0 ≤ sol.tileLoad k) ∧
      0 ≤ sol.maxTileLoad) := rfl

namespace PackingFeasible

variable {G : Type*} [Fintype G] {P : PackingProblem G} {sol : PackingSolution G P.numTiles}

/-- Conservation of total load across all dispensing tiles: $\sum_k \mu_k = \sum_g u_g$. -/
theorem sum_tileLoad_eq_sum_demand (h : PackingFeasible P sol) :
    ∑ k : Fin P.numTiles, sol.tileLoad k = ∑ g : G, P.drugUtil g := by
  rcases h with ⟨_, hbilin, hcount, _, hload, _, _, _, _, _⟩
  calc ∑ k : Fin P.numTiles, sol.tileLoad k
      = ∑ k : Fin P.numTiles, ∑ g : G, sol.dispenserLoad g * (boolInd (sol.assign k g) : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ (hload k).symm
    _ = ∑ g : G, ∑ k : Fin P.numTiles, sol.dispenserLoad g * (boolInd (sol.assign k g) : ℝ) :=
          Finset.sum_comm
    _ = ∑ g : G, sol.dispenserLoad g * ∑ k : Fin P.numTiles, (boolInd (sol.assign k g) : ℝ) := by
          refine Finset.sum_congr rfl fun g _ ↦ (Finset.mul_sum ..).symm
    _ = ∑ g : G, sol.dispenserLoad g * (sol.dispenserCount g : ℝ) := by
          refine Finset.sum_congr rfl fun g _ ↦ by
            rw [← Nat.cast_sum, hcount g]
    _ = ∑ g : G, P.drugUtil g :=
          Finset.sum_congr rfl fun g _ ↦ hbilin g

/-- Average-load lower bound: when `0 < numTiles`, the maximum tile load is at least the average
total demand $(\sum_g u_g) / n_{\text{tiles}}$. -/
theorem avg_demand_le_maxTileLoad (h : PackingFeasible P sol) (hpos : 0 < P.numTiles) :
    (∑ g : G, P.drugUtil g) / (P.numTiles : ℝ) ≤ sol.maxTileLoad := by
  have hsum := h.sum_tileLoad_eq_sum_demand
  have hle : ∑ k : Fin P.numTiles, sol.tileLoad k ≤
      ∑ _k : Fin P.numTiles, sol.maxTileLoad :=
    Finset.sum_le_sum fun k _ ↦ h.1 k
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum] at hle
  have hposR : (0 : ℝ) < (P.numTiles : ℝ) := Nat.cast_pos.mpr hpos
  rw [div_le_iff₀ hposR]
  linarith

/-- Any drug with strictly positive demand receives at least one dispenser. -/
theorem dispenserCount_pos_of_demand_pos (h : PackingFeasible P sol) {g : G}
    (hg : 0 < P.drugUtil g) : 0 < sol.dispenserCount g := by
  by_contra h0
  have hz : sol.dispenserCount g = 0 := by omega
  have hbilin := h.2.1 g
  rw [hz, Nat.cast_zero, mul_zero] at hbilin
  linarith

/-- For any drug with strictly positive demand, $\pi_g = u_g / z_g$. -/
theorem dispenserLoad_eq_div_of_demand_pos (h : PackingFeasible P sol) {g : G}
    (hg : 0 < P.drugUtil g) :
    sol.dispenserLoad g = P.drugUtil g / (sol.dispenserCount g : ℝ) := by
  have hz : (sol.dispenserCount g : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (h.dispenserCount_pos_of_demand_pos hg))
  exact eq_div_of_mul_eq hz (h.2.1 g)

/-- Necessary global dispenser-count bounds:
$n_{\text{tiles}} \le \sum_g z_g \le \min(n_{\text{disp}}, n_{\text{tiles}} \cdot d_{\max})$. -/
theorem card_bounds (h : PackingFeasible P sol) :
    P.numTiles ≤ ∑ g : G, sol.dispenserCount g ∧
    ∑ g : G, sol.dispenserCount g ≤ P.numDispensers ∧
    ∑ g : G, sol.dispenserCount g ≤ P.numTiles * P.dMax := by
  rcases h with ⟨_, _, hcount, htile, _, hdmax, _, _, _, _⟩
  have hsum : ∑ g : G, sol.dispenserCount g =
      ∑ k : Fin P.numTiles, ∑ g : G, boolInd (sol.assign k g) := by
    calc ∑ g : G, sol.dispenserCount g
        = ∑ g : G, ∑ k : Fin P.numTiles, boolInd (sol.assign k g) :=
            Finset.sum_congr rfl fun g _ ↦ (hcount g).symm
      _ = ∑ k : Fin P.numTiles, ∑ g : G, boolInd (sol.assign k g) := Finset.sum_comm
  rw [hsum]
  refine ⟨?_, hdmax, ?_⟩
  · calc P.numTiles = ∑ _k : Fin P.numTiles, 1 := by simp
      _ ≤ ∑ k : Fin P.numTiles, ∑ g : G, boolInd (sol.assign k g) :=
            Finset.sum_le_sum fun k _ ↦ (htile k).1
  · calc ∑ k : Fin P.numTiles, ∑ g : G, boolInd (sol.assign k g)
        ≤ ∑ _k : Fin P.numTiles, P.dMax := Finset.sum_le_sum fun k _ ↦ (htile k).2
      _ = P.numTiles * P.dMax := by simp

/-- Monotonicity in total available dispensers: increasing `numDispensers` preserves feasibility of
every Phase-1 packing solution. -/
theorem mono_numDispensers (h : PackingFeasible P sol) {nDisp' : ℕ}
    (hle : P.numDispensers ≤ nDisp') :
    PackingFeasible { P with numDispensers := nDisp' } sol := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨h1, h2, h3, h4, h5, h6.trans hle, h7, h8, h9, h10⟩

end PackingFeasible

/-! ### Section 2: Phase-2 Pairwise Correlation MIQP (Appendix B, Eqs. B.1–B.5) -/

/-- Pairwise drug correlation objective:
$\sum_{k=1}^{n_{\text{tiles}}} \sum_{g \ne g'} o_{g,g'} y_{k,g} y_{k,g'}$. -/
def correlationObj {G : Type*} [Fintype G] [DecidableEq G] {nTiles : ℕ}
    (O : G → G → ℝ) (y : Fin nTiles → G → Bool) : ℝ :=
  ∑ k : Fin nTiles, ∑ g : G, ∑ g' ∈ Finset.univ.erase g,
    O g g' * (boolInd (y k g) : ℝ) * (boolInd (y k g') : ℝ)

lemma correlationObj_def {G : Type*} [Fintype G] [DecidableEq G] {nTiles : ℕ}
    (O : G → G → ℝ) (y : Fin nTiles → G → Bool) :
    correlationObj O y =
      ∑ k : Fin nTiles, ∑ g : G, ∑ g' ∈ Finset.univ.erase g,
        O g g' * (boolInd (y k g) : ℝ) * (boolInd (y k g') : ℝ) := rfl

/-- Feasibility predicate for the Phase-2 pairwise correlation MIQP, fixing dispenser counts
`zHat`, per-dispenser loads `piHat`, tile capacity `dMax`, and enforcing the tile-load bound
`muMaxHat` across all dispensing tiles `k : Fin nTiles`. -/
def CorrelationFeasible {G : Type*} [Fintype G] {nTiles : ℕ}
    (dMax : ℕ) (zHat : G → ℕ) (piHat : G → ℝ) (muMaxHat : ℝ)
    (y : Fin nTiles → G → Bool) : Prop :=
  (∀ g, ∑ k : Fin nTiles, boolInd (y k g) = zHat g) ∧
  (∀ k, 1 ≤ ∑ g : G, boolInd (y k g) ∧ ∑ g : G, boolInd (y k g) ≤ dMax) ∧
  (∀ k, ∑ g : G, piHat g * (boolInd (y k g) : ℝ) ≤ muMaxHat)

lemma correlationFeasible_def {G : Type*} [Fintype G] {nTiles : ℕ}
    (dMax : ℕ) (zHat : G → ℕ) (piHat : G → ℝ) (muMaxHat : ℝ)
    (y : Fin nTiles → G → Bool) :
    CorrelationFeasible dMax zHat piHat muMaxHat y = (
      (∀ g, ∑ k : Fin nTiles, boolInd (y k g) = zHat g) ∧
      (∀ k, 1 ≤ ∑ g : G, boolInd (y k g) ∧ ∑ g : G, boolInd (y k g) ≤ dMax) ∧
      (∀ k, ∑ g : G, piHat g * (boolInd (y k g) : ℝ) ≤ muMaxHat)) := rfl

/-- Every Phase-1 feasible assignment is feasible for Phase-2 correlation optimization with the
fixed parameters `(\hat{z}, \hat{\pi}, \hat{\mu}_{\max})` from Phase 1. -/
theorem PackingFeasible.toCorrelationFeasible {G : Type*} [Fintype G] {P : PackingProblem G}
    {sol : PackingSolution G P.numTiles} (h : PackingFeasible P sol) :
    CorrelationFeasible P.dMax sol.dispenserCount sol.dispenserLoad sol.maxTileLoad sol.assign := by
  rcases h with ⟨hmax, _, hcount, htile, hload, _, _, _, _, _⟩
  refine ⟨hcount, htile, fun k ↦ ?_⟩
  rw [hload k]
  exact hmax k

/-- Any Phase-2 feasible assignment `y'` preserves Phase-1 feasibility with identical dispenser
multiplicities `\hat{z}`, per-dispenser loads `\hat{\pi}`, and maximum tile utilization bound
`\hat{\mu}_{\max}`. -/
theorem CorrelationFeasible.toPackingFeasible {G : Type*} [Fintype G] {P : PackingProblem G}
    {sol : PackingSolution G P.numTiles} (h1 : PackingFeasible P sol)
    {y' : Fin P.numTiles → G → Bool}
    (h2 : CorrelationFeasible P.dMax sol.dispenserCount sol.dispenserLoad sol.maxTileLoad y') :
    PackingFeasible P {
      assign := y'
      dispenserCount := sol.dispenserCount
      dispenserLoad := sol.dispenserLoad
      tileLoad := fun k ↦ ∑ g : G, sol.dispenserLoad g * (boolInd (y' k g) : ℝ)
      maxTileLoad := sol.maxTileLoad
    } := by
  rcases h1 with ⟨_, hbilin, hcount1, _, _, hdmax1, hmov, hpi0, _, hmu0⟩
  rcases h2 with ⟨hcount2, htile2, hload2⟩
  have hdisp : ∑ k : Fin P.numTiles, ∑ g : G, boolInd (y' k g) ≤ P.numDispensers := by
    calc ∑ k : Fin P.numTiles, ∑ g : G, boolInd (y' k g)
        = ∑ g : G, ∑ k : Fin P.numTiles, boolInd (y' k g) := Finset.sum_comm
      _ = ∑ g : G, sol.dispenserCount g := Finset.sum_congr rfl fun g _ ↦ hcount2 g
      _ = ∑ g : G, ∑ k : Fin P.numTiles, boolInd (sol.assign k g) :=
            Finset.sum_congr rfl fun g _ ↦ (hcount1 g).symm
      _ = ∑ k : Fin P.numTiles, ∑ g : G, boolInd (sol.assign k g) := Finset.sum_comm
      _ ≤ P.numDispensers := hdmax1
  refine ⟨hload2, hbilin, hcount2, htile2, fun _ ↦ rfl, hdisp, hmov, hpi0, ?_, hmu0⟩
  intro k
  exact Finset.sum_nonneg fun g _ ↦ mul_nonneg (hpi0 g) (Nat.cast_nonneg _)

/-! ### Section 3: Literal Eq. (B.4) Discrepancy Counterexample and Correlation Witness -/

/-- Phase-2 feasibility variant whose tile-load bound is restricted to tiles
`k < nTiles - nInter`. -/
def CorrelationFeasibleLiteralB4 {G : Type*} [Fintype G] {nTiles : ℕ}
    (nInter dMax : ℕ) (zHat : G → ℕ) (piHat : G → ℝ) (muMaxHat : ℝ)
    (y : Fin nTiles → G → Bool) : Prop :=
  (∀ g, ∑ k : Fin nTiles, boolInd (y k g) = zHat g) ∧
  (∀ k, 1 ≤ ∑ g : G, boolInd (y k g) ∧ ∑ g : G, boolInd (y k g) ≤ dMax) ∧
  (∀ k : Fin nTiles, k.1 < nTiles - nInter →
    ∑ g : G, piHat g * (boolInd (y k g) : ℝ) ≤ muMaxHat)

/-- Discrepancy witness for the truncated tile-load index bound: with `nTiles = 2` dispensing
tiles, `nInter = 1` interface tile, `3` drugs, and Phase-1 optimal maximum tile load
`\hat{\mu}_{\max} = 2`, restricting the cap to `k < nTiles - nInter` leaves tile `k = 1`
unconstrained, allowing a feasible assignment whose load on tile `1` equals `3 > 2`. -/
theorem exists_literalB4_exceeds_hatMaxLoad :
    ∃ (P : PackingProblem (Fin 3)) (sol : PackingSolution (Fin 3) P.numTiles)
      (y' : Fin P.numTiles → Fin 3 → Bool),
      P.numTiles = 2 ∧
      PackingFeasible P sol ∧
      sol.maxTileLoad = 2 ∧
      CorrelationFeasibleLiteralB4 1 P.dMax sol.dispenserCount sol.dispenserLoad
        sol.maxTileLoad y' ∧
      ∃ k : Fin P.numTiles,
        sol.maxTileLoad < ∑ g : Fin 3, sol.dispenserLoad g * (boolInd (y' k g) : ℝ) := by
  let P : PackingProblem (Fin 3) := {
    numTiles := 2
    numDispensers := 3
    dMax := 2
    maxMovers := 2
    drugUtil := ![2, 1, 1]
    drugUtil_nonneg := fun g ↦ by fin_cases g <;> norm_num
  }
  -- Phase 1 puts drug 0 (load 2) on tile 0 and drugs 1, 2 (load 1+1=2) on tile 1.
  let sol : PackingSolution (Fin 3) 2 := {
    assign := fun k g ↦ match k.1, g.1 with
      | 0, 0 => true
      | 1, 1 => true
      | 1, 2 => true
      | _, _ => false
    dispenserCount := ![1, 1, 1]
    dispenserLoad := ![2, 1, 1]
    tileLoad := ![2, 2]
    maxTileLoad := 2
  }
  -- Phase 2 under literal (B.4) with nInter = 1 only checks k < 2 - 1 = 1 (i.e. k = 0).
  -- Putting drug 1 (load 1) on tile 0 and drugs 0, 2 (load 2+1=3) on tile 1 violates muMaxHat = 2.
  let y' : Fin 2 → Fin 3 → Bool := fun k g ↦ match k.1, g.1 with
    | 0, 1 => true
    | 1, 0 => true
    | 1, 2 => true
    | _, _ => false
  refine ⟨P, sol, y', rfl, ?_, rfl, ?_, ⟨1, ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; fin_cases k <;> norm_num [sol]
    · intro g; fin_cases g <;> norm_num [P, sol]
    · intro g; fin_cases g <;> (rw [Fin.sum_univ_two]; decide)
    · intro k; fin_cases k <;> (rw [Fin.sum_univ_three]; decide)
    · intro k; fin_cases k <;> (rw [Fin.sum_univ_three]; norm_num [sol, boolInd])
    · rw [Fin.sum_univ_two]; simp only [Fin.sum_univ_three]; decide
    · intro g; fin_cases g <;> decide
    · intro g; fin_cases g <;> norm_num [sol]
    · intro k; fin_cases k <;> norm_num [sol]
    · norm_num [sol]
  · refine ⟨?_, ?_, ?_⟩
    · intro g; fin_cases g <;> (rw [Fin.sum_univ_two]; decide)
    · intro k; fin_cases k <;> (rw [Fin.sum_univ_three]; decide)
    · intro k hk
      fin_cases k
      · rw [Fin.sum_univ_three]
        norm_num [sol, y', boolInd]
      · simp [P] at hk
  · rw [Fin.sum_univ_three]
    norm_num [sol, y', boolInd]

/-- Non-vacuity and strict correlation-improvement witness on a 4-drug, 2-tile packing instance:
re-packing preserves the optimal Phase-1 maximum tile utilization `2` while strictly increasing
the pairwise correlation objective from `-4` to `4`. -/
theorem exists_packing_correlation_improvement :
    ∃ (P : PackingProblem (Fin 4)) (sol : PackingSolution (Fin 4) P.numTiles)
      (O : Fin 4 → Fin 4 → ℝ) (y' : Fin P.numTiles → Fin 4 → Bool),
      PackingFeasible P sol ∧
      CorrelationFeasible P.dMax sol.dispenserCount sol.dispenserLoad sol.maxTileLoad y' ∧
      correlationObj O sol.assign < correlationObj O y' := by
  let P : PackingProblem (Fin 4) := {
    numTiles := 2
    numDispensers := 4
    dMax := 2
    maxMovers := 2
    drugUtil := fun _ ↦ 1
    drugUtil_nonneg := fun _ ↦ by norm_num
  }
  -- Pair (0,1) and (2,3) have correlation +1; cross-pairs have correlation -1.
  let O : Fin 4 → Fin 4 → ℝ := fun g g' ↦
    if (g.1 < 2 ∧ g'.1 < 2) ∨ (2 ≤ g.1 ∧ 2 ≤ g'.1) then (1 : ℝ) else (-1 : ℝ)
  -- Initial packing groups {0, 2} on tile 0 and {1, 3} on tile 1 (correlation = -4).
  let sol : PackingSolution (Fin 4) 2 := {
    assign := fun k g ↦ (k.1 == 0 && (g.1 == 0 || g.1 == 2)) ||
                        (k.1 == 1 && (g.1 == 1 || g.1 == 3))
    dispenserCount := fun _ ↦ 1
    dispenserLoad := fun _ ↦ 1
    tileLoad := fun _ ↦ 2
    maxTileLoad := 2
  }
  -- Correlation-optimized packing groups {0, 1} on tile 0 and {2, 3} on tile 1 (correlation = +4).
  let y' : Fin 2 → Fin 4 → Bool := fun k g ↦
    (k.1 == 0 && (g.1 == 0 || g.1 == 1)) ||
    (k.1 == 1 && (g.1 == 2 || g.1 == 3))
  refine ⟨P, sol, O, y', ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; norm_num [sol]
    · intro g; norm_num [P, sol]
    · intro g; fin_cases g <;> (rw [Fin.sum_univ_two]; decide)
    · intro k; fin_cases k <;> (rw [Fin.sum_univ_four]; decide)
    · intro k; fin_cases k <;> (rw [Fin.sum_univ_four]; norm_num [sol, boolInd])
    · rw [Fin.sum_univ_two]; simp only [Fin.sum_univ_four]; decide
    · intro g; fin_cases g <;> decide
    · intro g; norm_num [sol]
    · intro k; norm_num [sol]
    · norm_num [sol]
  · refine ⟨?_, ?_, ?_⟩
    · intro g; fin_cases g <;> (rw [Fin.sum_univ_two]; decide)
    · intro k; fin_cases k <;> (rw [Fin.sum_univ_four]; decide)
    · intro k; fin_cases k <;> (rw [Fin.sum_univ_four]; norm_num [sol, y', boolInd])
  · change correlationObj O sol.assign < correlationObj O y'
    simp only [correlationObj, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_two,
      Fin.sum_univ_four]
    norm_num [O, sol, y', boolInd]

end Papers.arxiv_2604_21029
