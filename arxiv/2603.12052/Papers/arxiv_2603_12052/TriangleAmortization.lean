module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rasmussen Lolck, Mikkel Thorup, Shuyi
   Yan, "Pivot based correlation clustering in the presence of good clusters", arXiv:2603.12052,
   https://arxiv.org/abs/2603.12052. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12052.Defs
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pivot Step Amortization and Triangle Table

This file formalizes the single-step uniform pivot distribution, the triangle amortization
table (Figure `tab:costs-and-amortisation`), and Lemmas `lem:cost-ge-alg` and `lem:g-le-opt`
of Section 3 of Lolck, Thorup, and Yan (`arXiv:2603.12052`).
-/

public section

namespace Papers.arxiv_2603_12052

open Finset SimpleGraph
open scoped symmDiff

section PivotStepDefs

variable {V : Type*} [DecidableEq V]

/-- Single-step uniform pivot distribution on a nonempty active vertex set `S`: picks `p ∈ S`
uniformly at random and outputs the closed neighborhood `closedNeighborOn G S p`. -/
noncomputable def pivotStepPMFOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS : S.Nonempty) : PMF (Finset V) :=
  (Cslib.Probability.PMF.uniformOfFinset S hS).map (closedNeighborOn G S)

/-- Work (edge/neighborhood scans) performed when peeling the pivot cluster `C = N_S(p)`:
scanning the closed neighborhood of each vertex in `C`. -/
def pivotStepWorkOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (p : V) : ℕ :=
  ∑ v ∈ closedNeighborOn G S p, closedDegreeOn G S v

/-- Expected algorithm cost `E[ALG_t]` of one uniform pivot step on `S`. -/
noncomputable def expectedPivotAlgCostOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℝ :=
  (#S : ℝ)⁻¹ * ∑ p ∈ S, (stepAlgCostOn G S (closedNeighborOn G S p) : ℝ)

/-- Expected optimal cost decrease `E[OPT_t]` of one uniform pivot step on `S`. -/
noncomputable def expectedPivotOptDecrOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℝ :=
  (#S : ℝ)⁻¹ * ∑ p ∈ S, (stepOptDecrOn G S (closedNeighborOn G S p) : ℝ)

/-- Full-graph expected algorithm cost `E[ALG_t]` of one uniform pivot step. -/
noncomputable def expectedPivotAlgCost (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℝ :=
  expectedPivotAlgCostOn G Finset.univ

/-- Full-graph expected optimal cost decrease `E[OPT_t]` of one uniform pivot step. -/
noncomputable def expectedPivotOptDecr (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℝ :=
  expectedPivotOptDecrOn G Finset.univ

/-- Closed-form sum for `pivotStepWorkOn`. -/
theorem pivotStepWorkOn_eq (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (p : V) :
    pivotStepWorkOn G S p = ∑ v ∈ closedNeighborOn G S p, closedDegreeOn G S v := by
  simp [pivotStepWorkOn]

/-- Closed-form average for `expectedPivotAlgCostOn`. -/
theorem expectedPivotAlgCostOn_eq (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    expectedPivotAlgCostOn G S =
      (#S : ℝ)⁻¹ * ∑ p ∈ S, (stepAlgCostOn G S (closedNeighborOn G S p) : ℝ) := by
  simp [expectedPivotAlgCostOn]

/-- Closed-form average for `expectedPivotOptDecrOn`. -/
theorem expectedPivotOptDecrOn_eq (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    expectedPivotOptDecrOn G S =
      (#S : ℝ)⁻¹ * ∑ p ∈ S, (stepOptDecrOn G S (closedNeighborOn G S p) : ℝ) := by
  simp [expectedPivotOptDecrOn]

/-- `expectedPivotAlgCost` equals `expectedPivotAlgCostOn` on `Finset.univ`. -/
theorem expectedPivotAlgCost_eq_on (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    expectedPivotAlgCost G = expectedPivotAlgCostOn G Finset.univ := by
  simp [expectedPivotAlgCost]

/-- `expectedPivotOptDecr` equals `expectedPivotOptDecrOn` on `Finset.univ`. -/
theorem expectedPivotOptDecr_eq_on (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    expectedPivotOptDecr G = expectedPivotOptDecrOn G Finset.univ := by
  simp [expectedPivotOptDecr]

/-- Support validity for `pivotStepPMFOn`: every sampled cluster is nonempty and contained in
`S`. -/
theorem pivotStepPMFOn_valid (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS : S.Nonempty) (C : Finset V)
    (hC : C ∈ (pivotStepPMFOn G S hS).support) : C.Nonempty ∧ C ⊆ S := by
  rw [pivotStepPMFOn, PMF.mem_support_map_iff] at hC
  obtain ⟨p, hp, rfl⟩ := hC
  rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hp
  exact ⟨closedNeighborOn_nonempty hp, closedNeighborOn_subset⟩

/-- Expectation of any real-valued function under `pivotStepPMFOn` equals the uniform average
over pivots `p ∈ S`. -/
theorem sum_pivotStepPMFOn_mul [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS : S.Nonempty) (f : Finset V → ℝ) :
    (∑ C : Finset V, (pivotStepPMFOn G S hS C).toReal * f C) =
      (#S : ℝ)⁻¹ * ∑ p ∈ S, f (closedNeighborOn G S p) := by
  rw [pivotStepPMFOn, Cslib.Probability.PMF.sum_map_mul]
  calc
    ∑ p : V, ((Cslib.Probability.PMF.uniformOfFinset S hS) p).toReal * f (closedNeighborOn G S p)
        = ∑ p ∈ S, ((Cslib.Probability.PMF.uniformOfFinset S hS) p).toReal *
            f (closedNeighborOn G S p) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun p _ hp ↦ ?_
          rw [Cslib.Probability.PMF.uniformOfFinset_apply]
          simp [hp]
    _ = ∑ p ∈ S, (#S : ℝ)⁻¹ * f (closedNeighborOn G S p) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Cslib.Probability.PMF.uniformOfFinset_apply]
          simp [hp]
    _ = (#S : ℝ)⁻¹ * ∑ p ∈ S, f (closedNeighborOn G S p) := (Finset.mul_sum _ _ _).symm

/-- Predicate asserting that `(u, v, w)` is an ordered bad (`++-`) triangle: three distinct
vertices with exactly two edges among them. -/
@[expose] def isBadTri (G : SimpleGraph V) (u v w : V) : Prop :=
  u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
    ((G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj w u) ∨
     (G.Adj u v ∧ ¬ G.Adj v w ∧ G.Adj w u) ∨
     (¬ G.Adj u v ∧ G.Adj v w ∧ G.Adj w u))

/-- Decidability of `isBadTri`. -/
instance instDecidableIsBadTri (G : SimpleGraph V) [DecidableRel G.Adj] (u v w : V) :
    Decidable (isBadTri G u v w) :=
  inferInstanceAs (Decidable (_ ∧ _))

omit [DecidableEq V] in
/-- Characterization of `isBadTri` in terms of distinctness and adjacency. -/
theorem isBadTri_iff (G : SimpleGraph V) (u v w : V) :
    isBadTri G u v w ↔
      u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
        ((G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj w u) ∨
         (G.Adj u v ∧ ¬ G.Adj v w ∧ G.Adj w u) ∨
         (¬ G.Adj u v ∧ G.Adj v w ∧ G.Adj w u)) :=
  Iff.rfl

/-- Triangle pivot cost `cost(u, v, w)` from Figure `tab:costs-and-amortisation`: equals `3` on
ordered `++-` triangles and `0` otherwise. -/
def triCost (G : SimpleGraph V) [DecidableRel G.Adj] (u v w : V) : ℕ :=
  if isBadTri G u v w then 3 else 0

/-- Triangle optimal-decrease lower bound `opt(u, v, w)` from Figure `tab:costs-and-amortisation`
extended to all ordered triples `(u, v, w) ∈ S^3` (including degenerate pairs `{x, y, y}` from
pivots `p ∈ {x, y}`). -/
def optvOn (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (P : Finpartition S)
    (u v w : V) : ℕ :=
  if u ≠ v ∧ v ≠ w ∧ w ≠ u then
    (if pairDisagree G P v w ∧ (G.Adj u v ∨ G.Adj u w) then 1 else 0) +
    (if pairDisagree G P u w ∧ (G.Adj v u ∨ G.Adj v w) then 1 else 0) +
    (if pairDisagree G P u v ∧ (G.Adj w u ∨ G.Adj w v) then 1 else 0)
  else if u = v ∧ v = w then
    0
  else if u = v then
    if pairDisagree G P u w then 2 else 0
  else
    if pairDisagree G P u v then 2 else 0

/-- Amortized optimal decrease `g(u, v, w)` from Figure `tab:costs-and-amortisation`: equals
`optvOn` except on distinct internal `+--` triangles (where `g = 1` vs `opt = 2`) and distinct
internal `---` triangles (where `g = 3` vs `opt = 0`). -/
def amortGOn (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (P : Finpartition S)
    (u v w : V) : ℕ :=
  if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ P.part u = P.part v ∧ P.part v = P.part w then
    if ¬ G.Adj u v ∧ ¬ G.Adj v w ∧ ¬ G.Adj w u then 3
    else if (G.Adj u v ∧ ¬ G.Adj v w ∧ ¬ G.Adj w u) ∨
            (¬ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj w u) ∨
            (¬ G.Adj u v ∧ ¬ G.Adj v w ∧ G.Adj w u) then 1
    else optvOn G P u v w
  else
    optvOn G P u v w

/-- Evaluation of `triCost` in terms of `isBadTri`. -/
theorem triCost_eq (G : SimpleGraph V) [DecidableRel G.Adj] (u v w : V) :
    triCost G u v w = if isBadTri G u v w then 3 else 0 := by
  simp [triCost]

/-- Evaluation of `optvOn` on three distinct vertices. -/
theorem optvOn_of_distinct (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    optvOn G P u v w =
      (if pairDisagree G P v w ∧ (G.Adj u v ∨ G.Adj u w) then 1 else 0) +
      (if pairDisagree G P u w ∧ (G.Adj v u ∨ G.Adj v w) then 1 else 0) +
      (if pairDisagree G P u v ∧ (G.Adj w u ∨ G.Adj w v) then 1 else 0) := by
  simp [optvOn, huv, hvw, hwu]

/-- Evaluation of `optvOn` on a fully degenerate triple `(u, u, u)`. -/
theorem optvOn_diag (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) (u : V) : optvOn G P u u u = 0 := by
  simp [optvOn]

/-- Evaluation of `optvOn` on `(u, u, w)` with `u ≠ w`. -/
theorem optvOn_of_eq_left (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) {u w : V} (huw : u ≠ w) :
    optvOn G P u u w = if pairDisagree G P u w then 2 else 0 := by
  simp [optvOn, huw]

/-- Evaluation of `optvOn` on `(u, v, v)` with `u ≠ v`. -/
theorem optvOn_of_eq_right (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) {u v : V} (huv : u ≠ v) :
    optvOn G P u v v = if pairDisagree G P u v then 2 else 0 := by
  simp [optvOn, huv]

/-- Evaluation of `optvOn` on `(u, v, u)` with `u ≠ v`. -/
theorem optvOn_of_eq_ends (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) {u v : V} (huv : u ≠ v) :
    optvOn G P u v u = if pairDisagree G P u v then 2 else 0 := by
  simp [optvOn, huv]

/-- Evaluation of `amortGOn` on three distinct vertices in the same cluster. -/
theorem amortGOn_of_same_part (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hp1 : P.part u = P.part v) (hp2 : P.part v = P.part w) :
    amortGOn G P u v w =
      if ¬ G.Adj u v ∧ ¬ G.Adj v w ∧ ¬ G.Adj w u then 3
      else if (G.Adj u v ∧ ¬ G.Adj v w ∧ ¬ G.Adj w u) ∨
              (¬ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj w u) ∨
              (¬ G.Adj u v ∧ ¬ G.Adj v w ∧ G.Adj w u) then 1
      else optvOn G P u v w := by
  simp [amortGOn, huv, hvw, hwu, hp1, hp2]

/-- Evaluation of `amortGOn` when the vertices do not form a distinct same-cluster triple. -/
theorem amortGOn_of_not_same_part (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) {u v w : V}
    (h : ¬ (u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ P.part u = P.part v ∧ P.part v = P.part w)) :
    amortGOn G P u v w = optvOn G P u v w := by
  simp [amortGOn, h]

/-- `triCost` is always at most `3`. -/
theorem triCost_le_three (G : SimpleGraph V) [DecidableRel G.Adj] (u v w : V) :
    triCost G u v w ≤ if u ≠ v ∧ v ≠ w ∧ w ≠ u then 3 else 0 := by
  by_cases h : u ≠ v ∧ v ≠ w ∧ w ≠ u
  · by_cases hb : isBadTri G u v w <;> simp [triCost, h, hb]
  · have hnb : ¬ isBadTri G u v w := fun hb ↦ h ⟨hb.1, hb.2.1, hb.2.2.1⟩
    simp [triCost, h, hnb]

end PivotStepDefs

section TriangleCountingLemmas

variable {V : Type*}

/-- Symmetry of `isBadTri` under swapping `v` and `w`. -/
theorem isBadTri_swap_vw (G : SimpleGraph V) (u v w : V) :
    isBadTri G u v w ↔ isBadTri G u w v := by
  simp only [isBadTri]
  constructor
  · rintro ⟨huv, hvw, hwu, h⟩
    refine ⟨hwu.symm, hvw.symm, huv.symm, ?_⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inr ⟨fun ha ↦ h3 ha.symm, h2.symm, h1.symm⟩)
    · exact Or.inr (Or.inl ⟨h3.symm, fun ha ↦ h2 ha.symm, h1.symm⟩)
    · exact Or.inl ⟨h3.symm, h2.symm, fun ha ↦ h1 ha.symm⟩
  · rintro ⟨huw, hwv, hvu, h⟩
    refine ⟨hvu.symm, hwv.symm, huw.symm, ?_⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inr ⟨fun ha ↦ h3 ha.symm, h2.symm, h1.symm⟩)
    · exact Or.inr (Or.inl ⟨h3.symm, fun ha ↦ h2 ha.symm, h1.symm⟩)
    · exact Or.inl ⟨h3.symm, h2.symm, fun ha ↦ h1 ha.symm⟩

/-- Symmetry of `isBadTri` under cyclic permutation `(u, v, w) ↦ (v, w, u)`. -/
theorem isBadTri_rot (G : SimpleGraph V) (u v w : V) :
    isBadTri G u v w ↔ isBadTri G v w u := by
  simp only [isBadTri]
  tauto

variable [DecidableEq V]

/-- Symmetry of `optvOn` under swapping `v` and `w`. -/
theorem optvOn_swap_vw (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) (u v w : V) :
    optvOn G P u v w = optvOn G P u w v := by
  unfold optvOn
  by_cases hd : u ≠ v ∧ v ≠ w ∧ w ≠ u
  · have hd' : u ≠ w ∧ w ≠ v ∧ v ≠ u := ⟨hd.2.2.symm, hd.2.1.symm, hd.1.symm⟩
    have hL : (if u ≠ v ∧ v ≠ w ∧ w ≠ u then
        (if pairDisagree G P v w ∧ (G.Adj u v ∨ G.Adj u w) then 1 else 0) +
        (if pairDisagree G P u w ∧ (G.Adj v u ∨ G.Adj v w) then 1 else 0) +
        (if pairDisagree G P u v ∧ (G.Adj w u ∨ G.Adj w v) then 1 else 0)
      else if u = v ∧ v = w then 0
      else if u = v then if pairDisagree G P u w then 2 else 0
      else if pairDisagree G P u v then 2 else 0) =
      (if pairDisagree G P v w ∧ (G.Adj u v ∨ G.Adj u w) then 1 else 0) +
      (if pairDisagree G P u w ∧ (G.Adj v u ∨ G.Adj v w) then 1 else 0) +
      (if pairDisagree G P u v ∧ (G.Adj w u ∨ G.Adj w v) then 1 else 0) := by simp [hd]
    have hR : (if u ≠ w ∧ w ≠ v ∧ v ≠ u then
        (if pairDisagree G P w v ∧ (G.Adj u w ∨ G.Adj u v) then 1 else 0) +
        (if pairDisagree G P u v ∧ (G.Adj w u ∨ G.Adj w v) then 1 else 0) +
        (if pairDisagree G P u w ∧ (G.Adj v u ∨ G.Adj v w) then 1 else 0)
      else if u = w ∧ w = v then 0
      else if u = w then if pairDisagree G P u v then 2 else 0
      else if pairDisagree G P u w then 2 else 0) =
      (if pairDisagree G P w v ∧ (G.Adj u w ∨ G.Adj u v) then 1 else 0) +
      (if pairDisagree G P u v ∧ (G.Adj w u ∨ G.Adj w v) then 1 else 0) +
      (if pairDisagree G P u w ∧ (G.Adj v u ∨ G.Adj v w) then 1 else 0) := by simp [hd']
    rw [hL, hR]
    have h1 : (pairDisagree G P v w ∧ (G.Adj u v ∨ G.Adj u w)) ↔
        (pairDisagree G P w v ∧ (G.Adj u w ∨ G.Adj u v)) :=
      ⟨fun ⟨hp, ha⟩ ↦ ⟨pairDisagree_symm hp, ha.symm⟩,
       fun ⟨hp, ha⟩ ↦ ⟨pairDisagree_symm hp, ha.symm⟩⟩
    have heq1 : (if pairDisagree G P v w ∧ (G.Adj u v ∨ G.Adj u w) then 1 else 0) =
        (if pairDisagree G P w v ∧ (G.Adj u w ∨ G.Adj u v) then 1 else 0) :=
      if_congr h1 rfl rfl
    omega
  · by_cases huv : u = v
    · subst huv; by_cases huw : u = w <;> simp [huw]
    · by_cases huw : u = w
      · subst huw; simp [huv]
      · have hvw : v = w := by tauto
        subst hvw; simp [huv]

/-- Symmetry of `optvOn` under cyclic rotation `(u, v, w) ↦ (v, w, u)`. -/
theorem optvOn_rot (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) (u v w : V) :
    optvOn G P u v w = optvOn G P v w u := by
  by_cases hd : u ≠ v ∧ v ≠ w ∧ w ≠ u
  · obtain ⟨huv, hvw, hwu⟩ := hd
    rw [optvOn_of_distinct G P huv hvw hwu, optvOn_of_distinct G P hvw hwu huv]
    have heq2 : (if pairDisagree G P u w ∧ (G.Adj v u ∨ G.Adj v w) then 1 else 0) =
        (if pairDisagree G P w u ∧ (G.Adj v w ∨ G.Adj v u) then 1 else 0) :=
      if_congr ⟨fun ⟨hp, ha⟩ ↦ ⟨pairDisagree_symm hp, ha.symm⟩,
        fun ⟨hp, ha⟩ ↦ ⟨pairDisagree_symm hp, ha.symm⟩⟩ rfl rfl
    have heq3 : (if pairDisagree G P u v ∧ (G.Adj w u ∨ G.Adj w v) then 1 else 0) =
        (if pairDisagree G P v u ∧ (G.Adj w v ∨ G.Adj w u) then 1 else 0) :=
      if_congr ⟨fun ⟨hp, ha⟩ ↦ ⟨pairDisagree_symm hp, ha.symm⟩,
        fun ⟨hp, ha⟩ ↦ ⟨pairDisagree_symm hp, ha.symm⟩⟩ rfl rfl
    have heq1 : (if pairDisagree G P v w ∧ (G.Adj u v ∨ G.Adj u w) then 1 else 0) =
        (if pairDisagree G P v w ∧ (G.Adj u v ∨ G.Adj u w) then 1 else 0) := rfl
    omega
  · by_cases huv : u = v
    · subst huv
      by_cases huw : u = w
      · subst huw; rfl
      · rw [optvOn_of_eq_left G P huw, optvOn_of_eq_ends G P huw]
    · by_cases hvw : v = w
      · subst hvw
        rw [optvOn_of_eq_right G P huv, optvOn_of_eq_left G P (Ne.symm huv)]
        exact if_congr ⟨pairDisagree_symm, pairDisagree_symm⟩ rfl rfl
      · have hwu : w = u := by tauto
        subst hwu
        rw [optvOn_of_eq_ends G P huv, optvOn_of_eq_right G P (Ne.symm huv)]
        exact if_congr ⟨pairDisagree_symm, pairDisagree_symm⟩ rfl rfl

/-- Symmetry of `amortGOn` under swapping `v` and `w`. -/
theorem amortGOn_swap_vw (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) (u v w : V) :
    amortGOn G P u v w = amortGOn G P u w v := by
  by_cases hc : u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ P.part u = P.part v ∧ P.part v = P.part w
  · obtain ⟨huv, hvw, hwu, hp1, hp2⟩ := hc
    have hc' : u ≠ w ∧ w ≠ v ∧ v ≠ u ∧ P.part u = P.part w ∧ P.part w = P.part v :=
      ⟨hwu.symm, hvw.symm, huv.symm, hp1.trans hp2, hp2.symm⟩
    rw [amortGOn_of_same_part G P huv hvw hwu hp1 hp2,
        amortGOn_of_same_part G P hc'.1 hc'.2.1 hc'.2.2.1 hc'.2.2.2.1 hc'.2.2.2.2]
    have hmmm : (¬ G.Adj u v ∧ ¬ G.Adj v w ∧ ¬ G.Adj w u) ↔
        (¬ G.Adj u w ∧ ¬ G.Adj w v ∧ ¬ G.Adj v u) :=
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun h ↦ h3 h.symm, fun h ↦ h2 h.symm, fun h ↦ h1 h.symm⟩,
       fun ⟨h1, h2, h3⟩ ↦ ⟨fun h ↦ h3 h.symm, fun h ↦ h2 h.symm, fun h ↦ h1 h.symm⟩⟩
    have hpmm : ((G.Adj u v ∧ ¬ G.Adj v w ∧ ¬ G.Adj w u) ∨
        (¬ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj w u) ∨
        (¬ G.Adj u v ∧ ¬ G.Adj v w ∧ G.Adj w u)) ↔
        ((G.Adj u w ∧ ¬ G.Adj w v ∧ ¬ G.Adj v u) ∨
        (¬ G.Adj u w ∧ G.Adj w v ∧ ¬ G.Adj v u) ∨
        (¬ G.Adj u w ∧ ¬ G.Adj w v ∧ G.Adj v u)) := by
      constructor <;> rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inr ⟨fun h ↦ h3 h.symm, fun h ↦ h2 h.symm, h1.symm⟩)
      · exact Or.inr (Or.inl ⟨fun h ↦ h3 h.symm, h2.symm, fun h ↦ h1 h.symm⟩)
      · exact Or.inl ⟨h3.symm, fun h ↦ h2 h.symm, fun h ↦ h1 h.symm⟩
      · exact Or.inr (Or.inr ⟨fun h ↦ h3 h.symm, fun h ↦ h2 h.symm, h1.symm⟩)
      · exact Or.inr (Or.inl ⟨fun h ↦ h3 h.symm, h2.symm, fun h ↦ h1 h.symm⟩)
      · exact Or.inl ⟨h3.symm, fun h ↦ h2 h.symm, fun h ↦ h1 h.symm⟩
    exact if_congr hmmm rfl (if_congr hpmm rfl (optvOn_swap_vw G P u v w))
  · have hc' : ¬ (u ≠ w ∧ w ≠ v ∧ v ≠ u ∧ P.part u = P.part w ∧ P.part w = P.part v) := by
      rintro ⟨h1, h2, h3, h4, h5⟩
      exact hc ⟨h3.symm, h2.symm, h1.symm, h4.trans h5, h5.symm⟩
    rw [amortGOn_of_not_same_part G P hc, amortGOn_of_not_same_part G P hc']
    exact optvOn_swap_vw G P u v w

/-- Symmetry of `amortGOn` under cyclic rotation `(u, v, w) ↦ (v, w, u)`. -/
theorem amortGOn_rot (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) (u v w : V) :
    amortGOn G P u v w = amortGOn G P v w u := by
  by_cases hc : u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ P.part u = P.part v ∧ P.part v = P.part w
  · obtain ⟨huv, hvw, hwu, hp1, hp2⟩ := hc
    have hc' : v ≠ w ∧ w ≠ u ∧ u ≠ v ∧ P.part v = P.part w ∧ P.part w = P.part u :=
      ⟨hvw, hwu, huv, hp2, (hp1.trans hp2).symm⟩
    rw [amortGOn_of_same_part G P huv hvw hwu hp1 hp2,
        amortGOn_of_same_part G P hc'.1 hc'.2.1 hc'.2.2.1 hc'.2.2.2.1 hc'.2.2.2.2]
    have hmmm : (¬ G.Adj u v ∧ ¬ G.Adj v w ∧ ¬ G.Adj w u) ↔
        (¬ G.Adj v w ∧ ¬ G.Adj w u ∧ ¬ G.Adj u v) :=
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h1, h2⟩⟩
    have hpmm : ((G.Adj u v ∧ ¬ G.Adj v w ∧ ¬ G.Adj w u) ∨
        (¬ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj w u) ∨
        (¬ G.Adj u v ∧ ¬ G.Adj v w ∧ G.Adj w u)) ↔
        ((G.Adj v w ∧ ¬ G.Adj w u ∧ ¬ G.Adj u v) ∨
        (¬ G.Adj v w ∧ G.Adj w u ∧ ¬ G.Adj u v) ∨
        (¬ G.Adj v w ∧ ¬ G.Adj w u ∧ G.Adj u v)) := by
      constructor <;> rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inr ⟨h2, h3, h1⟩)
      · exact Or.inl ⟨h2, h3, h1⟩
      · exact Or.inr (Or.inl ⟨h2, h3, h1⟩)
      · exact Or.inr (Or.inl ⟨h3, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h3, h1, h2⟩)
      · exact Or.inl ⟨h3, h1, h2⟩
    exact if_congr hmmm rfl (if_congr hpmm rfl (optvOn_rot G P u v w))
  · have hc' : ¬ (v ≠ w ∧ w ≠ u ∧ u ≠ v ∧ P.part v = P.part w ∧ P.part w = P.part u) := by
      rintro ⟨h1, h2, h3, h4, h5⟩
      exact hc ⟨h3, h1, h2, (h4.trans h5).symm, h4⟩
    rw [amortGOn_of_not_same_part G P hc, amortGOn_of_not_same_part G P hc']
    exact optvOn_rot G P u v w

/-- **Exact identity for Lemma `lem:cost-ge-alg`**:
`∑ u, v, w ∈ S, triCost G u v w = 6 * ∑ p ∈ S, stepAlgCostOn G S (N_S(p))`. -/
theorem sum_triCost_eq_six_mul_sum_stepAlgCostOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, triCost G u v w =
      6 * ∑ p ∈ S, stepAlgCostOn G S (closedNeighborOn G S p) := by
  have hL : ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, triCost G u v w =
      3 * ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, if isBadTri G u v w then 1 else 0 := by
    simp only [triCost, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs <;> ring
  rw [hL]
  have hstep : ∀ p ∈ S, 2 * stepAlgCostOn G S (closedNeighborOn G S p) =
      (∑ v ∈ S, ∑ w ∈ S, if p ≠ v ∧ v ≠ w ∧ w ≠ p ∧
          G.Adj p v ∧ G.Adj p w ∧ ¬ G.Adj v w then 1 else 0) +
      2 * ∑ v ∈ S, ∑ w ∈ S, if p ≠ v ∧ v ≠ w ∧ w ≠ p ∧
          G.Adj p v ∧ ¬ G.Adj p w ∧ G.Adj v w then 1 else 0 := by
    intro p hp
    rw [two_mul_stepAlgCostOn G closedNeighborOn_subset]
    congr 1
    · calc
        ∑ v ∈ closedNeighborOn G S p,
            #(closedNeighborOn G S p \ closedNeighborOn G S v)
            = ∑ v ∈ closedNeighborOn G S p, ∑ w ∈ closedNeighborOn G S p,
                if w ∉ closedNeighborOn G S v then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1; ext w; simp
        _ = ∑ v ∈ S, ∑ w ∈ S, if p ≠ v ∧ v ≠ w ∧ w ≠ p ∧
              G.Adj p v ∧ G.Adj p w ∧ ¬ G.Adj v w then 1 else 0 := by
              have h1 : ∀ v ∈ S,
                  (if v ∈ closedNeighborOn G S p then
                    ∑ w ∈ closedNeighborOn G S p, if w ∉ closedNeighborOn G S v then 1 else 0
                  else 0) =
                  ∑ w ∈ S, if p ≠ v ∧ v ≠ w ∧ w ≠ p ∧
                    G.Adj p v ∧ G.Adj p w ∧ ¬ G.Adj v w then 1 else 0 := by
                intro v hv
                split_ifs with hvp
                · have hfil : S.filter (fun w ↦ w ∈ closedNeighborOn G S p) =
                      closedNeighborOn G S p := by
                    ext w; simp only [Finset.mem_filter, and_iff_right_iff_imp]
                    exact fun hw ↦ closedNeighborOn_subset hw
                  rw [← hfil, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun w hw ↦ ?_
                  simp only [mem_closedNeighborOn, hv, hw, true_and] at hvp ⊢
                  by_cases hcond : (w = p ∨ G.Adj p w) ∧ ¬ (w = v ∨ G.Adj v w)
                  · have hpv : p ≠ v := by
                      rintro rfl
                      exact hcond.2 (Or.inr (hcond.1.resolve_left (fun h ↦ hcond.2 (Or.inl h))))
                    have hvw : v ≠ w := fun h ↦ hcond.2 (Or.inl h.symm)
                    have hwp : w ≠ p := by
                      rintro rfl
                      exact hcond.2 (hvp.imp Eq.symm SimpleGraph.Adj.symm)
                    have hapv : G.Adj p v := hvp.resolve_left hpv.symm
                    have hapw : G.Adj p w := hcond.1.resolve_left hwp
                    have hnvw : ¬ G.Adj v w := fun h ↦ hcond.2 (Or.inr h)
                    simp [hpv, hvw, hvw.symm, hwp, hapv, hapw, hnvw]
                  · have hneg : ¬ (p ≠ v ∧ v ≠ w ∧ w ≠ p ∧
                        G.Adj p v ∧ G.Adj p w ∧ ¬ G.Adj v w) := by
                      rintro ⟨_, hvw, _, _, hapw, hnvw⟩
                      exact hcond ⟨Or.inr hapw, fun h ↦ h.elim (fun he ↦ hvw he.symm) hnvw⟩
                    by_cases h1 : w = p ∨ G.Adj p w <;> by_cases h2 : w = v ∨ G.Adj v w <;>
                      simp_all
                · symm
                  refine Finset.sum_eq_zero fun w _ ↦ ?_
                  have hneg : ¬ (p ≠ v ∧ v ≠ w ∧ w ≠ p ∧
                      G.Adj p v ∧ G.Adj p w ∧ ¬ G.Adj v w) := by
                    rintro ⟨_, _, _, hapv, _, _⟩
                    exact hvp (mem_closedNeighborOn.mpr ⟨hv, Or.inr hapv⟩)
                  simp [hneg]
              have hfil : S.filter (fun v ↦ v ∈ closedNeighborOn G S p) =
                  closedNeighborOn G S p := by
                ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]
                exact fun hv ↦ closedNeighborOn_subset hv
              calc
                ∑ v ∈ closedNeighborOn G S p,
                    ∑ w ∈ closedNeighborOn G S p,
                      (if w ∉ closedNeighborOn G S v then (1 : ℕ) else 0)
                    = ∑ v ∈ S.filter (fun v ↦ v ∈ closedNeighborOn G S p),
                        ∑ w ∈ closedNeighborOn G S p,
                          (if w ∉ closedNeighborOn G S v then (1 : ℕ) else 0) :=
                      Finset.sum_congr hfil.symm fun _ _ ↦ rfl
                _ = ∑ v ∈ S, if v ∈ closedNeighborOn G S p then
                        ∑ w ∈ closedNeighborOn G S p,
                          (if w ∉ closedNeighborOn G S v then (1 : ℕ) else 0)
                      else 0 := Finset.sum_filter _ _
                _ = ∑ v ∈ S, ∑ w ∈ S, if p ≠ v ∧ v ≠ w ∧ w ≠ p ∧
                      G.Adj p v ∧ G.Adj p w ∧ ¬ G.Adj v w then (1 : ℕ) else 0 :=
                    Finset.sum_congr rfl h1
    · congr 1
      calc
        ∑ v ∈ closedNeighborOn G S p,
            #(closedNeighborOn G S v \ closedNeighborOn G S p)
            = ∑ v ∈ closedNeighborOn G S p, ∑ w ∈ S,
                if w ∈ closedNeighborOn G S v ∧ w ∉ closedNeighborOn G S p then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1; ext w
              simp only [Finset.mem_sdiff, Finset.mem_filter]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨closedNeighborOn_subset h1, h1, h2⟩,
                fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
        _ = ∑ v ∈ S, ∑ w ∈ S, if p ≠ v ∧ v ≠ w ∧ w ≠ p ∧
              G.Adj p v ∧ ¬ G.Adj p w ∧ G.Adj v w then 1 else 0 := by
              have hfil : S.filter (fun v ↦ v ∈ closedNeighborOn G S p) =
                  closedNeighborOn G S p := by
                ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]
                exact fun hv ↦ closedNeighborOn_subset hv
              rw [← hfil, Finset.sum_filter]
              refine Finset.sum_congr rfl fun v hv ↦ ?_
              split_ifs with hvp
              · refine Finset.sum_congr rfl fun w hw ↦ ?_
                simp only [mem_closedNeighborOn, hv, hw, true_and] at hvp ⊢
                by_cases hcond : (w = v ∨ G.Adj v w) ∧ ¬ (w = p ∨ G.Adj p w)
                · have hwp : w ≠ p := fun h ↦ hcond.2 (Or.inl h)
                  have hnapw : ¬ G.Adj p w := fun h ↦ hcond.2 (Or.inr h)
                  have hpv : p ≠ v := by
                    rintro rfl
                    exact hcond.2 hcond.1
                  have hapv : G.Adj p v := hvp.resolve_left hpv.symm
                  have hvw : v ≠ w := by
                    rintro rfl
                    exact hcond.2 hvp
                  have havw : G.Adj v w := hcond.1.resolve_left hvw.symm
                  simp [hpv, hvw, hwp, hapv, hnapw, havw]
                · have hneg : ¬ (p ≠ v ∧ v ≠ w ∧ w ≠ p ∧
                      G.Adj p v ∧ ¬ G.Adj p w ∧ G.Adj v w) := by
                    rintro ⟨_, _, hwp, _, hnapw, havw⟩
                    exact hcond ⟨Or.inr havw, fun h ↦ h.elim hwp hnapw⟩
                  by_cases h1 : w = v ∨ G.Adj v w <;> by_cases h2 : w = p ∨ G.Adj p w <;>
                    simp_all
              · symm
                refine Finset.sum_eq_zero fun w _ ↦ ?_
                have hneg : ¬ (p ≠ v ∧ v ≠ w ∧ w ≠ p ∧
                    G.Adj p v ∧ ¬ G.Adj p w ∧ G.Adj v w) := by
                  rintro ⟨_, _, _, hapv, _, _⟩
                  exact hvp (mem_closedNeighborOn.mpr ⟨hv, Or.inr hapv⟩)
                simp [hneg]
  have hsum_step : 2 * ∑ p ∈ S, stepAlgCostOn G S (closedNeighborOn G S p) =
      (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ G.Adj u v ∧ G.Adj u w ∧ ¬ G.Adj v w then 1 else 0) +
      2 * (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ G.Adj u v ∧ ¬ G.Adj u w ∧ G.Adj v w then 1 else 0) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsymm_tri :
      (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ G.Adj u v ∧ ¬ G.Adj u w ∧ G.Adj v w then 1 else 0) =
      (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ G.Adj u v ∧ G.Adj u w ∧ ¬ G.Adj v w then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun w _ ↦ ?_
    refine if_congr ?_ rfl rfl
    simp only [G.adj_comm]; tauto
  have hbad_split :
      (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, if isBadTri G u v w then 1 else 0) =
      3 * (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ G.Adj u v ∧ G.Adj u w ∧ ¬ G.Adj v w then 1 else 0) := by
    have hsplit_pt : ∀ u v w : V,
        (if isBadTri G u v w then (1 : ℕ) else 0) =
        (if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj w u then 1 else 0) +
        (if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ G.Adj u v ∧ ¬ G.Adj v w ∧ G.Adj w u then 1 else 0) +
        (if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ ¬ G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then 1 else 0) := by
      intro u v w
      unfold isBadTri
      by_cases h1 : u ≠ v <;> by_cases h2 : v ≠ w <;> by_cases h3 : w ≠ u <;>
        by_cases e1 : G.Adj u v <;> by_cases e2 : G.Adj v w <;> by_cases e3 : G.Adj w u <;>
        simp [h1, h2, h3, e1, e2, e3]
    simp_rw [hsplit_pt, Finset.sum_add_distrib]
    have hA : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj w u then 1 else 0) =
      (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ G.Adj u v ∧ G.Adj u w ∧ ¬ G.Adj v w then 1 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦
        Finset.sum_congr rfl fun w _ ↦ if_congr (by simp only [G.adj_comm]; tauto) rfl rfl
    have hB : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ G.Adj u v ∧ ¬ G.Adj v w ∧ G.Adj w u then 1 else 0) =
      (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ G.Adj u v ∧ G.Adj u w ∧ ¬ G.Adj v w then 1 else 0) := by
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
        Finset.sum_congr rfl fun w _ ↦ if_congr (by simp only [G.adj_comm]; tauto) rfl rfl
    have hC : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ ¬ G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then (1 : ℕ) else 0) =
      (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ G.Adj u v ∧ G.Adj u w ∧ ¬ G.Adj v w then (1 : ℕ) else 0) := by
      calc
        ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
            (if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ ¬ G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then (1 : ℕ) else 0)
            = ∑ u ∈ S, ∑ w ∈ S, ∑ v ∈ S,
                (if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ ¬ G.Adj u v ∧ G.Adj v w ∧ G.Adj w u
                  then (1 : ℕ) else 0) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S,
              (if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ ¬ G.Adj u v ∧ G.Adj v w ∧ G.Adj w u
                then (1 : ℕ) else 0) :=
            Finset.sum_comm
        _ = ∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S,
              (if w ≠ u ∧ u ≠ v ∧ v ≠ w ∧ G.Adj w u ∧ G.Adj w v ∧ ¬ G.Adj u v
                then (1 : ℕ) else 0) := by
            refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦
              Finset.sum_congr rfl fun v _ ↦
                if_congr (by rw [G.adj_comm w v]; tauto) rfl rfl
    rw [hA, hB, hC]
    ring
  omega

/-- **Lemma `lem:cost-ge-alg` (L346, citing [ACN08])**:
`(1 / (6 |S|)) ∑_{u, v, w ∈ S} cost(u, v, w) ≥ E[ALG_t]` (in fact equality). -/
theorem cost_ge_alg_on (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (6 * (#S : ℝ))⁻¹ * (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (triCost G u v w : ℝ)) ≥
      expectedPivotAlgCostOn G S := by
  have heq : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (triCost G u v w : ℝ)) =
      6 * ∑ p ∈ S, (stepAlgCostOn G S (closedNeighborOn G S p) : ℝ) := by
    exact_mod_cast sum_triCost_eq_six_mul_sum_stepAlgCostOn G S
  unfold expectedPivotAlgCostOn
  rw [heq]
  by_cases hS : (#S : ℝ) = 0
  · simp [hS]
  · have h6 : (6 * (#S : ℝ))⁻¹ * (6 * ∑ p ∈ S, (stepAlgCostOn G S (closedNeighborOn G S p) : ℝ)) =
        (#S : ℝ)⁻¹ * ∑ p ∈ S, (stepAlgCostOn G S (closedNeighborOn G S p) : ℝ) := by
      field_simp
    exact le_of_eq h6.symm

/-- Full-graph version of **Lemma `lem:cost-ge-alg` (L346)**. -/
theorem cost_ge_alg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    (6 * (Fintype.card V : ℝ))⁻¹ * (∑ u : V, ∑ v : V, ∑ w : V, (triCost G u v w : ℝ)) ≥
      expectedPivotAlgCost G := by
  simpa [expectedPivotAlgCost, Finset.card_univ] using cost_ge_alg_on G Finset.univ

/-- Exact identity relating `∑ optvOn` over all triples `(u, v, w) ∈ S^3` to the fixed-partition
cost decrease summed over pivots `p ∈ S`. -/
theorem sum_optvOn_eq_six_mul_fixed_decr (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, optvOn G P u v w =
      6 * ∑ p ∈ S,
        (clusteringCostOn G S P -
          clusteringCostOn G (S \ closedNeighborOn G S p)
            (P.restrict (sdiff_subset : S \ closedNeighborOn G S p ⊆ S))) := by
  have hdecr_two : ∀ p ∈ S,
      2 * (clusteringCostOn G S P -
        clusteringCostOn G (S \ closedNeighborOn G S p)
          (P.restrict (sdiff_subset : S \ closedNeighborOn G S p ⊆ S))) =
      ∑ a ∈ S, ∑ b ∈ S,
        if pairDisagree G P a b ∧
            (a ∈ closedNeighborOn G S p ∨ b ∈ closedNeighborOn G S p) then 1 else 0 := by
    intro p _
    have hle := clusteringCostOn_restrict_le G P
      (sdiff_subset : S \ closedNeighborOn G S p ⊆ S)
    have h1 := two_mul_clusteringCostOn G S P
    have h2 := two_mul_clusteringCostOn G (S \ closedNeighborOn G S p)
      (P.restrict (sdiff_subset : S \ closedNeighborOn G S p ⊆ S))
    have hsub := orderedDisagreeCostOn_sub_restrict G P
      (sdiff_subset : S \ closedNeighborOn G S p ⊆ S)
    have hss : S \ (S \ closedNeighborOn G S p) = closedNeighborOn G S p := by
      ext x
      simp only [Finset.mem_sdiff]
      exact ⟨fun ⟨hxS, hnot⟩ ↦ by by_contra h; exact hnot ⟨hxS, h⟩,
        fun hx ↦ ⟨closedNeighborOn_subset hx, fun h ↦ h.2 hx⟩⟩
    rw [hss] at hsub
    have hR : (∑ a ∈ closedNeighborOn G S p, #{b ∈ S | pairDisagree G P a b}) +
        (∑ a ∈ S \ closedNeighborOn G S p, #{b ∈ closedNeighborOn G S p | pairDisagree G P a b}) =
        ∑ a ∈ S, ∑ b ∈ S,
          if pairDisagree G P a b ∧
              (a ∈ closedNeighborOn G S p ∨ b ∈ closedNeighborOn G S p) then 1 else 0 := by
      have hpart : ∑ a ∈ S, ∑ b ∈ S,
            (if pairDisagree G P a b ∧
              (a ∈ closedNeighborOn G S p ∨ b ∈ closedNeighborOn G S p) then 1 else 0) =
          (∑ a ∈ closedNeighborOn G S p, ∑ b ∈ S,
            if pairDisagree G P a b then 1 else 0) +
          (∑ a ∈ S \ closedNeighborOn G S p, ∑ b ∈ S,
            if pairDisagree G P a b ∧ b ∈ closedNeighborOn G S p then 1 else 0) := by
        rw [← Finset.sum_sdiff (closedNeighborOn_subset : closedNeighborOn G S p ⊆ S), add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp [ha]
        · refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          have hna : a ∉ closedNeighborOn G S p := (Finset.mem_sdiff.mp ha).2
          simp [hna]
      rw [hpart]
      congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_boole, Nat.cast_id]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext b
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hbN, hd⟩ ↦ ⟨closedNeighborOn_subset hbN, hd, hbN⟩,
          fun ⟨_, hd, hbN⟩ ↦ ⟨hbN, hd⟩⟩
    omega
  have hRHS : 6 * ∑ p ∈ S,
        (clusteringCostOn G S P -
          clusteringCostOn G (S \ closedNeighborOn G S p)
            (P.restrict (sdiff_subset : S \ closedNeighborOn G S p ⊆ S))) =
      3 * ∑ p ∈ S, ∑ a ∈ S, ∑ b ∈ S,
        if pairDisagree G P a b ∧
            (a ∈ closedNeighborOn G S p ∨ b ∈ closedNeighborOn G S p) then 1 else 0 := by
    calc
      6 * ∑ p ∈ S, (clusteringCostOn G S P -
            clusteringCostOn G (S \ closedNeighborOn G S p)
              (P.restrict (sdiff_subset : S \ closedNeighborOn G S p ⊆ S)))
          = 3 * ∑ p ∈ S, 2 * (clusteringCostOn G S P -
            clusteringCostOn G (S \ closedNeighborOn G S p)
              (P.restrict (sdiff_subset : S \ closedNeighborOn G S p ⊆ S))) := by
            rw [← Finset.mul_sum]; ring
      _ = 3 * ∑ p ∈ S, ∑ a ∈ S, ∑ b ∈ S,
            if pairDisagree G P a b ∧
              (a ∈ closedNeighborOn G S p ∨ b ∈ closedNeighborOn G S p) then 1 else 0 := by
            congr 1
            exact Finset.sum_congr rfl hdecr_two
  rw [hRHS]
  have hsplit_RHS :
      ∑ p ∈ S, ∑ a ∈ S, ∑ b ∈ S,
        (if pairDisagree G P a b ∧
          (a ∈ closedNeighborOn G S p ∨ b ∈ closedNeighborOn G S p) then 1 else 0) =
      (∑ p ∈ S, ∑ a ∈ S, ∑ b ∈ S,
        if p ≠ a ∧ a ≠ b ∧ b ≠ p ∧ pairDisagree G P a b ∧ (G.Adj p a ∨ G.Adj p b)
        then 1 else 0) +
      2 * ∑ a ∈ S, ∑ b ∈ S, if pairDisagree G P a b then 1 else 0 := by
    have hpt : ∀ p ∈ S, ∀ a ∈ S, ∀ b ∈ S,
        (if pairDisagree G P a b ∧
          (a ∈ closedNeighborOn G S p ∨ b ∈ closedNeighborOn G S p) then (1 : ℕ) else 0) =
        (if p ≠ a ∧ a ≠ b ∧ b ≠ p ∧ pairDisagree G P a b ∧ (G.Adj p a ∨ G.Adj p b)
          then 1 else 0) +
        (if p = a ∧ pairDisagree G P a b then 1 else 0) +
        (if p = b ∧ pairDisagree G P a b then 1 else 0) := by
      intro p hp a ha b hb
      simp only [mem_closedNeighborOn, ha, hb, true_and]
      by_cases hdis : pairDisagree G P a b
      · have hab : a ≠ b := hdis.1
        by_cases hpa : p = a
        · subst hpa
          simp [hdis, hab, hab.symm]
        · by_cases hpb : p = b
          · subst hpb
            simp [hdis, hab, hab.symm]
          · have hbp : b ≠ p := Ne.symm hpb
            have hap : a ≠ p := Ne.symm hpa
            by_cases hadj : G.Adj p a ∨ G.Adj p b
            · simp [hdis, hpa, hpb, hab, hbp, hap, hadj]
            · simp [hdis, hpa, hpb, hab, hbp, hap, hadj]
      · simp [hdis]
    calc
      ∑ p ∈ S, ∑ a ∈ S, ∑ b ∈ S,
          (if pairDisagree G P a b ∧
            (a ∈ closedNeighborOn G S p ∨ b ∈ closedNeighborOn G S p) then 1 else 0)
          = ∑ p ∈ S, ∑ a ∈ S, ∑ b ∈ S,
              ((if p ≠ a ∧ a ≠ b ∧ b ≠ p ∧ pairDisagree G P a b ∧ (G.Adj p a ∨ G.Adj p b)
                then 1 else 0) +
               (if p = a ∧ pairDisagree G P a b then 1 else 0) +
               (if p = b ∧ pairDisagree G P a b then 1 else 0)) :=
            Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun a ha ↦
              Finset.sum_congr rfl fun b hb ↦ hpt p hp a ha b hb
      _ = (∑ p ∈ S, ∑ a ∈ S, ∑ b ∈ S,
            if p ≠ a ∧ a ≠ b ∧ b ≠ p ∧ pairDisagree G P a b ∧ (G.Adj p a ∨ G.Adj p b)
            then 1 else 0) +
          (∑ p ∈ S, ∑ a ∈ S, ∑ b ∈ S, if p = a ∧ pairDisagree G P a b then 1 else 0) +
          (∑ p ∈ S, ∑ a ∈ S, ∑ b ∈ S, if p = b ∧ pairDisagree G P a b then 1 else 0) := by
            simp_rw [Finset.sum_add_distrib]
      _ = (∑ p ∈ S, ∑ a ∈ S, ∑ b ∈ S,
            if p ≠ a ∧ a ≠ b ∧ b ≠ p ∧ pairDisagree G P a b ∧ (G.Adj p a ∨ G.Adj p b)
            then 1 else 0) +
          2 * ∑ a ∈ S, ∑ b ∈ S, if pairDisagree G P a b then 1 else 0 := by
            have h1 : (∑ p ∈ S, ∑ a ∈ S, ∑ b ∈ S, if p = a ∧ pairDisagree G P a b then 1 else 0) =
                ∑ a ∈ S, ∑ b ∈ S, if pairDisagree G P a b then 1 else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.sum_eq_single a]
              · simp
              · intro p _ hpa; simp [hpa]
              · intro ha'; exact absurd ha ha'
            have h2 : (∑ p ∈ S, ∑ a ∈ S, ∑ b ∈ S, if p = b ∧ pairDisagree G P a b then 1 else 0) =
                ∑ a ∈ S, ∑ b ∈ S, if pairDisagree G P a b then 1 else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b hb ↦ ?_
              rw [Finset.sum_eq_single b]
              · simp
              · intro p _ hpb; simp [hpb]
              · intro hb'; exact absurd hb hb'
            rw [h1, h2]; ring
  rw [hsplit_RHS]
  have hLHS : ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, optvOn G P u v w =
      3 * (∑ p ∈ S, ∑ a ∈ S, ∑ b ∈ S,
        if p ≠ a ∧ a ≠ b ∧ b ≠ p ∧ pairDisagree G P a b ∧ (G.Adj p a ∨ G.Adj p b)
        then 1 else 0) +
      6 * ∑ a ∈ S, ∑ b ∈ S, if pairDisagree G P a b then 1 else 0 := by
    have hpt : ∀ u v w : V,
        optvOn G P u v w =
        (if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ pairDisagree G P v w ∧ (G.Adj u v ∨ G.Adj u w)
          then 1 else 0) +
        (if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ pairDisagree G P u w ∧ (G.Adj v u ∨ G.Adj v w)
          then 1 else 0) +
        (if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ pairDisagree G P u v ∧ (G.Adj w u ∨ G.Adj w v)
          then 1 else 0) +
        (if u = v ∧ pairDisagree G P u w then 2 else 0) +
        (if v = w ∧ pairDisagree G P u v then 2 else 0) +
        (if w = u ∧ pairDisagree G P u v then 2 else 0) := by
      intro u v w
      unfold optvOn
      by_cases hd : u ≠ v ∧ v ≠ w ∧ w ≠ u
      · obtain ⟨huv, hvw, hwu⟩ := hd
        simp [huv, hvw, hwu]
      · by_cases heq : u = v ∧ v = w
        · obtain ⟨rfl, rfl⟩ := heq
          simp [not_pairDisagree_self]
        · by_cases huv : u = v
          · subst huv
            have huw : u ≠ w := fun h ↦ heq ⟨rfl, h⟩
            simp [huw, Ne.symm huw, not_pairDisagree_self]
          · by_cases hvw : v = w
            · subst hvw
              simp [huv, Ne.symm huv, not_pairDisagree_self]
            · have hwu : w = u := by tauto
              subst hwu
              simp [huv, Ne.symm huv, not_pairDisagree_self]
    simp_rw [hpt, Finset.sum_add_distrib]
    set T := ∑ p ∈ S, ∑ a ∈ S, ∑ b ∈ S,
      if p ≠ a ∧ a ≠ b ∧ b ≠ p ∧ pairDisagree G P a b ∧ (G.Adj p a ∨ G.Adj p b) then 1 else 0
    set D := ∑ a ∈ S, ∑ b ∈ S, if pairDisagree G P a b then 1 else 0
    have hT2 : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ pairDisagree G P u w ∧ (G.Adj v u ∨ G.Adj v w)
        then 1 else 0) = T := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦
        Finset.sum_congr rfl fun w _ ↦ if_congr (by tauto) rfl rfl
    have hT3 : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ pairDisagree G P u v ∧ (G.Adj w u ∨ G.Adj w v)
        then (1 : ℕ) else 0) = T := by
      calc
        ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
            (if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ pairDisagree G P u v ∧ (G.Adj w u ∨ G.Adj w v)
              then (1 : ℕ) else 0)
            = ∑ u ∈ S, ∑ w ∈ S, ∑ v ∈ S,
                (if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ pairDisagree G P u v ∧ (G.Adj w u ∨ G.Adj w v)
                  then (1 : ℕ) else 0) := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S,
              (if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ pairDisagree G P u v ∧ (G.Adj w u ∨ G.Adj w v)
                then (1 : ℕ) else 0) := Finset.sum_comm
        _ = T := by
            refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦
              Finset.sum_congr rfl fun v _ ↦ if_congr (by tauto) rfl rfl
    have hD1 : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if u = v ∧ pairDisagree G P u w then 2 else 0) = 2 * D := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_eq_single u]
      · by_cases h : pairDisagree G P u w <;> simp [h]
      · intro v _ hvu; simp [Ne.symm hvu]
      · intro hu'; exact absurd hu hu'
    have hD2 : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if v = w ∧ pairDisagree G P u v then 2 else 0) = 2 * D := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [Finset.sum_eq_single v]
      · by_cases h : pairDisagree G P u v <;> simp [h]
      · intro w _ hwv; simp [Ne.symm hwv]
      · intro hv'; exact absurd hv hv'
    have hD3 : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if w = u ∧ pairDisagree G P u v then 2 else 0) = 2 * D := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_eq_single u]
      · by_cases h : pairDisagree G P u v <;> simp [h]
      · intro w _ hwu; simp [hwu]
      · intro hu'; exact absurd hu hu'
    rw [hT2, hT3, hD1, hD2, hD3]
    ring
  rw [hLHS]
  ring

/-- Splitting a single cluster `D ∈ Q.parts` of `Q : Finpartition T` into singletons yields a
valid partition of `T`. -/
private def splitPartToSingletons {T : Finset V} (Q : Finpartition T) {D : Finset V}
    (hD : D ∈ Q.parts) : Finpartition T :=
  Finpartition.ofExistsUnique
    ((Q.parts.erase D) ∪ D.image (fun x ↦ {x}))
    (by
      intro A hA
      rw [Finset.mem_union] at hA
      rcases hA with hA | hA
      · exact Q.subset (Finset.mem_of_mem_erase hA)
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
        exact Finset.singleton_subset_iff.mpr (Q.subset hD hx))
    (by
      intro a ha
      by_cases haD : a ∈ D
      · refine ⟨{a}, ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, haD, rfl⟩),
          Finset.mem_singleton_self a⟩, ?_⟩
        rintro B ⟨hB, haB⟩
        rw [Finset.mem_union] at hB
        rcases hB with hB | hB
        · exfalso
          have hBne : B ≠ D := (Finset.mem_erase.mp hB).1
          have hBQ : B ∈ Q.parts := (Finset.mem_erase.mp hB).2
          exact hBne (Q.eq_of_mem_parts hBQ hD haB haD)
        · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB
          rw [Finset.mem_singleton.mp haB]
      · refine ⟨Q.part a, ⟨Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨fun heq ↦ haD (heq ▸ Q.mem_part ha), Q.part_mem.mpr ha⟩),
          Q.mem_part ha⟩, ?_⟩
        rintro B ⟨hB, haB⟩
        rw [Finset.mem_union] at hB
        rcases hB with hB | hB
        · exact (Q.part_eq_of_mem (Finset.mem_erase.mp hB).2 haB).symm
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hB
          exact absurd (Finset.mem_singleton.mp haB ▸ hx) haD)
    (by
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_image, not_or]
      refine ⟨fun h ↦ Q.empty_notMem_parts h.2, ?_⟩
      rintro ⟨x, _, hx⟩
      exact Finset.singleton_ne_empty x hx)

/-- Exact cost change when splitting a single cluster `D ∈ Q.parts` into singletons:
`2 * (cost(Q) - cost(split D)) = ∑ v ∈ D, ∑ w ∈ D, (if v ≠ w then ±1 else 0)`. -/
private theorem two_mul_cost_sub_splitPartToSingletons (G : SimpleGraph V) [DecidableRel G.Adj]
    {T D : Finset V} (Q : Finpartition T) (hD : D ∈ Q.parts) :
    (2 * (clusteringCostOn G T Q : ℤ) -
      2 * (clusteringCostOn G T (splitPartToSingletons Q hD) : ℤ)) =
      ∑ v ∈ D, ∑ w ∈ D,
        if v ≠ w then (if G.Adj v w then (-1 : ℤ) else 1) else 0 := by
  set Q' := splitPartToSingletons Q hD
  have h1 : (2 * (clusteringCostOn G T Q : ℤ)) = (orderedDisagreeCostOn G T Q : ℤ) := by
    exact_mod_cast two_mul_clusteringCostOn G T Q
  have h2 : (2 * (clusteringCostOn G T Q' : ℤ)) = (orderedDisagreeCostOn G T Q' : ℤ) := by
    exact_mod_cast two_mul_clusteringCostOn G T Q'
  rw [h1, h2]
  have hpart_eq : ∀ u ∈ T, ∀ v ∈ T,
      (Q'.part u = Q'.part v) ↔
        ((u ∈ D ∧ v = u) ∨ (u ∉ D ∧ v ∉ D ∧ Q.part u = Q.part v)) := by
    have hQ'_in : ∀ x, x ∈ D → Q'.part x = {x} := fun x hxD ↦
      Q'.part_eq_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxD, rfl⟩))
        (Finset.mem_singleton_self x)
    have hQ'_out : ∀ x ∈ T, x ∉ D → Q'.part x = Q.part x := fun x hx hxD ↦
      Q'.part_eq_of_mem (Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨fun heq ↦ hxD (heq ▸ Q.mem_part hx), Q.part_mem.mpr hx⟩))
        (Q.mem_part hx)
    intro u hu v hv
    by_cases huD : u ∈ D <;> by_cases hvD : v ∈ D
    · rw [hQ'_in u huD, hQ'_in v hvD]
      simp [huD, hvD, eq_comm]
    · rw [hQ'_in u huD, hQ'_out v hv hvD]
      constructor
      · intro heq
        have hv_in : v ∈ ({u} : Finset V) := heq ▸ Q.mem_part hv
        exact absurd (Finset.mem_singleton.mp hv_in ▸ huD) hvD
      · rintro (⟨_, rfl⟩ | ⟨hnu, _⟩)
        · exact absurd huD hvD
        · exact absurd huD hnu
    · rw [hQ'_out u hu huD, hQ'_in v hvD]
      constructor
      · intro heq
        have hu_in : u ∈ ({v} : Finset V) := heq.symm ▸ Q.mem_part hu
        exact absurd (Finset.mem_singleton.mp hu_in ▸ hvD) huD
      · rintro (⟨h, _⟩ | ⟨_, hnv, _⟩)
        · exact absurd h huD
        · exact absurd hvD hnv
    · rw [hQ'_out u hu huD, hQ'_out v hv hvD]
      simp [huD, hvD]
  have hord : ∀ R : Finpartition T, (orderedDisagreeCostOn G T R : ℤ) =
      ∑ u ∈ T, ∑ v ∈ T, if pairDisagree G R u v then (1 : ℤ) else 0 := by
    intro R
    rw [orderedDisagreeCostOn_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_boole]
  rw [hord Q, hord Q', ← Finset.sum_sub_distrib]
  have hsub : ∀ u ∈ T,
      (∑ v ∈ T, (if pairDisagree G Q u v then (1 : ℤ) else 0) -
        ∑ v ∈ T, (if pairDisagree G Q' u v then (1 : ℤ) else 0)) =
      if u ∈ D then ∑ v ∈ D, if u ≠ v then (if G.Adj u v then (-1 : ℤ) else 1) else 0 else 0 := by
    intro u hu
    rw [← Finset.sum_sub_distrib]
    by_cases huD : u ∈ D
    · simp only [huD, ↓reduceIte]
      have hT : ∑ v ∈ T, ((if pairDisagree G Q u v then (1 : ℤ) else 0) -
            (if pairDisagree G Q' u v then (1 : ℤ) else 0)) =
          ∑ v ∈ D, ((if pairDisagree G Q u v then (1 : ℤ) else 0) -
            (if pairDisagree G Q' u v then (1 : ℤ) else 0)) := by
        symm
        refine Finset.sum_subset (Q.subset hD) fun v hv hvD ↦ ?_
        have hne : u ≠ v := fun h ↦ hvD (h ▸ huD)
        have hQp : Q.part u ≠ Q.part v := by
          rw [Q.part_eq_of_mem hD huD]
          exact fun h ↦ hvD (h ▸ Q.mem_part hv)
        have hQ'p : Q'.part u ≠ Q'.part v := by
          rw [ne_eq, hpart_eq u hu v hv]
          simp [huD, hne.symm]
        simp [pairDisagree_iff, hne, hQp, hQ'p]
      rw [hT]
      refine Finset.sum_congr rfl fun v hvD ↦ ?_
      have hv : v ∈ T := Q.subset hD hvD
      by_cases huv : u = v
      · subst huv
        simp [not_pairDisagree_self]
      · have hQp : Q.part u = Q.part v := by
          rw [Q.part_eq_of_mem hD huD, Q.part_eq_of_mem hD hvD]
        have hQ'p : Q'.part u ≠ Q'.part v := by
          rw [ne_eq, hpart_eq u hu v hv]
          simp [huD, Ne.symm huv]
        by_cases hadj : G.Adj u v <;> simp [pairDisagree_iff, huv, hQp, hQ'p, hadj]
    · simp only [huD, ↓reduceIte]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      by_cases huv : u = v
      · subst huv; simp [not_pairDisagree_self]
      · have hiff : Q'.part u = Q'.part v ↔ Q.part u = Q.part v := by
          rw [hpart_eq u hu v hv]
          simp only [huD, false_and, not_false_eq_true, true_and, false_or]
          constructor
          · exact fun h ↦ h.2
          · intro heq
            refine ⟨fun hvD ↦ huD ?_, heq⟩
            have : Q.part v = D := Q.part_eq_of_mem hD hvD
            exact this ▸ heq ▸ Q.mem_part hu
        simp [pairDisagree_iff, huv, hiff]
  rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
  have hfil : T.filter (· ∈ D) = D := by
    ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx ↦ Q.subset hD hx
  rw [hfil]

/-- **Lemma `lem:g-le-opt` (L354)**:
For any optimal clustering `P` of `S`,
`(1 / (6 |S|)) ∑_{u, v, w ∈ S} g(u, v, w) ≤ E[OPT_t]`. -/
theorem g_le_opt_on (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    {P : Finpartition S} (hP : IsOptimalClusteringOn G S P) :
    (6 * (#S : ℝ))⁻¹ * (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (amortGOn G P u v w : ℝ)) ≤
      expectedPivotOptDecrOn G S := by
  -- First prove the integer inequality `∑ amortGOn ≤ 6 * ∑ stepOptDecrOn`.
  have hint : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (amortGOn G P u v w : ℤ)) ≤
      6 * ∑ p ∈ S, (stepOptDecrOn G S (closedNeighborOn G S p) : ℤ) := by
    have hopt_fixed :
        (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (optvOn G P u v w : ℤ)) =
        6 * ∑ p ∈ S, ((clusteringCostOn G S P : ℤ) -
          (clusteringCostOn G (S \ closedNeighborOn G S p)
            (P.restrict (sdiff_subset : S \ closedNeighborOn G S p ⊆ S)) : ℤ)) := by
      have hnat := sum_optvOn_eq_six_mul_fixed_decr G S P
      have hcast : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (optvOn G P u v w : ℤ)) =
          6 * ∑ p ∈ S, ((clusteringCostOn G S P -
            clusteringCostOn G (S \ closedNeighborOn G S p)
              (P.restrict (sdiff_subset : S \ closedNeighborOn G S p ⊆ S)) : ℕ) : ℤ) := by
        exact_mod_cast hnat
      rw [hcast]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Nat.cast_sub (clusteringCostOn_restrict_le G P _)]
    -- Excess `amortGOn - optvOn` decomposes via `Δ_u(v, w)` as a triple sum over `C \ N(p)`.
    have hdiff : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
          ((amortGOn G P u v w : ℤ) - (optvOn G P u v w : ℤ))) =
        3 * ∑ C ∈ P.parts, ∑ p ∈ C, ∑ v ∈ C \ closedNeighborOn G S p,
          ∑ w ∈ C \ closedNeighborOn G S p,
            if v ≠ w then (if G.Adj v w then (-1 : ℤ) else 1) else 0 := by
      let delta : V → V → V → ℤ := fun u v w ↦
        if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ P.part u = P.part v ∧ P.part v = P.part w ∧
            ¬ G.Adj u v ∧ ¬ G.Adj u w then
          if G.Adj v w then -1 else 1
        else 0
      have hpt : ∀ u v w : V,
          ((amortGOn G P u v w : ℤ) - (optvOn G P u v w : ℤ)) =
            delta u v w + delta v u w + delta w u v := by
        intro u v w
        simp only [amortGOn, delta]
        by_cases hc : u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ P.part u = P.part v ∧ P.part v = P.part w
        · obtain ⟨huv, hvw, hwu, hp1, hp2⟩ := hc
          have hvu : v ≠ u := huv.symm
          have hwv : w ≠ v := hvw.symm
          have huw : u ≠ w := hwu.symm
          have hp3 : P.part u = P.part w := hp1.trans hp2
          have hopt_val : ∀ (a b c : V),
              a ≠ b → b ≠ c → c ≠ a → P.part a = P.part b → P.part b = P.part c →
              optvOn G P a b c =
                (if ¬ G.Adj b c ∧ (G.Adj a b ∨ G.Adj a c) then 1 else 0) +
                (if ¬ G.Adj a c ∧ (G.Adj b a ∨ G.Adj b c) then 1 else 0) +
                (if ¬ G.Adj a b ∧ (G.Adj c a ∨ G.Adj c b) then 1 else 0) := by
            intro a b c hab hbc hca h1 h2
            have hac : a ≠ c := hca.symm
            simp [optvOn, pairDisagree_iff, hab, hbc, hca, hac, h1, h2]
          rw [hopt_val u v w huv hvw hwu hp1 hp2]
          by_cases e1 : G.Adj u v <;> by_cases e2 : G.Adj v w <;> by_cases e3 : G.Adj w u
          · have e1' : G.Adj v u := e1.symm; have e2' : G.Adj w v := e2.symm
            have e3' : G.Adj u w := e3.symm
            simp [huv, hvw, hwu, hvu, hwv, huw, hp1, hp2, e1, e2, e3, e1', e2', e3']
          · have e1' : G.Adj v u := e1.symm; have e2' : G.Adj w v := e2.symm
            have e3' : ¬ G.Adj u w := fun h ↦ e3 h.symm
            simp [huv, hvw, hwu, hvu, hwv, huw, hp1, hp2, e1, e2, e3, e1', e2', e3']
          · have e1' : G.Adj v u := e1.symm; have e2' : ¬ G.Adj w v := fun h ↦ e2 h.symm
            have e3' : G.Adj u w := e3.symm
            simp [huv, hvw, hwu, hvu, hwv, huw, hp1, hp2, e1, e2, e3, e1', e2', e3']
          · have e1' : G.Adj v u := e1.symm; have e2' : ¬ G.Adj w v := fun h ↦ e2 h.symm
            have e3' : ¬ G.Adj u w := fun h ↦ e3 h.symm
            simp [huv, hvw, hwu, hvu, hwv, huw, hp1, hp2, e1, e2, e3, e1', e2', e3']
          · have e1' : ¬ G.Adj v u := fun h ↦ e1 h.symm; have e2' : G.Adj w v := e2.symm
            have e3' : G.Adj u w := e3.symm
            simp [huv, hvw, hwu, hvu, hwv, huw, hp1, hp2, e1, e2, e3, e1', e2', e3']
          · have e1' : ¬ G.Adj v u := fun h ↦ e1 h.symm; have e2' : G.Adj w v := e2.symm
            have e3' : ¬ G.Adj u w := fun h ↦ e3 h.symm
            simp [huv, hvw, hwu, hvu, hwv, huw, hp1, hp2, e1, e2, e3, e1', e2', e3']
          · have e1' : ¬ G.Adj v u := fun h ↦ e1 h.symm
            have e2' : ¬ G.Adj w v := fun h ↦ e2 h.symm; have e3' : G.Adj u w := e3.symm
            simp [huv, hvw, hwu, hvu, hwv, huw, hp1, hp2, e1, e2, e3, e1', e2', e3']
          · have e1' : ¬ G.Adj v u := fun h ↦ e1 h.symm
            have e2' : ¬ G.Adj w v := fun h ↦ e2 h.symm
            have e3' : ¬ G.Adj u w := fun h ↦ e3 h.symm
            simp [huv, hvw, hwu, hvu, hwv, huw, hp1, hp2, e1, e2, e3, e1', e2', e3']
        · have hc1 : ¬ (u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ P.part u = P.part v ∧ P.part v = P.part w) := hc
          have hc2 : ¬ (v ≠ u ∧ u ≠ w ∧ w ≠ v ∧ P.part v = P.part u ∧ P.part u = P.part w) := by
            rintro ⟨h1, h2, h3, h4, h5⟩
            exact hc ⟨h1.symm, h3.symm, h2.symm, h4.symm, h4.trans h5⟩
          have hc3 : ¬ (w ≠ u ∧ u ≠ v ∧ v ≠ w ∧ P.part w = P.part u ∧ P.part u = P.part v) := by
            rintro ⟨h1, h2, h3, h4, h5⟩
            exact hc ⟨h2, h3, h1, h5, (h4.trans h5).symm⟩
          have hd1 : ¬ (u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ P.part u = P.part v ∧ P.part v = P.part w ∧
              ¬ G.Adj u v ∧ ¬ G.Adj u w) :=
            fun h ↦ hc1 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
          have hd2 : ¬ (v ≠ u ∧ u ≠ w ∧ w ≠ v ∧ P.part v = P.part u ∧ P.part u = P.part w ∧
              ¬ G.Adj v u ∧ ¬ G.Adj v w) :=
            fun h ↦ hc2 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
          have hd3 : ¬ (w ≠ u ∧ u ≠ v ∧ v ≠ w ∧ P.part w = P.part u ∧ P.part u = P.part v ∧
              ¬ G.Adj w u ∧ ¬ G.Adj w v) :=
            fun h ↦ hc3 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
          simp [hc1, hd1, hd2, hd3]
      simp_rw [hpt, Finset.sum_add_distrib]
      have hsym2 : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, delta v u w) =
          ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, delta u v w := by
        rw [Finset.sum_comm]
      have hsym3 : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, delta w u v) =
          ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, delta u v w := by
        calc
          ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, delta w u v
              = ∑ u ∈ S, ∑ w ∈ S, ∑ v ∈ S, delta w u v :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S, delta w u v := Finset.sum_comm
      rw [hsym2, hsym3]
      have h3 : ∀ x : ℤ, x + x + x = 3 * x := fun x ↦ by ring
      rw [h3]
      congr 1
      calc
        ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, delta u v w
            = ∑ u ∈ P.parts.biUnion id, ∑ v ∈ S, ∑ w ∈ S, delta u v w :=
              Finset.sum_congr P.biUnion_parts.symm fun _ _ ↦ rfl
        _ = ∑ C ∈ P.parts, ∑ p ∈ C, ∑ v ∈ S, ∑ w ∈ S, delta p v w :=
              Finset.sum_biUnion P.supIndep.pairwiseDisjoint
        _ = ∑ C ∈ P.parts, ∑ p ∈ C, ∑ v ∈ C \ closedNeighborOn G S p,
              ∑ w ∈ C \ closedNeighborOn G S p,
                if v ≠ w then (if G.Adj v w then (-1 : ℤ) else 1) else 0 := by
              refine Finset.sum_congr rfl fun C hC ↦ Finset.sum_congr rfl fun p hp ↦ ?_
              have hsub_C : C \ closedNeighborOn G S p ⊆ S := sdiff_subset.trans (P.subset hC)
              calc
                ∑ v ∈ S, ∑ w ∈ S, delta p v w
                    = ∑ v ∈ C \ closedNeighborOn G S p, ∑ w ∈ S, delta p v w := by
                      symm
                      refine Finset.sum_subset hsub_C fun v hvS hv_not ↦ ?_
                      refine Finset.sum_eq_zero fun w _ ↦ ?_
                      have hneg : ¬ (p ≠ v ∧ v ≠ w ∧ w ≠ p ∧ P.part p = P.part v ∧
                          P.part v = P.part w ∧ ¬ G.Adj p v ∧ ¬ G.Adj p w) := by
                        rintro ⟨hpv, _, _, h1, _, hnapv, _⟩
                        apply hv_not
                        rw [Finset.mem_sdiff]
                        refine ⟨?_, fun hvN ↦ (mem_closedNeighborOn.mp hvN).2.elim hpv.symm hnapv⟩
                        have : P.part v = C := h1.symm.trans (P.part_eq_of_mem hC hp)
                        exact this ▸ P.mem_part hvS
                      simp [delta, hneg]
                _ = ∑ v ∈ C \ closedNeighborOn G S p,
                      ∑ w ∈ C \ closedNeighborOn G S p, delta p v w := by
                      refine Finset.sum_congr rfl fun v _ ↦ ?_
                      symm
                      refine Finset.sum_subset hsub_C fun w hwS hw_not ↦ ?_
                      have hneg : ¬ (p ≠ v ∧ v ≠ w ∧ w ≠ p ∧ P.part p = P.part v ∧
                          P.part v = P.part w ∧ ¬ G.Adj p v ∧ ¬ G.Adj p w) := by
                        rintro ⟨_, _, hwp, h1, h2, _, hnapw⟩
                        apply hw_not
                        rw [Finset.mem_sdiff]
                        refine ⟨?_, fun hwN ↦ (mem_closedNeighborOn.mp hwN).2.elim hwp hnapw⟩
                        have : P.part w = C := (h1.trans h2).symm.trans (P.part_eq_of_mem hC hp)
                        exact this ▸ P.mem_part hwS
                      simp [delta, hneg]
                _ = ∑ v ∈ C \ closedNeighborOn G S p,
                      ∑ w ∈ C \ closedNeighborOn G S p,
                        if v ≠ w then (if G.Adj v w then (-1 : ℤ) else 1) else 0 := by
                      refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun w hw ↦ ?_
                      obtain ⟨hvC, hvN⟩ := Finset.mem_sdiff.mp hv
                      obtain ⟨hwC, hwN⟩ := Finset.mem_sdiff.mp hw
                      have hpv : p ≠ v := fun h ↦
                        hvN (h ▸ mem_closedNeighborOn_self (P.subset hC hp))
                      have hwp : w ≠ p := fun h ↦
                        hwN (h.symm ▸ mem_closedNeighborOn_self (P.subset hC hp))
                      have hnapv : ¬ G.Adj p v := fun h ↦
                        hvN (mem_closedNeighborOn.mpr ⟨P.subset hC hvC, Or.inr h⟩)
                      have hnapw : ¬ G.Adj p w := fun h ↦
                        hwN (mem_closedNeighborOn.mpr ⟨P.subset hC hwC, Or.inr h⟩)
                      have hpart1 : P.part p = P.part v := by
                        rw [P.part_eq_of_mem hC hp, P.part_eq_of_mem hC hvC]
                      have hpart2 : P.part v = P.part w := by
                        rw [P.part_eq_of_mem hC hvC, P.part_eq_of_mem hC hwC]
                      by_cases hvw : v ≠ w
                      · simp [delta, hpv, hvw, hwp, hpart1, hpart2, hnapv, hnapw]
                      · simp [delta, hvw]
    -- For every `p ∈ C ∈ P.parts`, `2 * (cost(P|_{S \ N(p)}) - optCostOn(S \ N(p)))`
    -- dominates the inner sum.
    have hsplit_bound : ∀ C ∈ P.parts, ∀ p ∈ C,
        (∑ v ∈ C \ closedNeighborOn G S p, ∑ w ∈ C \ closedNeighborOn G S p,
          if v ≠ w then (if G.Adj v w then (-1 : ℤ) else 1) else 0) ≤
        2 * ((clusteringCostOn G (S \ closedNeighborOn G S p)
              (P.restrict (sdiff_subset : S \ closedNeighborOn G S p ⊆ S)) : ℤ) -
            (optCostOn G (S \ closedNeighborOn G S p) : ℤ)) := by
      intro C hC p _
      set T := S \ closedNeighborOn G S p
      set Q := P.restrict (sdiff_subset : T ⊆ S)
      set D := C \ closedNeighborOn G S p
      by_cases hDne : D.Nonempty
      · have hDQ : D ∈ Q.parts := by
          rw [Finpartition.parts_restrict]
          refine Finset.mem_erase.mpr ⟨hDne.ne_empty, Finset.mem_image.mpr ⟨C, hC, ?_⟩⟩
          ext x
          simp only [D, Finset.mem_inter, Finset.mem_sdiff]
          exact ⟨fun ⟨hxC, _, hxN⟩ ↦ ⟨hxC, hxN⟩, fun ⟨hxC, hxN⟩ ↦ ⟨hxC, P.subset hC hxC, hxN⟩⟩
        rw [← two_mul_cost_sub_splitPartToSingletons G Q hDQ]
        have hopt : optCostOn G T ≤ clusteringCostOn G T (splitPartToSingletons Q hDQ) :=
          optCostOn_le G _
        change (2 * (clusteringCostOn G T Q : ℤ) -
          2 * (clusteringCostOn G T (splitPartToSingletons Q hDQ) : ℤ)) ≤
          2 * ((clusteringCostOn G T Q : ℤ) - (optCostOn G T : ℤ))
        omega
      · have hDemp : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hDne
        rw [hDemp]
        simp only [Finset.sum_empty]
        have hopt : optCostOn G T ≤ clusteringCostOn G T Q := optCostOn_le G Q
        change (0 : ℤ) ≤ 2 * ((clusteringCostOn G T Q : ℤ) - (optCostOn G T : ℤ))
        omega
    have hsum_split :
        (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, ((amortGOn G P u v w : ℤ) - (optvOn G P u v w : ℤ))) ≤
        6 * ∑ p ∈ S,
          ((clusteringCostOn G (S \ closedNeighborOn G S p)
              (P.restrict (sdiff_subset : S \ closedNeighborOn G S p ⊆ S)) : ℤ) -
            (optCostOn G (S \ closedNeighborOn G S p) : ℤ)) := by
      rw [hdiff]
      calc
        3 * ∑ C ∈ P.parts, ∑ p ∈ C, ∑ v ∈ C \ closedNeighborOn G S p,
            ∑ w ∈ C \ closedNeighborOn G S p,
              (if v ≠ w then (if G.Adj v w then (-1 : ℤ) else 1) else 0)
            ≤ 3 * ∑ C ∈ P.parts, ∑ p ∈ C,
                2 * ((clusteringCostOn G (S \ closedNeighborOn G S p)
                      (P.restrict (sdiff_subset : S \ closedNeighborOn G S p ⊆ S)) : ℤ) -
                    (optCostOn G (S \ closedNeighborOn G S p) : ℤ)) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun C hC ↦ Finset.sum_le_sum fun p hp ↦ hsplit_bound C hC p hp)
                (by norm_num)
        _ = 6 * ∑ C ∈ P.parts, ∑ p ∈ C,
              ((clusteringCostOn G (S \ closedNeighborOn G S p)
                  (P.restrict (sdiff_subset : S \ closedNeighborOn G S p ⊆ S)) : ℤ) -
                (optCostOn G (S \ closedNeighborOn G S p) : ℤ)) := by
              simp_rw [← Finset.mul_sum]; ring
        _ = 6 * ∑ p ∈ S,
              ((clusteringCostOn G (S \ closedNeighborOn G S p)
                  (P.restrict (sdiff_subset : S \ closedNeighborOn G S p ⊆ S)) : ℤ) -
                (optCostOn G (S \ closedNeighborOn G S p) : ℤ)) := by
              congr 1
              calc
                ∑ C ∈ P.parts, ∑ p ∈ C, _ = ∑ p ∈ P.parts.biUnion id, _ :=
                  (Finset.sum_biUnion P.supIndep.pairwiseDisjoint).symm
                _ = ∑ p ∈ S, _ := Finset.sum_congr P.biUnion_parts fun _ _ ↦ rfl
    have hPcost : clusteringCostOn G S P = optCostOn G S := hP.cost_eq
    have hdecr_eq : ∀ p ∈ S, (stepOptDecrOn G S (closedNeighborOn G S p) : ℤ) =
        (clusteringCostOn G S P : ℤ) - (optCostOn G (S \ closedNeighborOn G S p) : ℤ) := by
      intro p _
      rw [stepOptDecrOn_eq_sub, Nat.cast_sub (optCostOn_mono G sdiff_subset), hPcost]
    have hsplit_sum :
        (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, ((amortGOn G P u v w : ℤ) - (optvOn G P u v w : ℤ))) =
        (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (amortGOn G P u v w : ℤ)) -
        (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (optvOn G P u v w : ℤ)) := by
      simp_rw [Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl hdecr_eq]
    have hadd :
        6 * ∑ p ∈ S, ((clusteringCostOn G S P : ℤ) -
          (clusteringCostOn G (S \ closedNeighborOn G S p)
            (P.restrict (sdiff_subset : S \ closedNeighborOn G S p ⊆ S)) : ℤ)) +
        6 * ∑ p ∈ S, ((clusteringCostOn G (S \ closedNeighborOn G S p)
            (P.restrict (sdiff_subset : S \ closedNeighborOn G S p ⊆ S)) : ℤ) -
          (optCostOn G (S \ closedNeighborOn G S p) : ℤ)) =
        6 * ∑ p ∈ S, ((clusteringCostOn G S P : ℤ) -
          (optCostOn G (S \ closedNeighborOn G S p) : ℤ)) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    linarith
  have hreal : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (amortGOn G P u v w : ℝ)) ≤
      6 * ∑ p ∈ S, (stepOptDecrOn G S (closedNeighborOn G S p) : ℝ) := by
    exact_mod_cast hint
  unfold expectedPivotOptDecrOn
  by_cases hS : (#S : ℝ) = 0
  · simp [hS]
  · have hpos : (0 : ℝ) < 6 * (#S : ℝ) := by
      have : (0 : ℝ) < (#S : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hS)
      linarith
    calc
      (6 * (#S : ℝ))⁻¹ * (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (amortGOn G P u v w : ℝ))
          ≤ (6 * (#S : ℝ))⁻¹ * (6 * ∑ p ∈ S, (stepOptDecrOn G S (closedNeighborOn G S p) : ℝ)) :=
            mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hpos.le)
      _ = (#S : ℝ)⁻¹ * ∑ p ∈ S, (stepOptDecrOn G S (closedNeighborOn G S p) : ℝ) := by
            field_simp

/-- Full-graph version of **Lemma `lem:g-le-opt` (L354)**. -/
theorem g_le_opt (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsOptimalClustering G P) :
    (6 * (Fintype.card V : ℝ))⁻¹ * (∑ u : V, ∑ v : V, ∑ w : V, (amortGOn G P u v w : ℝ)) ≤
      expectedPivotOptDecr G := by
  simpa [expectedPivotOptDecr, Finset.card_univ] using g_le_opt_on G hP.toOn


end TriangleCountingLemmas

end Papers.arxiv_2603_12052

end
