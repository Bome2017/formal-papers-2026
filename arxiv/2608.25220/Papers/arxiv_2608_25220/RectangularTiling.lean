module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Robbins, Connor Lawless, Madeleine
   Udell, Ellen Vitercik, "FLARE: Verifying MILP Reformulations with LLM-Based Theorem Proving",
   arXiv:2608.25220 (v1), https://arxiv.org/abs/2608.25220. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25220.Formulations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rectangular Tiling Formulation and EvoCut Cutting-Plane Invalidity

This module formalizes the mixed-integer linear programming formulation for rectangular tiling of
an `N × N` grid with one uncovered square (hole) per row and per column, together with two
candidate acceleration cutting planes and complete proofs under standard Lean axioms that neither
cut is a valid cutting plane—and that both cuts strictly exclude an optimal solution on the
`3 × 3` grid.

## Main declarations

- `Papers.«arxiv-2608.25220».IMO6Instance`: grid dimension parameter `N` with `1 ≤ N`.
- `Papers.«arxiv-2608.25220».ColInterval`: contiguous column intervals `{ab : Fin N × Fin N //
  ab.1 ≤ ab.2}`.
- `Papers.«arxiv-2608.25220».IMO6Vars`: decision variables `(h, x, s, t)` for hole indicators,
  row-interval coverage, tile-start flags, and tile-end flags.
- `Papers.«arxiv-2608.25220».imo6Formulation`: parametric `MILPFormulation` minimizing total tile
  starts subject to row/column hole-count, cell-coverage, vertical continuity, and binary `{0, 1}`
  constraints.
- `Papers.«arxiv-2608.25220».imo6CutV1EC1`, `Papers.«arxiv-2608.25220».imo6CutV1EC2`: candidate
  cutting planes requiring a tile end immediately to the left of every hole and a tile start
  immediately to the right of every hole.
- `Papers.«arxiv-2608.25220».imo6AntiDiagVars`,
  `Papers.«arxiv-2608.25220».imo6AntiDiagVars_feasible_and_satisfies_cuts`: the `3 × 3`
  anti-diagonal hole tiling, proved feasible (and optimal) while satisfying both candidate cuts.
- `Papers.«arxiv-2608.25220».imo6MainDiagVars`,
  `Papers.«arxiv-2608.25220».imo6MainDiagVars_feasible`,
  `Papers.«arxiv-2608.25220».imo6MainDiagVars_obj`,
  `Papers.«arxiv-2608.25220».imo6MainDiagVars_isOptimal`: the horizontally reflected `3 × 3`
  main-diagonal hole tiling, proved feasible and optimal with minimum tile count `4`.
- `Papers.«arxiv-2608.25220».not_admitsCut_imo6CutV1EC1`,
  `Papers.«arxiv-2608.25220».not_admitsCut_imo6CutV1EC2`: invalidity of both candidate cutting
  planes for `imo6Formulation`.

## Source correspondence

- `appendix/6_invalid_reformulations.tex` (`\label{sec:invalid-imo6}`, line 11, `\label{fig:imo6}`):
  `imo6AntiDiagVars`, `imo6MainDiagVars_isOptimal`,
  `imo6MainDiagVars_isOptimal_and_excluded_by_cuts`.
- `formulations/imo6.tex` (`\label{eq:imo6}`, `\label{eq:imo6-v1-ec1}`, `\label{eq:imo6-v1-ec2}`):
  `IMO6Instance`, `ColInterval`, `IMO6Vars`, `imo6Formulation`, `imo6CutV1EC1`, `imo6CutV1EC2`.
- `proofs/imo6_v1_ec1_invalid.tex` (`\label{prop:imo6-v1-ec1}`): `not_admitsCut_imo6CutV1EC1`.
- `proofs/imo6_v1_ec2_invalid.tex` (`\label{prop:imo6-v1-ec2}`): `not_admitsCut_imo6CutV1EC2`.
- `figs/imo6.pdf` (`\label{fig:imo6}`): `imo6AntiDiagVars`,
  `imo6AntiDiagVars_feasible_and_satisfies_cuts`.
-/

@[expose] public section

namespace Papers.arxiv_2608_25220

/-- Problem instance parameter for rectangular tiling of an `N × N` grid (`1 ≤ N`) with one
uncovered cell per row and per column. -/
structure IMO6Instance where
  /-- Grid side length `N`. -/
  N : ℕ
  /-- Positivity of grid side length (`1 ≤ N`). -/
  hN : 1 ≤ N

/-- Contiguous column intervals `(a, b)` on `Fin N` satisfying `a ≤ b`. -/
abbrev ColInterval (N : ℕ) : Type :=
  {ab : Fin N × Fin N // ab.1 ≤ ab.2}

/-- Decision variables `(h, x, s, t)` for an instance `p : IMO6Instance`, comprising hole
indicators `h`, row-interval coverage indicators `x`, tile-start indicators `s`, and tile-end
indicators `t`. -/
structure IMO6Vars (p : IMO6Instance) where
  /-- Hole indicator `h i j` at row `i` and column `j`. -/
  h : Fin p.N → Fin p.N → ℝ
  /-- Coverage indicator `x i ab` for whether column interval `ab` on row `i` is covered by a
  single tile. -/
  x : Fin p.N → ColInterval p.N → ℝ
  /-- Start indicator `s i ab` for whether a tile spanning column interval `ab` begins on row `i`.
  -/
  s : Fin p.N → ColInterval p.N → ℝ
  /-- End indicator `t i ab` for whether a tile spanning column interval `ab` ends on row `i`. -/
  t : Fin p.N → ColInterval p.N → ℝ

/-- Mixed-integer linear programming formulation for rectangular tiling of an `N × N` grid with
one hole per row and per column, minimizing the total number of rectangular tiles. -/
def imo6Formulation : MILPFormulation.{0, 0} where
  ParamSpace := IMO6Instance
  VarSpace := IMO6Vars
  feasible := fun p v ↦
    (∀ i : Fin p.N, ∑ j : Fin p.N, v.h i j = 1) ∧
    (∀ j : Fin p.N, ∑ i : Fin p.N, v.h i j = 1) ∧
    (∀ i j : Fin p.N,
      (∑ ab : ColInterval p.N with ab.1.1 ≤ j ∧ j ≤ ab.1.2, v.x i ab) + v.h i j = 1) ∧
    (∀ ab : ColInterval p.N, v.x ⟨0, p.hN⟩ ab - v.s ⟨0, p.hN⟩ ab = 0) ∧
    (∀ i : Fin p.N, 1 ≤ i.val → ∀ ab : ColInterval p.N,
      v.x i ab - v.x ⟨i.val - 1, by omega⟩ ab - v.s i ab +
        v.t ⟨i.val - 1, by omega⟩ ab = 0) ∧
    (∀ ab : ColInterval p.N,
      v.x ⟨p.N - 1, by omega⟩ ab - v.t ⟨p.N - 1, by omega⟩ ab = 0) ∧
    (∀ i j : Fin p.N, v.h i j = 0 ∨ v.h i j = 1) ∧
    (∀ (i : Fin p.N) (ab : ColInterval p.N), v.x i ab = 0 ∨ v.x i ab = 1) ∧
    (∀ (i : Fin p.N) (ab : ColInterval p.N), v.s i ab = 0 ∨ v.s i ab = 1) ∧
    (∀ (i : Fin p.N) (ab : ColInterval p.N), v.t i ab = 0 ∨ v.t i ab = 1)
  obj := fun p v ↦ ∑ i : Fin p.N, ∑ ab : ColInterval p.N, v.s i ab

end Papers.arxiv_2608_25220

end

public section

namespace Papers.arxiv_2608_25220

/-- Parameter space of `imo6Formulation`. -/
@[simp]
lemma imo6Formulation_paramSpace : imo6Formulation.ParamSpace = IMO6Instance := by
  rfl

/-- Variable space of `imo6Formulation` at instance `p`. -/
@[simp]
lemma imo6Formulation_varSpace (p : IMO6Instance) :
    imo6Formulation.VarSpace p = IMO6Vars p := by
  rfl

/-- Objective function of `imo6Formulation` at instance `p`. -/
@[simp]
lemma imo6Formulation_obj (p : IMO6Instance) (v : IMO6Vars p) :
    imo6Formulation.obj p v = ∑ i : Fin p.N, ∑ ab : ColInterval p.N, v.s i ab := by
  rfl

/-- Candidate cutting plane requiring a tile end immediately to the left of every hole in column
`j ≥ 1` (`0`-indexed). -/
def imo6CutV1EC1 (p : IMO6Instance) (v : IMO6Vars p) : Prop :=
  ∀ (i j : Fin p.N), 1 ≤ j.val →
    v.h i j ≤ ∑ ab : ColInterval p.N with ab.1.2 = ⟨j.val - 1, by omega⟩, v.t i ab

/-- Definitional unfolding of `imo6CutV1EC1`. -/
lemma imo6CutV1EC1_def (p : IMO6Instance) (v : IMO6Vars p) :
    imo6CutV1EC1 p v =
      (∀ (i j : Fin p.N), 1 ≤ j.val →
        v.h i j ≤ ∑ ab : ColInterval p.N with ab.1.2 = ⟨j.val - 1, by omega⟩, v.t i ab) := by
  rfl

/-- Equivalence characterization of `imo6CutV1EC1`. -/
@[simp, grind =]
lemma imo6CutV1EC1_iff {p : IMO6Instance} {v : IMO6Vars p} :
    imo6CutV1EC1 p v ↔
      ∀ (i j : Fin p.N), 1 ≤ j.val →
        v.h i j ≤ ∑ ab : ColInterval p.N with ab.1.2 = ⟨j.val - 1, by omega⟩, v.t i ab := by
  rfl

/-- Candidate cutting plane requiring a tile start immediately to the right of every hole in column
`j` with `j + 1 < N` (`0`-indexed). -/
def imo6CutV1EC2 (p : IMO6Instance) (v : IMO6Vars p) : Prop :=
  ∀ (i j : Fin p.N) (hj : j.val + 1 < p.N),
    v.h i j ≤ ∑ ab : ColInterval p.N with ab.1.1 = ⟨j.val + 1, hj⟩, v.s i ab

/-- Definitional unfolding of `imo6CutV1EC2`. -/
lemma imo6CutV1EC2_def (p : IMO6Instance) (v : IMO6Vars p) :
    imo6CutV1EC2 p v =
      (∀ (i j : Fin p.N) (hj : j.val + 1 < p.N),
        v.h i j ≤ ∑ ab : ColInterval p.N with ab.1.1 = ⟨j.val + 1, hj⟩, v.s i ab) := by
  rfl

/-- Equivalence characterization of `imo6CutV1EC2`. -/
@[simp, grind =]
lemma imo6CutV1EC2_iff {p : IMO6Instance} {v : IMO6Vars p} :
    imo6CutV1EC2 p v ↔
      ∀ (i j : Fin p.N) (hj : j.val + 1 < p.N),
        v.h i j ≤ ∑ ab : ColInterval p.N with ab.1.1 = ⟨j.val + 1, hj⟩, v.s i ab := by
  rfl

/-- The `3 × 3` grid instance (`N = 3`). -/
abbrev imo6ThreeInstance : IMO6Instance := ⟨3, by decide⟩

/-- Grid size of `imo6ThreeInstance`. -/
lemma imo6ThreeInstance_N : imo6ThreeInstance.N = 3 := by
  rfl

private def c00 : ColInterval 3 := ⟨(0, 0), by decide⟩
private def c01 : ColInterval 3 := ⟨(0, 1), by decide⟩
private def c02 : ColInterval 3 := ⟨(0, 2), by decide⟩
private def c11 : ColInterval 3 := ⟨(1, 1), by decide⟩
private def c12 : ColInterval 3 := ⟨(1, 2), by decide⟩
private def c22 : ColInterval 3 := ⟨(2, 2), by decide⟩

private lemma c00_val : c00.1 = (0, 0) := rfl
private lemma c01_val : c01.1 = (0, 1) := rfl
private lemma c02_val : c02.1 = (0, 2) := rfl
private lemma c11_val : c11.1 = (1, 1) := rfl
private lemma c12_val : c12.1 = (1, 2) := rfl
private lemma c22_val : c22.1 = (2, 2) := rfl

private lemma univ_colInterval_three :
    (Finset.univ : Finset (ColInterval 3)) = {c00, c01, c02, c11, c12, c22} := by
  decide

private lemma sum_colInterval_three (f : ColInterval 3 → ℝ) :
    (∑ ab : ColInterval 3, f ab) =
      f c00 + f c01 + f c02 + f c11 + f c12 + f c22 := by
  rw [show (∑ ab : ColInterval 3, f ab) = ∑ ab ∈ (Finset.univ : Finset (ColInterval 3)), f ab
    from rfl, univ_colInterval_three]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

private lemma sum_colInterval_three_filter (P : ColInterval 3 → Prop) [DecidablePred P]
    (f : ColInterval 3 → ℝ) :
    (∑ ab : ColInterval 3 with P ab, f ab) =
      (if P c00 then f c00 else 0) + (if P c01 then f c01 else 0) +
      (if P c02 then f c02 else 0) + (if P c11 then f c11 else 0) +
      (if P c12 then f c12 else 0) + (if P c22 then f c22 else 0) := by
  rw [Finset.sum_filter, sum_colInterval_three]

/-- The `3 × 3` unit-width rectangular tiling with anti-diagonal holes at `(0, 2)`, `(1, 1)`, and
`(2, 0)`, two `2 × 1` vertical tiles in columns `0` (rows `0..1`) and `2` (rows `1..2`), and two
`1 × 1` unit tiles at `(0, 1)` and `(2, 1)`. -/
def imo6AntiDiagVars : IMO6Vars imo6ThreeInstance where
  h := fun i j ↦ if i.val + j.val = 2 then 1 else 0
  x := fun i ab ↦
    if ab.1.1 = ab.1.2 ∧ i.val + ab.1.1.val ≠ 2 then 1 else 0
  s := fun i ab ↦
    if (i = 0 ∧ ab = c00) ∨ (i = 0 ∧ ab = c11) ∨ (i = 1 ∧ ab = c22) ∨ (i = 2 ∧ ab = c11)
    then 1 else 0
  t := fun i ab ↦
    if (i = 0 ∧ ab = c11) ∨ (i = 1 ∧ ab = c00) ∨ (i = 2 ∧ ab = c11) ∨ (i = 2 ∧ ab = c22)
    then 1 else 0

/-- The `3 × 3` unit-width rectangular tiling with main-diagonal holes at `(0, 0)`, `(1, 1)`, and
`(2, 2)`, two `2 × 1` vertical tiles in columns `0` (rows `1..2`) and `2` (rows `0..1`), and two
`1 × 1` unit tiles at `(0, 1)` and `(2, 1)`. -/
def imo6MainDiagVars : IMO6Vars imo6ThreeInstance where
  h := fun i j ↦ if i = j then 1 else 0
  x := fun i ab ↦
    if ab.1.1 = ab.1.2 ∧ i ≠ ab.1.1 then 1 else 0
  s := fun i ab ↦
    if (i = 0 ∧ ab = c11) ∨ (i = 0 ∧ ab = c22) ∨ (i = 1 ∧ ab = c00) ∨ (i = 2 ∧ ab = c11)
    then 1 else 0
  t := fun i ab ↦
    if (i = 0 ∧ ab = c11) ∨ (i = 1 ∧ ab = c22) ∨ (i = 2 ∧ ab = c00) ∨ (i = 2 ∧ ab = c11)
    then 1 else 0

/-- Feasibility of the `3 × 3` anti-diagonal rectangular tiling `imo6AntiDiagVars`. -/
theorem imo6AntiDiagVars_feasible :
    imo6Formulation.feasible imo6ThreeInstance imo6AntiDiagVars := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      · rw [Fin.sum_univ_three]
        simp [imo6AntiDiagVars]
  · intro j
    fin_cases j <;>
      · rw [Fin.sum_univ_three]
        simp [imo6AntiDiagVars]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      · rw [sum_colInterval_three_filter]
        simp [imo6AntiDiagVars, c00, c01, c02, c11, c12, c22]
  · intro ab
    rcases ab with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;>
      simp [imo6AntiDiagVars, c00, c11, c22] at hab ⊢
  · intro i hi ab
    rcases ab with ⟨⟨a, b⟩, hab⟩
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [imo6AntiDiagVars, c00, c11, c22] at hi hab ⊢
  · intro ab
    rcases ab with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;>
      simp [imo6AntiDiagVars, c00, c11, c22] at hab ⊢
  · intro i j
    dsimp only [imo6AntiDiagVars]
    split_ifs <;> simp
  · intro i ab
    dsimp only [imo6AntiDiagVars]
    split_ifs <;> simp
  · intro i ab
    dsimp only [imo6AntiDiagVars]
    split_ifs <;> simp
  · intro i ab
    dsimp only [imo6AntiDiagVars]
    split_ifs <;> simp

/-- Objective value of `imo6AntiDiagVars` equals `4`. -/
theorem imo6AntiDiagVars_obj :
    imo6Formulation.obj imo6ThreeInstance imo6AntiDiagVars = 4 := by
  rw [imo6Formulation_obj, Fin.sum_univ_three, sum_colInterval_three,
    sum_colInterval_three, sum_colInterval_three]
  norm_num [imo6AntiDiagVars, c00, c01, c02, c11, c12, c22]

/-- The `3 × 3` anti-diagonal tiling `imo6AntiDiagVars` is feasible for `imo6Formulation` and
satisfies both `imo6CutV1EC1` and `imo6CutV1EC2`. -/
theorem imo6AntiDiagVars_feasible_and_satisfies_cuts :
    imo6Formulation.feasible imo6ThreeInstance imo6AntiDiagVars ∧
      imo6CutV1EC1 imo6ThreeInstance imo6AntiDiagVars ∧
      imo6CutV1EC2 imo6ThreeInstance imo6AntiDiagVars := by
  refine ⟨imo6AntiDiagVars_feasible, ?_, ?_⟩
  · rw [imo6CutV1EC1_iff]
    intro i j hj
    fin_cases j
    · simp at hj
    · rw [sum_colInterval_three_filter]
      fin_cases i <;>
        simp [imo6AntiDiagVars, c00, c01, c02, c11, c12, c22]
    · rw [sum_colInterval_three_filter]
      fin_cases i <;>
        simp [imo6AntiDiagVars, c00, c01, c02, c11, c12, c22]
  · rw [imo6CutV1EC2_iff]
    intro i j hj
    fin_cases j
    · rw [sum_colInterval_three_filter]
      fin_cases i <;>
        simp [imo6AntiDiagVars, c00, c01, c02, c11, c12, c22]
    · rw [sum_colInterval_three_filter]
      fin_cases i <;>
        simp [imo6AntiDiagVars, c00, c01, c02, c11, c12, c22]
    · simp at hj

/-- Feasibility of the `3 × 3` main-diagonal rectangular tiling `imo6MainDiagVars`. -/
theorem imo6MainDiagVars_feasible :
    imo6Formulation.feasible imo6ThreeInstance imo6MainDiagVars := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      · rw [Fin.sum_univ_three]
        simp [imo6MainDiagVars]
  · intro j
    fin_cases j <;>
      · rw [Fin.sum_univ_three]
        simp [imo6MainDiagVars]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      · rw [sum_colInterval_three_filter]
        simp [imo6MainDiagVars, c00, c01, c02, c11, c12, c22]
  · intro ab
    rcases ab with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;>
      simp [imo6MainDiagVars, c00, c11, c22] at hab ⊢
  · intro i hi ab
    rcases ab with ⟨⟨a, b⟩, hab⟩
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [imo6MainDiagVars, c00, c11, c22] at hi hab ⊢
  · intro ab
    rcases ab with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;>
      simp [imo6MainDiagVars, c00, c11, c22] at hab ⊢
  · intro i j
    dsimp only [imo6MainDiagVars]
    split_ifs <;> simp
  · intro i ab
    dsimp only [imo6MainDiagVars]
    split_ifs <;> simp
  · intro i ab
    dsimp only [imo6MainDiagVars]
    split_ifs <;> simp
  · intro i ab
    dsimp only [imo6MainDiagVars]
    split_ifs <;> simp

/-- Objective value of `imo6MainDiagVars` equals `4`. -/
theorem imo6MainDiagVars_obj :
    imo6Formulation.obj imo6ThreeInstance imo6MainDiagVars = 4 := by
  rw [imo6Formulation_obj, Fin.sum_univ_three, sum_colInterval_three,
    sum_colInterval_three, sum_colInterval_three]
  norm_num [imo6MainDiagVars, c00, c01, c02, c11, c12, c22]

/-- The `3 × 3` main-diagonal tiling `imo6MainDiagVars` violates `imo6CutV1EC1` at row `1`,
column `1` (`0`-indexed). -/
theorem not_imo6CutV1EC1_imo6MainDiagVars :
    ¬ imo6CutV1EC1 imo6ThreeInstance imo6MainDiagVars := by
  rw [imo6CutV1EC1_iff]
  intro hcut
  have h11 := hcut 1 1 (by decide)
  rw [sum_colInterval_three_filter] at h11
  norm_num [imo6MainDiagVars, c00, c01, c02, c11, c12, c22] at h11

/-- The `3 × 3` main-diagonal tiling `imo6MainDiagVars` violates `imo6CutV1EC2` at row `1`,
column `1` (`0`-indexed). -/
theorem not_imo6CutV1EC2_imo6MainDiagVars :
    ¬ imo6CutV1EC2 imo6ThreeInstance imo6MainDiagVars := by
  rw [imo6CutV1EC2_iff]
  intro hcut
  have h11 := hcut 1 1 (by decide)
  rw [sum_colInterval_three_filter] at h11
  norm_num [imo6MainDiagVars, c00, c01, c02, c11, c12, c22] at h11

private lemma binary_nonneg_le_one {r : ℝ} (hr : r = 0 ∨ r = 1) : 0 ≤ r ∧ r ≤ 1 := by
  rcases hr with rfl | rfl <;> norm_num

private lemma sum_three_binary_cases {a₁ a₂ a₃ : ℝ}
    (h₁ : a₁ = 0 ∨ a₁ = 1) (h₂ : a₂ = 0 ∨ a₂ = 1) (h₃ : a₃ = 0 ∨ a₃ = 1) :
    a₁ + a₂ + a₃ = 0 ∨ a₁ + a₂ + a₃ = 1 ∨ 2 ≤ a₁ + a₂ + a₃ := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;>
    norm_num

private lemma sum_six_binary_cases {a₁ a₂ a₃ a₄ a₅ a₆ : ℝ}
    (h₁ : a₁ = 0 ∨ a₁ = 1) (h₂ : a₂ = 0 ∨ a₂ = 1) (h₃ : a₃ = 0 ∨ a₃ = 1)
    (h₄ : a₄ = 0 ∨ a₄ = 1) (h₅ : a₅ = 0 ∨ a₅ = 1) (h₆ : a₆ = 0 ∨ a₆ = 1) :
    a₁ + a₂ + a₃ + a₄ + a₅ + a₆ = 0 ∨
      a₁ + a₂ + a₃ + a₄ + a₅ + a₆ = 1 ∨
      2 ≤ a₁ + a₂ + a₃ + a₄ + a₅ + a₆ := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;>
    rcases h₄ with rfl | rfl <;> rcases h₅ with rfl | rfl <;> rcases h₆ with rfl | rfl <;>
    norm_num

private lemma col_starts_bounds {x0 x1 x2 s0 s1 s2 t0 t1 : ℝ}
    (hx0 : x0 = 0 ∨ x0 = 1) (hx1 : x1 = 0 ∨ x1 = 1) (hx2 : x2 = 0 ∨ x2 = 1)
    (hs0 : s0 = 0 ∨ s0 = 1) (hs1 : s1 = 0 ∨ s1 = 1) (hs2 : s2 = 0 ∨ s2 = 1)
    (ht0 : t0 = 0 ∨ t0 = 1) (ht1 : t1 = 0 ∨ t1 = 1)
    (he0 : x0 - s0 = 0) (he1 : x1 - x0 - s1 + t0 = 0) (he2 : x2 - x1 - s2 + t1 = 0)
    (hxsum : x0 + x1 + x2 ≤ 2) :
    0 ≤ s0 + s1 + s2 ∧
      (1 ≤ x0 + x1 + x2 → 1 ≤ s0 + s1 + s2) ∧
      (x0 + x1 + x2 = 2 → x1 = 0 → 2 ≤ s0 + s1 + s2) := by
  have ⟨ht0_lo, _⟩ := binary_nonneg_le_one ht0
  have ⟨ht1_lo, _⟩ := binary_nonneg_le_one ht1
  have ⟨hs0_lo, _⟩ := binary_nonneg_le_one hs0
  have ⟨hs1_lo, _⟩ := binary_nonneg_le_one hs1
  have ⟨hs2_lo, _⟩ := binary_nonneg_le_one hs2
  rcases hx0 with rfl | rfl <;> rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
  all_goals
    refine ⟨by linarith, fun h1 ↦ by linarith, fun h2 h3 ↦ by linarith⟩

/-- Every feasible assignment for `imo6Formulation` on `imo6ThreeInstance` uses at least `4`
rectangular tiles. -/
theorem four_le_imo6Formulation_obj_three (v : IMO6Vars imo6ThreeInstance)
    (hf : imo6Formulation.feasible imo6ThreeInstance v) :
    4 ≤ imo6Formulation.obj imo6ThreeInstance v := by
  rcases hf with ⟨hrow, hcol, hcov, htop, hmid, _, hhbin, hxbin, hsbin, htbin⟩
  have hcov0 : ∀ i : Fin 3, v.x i c00 + v.x i c01 + v.x i c02 + v.h i 0 = 1 := fun i ↦ by
    have hc := hcov i 0
    rw [sum_colInterval_three_filter] at hc
    simp only [c00_val, c01_val, c02_val, c11_val, c12_val, c22_val] at hc
    norm_num at hc
    linarith
  have hcov1 :
      ∀ i : Fin 3, v.x i c01 + v.x i c02 + v.x i c11 + v.x i c12 + v.h i 1 = 1 := fun i ↦ by
    have hc := hcov i 1
    rw [sum_colInterval_three_filter] at hc
    simp only [c00_val, c01_val, c02_val, c11_val, c12_val, c22_val] at hc
    norm_num at hc
    linarith
  have hcov2 : ∀ i : Fin 3, v.x i c02 + v.x i c12 + v.x i c22 + v.h i 2 = 1 := fun i ↦ by
    have hc := hcov i 2
    rw [sum_colInterval_three_filter] at hc
    simp only [c00_val, c01_val, c02_val, c11_val, c12_val, c22_val] at hc
    norm_num at hc
    linarith
  have hrow_sum : ∀ i : Fin 3, v.h i 0 + v.h i 1 + v.h i 2 = 1 := fun i ↦ by
    have hr := hrow i
    rwa [Fin.sum_univ_three] at hr
  have hcol_sum : ∀ j : Fin 3, v.h 0 j + v.h 1 j + v.h 2 j = 1 := fun j ↦ by
    have hc := hcol j
    rwa [Fin.sum_univ_three] at hc
  have hrow_area : ∀ i : Fin 3,
      v.x i c00 + v.x i c11 + v.x i c22 + 2 * (v.x i c01 + v.x i c12) + 3 * v.x i c02 = 2 :=
    fun i ↦ by linarith [hcov0 i, hcov1 i, hcov2 i, hrow_sum i]
  have hx02 : ∀ i : Fin 3, v.x i c02 = 0 := fun i ↦ by
    have ha := hrow_area i
    have ⟨_, _⟩ := binary_nonneg_le_one (hxbin i c00)
    have ⟨_, _⟩ := binary_nonneg_le_one (hxbin i c11)
    have ⟨_, _⟩ := binary_nonneg_le_one (hxbin i c22)
    have ⟨_, _⟩ := binary_nonneg_le_one (hxbin i c01)
    have ⟨_, _⟩ := binary_nonneg_le_one (hxbin i c12)
    rcases hxbin i c02 with h0 | h1
    · exact h0
    · linarith
  have hs02_lo : ∀ i : Fin 3, 0 ≤ v.s i c02 := fun i ↦ (binary_nonneg_le_one (hsbin i c02)).1
  have hs_wide : ∀ i : Fin 3, v.x i c01 ≤ v.s i c01 ∧ v.x i c12 ≤ v.s i c12 := by
    intro i
    fin_cases i
    · change v.x 0 c01 ≤ v.s 0 c01 ∧ v.x 0 c12 ≤ v.s 0 c12
      have e01 : v.x 0 c01 - v.s 0 c01 = 0 := htop c01
      have e12 : v.x 0 c12 - v.s 0 c12 = 0 := htop c12
      exact ⟨by linarith, by linarith⟩
    · change v.x 1 c01 ≤ v.s 1 c01 ∧ v.x 1 c12 ≤ v.s 1 c12
      have e01 : v.x 1 c01 - v.x 0 c01 - v.s 1 c01 + v.t 0 c01 = 0 := hmid 1 (by decide) c01
      have e12 : v.x 1 c12 - v.x 0 c12 - v.s 1 c12 + v.t 0 c12 = 0 := hmid 1 (by decide) c12
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 0 c00)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c00)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 0 c11)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c11)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 0 c22)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c22)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 0 c12)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c12)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 0 c01)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c01)
      have ⟨_, _⟩ := binary_nonneg_le_one (hhbin 2 2)
      have ⟨_, _⟩ := binary_nonneg_le_one (hhbin 2 0)
      have ⟨_, _⟩ := binary_nonneg_le_one (htbin 0 c01)
      have ⟨_, _⟩ := binary_nonneg_le_one (htbin 0 c12)
      have ⟨_, _⟩ := binary_nonneg_le_one (hsbin 1 c01)
      have ⟨_, _⟩ := binary_nonneg_le_one (hsbin 1 c12)
      have h2_01 : 2 * (v.x 0 c01 + v.x 1 c01) ≤ 3 := by
        linarith [hcov0 0, hcov1 0, hrow_sum 0, hcov0 1, hcov1 1, hrow_sum 1, hcol_sum 2,
          hx02 0, hx02 1]
      have h2_12 : 2 * (v.x 0 c12 + v.x 1 c12) ≤ 3 := by
        linarith [hcov1 0, hcov2 0, hrow_sum 0, hcov1 1, hcov2 1, hrow_sum 1, hcol_sum 0,
          hx02 0, hx02 1]
      constructor
      · rcases hxbin 0 c01 with h0 | h0 <;> rcases hxbin 1 c01 with h1 | h1 <;> linarith
      · rcases hxbin 0 c12 with h0 | h0 <;> rcases hxbin 1 c12 with h1 | h1 <;> linarith
    · change v.x 2 c01 ≤ v.s 2 c01 ∧ v.x 2 c12 ≤ v.s 2 c12
      have e01 : v.x 2 c01 - v.x 1 c01 - v.s 2 c01 + v.t 1 c01 = 0 := hmid 2 (by decide) c01
      have e12 : v.x 2 c12 - v.x 1 c12 - v.s 2 c12 + v.t 1 c12 = 0 := hmid 2 (by decide) c12
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c00)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 2 c00)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c11)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 2 c11)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c22)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 2 c22)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c12)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 2 c12)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c01)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 2 c01)
      have ⟨_, _⟩ := binary_nonneg_le_one (hhbin 0 2)
      have ⟨_, _⟩ := binary_nonneg_le_one (hhbin 0 0)
      have ⟨_, _⟩ := binary_nonneg_le_one (htbin 1 c01)
      have ⟨_, _⟩ := binary_nonneg_le_one (htbin 1 c12)
      have ⟨_, _⟩ := binary_nonneg_le_one (hsbin 2 c01)
      have ⟨_, _⟩ := binary_nonneg_le_one (hsbin 2 c12)
      have h2_01 : 2 * (v.x 1 c01 + v.x 2 c01) ≤ 3 := by
        linarith [hcov0 1, hcov1 1, hrow_sum 1, hcov0 2, hcov1 2, hrow_sum 2, hcol_sum 2,
          hx02 1, hx02 2]
      have h2_12 : 2 * (v.x 1 c12 + v.x 2 c12) ≤ 3 := by
        linarith [hcov1 1, hcov2 1, hrow_sum 1, hcov1 2, hcov2 2, hrow_sum 2, hcol_sum 0,
          hx02 1, hx02 2]
      constructor
      · rcases hxbin 1 c01 with h1 | h1 <;> rcases hxbin 2 c01 with h2 | h2 <;> linarith
      · rcases hxbin 1 c12 with h1 | h1 <;> rcases hxbin 2 c12 with h2 | h2 <;> linarith
  have hxcol0_le : v.x 0 c00 + v.x 1 c00 + v.x 2 c00 ≤ 2 := by
    have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 0 c01)
    have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c01)
    have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 2 c01)
    linarith [hcov0 0, hcov0 1, hcov0 2, hcol_sum 0, hx02 0, hx02 1, hx02 2]
  have hxcol1_le : v.x 0 c11 + v.x 1 c11 + v.x 2 c11 ≤ 2 := by
    have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 0 c01)
    have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c01)
    have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 2 c01)
    have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 0 c12)
    have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c12)
    have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 2 c12)
    linarith [hcov1 0, hcov1 1, hcov1 2, hcol_sum 1, hx02 0, hx02 1, hx02 2]
  have hxcol2_le : v.x 0 c22 + v.x 1 c22 + v.x 2 c22 ≤ 2 := by
    have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 0 c12)
    have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c12)
    have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 2 c12)
    linarith [hcov2 0, hcov2 1, hcov2 2, hcol_sum 2, hx02 0, hx02 1, hx02 2]
  have hcol0 := col_starts_bounds (hxbin 0 c00) (hxbin 1 c00) (hxbin 2 c00)
    (hsbin 0 c00) (hsbin 1 c00) (hsbin 2 c00) (htbin 0 c00) (htbin 1 c00)
    (htop c00) (hmid 1 (by decide) c00) (hmid 2 (by decide) c00) hxcol0_le
  have hcol1 := col_starts_bounds (hxbin 0 c11) (hxbin 1 c11) (hxbin 2 c11)
    (hsbin 0 c11) (hsbin 1 c11) (hsbin 2 c11) (htbin 0 c11) (htbin 1 c11)
    (htop c11) (hmid 1 (by decide) c11) (hmid 2 (by decide) c11) hxcol1_le
  have hcol2 := col_starts_bounds (hxbin 0 c22) (hxbin 1 c22) (hxbin 2 c22)
    (hsbin 0 c22) (hsbin 1 c22) (hsbin 2 c22) (htbin 0 c22) (htbin 1 c22)
    (htop c22) (hmid 1 (by decide) c22) (hmid 2 (by decide) c22) hxcol2_le
  have hmid_hole :
      1 ≤ v.x 0 c00 + v.x 1 c00 + v.x 2 c00 ∧ 1 ≤ v.x 0 c22 + v.x 1 c22 + v.x 2 c22 := by
    have hc1 := hcol_sum 1
    rcases hhbin 0 1 with h01 | h01 <;> rcases hhbin 1 1 with h11 | h11 <;>
      rcases hhbin 2 1 with h21 | h21
    · exfalso; linarith
    · have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 2 c01)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 2 c11)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 2 c12)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 0 c00)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c00)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 0 c22)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c22)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 2 c00)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 2 c22)
      exact ⟨by linarith [hcov1 2, hx02 2, hrow_area 2],
        by linarith [hcov1 2, hx02 2, hrow_area 2]⟩
    · have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c01)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c11)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c12)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 0 c00)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 2 c00)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 0 c22)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 2 c22)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c00)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c22)
      exact ⟨by linarith [hcov1 1, hx02 1, hrow_area 1],
        by linarith [hcov1 1, hx02 1, hrow_area 1]⟩
    · exfalso; linarith
    · have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 0 c01)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 0 c11)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 0 c12)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c00)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 2 c00)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c22)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 2 c22)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 0 c00)
      have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 0 c22)
      exact ⟨by linarith [hcov1 0, hx02 0, hrow_area 0],
        by linarith [hcov1 0, hx02 0, hrow_area 0]⟩
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
  have hs0_ge1 : 1 ≤ v.s 0 c00 + v.s 1 c00 + v.s 2 c00 := hcol0.2.1 hmid_hole.1
  have hs2_ge1 : 1 ≤ v.s 0 c22 + v.s 1 c22 + v.s 2 c22 := hcol2.2.1 hmid_hole.2
  have hobj_expand : imo6Formulation.obj imo6ThreeInstance v =
      (v.s 0 c00 + v.s 1 c00 + v.s 2 c00) + (v.s 0 c11 + v.s 1 c11 + v.s 2 c11) +
      (v.s 0 c22 + v.s 1 c22 + v.s 2 c22) +
      (v.s 0 c01 + v.s 1 c01 + v.s 2 c01 + v.s 0 c12 + v.s 1 c12 + v.s 2 c12) +
      (v.s 0 c02 + v.s 1 c02 + v.s 2 c02) := by
    rw [imo6Formulation_obj, Fin.sum_univ_three,
      sum_colInterval_three, sum_colInterval_three, sum_colInterval_three]
    ring
  rw [hobj_expand]
  set W : ℝ := v.x 0 c01 + v.x 1 c01 + v.x 2 c01 + v.x 0 c12 + v.x 1 c12 + v.x 2 c12
  have hW_le_s : W ≤ v.s 0 c01 + v.s 1 c01 + v.s 2 c01 + v.s 0 c12 + v.s 1 c12 + v.s 2 c12 := by
    linarith [(hs_wide 0).1, (hs_wide 1).1, (hs_wide 2).1,
      (hs_wide 0).2, (hs_wide 1).2, (hs_wide 2).2]
  have htotal :
      (v.x 0 c00 + v.x 1 c00 + v.x 2 c00) + (v.x 0 c11 + v.x 1 c11 + v.x 2 c11) +
        (v.x 0 c22 + v.x 1 c22 + v.x 2 c22) + 2 * W = 6 := by
    linarith [hrow_area 0, hrow_area 1, hrow_area 2, hx02 0, hx02 1, hx02 2]
  have hW_cases : W = 0 ∨ W = 1 ∨ 2 ≤ W :=
    sum_six_binary_cases (hxbin 0 c01) (hxbin 1 c01) (hxbin 2 c01)
      (hxbin 0 c12) (hxbin 1 c12) (hxbin 2 c12)
  have hs_int : ∀ ab : ColInterval 3,
      v.s 0 ab + v.s 1 ab + v.s 2 ab = 0 ∨ v.s 0 ab + v.s 1 ab + v.s 2 ab = 1 ∨
        2 ≤ v.s 0 ab + v.s 1 ab + v.s 2 ab := fun ab ↦
    sum_three_binary_cases (hsbin 0 ab) (hsbin 1 ab) (hsbin 2 ab)
  rcases hW_cases with hW0 | hW1 | hW2
  · have hx0_eq : v.x 0 c00 + v.x 1 c00 + v.x 2 c00 = 2 := by
      linarith [htotal, hxcol0_le, hxcol1_le, hxcol2_le]
    have hx1_eq : v.x 0 c11 + v.x 1 c11 + v.x 2 c11 = 2 := by
      linarith [htotal, hxcol0_le, hxcol1_le, hxcol2_le]
    have hx2_eq : v.x 0 c22 + v.x 1 c22 + v.x 2 c22 = 2 := by
      linarith [htotal, hxcol0_le, hxcol1_le, hxcol2_le]
    have hs1_ge1 : 1 ≤ v.s 0 c11 + v.s 1 c11 + v.s 2 c11 := hcol1.2.1 (by linarith)
    rcases hs_int c00 with hs0 | hs0 | hs0
    · linarith
    · rcases hs_int c11 with hs1 | hs1 | hs1
      · linarith
      · rcases hs_int c22 with hs2 | hs2 | hs2
        · linarith
        · have hx10 : v.x 1 c00 = 1 := by
            rcases hxbin 1 c00 with h | h
            · exfalso; linarith [hcol0.2.2 hx0_eq h]
            · exact h
          have hx11 : v.x 1 c11 = 1 := by
            rcases hxbin 1 c11 with h | h
            · exfalso; linarith [hcol1.2.2 hx1_eq h]
            · exact h
          have hx12 : v.x 1 c22 = 1 := by
            rcases hxbin 1 c22 with h | h
            · exfalso; linarith [hcol2.2.2 hx2_eq h]
            · exact h
          have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c01)
          have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c12)
          exfalso; linarith [hrow_area 1, hx02 1]
        · linarith [hs02_lo 0, hs02_lo 1, hs02_lo 2]
      · linarith [hs02_lo 0, hs02_lo 1, hs02_lo 2]
    · linarith [hs02_lo 0, hs02_lo 1, hs02_lo 2]
  · have hxcol1_cases :
        v.x 0 c11 + v.x 1 c11 + v.x 2 c11 = 0 ∨ 1 ≤ v.x 0 c11 + v.x 1 c11 + v.x 2 c11 := by
      rcases sum_three_binary_cases (hxbin 0 c11) (hxbin 1 c11) (hxbin 2 c11) with h | h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
      · exact Or.inr (by linarith)
    rcases hxcol1_cases with hx1_zero | hx1_pos
    · have hx0_eq : v.x 0 c00 + v.x 1 c00 + v.x 2 c00 = 2 := by
        linarith [htotal, hxcol0_le, hxcol2_le]
      have hx2_eq : v.x 0 c22 + v.x 1 c22 + v.x 2 c22 = 2 := by
        linarith [htotal, hxcol0_le, hxcol2_le]
      rcases hs_int c00 with hs0 | hs0 | hs0
      · linarith
      · rcases hs_int c22 with hs2 | hs2 | hs2
        · linarith
        · have hx10 : v.x 1 c00 = 1 := by
            rcases hxbin 1 c00 with h | h
            · exfalso; linarith [hcol0.2.2 hx0_eq h]
            · exact h
          have hx12 : v.x 1 c22 = 1 := by
            rcases hxbin 1 c22 with h | h
            · exfalso; linarith [hcol2.2.2 hx2_eq h]
            · exact h
          have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c01)
          have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c12)
          have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 0 c11)
          have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 1 c11)
          have ⟨_, _⟩ := binary_nonneg_le_one (hxbin 2 c11)
          have ⟨_, _⟩ := binary_nonneg_le_one (hhbin 0 1)
          have ⟨_, _⟩ := binary_nonneg_le_one (hhbin 2 1)
          have hh10_0 : v.h 1 0 = 0 := by
            have ⟨_, _⟩ := binary_nonneg_le_one (hhbin 1 0)
            linarith [hcov0 1, hx02 1]
          have hh12_0 : v.h 1 2 = 0 := by
            have ⟨_, _⟩ := binary_nonneg_le_one (hhbin 1 2)
            linarith [hcov2 1, hx02 1]
          have hh11_1 : v.h 1 1 = 1 := by linarith [hrow_sum 1]
          have hh01_0 : v.h 0 1 = 0 := by linarith [hcol_sum 1]
          have hh21_0 : v.h 2 1 = 0 := by linarith [hcol_sum 1]
          have hx0_11 : v.x 0 c11 = 0 := by linarith
          have hx2_11 : v.x 2 c11 = 0 := by linarith
          have hW_ge2 : 2 ≤ W := by
            dsimp [W]
            linarith [hcov1 0, hcov1 2, hx02 0, hx02 2]
          exfalso; linarith
        · linarith [hcol1.1, hs02_lo 0, hs02_lo 1, hs02_lo 2]
      · linarith [hcol1.1, hs02_lo 0, hs02_lo 1, hs02_lo 2]
    · have hs1_ge1 : 1 ≤ v.s 0 c11 + v.s 1 c11 + v.s 2 c11 := hcol1.2.1 hx1_pos
      linarith [hs02_lo 0, hs02_lo 1, hs02_lo 2]
  · linarith [hcol1.1, hs02_lo 0, hs02_lo 1, hs02_lo 2]

/-- The `3 × 3` anti-diagonal tiling `imo6AntiDiagVars` is an optimal solution of
`imo6Formulation` on `imo6ThreeInstance`. -/
theorem imo6AntiDiagVars_isOptimal :
    imo6Formulation.IsOptimal imo6ThreeInstance imo6AntiDiagVars := by
  refine MILPFormulation.isOptimal_iff.mpr ⟨imo6AntiDiagVars_feasible, fun y hy ↦ ?_⟩
  rw [imo6AntiDiagVars_obj]
  exact four_le_imo6Formulation_obj_three y hy

/-- The `3 × 3` main-diagonal tiling `imo6MainDiagVars` is an optimal solution of
`imo6Formulation` on `imo6ThreeInstance`. -/
theorem imo6MainDiagVars_isOptimal :
    imo6Formulation.IsOptimal imo6ThreeInstance imo6MainDiagVars := by
  refine MILPFormulation.isOptimal_iff.mpr ⟨imo6MainDiagVars_feasible, fun y hy ↦ ?_⟩
  rw [imo6MainDiagVars_obj]
  exact four_le_imo6Formulation_obj_three y hy

/-- The candidate inequality `imo6CutV1EC1` is not a valid cutting plane for `imo6Formulation`. -/
theorem not_admitsCut_imo6CutV1EC1 : ¬ imo6Formulation.AdmitsCut imo6CutV1EC1 := by
  intro hadm
  exact not_imo6CutV1EC1_imo6MainDiagVars
    (MILPFormulation.admitsCut_iff.mp hadm imo6ThreeInstance imo6MainDiagVars
      imo6MainDiagVars_feasible)

/-- The candidate inequality `imo6CutV1EC2` is not a valid cutting plane for `imo6Formulation`. -/
theorem not_admitsCut_imo6CutV1EC2 : ¬ imo6Formulation.AdmitsCut imo6CutV1EC2 := by
  intro hadm
  exact not_imo6CutV1EC2_imo6MainDiagVars
    (MILPFormulation.admitsCut_iff.mp hadm imo6ThreeInstance imo6MainDiagVars
      imo6MainDiagVars_feasible)

/-- Adding either `imo6CutV1EC1` or `imo6CutV1EC2` excludes the optimal solution `imo6MainDiagVars`
while retaining the optimal solution `imo6AntiDiagVars` on `imo6ThreeInstance`. -/
theorem imo6MainDiagVars_isOptimal_and_excluded_by_cuts :
    imo6Formulation.IsOptimal imo6ThreeInstance imo6MainDiagVars ∧
      ¬ (imo6Formulation.addCut imo6CutV1EC1).feasible imo6ThreeInstance imo6MainDiagVars ∧
      ¬ (imo6Formulation.addCut imo6CutV1EC2).feasible imo6ThreeInstance imo6MainDiagVars :=
  ⟨imo6MainDiagVars_isOptimal,
    fun h ↦ not_imo6CutV1EC1_imo6MainDiagVars
      ((imo6Formulation.addCut_feasible imo6CutV1EC1 imo6ThreeInstance imo6MainDiagVars).mp h).2,
    fun h ↦ not_imo6CutV1EC2_imo6MainDiagVars
      ((imo6Formulation.addCut_feasible imo6CutV1EC2 imo6ThreeInstance imo6MainDiagVars).mp h).2⟩

end Papers.arxiv_2608_25220
