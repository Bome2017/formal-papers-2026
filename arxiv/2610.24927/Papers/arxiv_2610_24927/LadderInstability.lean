

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daksh Pandey, "Metric preservation under
   approximate algebraic laws", arXiv:2610.24927, https://arxiv.org/abs/2610.24927. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24927.FreeRealization
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Boundary Instability and Non-Lipschitz Dependence in a Countable Ladder Presentation

Formalization of Section 6.3 (`Boundary instability`) of Daksh Pandey,
*Metric preservation under approximate algebraic laws* (`arXiv:2610.24927v1`), in
`namespace Papers.arxiv_2610_24927`, constructed directly over Mathlib's
`FirstOrder.Language.empty` via `QuantPresentation`.

## Main declarations

- `LadderGen`, `LadderGen.level`, `LadderGen.isB`: countable generator labels `a_n, b_n` indexed by
  `n : ℕ`.
- `LadderSpace`, `LadderSpace.a`, `LadderSpace.b`, `LadderSpace.instMetricSpace`,
  `diam_univ_ladderSpace`: bounded diameter-one metric space on `{a_n, b_n : n ≥ 0}` with
  `dist (a_n, b_n) = q ^ n` and `1` on all other distinct pairs.
- `emptyWeightedSig`, `ladderPresentation`, `ladderPathDist`, `dist_freeEta_ladderPresentation`,
  `ladderDistFun`: countable rail-constrained quantitative presentation over
  `FirstOrder.Language.empty` and its free path distance between `a_0` and `b_0`.
- `ladderPathDist_eq_sInf`, `ladderDistFun_eq_sInf`, `ladderPathDist_zero`: exact path-distance
  formula `δ_ε(a_0, b_0) = inf_{n ≥ 0} (2 n ε + q ^ n)` and vanishing at `0`.
- `continuousMin_le_ladderPathDist`, `ladderPathDist_le_continuousMin_add`,
  `abs_ladderPathDist_sub_le`, `isBigO_ladderDist_sub`: continuous minimization sandwich, explicit
  linear error bound, and `O(ε)` asymptotic expansion around `(2 / log (1 / q)) * ε * log (1 / ε)`
  as `ε → 0⁺`.
- `tendsto_ladderDistFun_nhdsGT_zero`, `continuousWithinAt_ladderDistFun_zero`,
  `tendsto_ladderDistFun_div_atTop`, `not_exists_upper_lipschitz_ladderPathDist_zero`,
  `not_exists_lipschitzOnWith_ladderDistFun_Icc`, `not_exists_lipschitzOnWith_ladderDistFun_Ici`:
  continuity at `ε = 0` combined with divergence of difference quotients and failure of Lipschitz
  continuity at `0`.
- `ladder_zero_every_path_cost_pos`, `ladderFinitePresentation`,
  `ladderFinitePresentation_pathDist_zero`, `ladderFinitePresentation_pathDist_zero_pos`: positivity
  of every individual finite path at `ε = 0` and strict positivity `q ^ N > 0` for every finite
  `N`-stage rail subpresentation.

## Source correspondence

- `main.tex` (`arXiv:2610.24927v1`), Section 6.3 (`Boundary
  instability`, in `namespace Papers.arxiv_2610_24927`):
  - `\label{eq:ladder-generators}`–`\label{eq:ladder-constraints}`: `LadderGen`, `LadderSpace`,
    `emptyWeightedSig`, `ladderPresentation`, `ladderPathDist`, `ladderDistFun`.
  - Theorem 6.3 (`\label{thm:ladder-instability}`):
    - `\label{eq:ladder-exact}`: `ladderPathDist_eq_sInf`, `ladderDistFun_eq_sInf`.
    - `\label{eq:ladder-continuous-min}`: `continuousMin_le_ladderPathDist`,
      `ladderPathDist_le_continuousMin_add`.
    - `\label{eq:ladder-asymptotic}`: `abs_ladderPathDist_sub_le`, `isBigO_ladderDist_sub`.
    - Continuity and non-Lipschitzness at zero: `ladderPathDist_zero`,
      `tendsto_ladderDistFun_nhdsGT_zero`, `continuousWithinAt_ladderDistFun_zero`,
      `tendsto_ladderDistFun_div_atTop`, `not_exists_upper_lipschitz_ladderPathDist_zero`,
      `not_exists_lipschitzOnWith_ladderDistFun_Icc`,
      `not_exists_lipschitzOnWith_ladderDistFun_Ici`.
  - Remark 6.4 (`\label{rem:ladder-limit}`): `ladder_zero_every_path_cost_pos`,
    `ladderFinitePresentation`, `ladderFinitePresentation_pathDist_zero`,
    `ladderFinitePresentation_pathDist_zero_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2610_24927

open Filter FirstOrder FirstOrder.Language
open scoped Topology

/-! ### Countable Ladder Generator Space -/

/-- Generator labels for the two parallel rails `a_n` and `b_n` (`n : ℕ`) of the ladder
presentation. -/
inductive LadderGen where
  /-- Generator `a_n` on the `a`-rail at level `n`. -/
  | a (n : ℕ)
  /-- Generator `b_n` on the `b`-rail at level `n`. -/
  | b (n : ℕ)
  deriving DecidableEq

namespace LadderGen

/-- Nonnegative integer level `n` of a ladder generator `a_n` or `b_n`. -/
def level : LadderGen → ℕ
  | .a n => n
  | .b n => n

/-- Rail indicator returning `false` on the `a`-rail and `true` on the `b`-rail. -/
def isB : LadderGen → Bool
  | .a _ => false
  | .b _ => true

@[simp, grind =] theorem level_a (n : ℕ) : (LadderGen.a n).level = n := rfl
@[simp, grind =] theorem level_b (n : ℕ) : (LadderGen.b n).level = n := rfl
@[simp, grind =] theorem isB_a (n : ℕ) : (LadderGen.a n).isB = false := rfl
@[simp, grind =] theorem isB_b (n : ℕ) : (LadderGen.b n).isB = true := rfl

/-- Two ladder generators with equal level and equal rail indicator coincide. -/
theorem ext_level_isB {x y : LadderGen} (hl : x.level = y.level) (hb : x.isB = y.isB) :
    x = y := by
  cases x <;> cases y <;> simp_all

end LadderGen

/-- Generator space `X = {a_n, b_n : n ≥ 0}` parameterized by rung base `q : ℝ`. -/
@[ext]
structure LadderSpace (q : ℝ) where
  /-- Wraps a generator label `gen : LadderGen` as a point of `LadderSpace q`. -/
  ofGen ::
  /-- Underlying generator label. -/
  gen : LadderGen
  deriving DecidableEq

namespace LadderSpace

/-- Generator `a_n` on the `a`-rail of `LadderSpace q`. -/
def a (q : ℝ) (n : ℕ) : LadderSpace q := ofGen (.a n)

/-- Generator `b_n` on the `b`-rail of `LadderSpace q`. -/
def b (q : ℝ) (n : ℕ) : LadderSpace q := ofGen (.b n)

/-- Definitional equality for `LadderSpace.a`. -/
theorem a_def (q : ℝ) (n : ℕ) : a q n = ofGen (.a n) := rfl

/-- Definitional equality for `LadderSpace.b`. -/
theorem b_def (q : ℝ) (n : ℕ) : b q n = ofGen (.b n) := rfl

@[simp, grind =] theorem gen_a (q : ℝ) (n : ℕ) : (a q n).gen = .a n := rfl
@[simp, grind =] theorem gen_b (q : ℝ) (n : ℕ) : (b q n).gen = .b n := rfl
@[simp] theorem a_ne_b (q : ℝ) (m n : ℕ) : a q m ≠ b q n := by intro h; cases h
@[simp] theorem b_ne_a (q : ℝ) (m n : ℕ) : b q m ≠ a q n := by intro h; cases h
@[simp] theorem a_inj {q : ℝ} {m n : ℕ} : a q m = a q n ↔ m = n := by
  simp [a_def, LadderSpace.ext_iff]
@[simp] theorem b_inj {q : ℝ} {m n : ℕ} : b q m = b q n ↔ m = n := by
  simp [b_def, LadderSpace.ext_iff]

/-- Explicit distance function on `LadderSpace q`: `0` on the diagonal, `q ^ n` between `a_n` and
`b_n`, and `1` on all other distinct pairs. -/
def ladderDist (q : ℝ) (x y : LadderSpace q) : ℝ :=
  if x = y then 0 else if x.gen.level = y.gen.level then q ^ x.gen.level else 1

/-- Definitional unfolding of `LadderSpace.ladderDist`. -/
theorem ladderDist_def (q : ℝ) (x y : LadderSpace q) :
    ladderDist q x y =
      if x = y then 0 else if x.gen.level = y.gen.level then q ^ x.gen.level else 1 := rfl

/-- `ladderDist q x y` is always nonnegative for `0 < q`. -/
theorem ladderDist_nonneg (q : ℝ) [Fact (0 < q)] (x y : LadderSpace q) :
    0 ≤ ladderDist q x y := by
  have hq : 0 < q := Fact.out
  dsimp [ladderDist]
  split_ifs
  · exact le_rfl
  · exact pow_nonneg hq.le _
  · exact zero_le_one

/-- `ladderDist q x y` is bounded above by `1` for `0 < q < 1`. -/
theorem ladderDist_le_one (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] (x y : LadderSpace q) :
    ladderDist q x y ≤ 1 := by
  have hq0 : 0 < q := Fact.out
  have hq1 : q < 1 := Fact.out
  dsimp [ladderDist]
  split_ifs
  · exact zero_le_one
  · exact pow_le_one₀ hq0.le hq1.le
  · exact le_rfl

/-- `ladderDist q` vanishes on the diagonal. -/
theorem ladderDist_self (q : ℝ) (x : LadderSpace q) : ladderDist q x x = 0 := by
  dsimp [ladderDist]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- `ladderDist q` is symmetric. -/
theorem ladderDist_comm (q : ℝ) (x y : LadderSpace q) :
    ladderDist q x y = ladderDist q y x := by
  dsimp [ladderDist]
  have h1 : (y = x) ↔ (x = y) := eq_comm
  have h2 : (y.gen.level = x.gen.level) ↔ (x.gen.level = y.gen.level) := eq_comm
  simp_rw [h1, h2]
  split_ifs with _ hlv
  · rfl
  · rw [hlv]
  · rfl

/-- Distinct points of `LadderSpace q` have nonzero `ladderDist q` when `0 < q`. -/
theorem eq_of_ladderDist_eq_zero (q : ℝ) [Fact (0 < q)] {x y : LadderSpace q}
    (h : ladderDist q x y = 0) : x = y := by
  have hq : 0 < q := Fact.out
  dsimp [ladderDist] at h
  split_ifs at h with hxy _
  · exact hxy
  · exact absurd h (pow_pos hq _).ne'
  · exact absurd h one_ne_zero

/-- Triangle inequality for `ladderDist q` when `0 < q < 1`. -/
theorem ladderDist_triangle (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] (x y z : LadderSpace q) :
    ladderDist q x z ≤ ladderDist q x y + ladderDist q y z := by
  by_cases hxy : x = y
  · subst hxy; rw [ladderDist_self, zero_add]
  by_cases hyz : y = z
  · subst hyz; rw [ladderDist_self, add_zero]
  by_cases hxz : x = z
  · subst hxz; rw [ladderDist_self]
    exact add_nonneg (ladderDist_nonneg q x y) (ladderDist_nonneg q y x)
  by_cases h1 : x.gen.level = y.gen.level
  · by_cases h2 : y.gen.level = z.gen.level
    · have hb1 : x.gen.isB ≠ y.gen.isB :=
        fun h ↦ hxy (LadderSpace.ext (LadderGen.ext_level_isB h1 h))
      have hb2 : y.gen.isB ≠ z.gen.isB :=
        fun h ↦ hyz (LadderSpace.ext (LadderGen.ext_level_isB h2 h))
      have hb13 : x.gen.isB = z.gen.isB := by
        cases hbx : x.gen.isB <;> cases hby : y.gen.isB <;> cases hbz : z.gen.isB <;> simp_all
      exact absurd (LadderSpace.ext (LadderGen.ext_level_isB (h1.trans h2) hb13)) hxz
    · have hyz1 : ladderDist q y z = 1 := by simp [ladderDist, hyz, h2]
      calc ladderDist q x z ≤ 1 := ladderDist_le_one q x z
        _ ≤ ladderDist q x y + 1 := le_add_of_nonneg_left (ladderDist_nonneg q x y)
        _ = ladderDist q x y + ladderDist q y z := by rw [hyz1]
  · have hxy1 : ladderDist q x y = 1 := by simp [ladderDist, hxy, h1]
    calc ladderDist q x z ≤ 1 := ladderDist_le_one q x z
      _ ≤ 1 + ladderDist q y z := le_add_of_nonneg_right (ladderDist_nonneg q y z)
      _ = ladderDist q x y + ladderDist q y z := by rw [hxy1]

private lemma q_pos (q : ℝ) [Fact (0 < q)] : 0 < q := Fact.out
private lemma q_lt_one (q : ℝ) [Fact (q < 1)] : q < 1 := Fact.out

section Metric

variable (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]

/-- Metric space structure on `LadderSpace q` for `0 < q < 1`, setting `dist (a_n, b_n) = q ^ n`
and assigning distance `1` to all other distinct generator pairs. -/
noncomputable instance instMetricSpace : MetricSpace (LadderSpace q) where
  dist := ladderDist q
  dist_self := ladderDist_self q
  dist_comm := ladderDist_comm q
  dist_triangle := ladderDist_triangle q
  eq_of_dist_eq_zero := eq_of_ladderDist_eq_zero q

/-- Distance in `LadderSpace q` coincides with `LadderSpace.ladderDist q`. -/
theorem dist_eq_ladderDist (x y : LadderSpace q) : dist x y = ladderDist q x y := rfl

@[simp, grind =] theorem dist_a_b (n : ℕ) : dist (a q n) (b q n) = q ^ n := by
  simp [dist_eq_ladderDist, ladderDist]

@[simp, grind =] theorem dist_b_a (n : ℕ) : dist (b q n) (a q n) = q ^ n := by
  simp [dist_eq_ladderDist, ladderDist]

/-- Distinct points on the `a`-rail have distance `1`. -/
theorem dist_a_a_of_ne {m n : ℕ} (h : m ≠ n) : dist (a q m) (a q n) = 1 := by
  simp [dist_eq_ladderDist, ladderDist, h]

/-- Distinct points on the `b`-rail have distance `1`. -/
theorem dist_b_b_of_ne {m n : ℕ} (h : m ≠ n) : dist (b q m) (b q n) = 1 := by
  simp [dist_eq_ladderDist, ladderDist, h]

/-- Generators on opposite rails at different levels have distance `1`. -/
theorem dist_a_b_of_ne {m n : ℕ} (h : m ≠ n) : dist (a q m) (b q n) = 1 := by
  simp [dist_eq_ladderDist, ladderDist, h]

/-- Generators on opposite rails at different levels have distance `1`. -/
theorem dist_b_a_of_ne {m n : ℕ} (h : m ≠ n) : dist (b q m) (a q n) = 1 := by
  simp [dist_eq_ladderDist, ladderDist, h]

/-- Every pair of points in `LadderSpace q` has distance at most `1`. -/
theorem dist_le_one (x y : LadderSpace q) : dist x y ≤ 1 :=
  ladderDist_le_one q x y

/-- `LadderSpace q` is bounded with all pairwise distances at most `1`. -/
instance instBoundedSpace : BoundedSpace (LadderSpace q) :=
  Metric.boundedSpace_iff.mpr ⟨1, dist_le_one q⟩

end Metric

/-- `LadderSpace q` is nonempty, inhabited by `a_0`. -/
instance instNonempty (q : ℝ) : Nonempty (LadderSpace q) := ⟨a q 0⟩

/-- `LadderSpace q` is nontrivial, since `a_0 ≠ b_0`. -/
instance instNontrivial (q : ℝ) : Nontrivial (LadderSpace q) :=
  ⟨⟨a q 0, b q 0, a_ne_b q 0 0⟩⟩

end LadderSpace

/-- The diameter of `LadderSpace q` is `1` whenever `0 < q < 1`. -/
theorem diam_univ_ladderSpace (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] :
    Metric.diam (Set.univ : Set (LadderSpace q)) = 1 := by
  refine le_antisymm ?_ ?_
  · exact Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ LadderSpace.dist_le_one q x y
  · have hdist : dist (LadderSpace.a q 0) (LadderSpace.a q 1) = 1 :=
      LadderSpace.dist_a_a_of_ne q (by decide)
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (Set.mem_univ _) (Set.mem_univ _)

/-! ### Countable Ladder Quantitative Presentation -/

/-- The unique weighted signature over `FirstOrder.Language.empty`, which has no operation
symbols. -/
def emptyWeightedSig : WeightedSignature Language.empty where
  weight {_} σ := isEmptyElim σ
  weight_nonneg σ := isEmptyElim σ

/-- Definitional equality for `emptyWeightedSig`. -/
theorem emptyWeightedSig_def :
    emptyWeightedSig =
      ({ weight := fun {_} σ ↦ isEmptyElim σ, weight_nonneg := fun σ ↦ isEmptyElim σ } :
        WeightedSignature Language.empty) := rfl

/-- The countable ladder quantitative presentation over `Language.empty` with generator space
`LadderSpace q`, no universal laws, and ground constraints `d(a_n, a_{n+1}) ≤ ε` (`(false, n)`)
and `d(b_n, b_{n+1}) ≤ ε` (`(true, n)`) for all `n : ℕ`. -/
def ladderPresentation (q : ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    QuantPresentation Language.empty (LadderSpace q) Empty (Bool × ℕ) where
  sig := emptyWeightedSig
  laws := isEmptyElim
  grounds g :=
    if g.1 then
      ⟨Term.var (LadderSpace.b q g.2), Term.var (LadderSpace.b q (g.2 + 1)), ε, hε⟩
    else
      ⟨Term.var (LadderSpace.a q g.2), Term.var (LadderSpace.a q (g.2 + 1)), ε, hε⟩

/-- Definitional equality for `ladderPresentation`. -/
theorem ladderPresentation_def (q : ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    ladderPresentation q ε hε =
      { sig := emptyWeightedSig
        laws := isEmptyElim
        grounds := fun g ↦
          if g.1 then
            ⟨Term.var (LadderSpace.b q g.2), Term.var (LadderSpace.b q (g.2 + 1)), ε, hε⟩
          else
            ⟨Term.var (LadderSpace.a q g.2), Term.var (LadderSpace.a q (g.2 + 1)), ε, hε⟩ } := rfl

@[simp, grind =] theorem ladderPresentation_sig (q : ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    (ladderPresentation q ε hε).sig = emptyWeightedSig := rfl

@[simp, grind =] theorem ladderPresentation_grounds_false (q : ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) :
    (ladderPresentation q ε hε).grounds (false, n) =
      ⟨Term.var (LadderSpace.a q n), Term.var (LadderSpace.a q (n + 1)), ε, hε⟩ := rfl

@[simp, grind =] theorem ladderPresentation_grounds_true (q : ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) :
    (ladderPresentation q ε hε).grounds (true, n) =
      ⟨Term.var (LadderSpace.b q n), Term.var (LadderSpace.b q (n + 1)), ε, hε⟩ := rfl

/-- Free path pseudodistance `δ_ε(a_0, b_0)` between `Term.var (a_0)` and `Term.var (b_0)` in
`ladderPresentation q ε hε`. -/
noncomputable def ladderPathDist (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    (ε : ℝ) (hε : 0 ≤ ε) : ℝ :=
  (ladderPresentation q ε hε).pathDist
    (Term.var (LadderSpace.a q 0)) (Term.var (LadderSpace.b q 0))

/-- Definitional unfolding of `ladderPathDist`. -/
theorem ladderPathDist_def (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] (ε : ℝ) (hε : 0 ≤ ε) :
    ladderPathDist q ε hε =
      (ladderPresentation q ε hε).pathDist
        (Term.var (LadderSpace.a q 0)) (Term.var (LadderSpace.b q 0)) := rfl

/-- The distance between `freeEta` images of `a_0` and `b_0` in `FreeRealization` equals
`ladderPathDist q ε hε`. -/
theorem dist_freeEta_ladderPresentation (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    (ε : ℝ) (hε : 0 ≤ ε) :
    dist (freeEta (ladderPresentation q ε hε) (LadderSpace.a q 0))
         (freeEta (ladderPresentation q ε hε) (LadderSpace.b q 0)) =
      ladderPathDist q ε hε := by
  rw [dist_freeEta_eq_pathDist, ladderPathDist_def]

/-- Total real-valued extension `ε ↦ δ_ε(a_0, b_0)` of `ladderPathDist` to `ℝ`, agreeing with
`ladderPathDist` for `0 ≤ ε` and vanishing for `ε < 0`. -/
noncomputable def ladderDistFun (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] (ε : ℝ) : ℝ :=
  if hε : 0 ≤ ε then ladderPathDist q ε hε else 0

/-- Definitional unfolding of `ladderDistFun`. -/
theorem ladderDistFun_def (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] (ε : ℝ) :
    ladderDistFun q ε = if hε : 0 ≤ ε then ladderPathDist q ε hε else 0 := rfl

/-- For nonnegative `ε`, `ladderDistFun q ε` agrees with `ladderPathDist q ε hε`. -/
@[grind =] theorem ladderDistFun_of_nonneg (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    {ε : ℝ} (hε : 0 ≤ ε) : ladderDistFun q ε = ladderPathDist q ε hε := by
  simp [ladderDistFun, hε]

/-- For negative `ε`, `ladderDistFun q ε` evaluates to `0`. -/
theorem ladderDistFun_of_neg (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    {ε : ℝ} (hε : ε < 0) : ladderDistFun q ε = 0 := by
  simp [ladderDistFun, not_le_of_gt hε]

/-! ### Exact Path-Distance Formula and Finite-Stage Infrastructure -/

section PathAnalysis

private def termVar {X : Type*} : Language.empty.Term X → X
  | .var x => x
  | .func σ _ => isEmptyElim σ

@[simp] private lemma termVar_var {X : Type*} (x : X) :
    termVar (Term.var x : Language.empty.Term X) = x := rfl

private def baseIsSimple {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G} :
    ∀ {u v : Language.empty.Term (LadderSpace q)}, BaseEdge P u v → Prop
  | _, _, .gen x y => x.gen.level = y.gen.level
  | _, _, .diamOne _ _ => False
  | _, _, .lawFwd j _ => isEmptyElim j
  | _, _, .lawBwd j _ => isEmptyElim j
  | _, _, .groundFwd _ => True
  | _, _, .groundBwd _ => True

private noncomputable def baseRailCost {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G} :
    ∀ {u v : Language.empty.Term (LadderSpace q)}, BaseEdge P u v → ℝ
  | _, _, .groundFwd g => (P.grounds g).tol
  | _, _, .groundBwd g => (P.grounds g).tol
  | _, _, _ => 0

private noncomputable def baseRungCost {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G} :
    ∀ {u v : Language.empty.Term (LadderSpace q)}, BaseEdge P u v → ℝ
  | _, _, .gen x y => dist x y
  | _, _, .diamOne _ _ => 1
  | _, _, .lawFwd j _ => isEmptyElim j
  | _, _, .lawBwd j _ => isEmptyElim j
  | _, _, .groundFwd _ => 0
  | _, _, .groundBwd _ => 0

private def edgeIsSimple {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G} :
    ∀ {s t : Language.empty.Term (LadderSpace q)}, ElemEdge P s t → Prop
  | _, _, .mk _ base => baseIsSimple base

private noncomputable def edgeRailCost {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G} :
    ∀ {s t : Language.empty.Term (LadderSpace q)}, ElemEdge P s t → ℝ
  | _, _, .mk _ base => baseRailCost base

private noncomputable def edgeRungCost {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G} :
    ∀ {s t : Language.empty.Term (LadderSpace q)}, ElemEdge P s t → ℝ
  | _, _, .mk _ base => baseRungCost base

private def pathIsSimple {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G} :
    ∀ {s t : Language.empty.Term (LadderSpace q)}, TermPath P s t → Prop
  | _, _, .nil _ => True
  | _, _, .cons e rest => edgeIsSimple e ∧ pathIsSimple rest

private noncomputable def pathRailCost {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G} :
    ∀ {s t : Language.empty.Term (LadderSpace q)}, TermPath P s t → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons e rest => edgeRailCost e + pathRailCost rest

private noncomputable def pathRungCost {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G} :
    ∀ {s t : Language.empty.Term (LadderSpace q)}, TermPath P s t → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons e rest => edgeRungCost e + pathRungCost rest

private noncomputable def pathMaxLevel {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G} :
    ∀ {s t : Language.empty.Term (LadderSpace q)}, TermPath P s t → ℕ
  | _, _, .nil s => (termVar s).gen.level
  | s, _, .cons _ rest => max (termVar s).gen.level (pathMaxLevel rest)

private lemma start_le_pathMaxLevel {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G} :
    ∀ {s t : Language.empty.Term (LadderSpace q)} (p : TermPath P s t),
      (termVar s).gen.level ≤ pathMaxLevel p
  | _, _, .nil _ => le_rfl
  | _, _, .cons _ _ => le_max_left _ _

private lemma baseCost_eq_rail_add_rung {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G}
    {u v : Language.empty.Term (LadderSpace q)} (b : BaseEdge P u v) :
    b.cost = baseRailCost b + baseRungCost b := by
  cases b with
  | gen x y => simp [baseRailCost, baseRungCost]
  | diamOne s t => simp [baseRailCost, baseRungCost]
  | lawFwd j _ => cases j
  | lawBwd j _ => cases j
  | groundFwd g => simp [baseRailCost, baseRungCost]
  | groundBwd g => simp [baseRailCost, baseRungCost]

private lemma edgeCost_eq_rail_add_rung {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G}
    {s t : Language.empty.Term (LadderSpace q)} (e : ElemEdge P s t) :
    e.cost = edgeRailCost e + edgeRungCost e := by
  cases e with
  | mk ctx base =>
    cases ctx with
    | hole =>
      rw [ElemEdge.cost_mk, TermContext.weight_hole, one_mul]
      exact baseCost_eq_rail_add_rung base
    | step σ _ _ _ => exact isEmptyElim σ

private lemma edgeRungCost_nonneg {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G}
    {s t : Language.empty.Term (LadderSpace q)} (e : ElemEdge P s t) :
    0 ≤ edgeRungCost e := by
  cases e with
  | mk ctx base =>
    cases base with
    | gen => exact dist_nonneg
    | diamOne => exact zero_le_one
    | lawFwd j _ => cases j
    | lawBwd j _ => cases j
    | groundFwd => exact le_rfl
    | groundBwd => exact le_rfl

private lemma pathRungCost_nonneg {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G} :
    ∀ {s t : Language.empty.Term (LadderSpace q)} (p : TermPath P s t), 0 ≤ pathRungCost p
  | _, _, .nil _ => le_rfl
  | _, _, .cons e rest => add_nonneg (edgeRungCost_nonneg e) (pathRungCost_nonneg rest)

private lemma pathCost_eq_rail_add_rung {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G} :
    ∀ {s t : Language.empty.Term (LadderSpace q)} (p : TermPath P s t),
      p.cost = pathRailCost p + pathRungCost p
  | _, _, .nil _ => by simp [pathRailCost, pathRungCost]
  | _, _, .cons e rest => by
    rw [TermPath.cost_cons, edgeCost_eq_rail_add_rung, pathCost_eq_rail_add_rung rest]
    simp only [pathRailCost, pathRungCost]; ring

private lemma one_le_edgeCost_of_not_simple {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G}
    {s t : Language.empty.Term (LadderSpace q)} {e : ElemEdge P s t}
    (he : ¬ edgeIsSimple e) : 1 ≤ e.cost := by
  cases e with
  | mk ctx base =>
    cases ctx with
    | hole =>
      rw [ElemEdge.cost_mk, TermContext.weight_hole, one_mul]
      cases base with
      | gen x y =>
        have hne_lv : x.gen.level ≠ y.gen.level := he
        have hxy : x ≠ y := fun h ↦ hne_lv (congrArg (fun z ↦ z.gen.level) h)
        have hdist : dist x y = 1 := by
          simp [LadderSpace.dist_eq_ladderDist, LadderSpace.ladderDist, hxy, hne_lv]
        simp [hdist]
      | diamOne => simp
      | lawFwd j _ => cases j
      | lawBwd j _ => cases j
      | groundFwd => exact (he trivial).elim
      | groundBwd => exact (he trivial).elim
    | step σ _ _ _ => exact isEmptyElim σ

private lemma one_le_pathCost_of_not_simple {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G} :
    ∀ {s t : Language.empty.Term (LadderSpace q)} {p : TermPath P s t},
      ¬ pathIsSimple p → 1 ≤ p.cost
  | _, _, .nil _, hp => (hp trivial).elim
  | _, _, .cons e rest, hp => by
    rw [TermPath.cost_cons]
    by_cases he : edgeIsSimple e
    · have hrest : ¬ pathIsSimple rest := fun h ↦ hp ⟨he, h⟩
      exact le_add_of_nonneg_of_le e.cost_nonneg (one_le_pathCost_of_not_simple hrest)
    · exact le_add_of_le_of_nonneg (one_le_edgeCost_of_not_simple he) rest.cost_nonneg

private lemma simple_edge_step_info {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G} {ε : ℝ} {hε : 0 ≤ ε}
    (hground : ∀ g : G, ∃ (isB : Bool) (n : ℕ), P.grounds g =
      if isB then
        ⟨Term.var (LadderSpace.b q n), Term.var (LadderSpace.b q (n + 1)), ε, hε⟩
      else
        ⟨Term.var (LadderSpace.a q n), Term.var (LadderSpace.a q (n + 1)), ε, hε⟩)
    {s u : Language.empty.Term (LadderSpace q)} (e : ElemEdge P s u) (he : edgeIsSimple e) :
    ((termVar s).gen.level = (termVar u).gen.level ∧
      edgeRailCost e = 0 ∧
      ((termVar s).gen.isB ≠ (termVar u).gen.isB →
        edgeRungCost e = q ^ (termVar s).gen.level)) ∨
    ((termVar s).gen.isB = (termVar u).gen.isB ∧
      ((termVar u).gen.level = (termVar s).gen.level + 1 ∨
        (termVar s).gen.level = (termVar u).gen.level + 1) ∧
      edgeRailCost e = ε) := by
  cases e with
  | mk ctx base =>
    cases ctx with
    | hole =>
      simp only [TermContext.plug_hole]
      cases base with
      | gen x y =>
        have hlv : x.gen.level = y.gen.level := he
        left
        refine ⟨hlv, rfl, fun hne ↦ ?_⟩
        have hxy : x ≠ y := fun h ↦ hne (congrArg (fun z ↦ z.gen.isB) h)
        change dist x y = q ^ x.gen.level
        simp [LadderSpace.dist_eq_ladderDist, LadderSpace.ladderDist, hxy, hlv]
      | diamOne => exact he.elim
      | lawFwd j _ => cases j
      | lawBwd j _ => cases j
      | groundFwd g =>
        right
        obtain ⟨isB, n, hg⟩ := hground g
        change (termVar (P.grounds g).lhs).gen.isB = (termVar (P.grounds g).rhs).gen.isB ∧
          ((termVar (P.grounds g).rhs).gen.level = (termVar (P.grounds g).lhs).gen.level + 1 ∨
            (termVar (P.grounds g).lhs).gen.level = (termVar (P.grounds g).rhs).gen.level + 1) ∧
          (P.grounds g).tol = ε
        rw [hg]
        cases isB <;> simp
      | groundBwd g =>
        right
        obtain ⟨isB, n, hg⟩ := hground g
        change (termVar (P.grounds g).rhs).gen.isB = (termVar (P.grounds g).lhs).gen.isB ∧
          ((termVar (P.grounds g).lhs).gen.level = (termVar (P.grounds g).rhs).gen.level + 1 ∨
            (termVar (P.grounds g).rhs).gen.level = (termVar (P.grounds g).lhs).gen.level + 1) ∧
          (P.grounds g).tol = ε
        rw [hg]
        cases isB <;> simp
    | step σ _ _ _ => exact isEmptyElim σ

private lemma rail_lower_of_simple {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G} {ε : ℝ} {hε : 0 ≤ ε}
    (hground : ∀ g : G, ∃ (isB : Bool) (n : ℕ), P.grounds g =
      if isB then
        ⟨Term.var (LadderSpace.b q n), Term.var (LadderSpace.b q (n + 1)), ε, hε⟩
      else
        ⟨Term.var (LadderSpace.a q n), Term.var (LadderSpace.a q (n + 1)), ε, hε⟩) :
    ∀ {s t : Language.empty.Term (LadderSpace q)} (p : TermPath P s t),
      pathIsSimple p →
      (2 * (pathMaxLevel p : ℝ) - ((termVar s).gen.level : ℝ) - ((termVar t).gen.level : ℝ)) * ε ≤
        pathRailCost p
  | _, _, .nil _, _ => by
    simp only [pathMaxLevel, pathRailCost]
    ring_nf
    exact le_rfl
  | s, t, .cons (u := u) e rest, hp => by
    have ih := rail_lower_of_simple hground rest hp.2
    have hstart : (termVar u).gen.level ≤ pathMaxLevel rest := start_le_pathMaxLevel rest
    have hstartR : ((termVar u).gen.level : ℝ) ≤ (pathMaxLevel rest : ℝ) := Nat.cast_le.mpr hstart
    rw [pathRailCost]
    rcases simple_edge_step_info hground e hp.1 with
      ⟨hlv, hrc, _⟩ | ⟨_, hstep, hrc⟩
    · have hmax : pathMaxLevel (.cons e rest) = pathMaxLevel rest :=
        max_eq_right (hlv ▸ hstart)
      rw [hmax, hrc, zero_add, hlv]
      exact ih
    · rw [hrc]
      have hbound :
          2 * (pathMaxLevel (.cons e rest) : ℝ) -
            ((termVar s).gen.level : ℝ) - ((termVar t).gen.level : ℝ) ≤
            (2 * (pathMaxLevel rest : ℝ) -
              ((termVar u).gen.level : ℝ) - ((termVar t).gen.level : ℝ)) + 1 := by
        rcases le_or_gt (termVar s).gen.level (pathMaxLevel rest) with hle | hgt
        · have hmax : pathMaxLevel (.cons e rest) = pathMaxLevel rest := max_eq_right hle
          rw [hmax]
          rcases hstep with h1 | h1
          · have h1R : ((termVar u).gen.level : ℝ) = ((termVar s).gen.level : ℝ) + 1 := by
              exact_mod_cast h1
            linarith
          · have h1R : ((termVar s).gen.level : ℝ) = ((termVar u).gen.level : ℝ) + 1 := by
              exact_mod_cast h1
            linarith
        · rcases hstep with h1 | h1
          · omega
          · have hu_eq : (termVar u).gen.level = pathMaxLevel rest := by omega
            have hs_eq : (termVar s).gen.level = pathMaxLevel rest + 1 := by omega
            have hmax : pathMaxLevel (.cons e rest) = pathMaxLevel rest + 1 := by
              change max (termVar s).gen.level (pathMaxLevel rest) = pathMaxLevel rest + 1
              rw [hs_eq]
              exact max_eq_left (Nat.le_succ _)
            rw [hmax, hs_eq, hu_eq]
            push_cast
            linarith
      calc
        (2 * (pathMaxLevel (.cons e rest) : ℝ) -
          ((termVar s).gen.level : ℝ) - ((termVar t).gen.level : ℝ)) * ε
            ≤ ((2 * (pathMaxLevel rest : ℝ) -
                ((termVar u).gen.level : ℝ) - ((termVar t).gen.level : ℝ)) + 1) * ε :=
              mul_le_mul_of_nonneg_right hbound hε
        _ = ε + (2 * (pathMaxLevel rest : ℝ) -
              ((termVar u).gen.level : ℝ) - ((termVar t).gen.level : ℝ)) * ε := by ring
        _ ≤ ε + pathRailCost rest := add_le_add le_rfl ih

private lemma rung_lower_of_simple {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G} {ε : ℝ} {hε : 0 ≤ ε}
    (hground : ∀ g : G, ∃ (isB : Bool) (n : ℕ), P.grounds g =
      if isB then
        ⟨Term.var (LadderSpace.b q n), Term.var (LadderSpace.b q (n + 1)), ε, hε⟩
      else
        ⟨Term.var (LadderSpace.a q n), Term.var (LadderSpace.a q (n + 1)), ε, hε⟩) :
    ∀ {s t : Language.empty.Term (LadderSpace q)} (p : TermPath P s t),
      pathIsSimple p → (termVar s).gen.isB ≠ (termVar t).gen.isB →
      q ^ pathMaxLevel p ≤ pathRungCost p
  | _, _, .nil _, _, hb => (hb rfl).elim
  | s, t, .cons (u := u) e rest, hp, hb => by
    have hq0 : 0 ≤ q := (LadderSpace.q_pos q).le
    have hq1 : q ≤ 1 := (LadderSpace.q_lt_one q).le
    rw [pathRungCost]
    by_cases hsu : (termVar s).gen.isB = (termVar u).gen.isB
    · have hut : (termVar u).gen.isB ≠ (termVar t).gen.isB := hsu ▸ hb
      have ih := rung_lower_of_simple hground rest hp.2 hut
      have hpow : q ^ pathMaxLevel (.cons e rest) ≤ q ^ pathMaxLevel rest :=
        pow_right_anti₀ hq0 hq1 (le_max_right _ _)
      exact hpow.trans (ih.trans (le_add_of_nonneg_left (edgeRungCost_nonneg e)))
    · rcases simple_edge_step_info hground e hp.1 with
        ⟨_, _, hrung⟩ | ⟨hbis, _, _⟩
      · have heq := hrung hsu
        have hpow : q ^ pathMaxLevel (.cons e rest) ≤ q ^ (termVar s).gen.level :=
          pow_right_anti₀ hq0 hq1 (le_max_left _ _)
        rw [← heq] at hpow
        exact hpow.trans (le_add_of_nonneg_right (pathRungCost_nonneg rest))
      · exact (hsu hbis).elim

private lemma exists_nat_cost_le_of_ground {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G} {ε : ℝ} {hε : 0 ≤ ε}
    (hground : ∀ g : G, ∃ (isB : Bool) (n : ℕ), P.grounds g =
      if isB then
        ⟨Term.var (LadderSpace.b q n), Term.var (LadderSpace.b q (n + 1)), ε, hε⟩
      else
        ⟨Term.var (LadderSpace.a q n), Term.var (LadderSpace.a q (n + 1)), ε, hε⟩)
    (p : TermPath P (Term.var (LadderSpace.a q 0)) (Term.var (LadderSpace.b q 0))) :
    ∃ n : ℕ, 2 * (n : ℝ) * ε + q ^ n ≤ p.cost := by
  by_cases hp : pathIsSimple p
  · refine ⟨pathMaxLevel p, ?_⟩
    have hrail := rail_lower_of_simple hground p hp
    simp only [termVar_var, LadderSpace.gen_a, LadderSpace.gen_b, LadderGen.level_a,
      LadderGen.level_b, Nat.cast_zero, sub_zero] at hrail
    have hrung := rung_lower_of_simple hground p hp (by simp)
    rw [pathCost_eq_rail_add_rung p]
    exact add_le_add hrail hrung
  · refine ⟨0, ?_⟩
    simpa using one_le_pathCost_of_not_simple hp

private lemma pathMaxLevel_le_of_simple_bound {q : ℝ} [Fact (0 < q)] [Fact (q < 1)] {G : Type*}
    {P : QuantPresentation Language.empty (LadderSpace q) Empty G} {N : ℕ}
    (hbound : ∀ g : G,
      (termVar (P.grounds g).lhs).gen.level ≤ N ∧ (termVar (P.grounds g).rhs).gen.level ≤ N) :
    ∀ {s t : Language.empty.Term (LadderSpace q)} (p : TermPath P s t),
      pathIsSimple p → (termVar s).gen.level ≤ N → pathMaxLevel p ≤ N
  | _, _, .nil _, _, hs => hs
  | _, _, .cons (u := u) e rest, hp, hs => by
    have hu : (termVar u).gen.level ≤ N := by
      cases e with
      | mk ctx base =>
        cases ctx with
        | hole =>
          simp only [TermContext.plug_hole] at hs ⊢
          cases base with
          | gen x y =>
            have hlv : x.gen.level = y.gen.level := hp.1
            simpa [← hlv] using hs
          | diamOne => exact hp.1.elim
          | lawFwd j _ => cases j
          | lawBwd j _ => cases j
          | groundFwd g => exact (hbound g).2
          | groundBwd g => exact (hbound g).1
        | step σ _ _ _ => exact isEmptyElim σ
    exact max_le hs (pathMaxLevel_le_of_simple_bound hbound rest hp.2 hu)

private lemma ladderPresentation_ground_shape (q : ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ g : Bool × ℕ, ∃ (isB : Bool) (n : ℕ), (ladderPresentation q ε hε).grounds g =
      if isB then
        ⟨Term.var (LadderSpace.b q n), Term.var (LadderSpace.b q (n + 1)), ε, hε⟩
      else
        ⟨Term.var (LadderSpace.a q n), Term.var (LadderSpace.a q (n + 1)), ε, hε⟩ := by
  rintro ⟨isB, n⟩
  refine ⟨isB, n, ?_⟩
  cases isB <;> simp

private noncomputable def aStepEdge (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] (ε : ℝ) (hε : 0 ≤ ε)
    (n : ℕ) : ElemEdge (ladderPresentation q ε hε)
      (Term.var (LadderSpace.a q n)) (Term.var (LadderSpace.a q (n + 1))) :=
  ElemEdge.ofBase (.groundFwd (false, n))

private noncomputable def bStepEdge (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] (ε : ℝ) (hε : 0 ≤ ε)
    (n : ℕ) : ElemEdge (ladderPresentation q ε hε)
      (Term.var (LadderSpace.b q (n + 1))) (Term.var (LadderSpace.b q n)) :=
  ElemEdge.ofBase (.groundBwd (true, n))

private lemma cost_aStepEdge (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] (ε : ℝ) (hε : 0 ≤ ε)
    (n : ℕ) : (aStepEdge q ε hε n).cost = ε := by
  change (ElemEdge.ofBase (BaseEdge.groundFwd (P := ladderPresentation q ε hε) (false, n))).cost = ε
  rw [ElemEdge.cost_ofBase, BaseEdge.cost_groundFwd, ladderPresentation_grounds_false]

private lemma cost_bStepEdge (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] (ε : ℝ) (hε : 0 ≤ ε)
    (n : ℕ) : (bStepEdge q ε hε n).cost = ε := by
  change (ElemEdge.ofBase (BaseEdge.groundBwd (P := ladderPresentation q ε hε) (true, n))).cost = ε
  rw [ElemEdge.cost_ofBase, BaseEdge.cost_groundBwd, ladderPresentation_grounds_true]

private noncomputable def aRailPath (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ n : ℕ, TermPath (ladderPresentation q ε hε)
      (Term.var (LadderSpace.a q 0)) (Term.var (LadderSpace.a q n))
  | 0 => .nil _
  | n + 1 => (aRailPath q ε hε n).append (TermPath.single (aStepEdge q ε hε n))

private lemma cost_aRailPath (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ n : ℕ, (aRailPath q ε hε n).cost = (n : ℝ) * ε
  | 0 => by simp [aRailPath]
  | n + 1 => by
    rw [aRailPath, TermPath.cost_append, cost_aRailPath q ε hε n, TermPath.cost_single,
      cost_aStepEdge]
    push_cast
    ring

private noncomputable def bRailPath (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ n : ℕ, TermPath (ladderPresentation q ε hε)
      (Term.var (LadderSpace.b q n)) (Term.var (LadderSpace.b q 0))
  | 0 => .nil _
  | n + 1 => (TermPath.single (bStepEdge q ε hε n)).append (bRailPath q ε hε n)

private lemma cost_bRailPath (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ n : ℕ, (bRailPath q ε hε n).cost = (n : ℝ) * ε
  | 0 => by simp [bRailPath]
  | n + 1 => by
    rw [bRailPath, TermPath.cost_append, cost_bRailPath q ε hε n, TermPath.cost_single,
      cost_bStepEdge]
    push_cast
    ring

private noncomputable def ladderWitnessPath (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) : TermPath (ladderPresentation q ε hε)
      (Term.var (LadderSpace.a q 0)) (Term.var (LadderSpace.b q 0)) :=
  (aRailPath q ε hε n).append
    ((TermPath.single (.ofBase (.gen (LadderSpace.a q n) (LadderSpace.b q n)))).append
      (bRailPath q ε hε n))

private lemma cost_ladderWitnessPath (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] (ε : ℝ) (hε : 0 ≤ ε)
    (n : ℕ) : (ladderWitnessPath q ε hε n).cost = 2 * (n : ℝ) * ε + q ^ n := by
  rw [ladderWitnessPath, TermPath.cost_append, TermPath.cost_append, cost_aRailPath,
    TermPath.cost_single, ElemEdge.cost_ofBase, BaseEdge.cost_gen, LadderSpace.dist_a_b,
    cost_bRailPath]
  ring

private lemma bddBelow_ladderRange (q : ℝ) [Fact (0 < q)] (ε : ℝ) (hε : 0 ≤ ε) :
    BddBelow (Set.range fun n : ℕ ↦ 2 * (n : ℝ) * ε + q ^ n) :=
  ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n)) hε)
      (pow_nonneg (LadderSpace.q_pos q).le n)⟩

end PathAnalysis

/-! ### Exact Path-Distance Formula and Continuity/Asymptotic Behavior -/

/-- For every `n : ℕ`, `ladderPathDist q ε hε` is bounded above by `2 * n * ε + q ^ n`. -/
theorem ladderPathDist_le_formula (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) :
    ladderPathDist q ε hε ≤ 2 * (n : ℝ) * ε + q ^ n := by
  rw [ladderPathDist_def]
  exact ((ladderPresentation q ε hε).pathDist_le_cost (ladderWitnessPath q ε hε n)).trans_eq
    (cost_ladderWitnessPath q ε hε n)

/-- Exact path-distance formula in the ladder presentation:
`δ_ε(a_0, b_0) = inf_{n ≥ 0} (2 n ε + q ^ n)`. -/
theorem ladderPathDist_eq_sInf (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    (ε : ℝ) (hε : 0 ≤ ε) :
    ladderPathDist q ε hε = sInf (Set.range fun n : ℕ ↦ 2 * (n : ℝ) * ε + q ^ n) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨n, rfl⟩
    exact ladderPathDist_le_formula q ε hε n
  · rw [ladderPathDist_def, QuantPresentation.le_pathDist_iff]
    intro p
    obtain ⟨n, hn⟩ := exists_nat_cost_le_of_ground (ladderPresentation_ground_shape q ε hε) p
    exact (csInf_le (bddBelow_ladderRange q ε hε) ⟨n, rfl⟩).trans hn

/-- For `0 ≤ ε`, `ladderDistFun q ε` equals `sInf (Set.range fun n : ℕ ↦ 2 * n * ε + q ^ n)`. -/
theorem ladderDistFun_eq_sInf (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    {ε : ℝ} (hε : 0 ≤ ε) :
    ladderDistFun q ε = sInf (Set.range fun n : ℕ ↦ 2 * (n : ℝ) * ε + q ^ n) := by
  rw [ladderDistFun_of_nonneg q hε, ladderPathDist_eq_sInf]

/-- At tolerance `ε = 0`, the free path distance between `a_0` and `b_0` vanishes. -/
theorem ladderPathDist_zero (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] :
    ladderPathDist q 0 le_rfl = 0 := by
  refine le_antisymm ?_ ?_
  · have hlim : Tendsto (fun n : ℕ ↦ q ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (LadderSpace.q_pos q).le (LadderSpace.q_lt_one q)
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n ↦ ?_
    simpa using ladderPathDist_le_formula q 0 le_rfl n
  · rw [ladderPathDist_def]
    exact (ladderPresentation q 0 le_rfl).pathDist_nonneg _ _

@[simp, grind =] theorem ladderDistFun_zero (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] :
    ladderDistFun q 0 = 0 := by
  rw [ladderDistFun_of_nonneg q le_rfl, ladderPathDist_zero]

section Asymptotics

private lemma log_inv_pos (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] : 0 < Real.log (1 / q) :=
  Real.log_pos (one_lt_one_div (LadderSpace.q_pos q) (LadderSpace.q_lt_one q))

private lemma exp_neg_log_inv_mul (q : ℝ) [Fact (0 < q)] (n : ℕ) :
    Real.exp (-Real.log (1 / q) * (n : ℝ)) = q ^ n := by
  rw [one_div, Real.log_inv, neg_neg, mul_comm, Real.exp_nat_mul,
    Real.exp_log (LadderSpace.q_pos q)]

/-- Lower bound on `ladderPathDist q ε` by the continuous global minimum of
`u ↦ 2 u ε + exp (-log (1 / q) * u)`. -/
theorem continuousMin_le_ladderPathDist (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    {ε : ℝ} (hε : 0 < ε) :
    (2 * ε / Real.log (1 / q)) * (Real.log (Real.log (1 / q) / (2 * ε)) + 1) ≤
      ladderPathDist q ε hε.le := by
  set c : ℝ := Real.log (1 / q)
  have hc : 0 < c := log_inv_pos q
  set uStar : ℝ := (1 / c) * Real.log (c / (2 * ε))
  rw [ladderPathDist_eq_sInf]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨n, rfl⟩
  have h1 : 1 + (-c * ((n : ℝ) - uStar)) ≤ Real.exp (-c * ((n : ℝ) - uStar)) := by
    linarith [Real.add_one_le_exp (-c * ((n : ℝ) - uStar))]
  have hexp_split : Real.exp (-c * ((n : ℝ) - uStar)) = (c / (2 * ε)) * q ^ n := by
    have hmul : -c * ((n : ℝ) - uStar) = -c * (n : ℝ) + c * uStar := by ring
    have hexp_pos_uStar : Real.exp (c * uStar) = c / (2 * ε) := by
      have hcu : c * uStar = Real.log (c / (2 * ε)) := by
        dsimp [uStar]
        field_simp [hc.ne']
      rw [hcu, Real.exp_log (div_pos hc (by linarith))]
    rw [hmul, Real.exp_add, exp_neg_log_inv_mul q n, hexp_pos_uStar, mul_comm]
  rw [hexp_split] at h1
  have hk : 0 < 2 * ε / c := div_pos (by linarith) hc
  have h2 := mul_le_mul_of_nonneg_left h1 hk.le
  have hleft : (2 * ε / c) * (1 + (-c * ((n : ℝ) - uStar))) =
      (2 * ε / c) * (Real.log (c / (2 * ε)) + 1) - 2 * (n : ℝ) * ε := by
    dsimp [uStar]
    field_simp [hc.ne']
    ring
  have hright : (2 * ε / c) * ((c / (2 * ε)) * q ^ n) = q ^ n := by
    field_simp [hc.ne', hε.ne']
  rw [hleft, hright] at h2
  linarith

/-- Upper bound on `ladderPathDist q ε` within `2 * ε` of the continuous global minimum when
`0 < ε ≤ Real.log (1 / q) / 2`. -/
theorem ladderPathDist_le_continuousMin_add (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ Real.log (1 / q) / 2) :
    ladderPathDist q ε hε₀.le ≤
      (2 * ε / Real.log (1 / q)) * (Real.log (Real.log (1 / q) / (2 * ε)) + 1) + 2 * ε := by
  set c : ℝ := Real.log (1 / q)
  have hc : 0 < c := log_inv_pos q
  set uStar : ℝ := (1 / c) * Real.log (c / (2 * ε))
  have huStar_nonneg : 0 ≤ uStar := by
    have hge1 : 1 ≤ c / (2 * ε) := (one_le_div (by linarith)).mpr (by linarith)
    exact mul_nonneg (div_nonneg zero_le_one hc.le) (Real.log_nonneg hge1)
  let n : ℕ := Nat.ceil uStar
  have hn_ge : uStar ≤ (n : ℝ) := Nat.le_ceil uStar
  have hn_lt : (n : ℝ) < uStar + 1 := Nat.ceil_lt_add_one huStar_nonneg
  have hlin : 2 * (n : ℝ) * ε ≤ 2 * uStar * ε + 2 * ε := by nlinarith
  have hexp_le : q ^ n ≤ 2 * ε / c := by
    rw [← exp_neg_log_inv_mul q n]
    have hexp_uStar : Real.exp (-c * uStar) = 2 * ε / c := by
      have hcu : -c * uStar = -Real.log (c / (2 * ε)) := by
        dsimp [uStar]
        field_simp [hc.ne']
      rw [hcu, Real.exp_neg, Real.exp_log (div_pos hc (by linarith)), inv_div]
    rw [← hexp_uStar]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hmin_eq : 2 * uStar * ε + 2 * ε / c =
      (2 * ε / c) * (Real.log (c / (2 * ε)) + 1) := by
    dsimp [uStar]
    field_simp [hc.ne']
  calc
    ladderPathDist q ε hε₀.le ≤ 2 * (n : ℝ) * ε + q ^ n :=
      ladderPathDist_le_formula q ε hε₀.le n
    _ ≤ (2 * uStar * ε + 2 * ε) + 2 * ε / c := add_le_add hlin hexp_le
    _ = (2 * ε / c) * (Real.log (c / (2 * ε)) + 1) + 2 * ε := by linarith [hmin_eq]

/-- Explicit `O(ε)` error estimate comparing `ladderPathDist q ε` with its leading term
`(2 / Real.log (1 / q)) * ε * Real.log (1 / ε)` for `0 < ε ≤ Real.log (1 / q) / 2`. -/
theorem abs_ladderPathDist_sub_le (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ Real.log (1 / q) / 2) :
    |ladderPathDist q ε hε₀.le - (2 / Real.log (1 / q)) * ε * Real.log (1 / ε)| ≤
      (|(2 / Real.log (1 / q)) * (Real.log (Real.log (1 / q) / 2) + 1)| + 2) * ε := by
  set c : ℝ := Real.log (1 / q)
  have hc : 0 < c := log_inv_pos q
  have hlog_expand : Real.log (c / (2 * ε)) = Real.log (c / 2) + Real.log (1 / ε) := by
    have hmul : c / (2 * ε) = (c / 2) * (1 / ε) := by ring
    rw [hmul, Real.log_mul (by positivity) (by positivity)]
  have hmin_rewrite :
      (2 * ε / c) * (Real.log (c / (2 * ε)) + 1) =
        (2 / c) * ε * Real.log (1 / ε) +
          ((2 / c) * (Real.log (c / 2) + 1)) * ε := by
    rw [hlog_expand]
    ring
  have hlo := continuousMin_le_ladderPathDist q hε₀
  have hhi := ladderPathDist_le_continuousMin_add q hε₀ hε₁
  rw [hmin_rewrite] at hlo hhi
  set A : ℝ := (2 / c) * (Real.log (c / 2) + 1)
  have hneg : -((|A| + 2) * ε) ≤
      ladderPathDist q ε hε₀.le - (2 / c) * ε * Real.log (1 / ε) := by
    have habs : -|A| ≤ A := neg_abs_le A
    nlinarith
  have hpos : ladderPathDist q ε hε₀.le - (2 / c) * ε * Real.log (1 / ε) ≤
      (|A| + 2) * ε := by
    have habs : A ≤ |A| := le_abs_self A
    nlinarith
  exact abs_le.mpr ⟨hneg, hpos⟩

/-- Asymptotic expansion `δ_ε(a_0, b_0) = (2 / log (1 / q)) * ε * log (1 / ε) + O(ε)` as
`ε → 0⁺`. -/
theorem isBigO_ladderDist_sub (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] :
    (fun ε : ℝ ↦ ladderDistFun q ε - (2 / Real.log (1 / q)) * ε * Real.log (1 / ε))
      =O[𝓝[>] (0 : ℝ)] id := by
  have hc : 0 < Real.log (1 / q) := log_inv_pos q
  let C : ℝ := |(2 / Real.log (1 / q)) * (Real.log (Real.log (1 / q) / 2) + 1)| + 2
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioc_mem_nhdsGT (half_pos hc)] with ε hε
  have hε₀ : 0 < ε := hε.1
  have hε₁ : ε ≤ Real.log (1 / q) / 2 := hε.2
  rw [ladderDistFun_of_nonneg q hε₀.le, Real.norm_eq_abs, Real.norm_eq_abs,
    id_eq, abs_of_pos hε₀]
  exact abs_ladderPathDist_sub_le q hε₀ hε₁

/-- As `ε → 0⁺`, `ladderDistFun q ε` converges to `0`. -/
theorem tendsto_ladderDistFun_nhdsGT_zero (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] :
    Tendsto (ladderDistFun q) (𝓝[>] 0) (𝓝 0) := by
  have hrem : Tendsto
      (fun ε : ℝ ↦ ladderDistFun q ε - (2 / Real.log (1 / q)) * ε * Real.log (1 / ε))
      (𝓝[>] 0) (𝓝 0) :=
    (isBigO_ladderDist_sub q).trans_tendsto (continuousWithinAt_id.tendsto)
  have hmul_log : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x * Real.log x) 0 := Real.continuous_mul_log.continuousAt
    have h0 : (0 : ℝ) * Real.log 0 = 0 := zero_mul _
    simpa only [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlead_aux : Tendsto (fun ε : ℝ ↦ -(2 / Real.log (1 / q)) * (ε * Real.log ε))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hmul_log
  have hlead : Tendsto (fun ε : ℝ ↦ (2 / Real.log (1 / q)) * ε * Real.log (1 / ε))
      (𝓝[>] 0) (𝓝 0) := by
    refine hlead_aux.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    rw [one_div ε, Real.log_inv]
    ring
  simpa only [sub_add_cancel, add_zero] using hrem.add hlead

/-- `ladderDistFun q` is right-continuous at `0` on `Set.Ici 0`. -/
theorem continuousWithinAt_ladderDistFun_zero (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] :
    ContinuousWithinAt (ladderDistFun q) (Set.Ici 0) 0 := by
  rw [ContinuousWithinAt, ladderDistFun_zero]
  have hIci : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
    ext x
    simp [le_iff_eq_or_lt, eq_comm]
  rw [hIci, nhdsWithin_insert]
  refine Tendsto.sup ?_ (tendsto_ladderDistFun_nhdsGT_zero q)
  rw [tendsto_pure_left]
  intro s hs
  rw [ladderDistFun_zero]
  exact mem_of_mem_nhds hs

/-- The difference quotient `(ladderDistFun q ε - ladderDistFun q 0) / ε` diverges to `+∞` as
`ε → 0⁺`. -/
theorem tendsto_ladderDistFun_div_atTop (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] :
    Tendsto (fun ε : ℝ ↦ (ladderDistFun q ε - ladderDistFun q 0) / ε) (𝓝[>] 0) atTop := by
  set c : ℝ := Real.log (1 / q)
  have hc : 0 < c := log_inv_pos q
  have harg : Tendsto (fun ε : ℝ ↦ c / (2 * ε)) (𝓝[>] 0) atTop := by
    have hmul : Tendsto (fun ε : ℝ ↦ (c / 2) * ε⁻¹) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (half_pos hc) tendsto_inv_nhdsGT_zero
    refine hmul.congr fun ε ↦ ?_
    ring
  have hlog : Tendsto (fun ε : ℝ ↦ Real.log (c / (2 * ε))) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp harg
  have hlower : Tendsto (fun ε : ℝ ↦ (2 / c) * (Real.log (c / (2 * ε)) + 1)) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop (by positivity) (hlog.atTop_add tendsto_const_nhds)
  refine tendsto_atTop_mono' _ ?_ hlower
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε₀ : 0 < ε := hε
  rw [ladderDistFun_of_nonneg q hε₀.le, ladderDistFun_zero, sub_zero]
  have hmin := continuousMin_le_ladderPathDist q hε₀
  rw [le_div_iff₀ hε₀]
  refine le_trans ?_ hmin
  refine le_of_eq ?_
  ring

/-- `ladderPathDist q` fails to satisfy any local linear upper bound `≤ C * ε` near `ε = 0`. -/
theorem not_exists_upper_lipschitz_ladderPathDist_zero (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] :
    ¬ ∃ C : ℝ, ∃ r > 0, ∀ (ε : ℝ) (hε : 0 < ε), ε < r → ladderPathDist q ε hε.le ≤ C * ε := by
  rintro ⟨C, r, hr, hC⟩
  have hge : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C + 1 ≤ (ladderDistFun q ε - ladderDistFun q 0) / ε :=
    (tendsto_ladderDistFun_div_atTop q).eventually_ge_atTop (C + 1)
  have hmem : Set.Ioo (0 : ℝ) r ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hr
  obtain ⟨ε, ⟨hε₀, hεr⟩, hdiv⟩ := Filter.nonempty_of_mem (Filter.inter_mem hmem hge)
  change C + 1 ≤ (ladderDistFun q ε - ladderDistFun q 0) / ε at hdiv
  have hbound := hC ε hε₀ hεr
  rw [ladderDistFun_of_nonneg q hε₀.le, ladderDistFun_zero, sub_zero, le_div_iff₀ hε₀] at hdiv
  nlinarith

/-- `ladderDistFun q` is not Lipschitz on any closed interval `[0, r]` with `r > 0`. -/
theorem not_exists_lipschitzOnWith_ladderDistFun_Icc (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] :
    ¬ ∃ r > 0, ∃ K : NNReal, LipschitzOnWith K (ladderDistFun q) (Set.Icc 0 r) := by
  rintro ⟨r, hr, K, hK⟩
  refine not_exists_upper_lipschitz_ladderPathDist_zero q ⟨(K : ℝ), r, hr, fun ε hε₀ hεr ↦ ?_⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 r := ⟨le_rfl, hr.le⟩
  have hε_mem : ε ∈ Set.Icc 0 r := ⟨hε₀.le, hεr.le⟩
  have hdist := hK.dist_le_mul ε hε_mem 0 h0_mem
  rw [Real.dist_eq, ladderDistFun_of_nonneg q hε₀.le, ladderDistFun_zero, sub_zero,
    Real.dist_eq, sub_zero, abs_of_pos hε₀] at hdist
  exact (le_abs_self _).trans hdist

/-- `ladderDistFun q` is not globally Lipschitz on `[0, ∞)`. -/
theorem not_exists_lipschitzOnWith_ladderDistFun_Ici (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] :
    ¬ ∃ K : NNReal, LipschitzOnWith K (ladderDistFun q) (Set.Ici 0) := by
  rintro ⟨K, hK⟩
  refine not_exists_lipschitzOnWith_ladderDistFun_Icc q ⟨1, zero_lt_one, K, ?_⟩
  exact hK.mono fun x hx ↦ hx.1

end Asymptotics

/-! ### Finite Paths at Zero and Finite-Stage Fragments -/

/-- Even though `ladderPathDist q 0 le_rfl = 0`, every individual finite path from `a_0` to `b_0`
at tolerance `ε = 0` has strictly positive cost. -/
theorem ladder_zero_every_path_cost_pos (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    (p : TermPath (ladderPresentation q 0 le_rfl)
      (Term.var (LadderSpace.a q 0)) (Term.var (LadderSpace.b q 0))) :
    0 < p.cost := by
  obtain ⟨n, hn⟩ := exists_nat_cost_le_of_ground (ladderPresentation_ground_shape q 0 le_rfl) p
  have hqn : 0 < q ^ n := pow_pos (LadderSpace.q_pos q) n
  linarith

/-- The finite `N`-stage rail subpresentation retaining only the ground constraints
`d(a_n, a_{n+1}) ≤ ε` and `d(b_n, b_{n+1}) ≤ ε` for `n < N`. -/
def ladderFinitePresentation (q : ℝ)
    (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    QuantPresentation Language.empty (LadderSpace q) Empty (Bool × Fin N) where
  sig := emptyWeightedSig
  laws := isEmptyElim
  grounds g :=
    if g.1 then
      ⟨Term.var (LadderSpace.b q (g.2 : ℕ)), Term.var (LadderSpace.b q ((g.2 : ℕ) + 1)), ε, hε⟩
    else
      ⟨Term.var (LadderSpace.a q (g.2 : ℕ)), Term.var (LadderSpace.a q ((g.2 : ℕ) + 1)), ε, hε⟩

/-- Definitional equality for `ladderFinitePresentation`. -/
theorem ladderFinitePresentation_def (q : ℝ)
    (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    ladderFinitePresentation q N ε hε =
      { sig := emptyWeightedSig
        laws := isEmptyElim
        grounds := fun g ↦
          if g.1 then
            ⟨Term.var (LadderSpace.b q (g.2 : ℕ)),
              Term.var (LadderSpace.b q ((g.2 : ℕ) + 1)), ε, hε⟩
          else
            ⟨Term.var (LadderSpace.a q (g.2 : ℕ)),
              Term.var (LadderSpace.a q ((g.2 : ℕ) + 1)), ε, hε⟩ } := rfl

@[simp, grind =] theorem ladderFinitePresentation_sig (q : ℝ)
    (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    (ladderFinitePresentation q N ε hε).sig = emptyWeightedSig := rfl

@[simp, grind =] theorem ladderFinitePresentation_grounds_false
    (q : ℝ) (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (k : Fin N) :
    (ladderFinitePresentation q N ε hε).grounds (false, k) =
      ⟨Term.var (LadderSpace.a q (k : ℕ)), Term.var (LadderSpace.a q ((k : ℕ) + 1)), ε, hε⟩ := rfl

@[simp, grind =] theorem ladderFinitePresentation_grounds_true
    (q : ℝ) (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (k : Fin N) :
    (ladderFinitePresentation q N ε hε).grounds (true, k) =
      ⟨Term.var (LadderSpace.b q (k : ℕ)), Term.var (LadderSpace.b q ((k : ℕ) + 1)), ε, hε⟩ := rfl

section FiniteFragment

private lemma ladderFinitePresentation_ground_shape (q : ℝ)
    (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ g : Bool × Fin N, ∃ (isB : Bool) (n : ℕ),
      (ladderFinitePresentation q N ε hε).grounds g =
        if isB then
          ⟨Term.var (LadderSpace.b q n), Term.var (LadderSpace.b q (n + 1)), ε, hε⟩
        else
          ⟨Term.var (LadderSpace.a q n), Term.var (LadderSpace.a q (n + 1)), ε, hε⟩ := by
  rintro ⟨isB, k⟩
  refine ⟨isB, (k : ℕ), ?_⟩
  cases isB <;> simp

private lemma ladderFinitePresentation_ground_bound (q : ℝ)
    (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (g : Bool × Fin N) :
    (termVar ((ladderFinitePresentation q N ε hε).grounds g).lhs).gen.level ≤ N ∧
      (termVar ((ladderFinitePresentation q N ε hε).grounds g).rhs).gen.level ≤ N := by
  rcases g with ⟨isB, k⟩
  cases isB <;> exact ⟨k.isLt.le, k.isLt⟩

private noncomputable def aFiniteStepEdge (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (k : Fin N) :
    ElemEdge (ladderFinitePresentation q N ε hε)
      (Term.var (LadderSpace.a q (k : ℕ))) (Term.var (LadderSpace.a q ((k : ℕ) + 1))) :=
  ElemEdge.ofBase (.groundFwd (false, k))

private noncomputable def bFiniteStepEdge (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (k : Fin N) :
    ElemEdge (ladderFinitePresentation q N ε hε)
      (Term.var (LadderSpace.b q ((k : ℕ) + 1))) (Term.var (LadderSpace.b q (k : ℕ))) :=
  ElemEdge.ofBase (.groundBwd (true, k))

private lemma cost_aFiniteStepEdge (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (k : Fin N) :
    (aFiniteStepEdge q N ε hε k).cost = ε := by
  change (ElemEdge.ofBase (BaseEdge.groundFwd
    (P := ladderFinitePresentation q N ε hε) (false, k))).cost = ε
  rw [ElemEdge.cost_ofBase, BaseEdge.cost_groundFwd, ladderFinitePresentation_grounds_false]

private lemma cost_bFiniteStepEdge (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (k : Fin N) :
    (bFiniteStepEdge q N ε hε k).cost = ε := by
  change (ElemEdge.ofBase (BaseEdge.groundBwd
    (P := ladderFinitePresentation q N ε hε) (true, k))).cost = ε
  rw [ElemEdge.cost_ofBase, BaseEdge.cost_groundBwd, ladderFinitePresentation_grounds_true]

private noncomputable def aFiniteRailPath (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ n : ℕ, n ≤ N → TermPath (ladderFinitePresentation q N ε hε)
      (Term.var (LadderSpace.a q 0)) (Term.var (LadderSpace.a q n))
  | 0, _ => .nil _
  | n + 1, hn =>
    (aFiniteRailPath q N ε hε n (Nat.le_of_lt hn)).append
      (TermPath.single (aFiniteStepEdge q N ε hε ⟨n, hn⟩))

private lemma cost_aFiniteRailPath (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ (n : ℕ) (hn : n ≤ N), (aFiniteRailPath q N ε hε n hn).cost = (n : ℝ) * ε
  | 0, _ => by simp [aFiniteRailPath]
  | n + 1, hn => by
    rw [aFiniteRailPath, TermPath.cost_append,
      cost_aFiniteRailPath q N ε hε n (Nat.le_of_lt hn), TermPath.cost_single,
      cost_aFiniteStepEdge]
    push_cast
    ring

private noncomputable def bFiniteRailPath (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ n : ℕ, n ≤ N → TermPath (ladderFinitePresentation q N ε hε)
      (Term.var (LadderSpace.b q n)) (Term.var (LadderSpace.b q 0))
  | 0, _ => .nil _
  | n + 1, hn =>
    (TermPath.single (bFiniteStepEdge q N ε hε ⟨n, hn⟩)).append
      (bFiniteRailPath q N ε hε n (Nat.le_of_lt hn))

private lemma cost_bFiniteRailPath (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ (n : ℕ) (hn : n ≤ N), (bFiniteRailPath q N ε hε n hn).cost = (n : ℝ) * ε
  | 0, _ => by simp [bFiniteRailPath]
  | n + 1, hn => by
    rw [bFiniteRailPath, TermPath.cost_append,
      cost_bFiniteRailPath q N ε hε n (Nat.le_of_lt hn), TermPath.cost_single,
      cost_bFiniteStepEdge]
    push_cast
    ring

private noncomputable def ladderFiniteWitnessPath (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    TermPath (ladderFinitePresentation q N ε hε)
      (Term.var (LadderSpace.a q 0)) (Term.var (LadderSpace.b q 0)) :=
  (aFiniteRailPath q N ε hε N le_rfl).append
    ((TermPath.single (.ofBase (.gen (LadderSpace.a q N) (LadderSpace.b q N)))).append
      (bFiniteRailPath q N ε hε N le_rfl))

private lemma cost_ladderFiniteWitnessPath (q : ℝ) [Fact (0 < q)] [Fact (q < 1)]
    (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    (ladderFiniteWitnessPath q N ε hε).cost = 2 * (N : ℝ) * ε + q ^ N := by
  rw [ladderFiniteWitnessPath, TermPath.cost_append, TermPath.cost_append,
    cost_aFiniteRailPath, TermPath.cost_single, ElemEdge.cost_ofBase, BaseEdge.cost_gen,
    LadderSpace.dist_a_b, cost_bFiniteRailPath]
  ring

end FiniteFragment

/-- At tolerance `ε = 0`, the finite `N`-stage rail fragment leaves `a_0` and `b_0` at path
distance `q ^ N`. -/
theorem ladderFinitePresentation_pathDist_zero (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] (N : ℕ) :
    (ladderFinitePresentation q N 0 le_rfl).pathDist
      (Term.var (LadderSpace.a q 0)) (Term.var (LadderSpace.b q 0)) = q ^ N := by
  refine le_antisymm ?_ ?_
  · have hle := (ladderFinitePresentation q N 0 le_rfl).pathDist_le_cost
      (ladderFiniteWitnessPath q N 0 le_rfl)
    rw [cost_ladderFiniteWitnessPath] at hle
    simpa using hle
  · rw [QuantPresentation.le_pathDist_iff]
    intro p
    by_cases hp : pathIsSimple p
    · have hmax : pathMaxLevel p ≤ N :=
        pathMaxLevel_le_of_simple_bound
          (ladderFinitePresentation_ground_bound q N 0 le_rfl) p hp (by simp)
      have hpow : q ^ N ≤ q ^ pathMaxLevel p :=
        pow_right_anti₀ (LadderSpace.q_pos q).le (LadderSpace.q_lt_one q).le hmax
      have hrung := rung_lower_of_simple
        (ladderFinitePresentation_ground_shape q N 0 le_rfl) p hp (by simp)
      have hcost : pathRungCost p ≤ p.cost := by
        rw [pathCost_eq_rail_add_rung p]
        have hrail := rail_lower_of_simple
          (ladderFinitePresentation_ground_shape q N 0 le_rfl) p hp
        simp only [mul_zero] at hrail
        linarith
      exact hpow.trans (hrung.trans hcost)
    · have h1 : 1 ≤ p.cost := one_le_pathCost_of_not_simple hp
      have hq : q ^ N ≤ 1 := pow_le_one₀ (LadderSpace.q_pos q).le (LadderSpace.q_lt_one q).le
      exact hq.trans h1

/-- For every finite stage `N : ℕ`, the zero-tolerance path distance between `a_0` and `b_0`
in `ladderFinitePresentation q N 0 le_rfl` is strictly positive. -/
theorem ladderFinitePresentation_pathDist_zero_pos (q : ℝ) [Fact (0 < q)] [Fact (q < 1)] (N : ℕ) :
    0 < (ladderFinitePresentation q N 0 le_rfl).pathDist
      (Term.var (LadderSpace.a q 0)) (Term.var (LadderSpace.b q 0)) := by
  rw [ladderFinitePresentation_pathDist_zero]
  exact pow_pos (LadderSpace.q_pos q) N

end Papers.arxiv_2610_24927
