module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Liell-Cock, Sam Staton, "Imprecise
   Probabilistic Programming, Precisely: Credal Sets via Graded Monads, BDDs, and
   Semiring-Parametric Inference (Functional Pearl)", arXiv:2607.20801 (v1),
   https://arxiv.org/abs/2607.20801v1, DOI: https://doi.org/10.1145/3828698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20801.Combinators
public import Papers.arxiv_2607_20801.InferenceApprox
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples, Credal Geometry, and Formalization Notes (§1, §2.1, §3.2)

Formalizes the core worked examples, geometric credal-set characterizations (`Fig. 1`, `Fig. 2`),
and source discrepancy counterexamples from `pearl.tex`:

1. **Ellsberg's urn (`ellsberg`, `§1`, `Fig. 1`)**: exact credal interval `[1/3, 1/3]` for `Red`,
   `[0, 2/3]` for `Green` and `Blue`, and full characterization of the credal line segment
   (`ellsberg_credalSet_segment`).
2. **Interval-valued MDPs (`simpleRobot` and `complexRobot`, `§2.1`, `Fig. 1`)**: exact table
   probabilities, symmetry collapse from 4 valuations to 3 extreme vertices
   (`simpleRobot_credalVertices`, `simpleRobot_credalSet_triangle`), and the 16-valuation
   `complexRobot` model (together with its `foldN` formulation from `§3.4`).
3. **Source discrepancies (§2.1.2 and Fig. 1)**:
   - `complexRobot_score_counterexample`: at `("move1.b" ↦ 0, "move1.f" ↦ 1, "move2.b" ↦ 0,
     "move2.f" ↦ 0)`, the distribution is `(0.10, 0.50, 0.40)` and expected score is `-1` (global
     minimum `-2.5`), refuting printed `+4.5`.
   - `complexRobot_hull_five_vertices`: across all 16 valuations, `P(P2) ≤ 0.64` (unlike the `0.96`
     coordinates in `Fig. 1`) and the convex hull is supported by exactly **5** extreme vertices
     rather than 6 (`(0.12, 0.48, 0.40)` and `(0.18, 0.42, 0.40)` lie strictly inside).
4. **Correlation vs. independence (`dependent` vs. `independent`, `§3.2`, `Fig. 2`)**: exact
   segment and quadrilateral characterizations, strict credal-set inclusion, and duplicate-name
   rejection (`Fig. 3` compiled BDD structure and `§5.3` interval looseness are proved in
   `Papers.arxiv_2607_20801.ExamplesBDD`).

## Source correspondence

- `pearl.tex` §1 (`\label{sec:intro}`, `ellsberg`), §2.1
  (`\label{sec:robot-example}`, `simpleRobot`, `complexRobot`, `score`), §3.2
  (`\label{sec:correlation}`, `dependent`, `independent`), and §3.4
  (`complexRobot = foldN`).

## Formalization notes

- `pearl.tex` §2.1.2 (table and text after `\label{sec:unknown-dynamics}`): `complexRobot`
  expected score is `-1.0` at `(0, 1, 0, 0)` (global minimum `-2.5`), rather than `+4.5`.
- `pearl.tex` Fig. 1 (`\label{fig:credal-examples}`, lines 264–285): `complexRobot` satisfies
  `P(P2) ≤ 0.64` (not `0.96`) and its credal hull has 5 extreme supporting vertices, not 6.
-/

public section

namespace Papers.arxiv_2607_20801

/-! ### Helper Bind Combinator for Sorted Concrete Grades -/

/-- Helper monadic bind for concrete sorted grades discharged by grade-merge simplification. -/
@[expose]
def bindG {α β : Type} {g1 g2 g : List KnightName}
    (m : Imp g1 α) (f : α → Imp g2 β)
    (hmerge : mergeGrades g1 g2 = some g := by simp [mergeGrades_cons_cons]) :
    Imp g β :=
  Imp.impBind hmerge m f

@[simp]
theorem bindG_def {α β : Type} {g1 g2 g : List KnightName}
    (m : Imp g1 α) (f : α → Imp g2 β)
    (hmerge : mergeGrades g1 g2 = some g) :
    bindG m f hmerge = Imp.impBind hmerge m f := rfl

/-- Normalization identity `clamp01 (1 / 2) = 1 / 2`. -/
lemma clamp01_one_half : clamp01 (1 / 2 : ℝ) = 1 / 2 :=
  clamp01_eq_of_mem_Icc (by norm_num) (by norm_num)

/-- Normalization identity `clamp01 (1 / 3) = 1 / 3`. -/
lemma clamp01_one_third : clamp01 (1 / 3 : ℝ) = 1 / 3 :=
  clamp01_eq_of_mem_Icc (by norm_num) (by norm_num)

/-- Normalization identity `clamp01 2⁻¹ = 2⁻¹`. -/
lemma clamp01_inv_two : clamp01 ((2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ :=
  clamp01_eq_of_mem_Icc (by norm_num) (by norm_num)

/-- Normalization identity `clamp01 3⁻¹ = 3⁻¹`. -/
lemma clamp01_inv_three : clamp01 ((3 : ℝ)⁻¹) = (3 : ℝ)⁻¹ :=
  clamp01_eq_of_mem_Icc (by norm_num) (by norm_num)

private lemma clamp01_inv_five : clamp01 ((5 : ℝ)⁻¹) = (5 : ℝ)⁻¹ :=
  clamp01_eq_of_mem_Icc (by norm_num) (by norm_num)

/-! ### 1. Ellsberg's Urn (§1, Fig. 1) -/

/-- Outcome type of drawing a ball from the Ellsberg urn (`§1`). -/
inductive Ball where
  | red : Ball
  | green : Ball
  | blue : Ball
  deriving DecidableEq, Repr

/-- Ellsberg's urn program (`ellsberg :: Imp '["split"] Ball` in `§1`). -/
noncomputable def ellsberg : Imp ["split"] Ball :=
  bindG (g := ["split"]) (flip (1 / 3)) fun isRed ↦
    bindG (g := ["split"]) (knight "split") fun isGreen ↦
      Imp.impReturn (if isRed then .red else if isGreen then .green else .blue)

theorem ellsberg_def :
    ellsberg =
      bindG (g := ["split"]) (flip (1 / 3)) fun isRed ↦
        bindG (g := ["split"]) (knight "split") fun isGreen ↦
          Imp.impReturn (if isRed then .red else if isGreen then .green else .blue) := by rfl

/-- Exact unnormalized probability mass of `ellsberg` under valuation `v` (`§1`). -/
theorem massOfImp_ellsberg (v : KnightValuation) (b : Ball) :
    massOfImp ellsberg v b =
      match b with
      | .red => 1 / 3
      | .green => if v "split" then 2 / 3 else 0
      | .blue => if v "split" then 0 else 2 / 3 := by
  cases b <;> cases hv : v "split" <;>
    simp [ellsberg, bindG, flip_def, knight_def, massOfImp_def, clamp01_inv_three, hv] <;>
    norm_num

/-- Total probability mass of `ellsberg` is `1` under every valuation (`§1`). -/
theorem totalMassOfImp_ellsberg (v : KnightValuation) :
    totalMassOfImp ellsberg v = 1 := by
  cases hv : v "split" <;>
    simp [ellsberg, bindG, flip_def, knight_def, totalMassOfImp_def, clamp01_inv_three, hv]

/-- Lower and upper probability of drawing `Red` in `ellsberg` is `[1/3, 1/3]` (`§1`). -/
theorem intervalProbability_ellsberg_red :
    intervalProbability ellsberg (fun b ↦ decide (b = .red)) = (1 / 3, 1 / 3) := by
  simp [intervalProbability_def, allValuations_cons, allValuations_nil, ellsberg, bindG,
    flip_def, knight_def, totalMassOfImp_def, clamp01_inv_three]

/-- Lower and upper probability of drawing `Green` in `ellsberg` is `[0, 2/3]` (`§1`). -/
theorem intervalProbability_ellsberg_green :
    intervalProbability ellsberg (fun b ↦ decide (b = .green)) = (0, 2 / 3) := by
  simp [intervalProbability_def, allValuations_cons, allValuations_nil, ellsberg, bindG,
    flip_def, knight_def, totalMassOfImp_def, clamp01_inv_three]
  norm_num

/-- Lower and upper probability of drawing `Blue` in `ellsberg` is `[0, 2/3]` (`§1`). -/
theorem intervalProbability_ellsberg_blue :
    intervalProbability ellsberg (fun b ↦ decide (b = .blue)) = (0, 2 / 3) := by
  simp [intervalProbability_def, allValuations_cons, allValuations_nil, ellsberg, bindG,
    flip_def, knight_def, totalMassOfImp_def, clamp01_inv_three]
  norm_num

/-- Geometric credal-set characterization for `ellsberg` (`Fig. 1` left): the line segment of
distributions with `p .red = 1 / 3` and `p .green + p .blue = 2 / 3` (`p .green, p .blue ≥ 0`). -/
theorem ellsberg_credalSet_segment (p : Ball → ℝ) :
    p ∈ credalSet ellsberg ↔
      p .red = 1 / 3 ∧ 0 ≤ p .green ∧ 0 ≤ p .blue ∧ p .green + p .blue = 2 / 3 := by
  constructor
  · intro hp
    have hsub : { q : Ball → ℝ | ∃ v : KnightValuation,
        totalMassOfImp ellsberg v ≠ 0 ∧ q = condProbOfImp ellsberg v } ⊆
        { q : Ball → ℝ | q .red = 1 / 3 ∧ 0 ≤ q .green ∧ 0 ≤ q .blue ∧
          q .green + q .blue = 2 / 3 } := by
      rintro q ⟨v, _, rfl⟩
      simp only [Set.mem_ofPred_eq, condProbOfImp_def, totalMassOfImp_ellsberg, one_ne_zero,
        ↓reduceIte, div_one, massOfImp_ellsberg]
      cases v "split" <;> norm_num
    have hconv : Convex ℝ { q : Ball → ℝ | q .red = 1 / 3 ∧ 0 ≤ q .green ∧ 0 ≤ q .blue ∧
        q .green + q .blue = 2 / 3 } := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hx.1, hy.1]; linear_combination (1 / 3 : ℝ) * hab
      · exact add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1)
      · exact add_nonneg (mul_nonneg ha hx.2.2.1) (mul_nonneg hb hy.2.2.1)
      · linear_combination a * hx.2.2.2 + b * hy.2.2.2 + (2 / 3 : ℝ) * hab
    rw [mem_credalSet_iff] at hp
    exact convexHull_min hsub hconv hp
  · rintro ⟨hR, hG0, hB0, hGB⟩
    let vT : KnightValuation := fun _ ↦ true
    let vF : KnightValuation := fun _ ↦ false
    have hmT : condProbOfImp ellsberg vT ∈ credalSet ellsberg :=
      condProbOfImp_mem_credalSet ellsberg (by rw [totalMassOfImp_ellsberg]; exact one_ne_zero)
    have hmF : condProbOfImp ellsberg vF ∈ credalSet ellsberg :=
      condProbOfImp_mem_credalSet ellsberg (by rw [totalMassOfImp_ellsberg]; exact one_ne_zero)
    let t : ℝ := (3 / 2 : ℝ) * p .green
    have ht0 : 0 ≤ t := by positivity
    have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
    have hcomb : t • condProbOfImp ellsberg vT + (1 - t) • condProbOfImp ellsberg vF = p := by
      funext b
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, condProbOfImp_def,
        totalMassOfImp_ellsberg, one_ne_zero, ↓reduceIte, div_one, massOfImp_ellsberg, vT, vF]
      cases b <;> dsimp [t] <;> linarith
    rw [← hcomb]
    exact (convex_credalSet ellsberg) hmT hmF ht0 ht1 (by ring)

/-! ### 2. Interval-Valued MDPs: `simpleRobot` and `complexRobot` (§2.1, Fig. 1) -/

/-- Three-state grid positions for the robot navigation IMDP (`§2.1`). -/
inductive Position where
  | P0 : Position
  | P1 : Position
  | P2 : Position
  deriving DecidableEq, Repr

/-- Single-step transition for `simpleRobot`, with `P2` absorbing (`§2.1`). -/
def stepSimple (pos : Position) (advance : Bool) : Position :=
  match pos with
  | .P0 => if advance then .P1 else .P0
  | .P1 => if advance then .P2 else .P1
  | .P2 => .P2

theorem stepSimple_def (pos : Position) (advance : Bool) :
    stepSimple pos advance =
      match pos with
      | .P0 => if advance then .P1 else .P0
      | .P1 => if advance then .P2 else .P1
      | .P2 => .P2 := by
  cases pos <;> rfl

private lemma merge_move1_move2 :
    mergeGrades ["move1"] ["move2"] = some ["move1", "move2"] := by
  have h : ("move1" : KnightName) < "move2" := by
    rw [String.lt_iff_toList_lt]; decide
  simp only [mergeGrades_cons_cons, mergeGrades_nil_left, h, ↓reduceIte, Option.map_some]

/-- Two-step interval-valued MDP `simpleRobot :: Imp '["move1", "move2"] Position` (`§2.1`). -/
noncomputable def simpleRobot : Imp ["move1", "move2"] Position :=
  bindG (g := ["move1", "move2"]) (interval "move1" (3 / 5) (9 / 10))
    (fun m1 ↦
      let pos1 := stepSimple .P0 m1
      bindG (g := ["move2"]) (interval "move2" (3 / 5) (9 / 10)) fun m2 ↦
        Imp.impReturn (stepSimple pos1 m2))
    merge_move1_move2

theorem simpleRobot_def (h : mergeGrades ["move1"] ["move2"] = some ["move1", "move2"]) :
    simpleRobot =
      bindG (g := ["move1", "move2"]) (interval "move1" (3 / 5) (9 / 10))
        (fun m1 ↦
          let pos1 := stepSimple .P0 m1
          bindG (g := ["move2"]) (interval "move2" (3 / 5) (9 / 10)) fun m2 ↦
            Imp.impReturn (stepSimple pos1 m2))
        h := by rfl

private lemma clamp01_three_fifths : clamp01 (3 / 5 : ℝ) = 3 / 5 :=
  clamp01_eq_of_mem_Icc (by norm_num) (by norm_num)

private lemma clamp01_nine_tenths : clamp01 (9 / 10 : ℝ) = 9 / 10 :=
  clamp01_eq_of_mem_Icc (by norm_num) (by norm_num)

/-- Exact extreme-vertex probabilities for `simpleRobot` matching the table in `§2.1`. -/
theorem massOfImp_simpleRobot (v : KnightValuation) (pos : Position) :
    massOfImp simpleRobot v pos =
      let p1 : ℝ := if v "move1" then 9 / 10 else 3 / 5
      let p2 : ℝ := if v "move2" then 9 / 10 else 3 / 5
      match pos with
      | .P0 => (1 - p1) * (1 - p2)
      | .P1 => (1 - p1) * p2 + p1 * (1 - p2)
      | .P2 => p1 * p2 := by
  cases pos <;> cases h1 : v "move1" <;> cases h2 : v "move2" <;>
    simp [simpleRobot, bindG, interval_def, stepSimple, massOfImp_def,
      clamp01_three_fifths, clamp01_nine_tenths, h1, h2] <;>
    norm_num

/-- Total mass of `simpleRobot` is `1` under every valuation. -/
theorem totalMassOfImp_simpleRobot (v : KnightValuation) :
    totalMassOfImp simpleRobot v = 1 := by
  cases h1 : v "move1" <;> cases h2 : v "move2" <;>
    simp [simpleRobot, bindG, interval_def, stepSimple, totalMassOfImp_def,
      clamp01_three_fifths, clamp01_nine_tenths, h1, h2] <;>
    norm_num

/-- Symmetry collapse (`§2.1`): swapping the two extreme valuations `(false, true)` and
`(true, false)` yields the identical distribution `(0.04, 0.42, 0.54)`. -/
theorem simpleRobot_symmetry_collapse :
    let v01 : KnightValuation := fun n ↦ decide (n = "move2")
    let v10 : KnightValuation := fun n ↦ decide (n = "move1")
    condProbOfImp simpleRobot v01 = condProbOfImp simpleRobot v10 ∧
      condProbOfImp simpleRobot v01 .P0 = 1 / 25 ∧
      condProbOfImp simpleRobot v01 .P1 = 21 / 50 ∧
      condProbOfImp simpleRobot v01 .P2 = 27 / 50 := by
  refine ⟨funext fun pos ↦ ?_, ?_, ?_, ?_⟩
  · simp only [condProbOfImp_def, totalMassOfImp_simpleRobot, one_ne_zero, ↓reduceIte, div_one,
      massOfImp_simpleRobot]
    cases pos <;> norm_num
  · simp [condProbOfImp_def, totalMassOfImp_simpleRobot, massOfImp_simpleRobot]; norm_num
  · simp [condProbOfImp_def, totalMassOfImp_simpleRobot, massOfImp_simpleRobot]; norm_num
  · simp [condProbOfImp_def, totalMassOfImp_simpleRobot, massOfImp_simpleRobot]; norm_num

/-- Vertex `(0.16, 0.48, 0.36)` of the `simpleRobot` credal triangle (`§2.1`). -/
noncomputable def sr0606 : Position → ℝ
  | .P0 => 4 / 25
  | .P1 => 12 / 25
  | .P2 => 9 / 25

theorem sr0606_def :
    sr0606 = fun pos ↦ match pos with | .P0 => 4 / 25 | .P1 => 12 / 25 | .P2 => 9 / 25 := by
  funext pos; cases pos <;> rfl

/-- Vertex `(0.04, 0.42, 0.54)` of the `simpleRobot` credal triangle (`§2.1`). -/
noncomputable def sr0609 : Position → ℝ
  | .P0 => 1 / 25
  | .P1 => 21 / 50
  | .P2 => 27 / 50

theorem sr0609_def :
    sr0609 = fun pos ↦ match pos with | .P0 => 1 / 25 | .P1 => 21 / 50 | .P2 => 27 / 50 := by
  funext pos; cases pos <;> rfl

/-- Vertex `(0.01, 0.18, 0.81)` of the `simpleRobot` credal triangle (`§2.1`). -/
noncomputable def sr0909 : Position → ℝ
  | .P0 => 1 / 100
  | .P1 => 9 / 50
  | .P2 => 81 / 100

theorem sr0909_def :
    sr0909 = fun pos ↦ match pos with | .P0 => 1 / 100 | .P1 => 9 / 50 | .P2 => 81 / 100 := by
  funext pos; cases pos <;> rfl

/-- Exact 4-row table generated by `credalVertices simpleRobot` (`§2.1`, `pearl.tex:319-332`). -/
theorem simpleRobot_credalVertices :
    credalVertices simpleRobot = [sr0606, sr0609, sr0609, sr0909] := by
  have hfilt : (allValuations ["move1", "move2"]).filter
      (fun v ↦ decide (totalMassOfImp simpleRobot v ≠ 0)) = allValuations ["move1", "move2"] := by
    apply List.filter_eq_self.mpr
    intro v _
    rw [totalMassOfImp_simpleRobot]
    exact decide_eq_true one_ne_zero
  rw [credalVertices_def, hfilt]
  simp only [allValuations_cons, allValuations_nil, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · funext pos
    simp only [condProbOfImp_def, totalMassOfImp_simpleRobot, one_ne_zero, ↓reduceIte, div_one,
      massOfImp_simpleRobot, sr0606]
    cases pos <;> norm_num
  · funext pos
    simp only [condProbOfImp_def, totalMassOfImp_simpleRobot, one_ne_zero, ↓reduceIte, div_one,
      massOfImp_simpleRobot, sr0609]
    cases pos <;> norm_num
  · funext pos
    simp only [condProbOfImp_def, totalMassOfImp_simpleRobot, one_ne_zero, ↓reduceIte, div_one,
      massOfImp_simpleRobot, sr0609]
    cases pos <;> norm_num
  · funext pos
    simp only [condProbOfImp_def, totalMassOfImp_simpleRobot, one_ne_zero, ↓reduceIte, div_one,
      massOfImp_simpleRobot, sr0909]
    cases pos <;> norm_num

/-- Credal-set triangle characterization for `simpleRobot` (`§2.1`, `Fig. 1`): the 4 valuations
collapse to the convex hull of 3 affinely independent vertices `{sr0606, sr0609, sr0909}`. -/
theorem simpleRobot_credalSet_triangle :
    credalSet simpleRobot = convexHull ℝ {sr0606, sr0609, sr0909} ∧
      sr0606 ∉ convexHull ℝ {sr0609, sr0909} ∧
      sr0609 ∉ convexHull ℝ {sr0606, sr0909} ∧
      sr0909 ∉ convexHull ℝ {sr0606, sr0609} := by
  have heq_set : credalSet simpleRobot = convexHull ℝ {sr0606, sr0609, sr0909} := by
    rw [credalSet_eq_convexHull_credalVertices, simpleRobot_credalVertices]
    congr 1
    ext p
    simp [Set.mem_ofPred_eq, List.mem_cons]
  refine ⟨heq_set, ?_, ?_, ?_⟩
  · intro hm
    have hs : ({sr0609, sr0909} : Set (Position → ℝ)) ⊆ { q | q .P0 ≤ 1 / 25 } := by
      rintro q (rfl | rfl) <;> simp [sr0609, sr0909]; norm_num
    have hc : Convex ℝ { q : Position → ℝ | q .P0 ≤ 1 / 25 } := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      nlinarith
    have := convexHull_min hs hc hm
    simp [sr0606] at this; norm_num at this
  · intro hm
    have hs : ({sr0606, sr0909} : Set (Position → ℝ)) ⊆
        { q | 43 / 50 ≤ 5 * q .P0 + q .P2 } := by
      rintro q (rfl | rfl) <;> simp [sr0606, sr0909] <;> norm_num
    have hc : Convex ℝ { q : Position → ℝ | 43 / 50 ≤ 5 * q .P0 + q .P2 } := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      nlinarith
    have := convexHull_min hs hc hm
    simp [sr0609] at this; norm_num at this
  · intro hm
    have hs : ({sr0606, sr0609} : Set (Position → ℝ)) ⊆ { q | q .P2 ≤ 27 / 50 } := by
      rintro q (rfl | rfl) <;> simp [sr0606, sr0609]; norm_num
    have hc : Convex ℝ { q : Position → ℝ | q .P2 ≤ 27 / 50 } := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      nlinarith
    have := convexHull_min hs hc hm
    simp [sr0909] at this; norm_num at this

@[simp] theorem sr0606_P0 : sr0606 .P0 = 4 / 25 := by rfl
@[simp] theorem sr0606_P1 : sr0606 .P1 = 12 / 25 := by rfl
@[simp] theorem sr0606_P2 : sr0606 .P2 = 9 / 25 := by rfl
@[simp] theorem sr0609_P0 : sr0609 .P0 = 1 / 25 := by rfl
@[simp] theorem sr0609_P1 : sr0609 .P1 = 21 / 50 := by rfl
@[simp] theorem sr0609_P2 : sr0609 .P2 = 27 / 50 := by rfl
@[simp] theorem sr0909_P0 : sr0909 .P0 = 1 / 100 := by rfl
@[simp] theorem sr0909_P1 : sr0909 .P1 = 9 / 50 := by rfl
@[simp] theorem sr0909_P2 : sr0909 .P2 = 81 / 100 := by rfl

/-- Three-action movement type for `complexRobot` (`§2.1.1`). -/
inductive Move where
  | backwards : Move
  | stationary : Move
  | forwards : Move
  deriving DecidableEq, Repr

/-- Transition function for `complexRobot`, clamping at `P0` and absorbing at `P2` (`§2.1.1`). -/
def stepMove (pos : Position) (mv : Move) : Position :=
  match pos, mv with
  | .P0, .forwards => .P1
  | .P0, _ => .P0
  | .P1, .forwards => .P2
  | .P1, .stationary => .P1
  | .P1, .backwards => .P0
  | .P2, _ => .P2

theorem stepMove_def (pos : Position) (mv : Move) :
    stepMove pos mv =
      match pos, mv with
      | .P0, .forwards => .P1
      | .P0, _ => .P0
      | .P1, .forwards => .P2
      | .P1, .stationary => .P1
      | .P1, .backwards => .P0
      | .P2, _ => .P2 := by
  cases pos <;> cases mv <;> rfl

private lemma merge_f_b : mergeGrades ["f"] ["b"] = some ["b", "f"] := by
  have h1 : ¬(("f" : KnightName) < "b") := by rw [String.lt_iff_toList_lt]; decide
  have h2 : ("b" : KnightName) < "f" := by rw [String.lt_iff_toList_lt]; decide
  simp only [mergeGrades_cons_cons, mergeGrades_nil_right, h1, h2, ↓reduceIte, Option.map_some]

/-- Single-step unknown dynamics `robotDynamics :: Imp '["b", "f"] Move` (`§2.1.1`). -/
noncomputable def robotDynamics : Imp ["b", "f"] Move :=
  bindG (g := ["b", "f"]) (interval "f" (1 / 2) (4 / 5))
    (fun goForwards ↦
      bindG (g := ["b"]) (interval "b" 0 (1 / 5)) fun goBackwards ↦
        Imp.impReturn
          (if goForwards then .forwards else if goBackwards then .backwards else .stationary))
    merge_f_b

theorem robotDynamics_def (h : mergeGrades ["f"] ["b"] = some ["b", "f"]) :
    robotDynamics =
      bindG (g := ["b", "f"]) (interval "f" (1 / 2) (4 / 5))
        (fun goForwards ↦
          bindG (g := ["b"]) (interval "b" 0 (1 / 5)) fun goBackwards ↦
            Imp.impReturn
              (if goForwards then .forwards
               else if goBackwards then .backwards else .stationary))
        h := by rfl

private lemma tagName_move1_b : tagName "move1" "b" = "move1.b" := by decide
private lemma tagName_move1_f : tagName "move1" "f" = "move1.f" := by decide
private lemma tagName_move2_b : tagName "move2" "b" = "move2.b" := by decide
private lemma tagName_move2_f : tagName "move2" "f" = "move2.f" := by decide

private lemma merge_move12_robot :
    mergeGrades (tagGrade "move1" ["b", "f"]) ["move2.b", "move2.f"] =
      some ["move1.b", "move1.f", "move2.b", "move2.f"] := by
  have h1 : ("move1.b" : KnightName) < "move2.b" := by rw [String.lt_iff_toList_lt]; decide
  have h2 : ("move1.f" : KnightName) < "move2.b" := by rw [String.lt_iff_toList_lt]; decide
  simp only [tagGrade_def, List.map_cons, List.map_nil, tagName_move1_b, tagName_move1_f,
    mergeGrades_cons_cons, mergeGrades_nil_left, h1, h2, ↓reduceIte, Option.map_some]

/-- Two-step unknown-dynamics navigation program `complexRobot` (`§2.1.1`). -/
noncomputable def complexRobot : Imp ["move1.b", "move1.f", "move2.b", "move2.f"] Position :=
  bindG (g2 := ["move2.b", "move2.f"]) (tag "move1" robotDynamics)
    (fun m1 ↦
      let pos1 := stepMove .P0 m1
      bindG (g2 := []) (tag "move2" robotDynamics)
        (fun m2 ↦ Imp.impReturn (stepMove pos1 m2))
        (by
          simp only [tagGrade_def, List.map_cons, List.map_nil, tagName_move2_b, tagName_move2_f,
            mergeGrades_nil_right]))
    merge_move12_robot

theorem complexRobot_def
    (h1 : mergeGrades (tagGrade "move1" ["b", "f"]) ["move2.b", "move2.f"] =
      some ["move1.b", "move1.f", "move2.b", "move2.f"])
    (h2 : mergeGrades (tagGrade "move2" ["b", "f"]) [] =
      some (tagGrade "move2" ["b", "f"])) :
    complexRobot =
      bindG (g2 := ["move2.b", "move2.f"]) (tag "move1" robotDynamics)
        (fun m1 ↦
          let pos1 := stepMove .P0 m1
          bindG (g2 := []) (tag "move2" robotDynamics)
            (fun m2 ↦ Imp.impReturn (stepMove pos1 m2))
            h2)
        h1 := by rfl

/-- Grade-merging witness for `foldN @2 @"move" robotDynamics .P0 stepMove`
(`§3.4`, `pearl.tex:685`). -/
theorem mergeTagGrades_move_two :
    mergeTagGrades (numberedTags "move" 2) ["b", "f"] =
      some ["move1.b", "move1.f", "move2.b", "move2.f"] := by
  rw [numberedTags_two]
  have hm1 : ("move" ++ "1" : KnightName) = "move1" := rfl
  have hm2 : ("move" ++ "2" : KnightName) = "move2" := rfl
  rw [hm1, hm2, mergeTagGrades_cons, mergeTagGrades_cons, mergeTagGrades_nil, Option.bind_some]
  simp only [tagGrade_def, List.map_cons, List.map_nil, tagName_move2_b, tagName_move2_f,
    mergeGrades_nil_right, Option.bind_some]
  simpa [tagGrade_def, List.map_cons, List.map_nil] using merge_move12_robot

/-- Road-crossing score function assigning `0` to `P0`, `-10` to `P1`, and `10` to `P2`
(`§2.1.2`). -/
def robotScore : Position → ℝ
  | .P0 => 0
  | .P1 => -10
  | .P2 => 10

theorem robotScore_def :
    robotScore = fun pos ↦ match pos with | .P0 => 0 | .P1 => -10 | .P2 => 10 := by
  funext pos; cases pos <;> rfl

private lemma clamp01_four_fifths : clamp01 (4 / 5 : ℝ) = 4 / 5 :=
  clamp01_eq_of_mem_Icc (by norm_num) (by norm_num)

/-- Exact closed-form probabilities for `complexRobot` across all 16 valuations (`§2.1.1`). -/
theorem massOfImp_complexRobot (v : KnightValuation) (pos : Position) :
    massOfImp complexRobot v pos =
      let f1 : ℝ := if v "move1.f" then 4 / 5 else 1 / 2
      let f2 : ℝ := if v "move2.f" then 4 / 5 else 1 / 2
      let b2 : ℝ := if v "move2.b" then 1 / 5 else 0
      match pos with
      | .P0 => (1 - f1) * (1 - f2) + f1 * (1 - f2) * b2
      | .P1 => (1 - f1) * f2 + f1 * (1 - f2) * (1 - b2)
      | .P2 => f1 * f2 := by
  cases pos <;> cases hf1 : v "move1.f" <;> cases hb1 : v "move1.b" <;>
    cases hf2 : v "move2.f" <;> cases hb2 : v "move2.b" <;>
    simp [complexRobot, robotDynamics, bindG, tag_def, tagName_def, interval_def, stepMove,
      massOfImp_def, clamp01_inv_two, clamp01_four_fifths, clamp01_inv_five,
      hf1, hb1, hf2, hb2] <;>
    norm_num

/-- Total mass of `complexRobot` is `1` under every valuation. -/
theorem totalMassOfImp_complexRobot (v : KnightValuation) :
    totalMassOfImp complexRobot v = 1 := by
  cases hf1 : v "move1.f" <;> cases hb1 : v "move1.b" <;>
    cases hf2 : v "move2.f" <;> cases hb2 : v "move2.b" <;>
    simp [complexRobot, robotDynamics, bindG, tag_def, tagName_def, interval_def, stepMove,
      totalMassOfImp_def, clamp01_inv_two, clamp01_four_fifths, clamp01_inv_five,
      hf1, hb1, hf2, hb2] <;>
    norm_num

/-- Equivalence of `foldN (numberedTags "move" 2) robotDynamics .P0 stepMove` (`pearl.tex:685`)
and `complexRobot` at unnormalized mass, total mass, normalized conditional probabilities, and
full credal set (`§3.4`). -/
theorem complexRobot_foldN_equiv
    (h : mergeTagGrades (numberedTags "move" 2) ["b", "f"] =
      some ["move1.b", "move1.f", "move2.b", "move2.f"]) :
    let prog := foldN (numberedTags "move" 2) robotDynamics .P0 stepMove h
    (∀ v pos, massOfImp prog v pos = massOfImp complexRobot v pos) ∧
      (∀ v, totalMassOfImp prog v = totalMassOfImp complexRobot v) ∧
      (∀ v, condProbOfImp prog v = condProbOfImp complexRobot v) ∧
      credalSet prog = credalSet complexRobot := by
  have hmass : ∀ v pos,
      massOfImp (foldN (numberedTags "move" 2) robotDynamics .P0 stepMove h) v pos =
        massOfImp complexRobot v pos := by
    intro v pos
    have hts : numberedTags "move" 2 = ["move1", "move2"] := by
      rw [numberedTags_two]
      rfl
    have hrew : ∀ (ts : List KnightName) (hts_eq : ts = ["move1", "move2"])
        (h' : mergeTagGrades ts ["b", "f"] =
          some ["move1.b", "move1.f", "move2.b", "move2.f"]),
        massOfImp (foldN ts robotDynamics .P0 stepMove h') v pos =
          massOfImp (foldN ["move1", "move2"] robotDynamics .P0 stepMove
            (hts_eq ▸ h')) v pos := by
      rintro ts rfl h'
      rfl
    rw [hrew (numberedTags "move" 2) hts h, massOfImp_foldN_two, massOfImp_complexRobot]
    cases pos <;> cases hf1 : v "move1.f" <;> cases hb1 : v "move1.b" <;>
      cases hf2 : v "move2.f" <;> cases hb2 : v "move2.b" <;>
      simp [robotDynamics, bindG, interval_def, stepMove, tagName_def,
        clamp01_inv_two, clamp01_four_fifths, clamp01_inv_five, hf1, hb1, hf2, hb2] <;>
      norm_num
  have htot : ∀ v,
      totalMassOfImp (foldN (numberedTags "move" 2) robotDynamics .P0 stepMove h) v =
        totalMassOfImp complexRobot v := by
    intro v
    rw [totalMassOfImp_foldN, totalMassOfImp_complexRobot, numberedTags_two]
    have hm1 : ("move" ++ "1" : KnightName) = "move1" := rfl
    have hm2 : ("move" ++ "2" : KnightName) = "move2" := rfl
    rw [hm1, hm2, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one]
    have hunit : ∀ w : KnightValuation, totalMassOfImp robotDynamics w = 1 := by
      intro w
      cases hf : w "f" <;> cases hb : w "b" <;>
        simp [robotDynamics, bindG, interval_def, totalMassOfImp_def,
          clamp01_inv_two, clamp01_four_fifths, clamp01_inv_five, hf, hb] <;>
        norm_num
    rw [hunit, hunit, mul_one]
  have hcond : ∀ v,
      condProbOfImp (foldN (numberedTags "move" 2) robotDynamics .P0 stepMove h) v =
        condProbOfImp complexRobot v := by
    intro v
    funext pos
    simp only [condProbOfImp_def, htot v, hmass v pos]
  refine ⟨hmass, htot, hcond, ?_⟩
  rw [credalSet_def, credalSet_def]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, htot, hcond]

private lemma sum_pos_map_mul (xs : List (Position × ℝ)) (F : Position → ℝ) :
    (xs.map fun p ↦ p.2 * F p.1).sum =
      ((xs.filter fun p ↦ decide (p.1 = .P0)).map Prod.snd).sum * F .P0 +
      ((xs.filter fun p ↦ decide (p.1 = .P1)).map Prod.snd).sum * F .P1 +
      ((xs.filter fun p ↦ decide (p.1 = .P2)).map Prod.snd).sum * F .P2 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨pos, w⟩
    cases pos <;> simp [ih] <;> ring

private lemma expectedScore_complexRobot (v : KnightValuation) :
    expectedScore complexRobot v robotScore =
      massOfImp complexRobot v .P0 * 0 +
      massOfImp complexRobot v .P1 * (-10) +
      massOfImp complexRobot v .P2 * 10 := by
  rw [expectedScore_def, totalMassOfImp_complexRobot]
  simp only [one_ne_zero, ↓reduceIte, div_one]
  rw [sum_pos_map_mul _ robotScore]
  simp only [← massOfImp_def, robotScore]

/-- Counterexample to the printed score `4.5` in `pearl.tex` §2.1.2 (`p. 6`):
at `("move1.b" = 0.0, "move1.f" = 1.0, "move2.b" = 0.0, "move2.f" = 0.0)`, the state distribution
is `(0.10, 0.50, 0.40)` and the expected score is `-1.0` (`< 0`), while the true global minimum
across all 16 valuations is `-2.5`. -/
theorem complexRobot_score_counterexample :
    let vTable : KnightValuation := fun n ↦ decide (n = "move1.f")
    let vMin : KnightValuation := fun _ ↦ false
    condProbOfImp complexRobot vTable .P0 = 1 / 10 ∧
    condProbOfImp complexRobot vTable .P1 = 1 / 2 ∧
    condProbOfImp complexRobot vTable .P2 = 2 / 5 ∧
    expectedScore complexRobot vTable robotScore = -1 ∧
    expectedScore complexRobot vTable robotScore ≠ 9 / 2 ∧
    expectedScore complexRobot vMin robotScore = -5 / 2 ∧
    ∀ v : KnightValuation, -5 / 2 ≤ expectedScore complexRobot v robotScore := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [condProbOfImp_def, totalMassOfImp_complexRobot, massOfImp_complexRobot]; norm_num
  · simp [condProbOfImp_def, totalMassOfImp_complexRobot, massOfImp_complexRobot]; norm_num
  · simp [condProbOfImp_def, totalMassOfImp_complexRobot, massOfImp_complexRobot]; norm_num
  · rw [expectedScore_complexRobot]
    simp only [massOfImp_complexRobot]
    norm_num
  · rw [expectedScore_complexRobot]
    simp only [massOfImp_complexRobot]
    norm_num
  · rw [expectedScore_complexRobot]
    simp only [massOfImp_complexRobot]
    norm_num
  · intro v
    rw [expectedScore_complexRobot]
    simp only [massOfImp_complexRobot]
    cases v "move1.f" <;> cases v "move2.f" <;> cases v "move2.b" <;> norm_num

@[simp] theorem robotScore_P0 : robotScore .P0 = 0 := by rfl
@[simp] theorem robotScore_P1 : robotScore .P1 = -10 := by rfl
@[simp] theorem robotScore_P2 : robotScore .P2 = 10 := by rfl

/-- Extreme vertex `(0.25, 0.50, 0.25)` of the `complexRobot` credal hull (`Fig. 1`). -/
noncomputable def crA : Position → ℝ | .P0 => 1 / 4 | .P1 => 1 / 2 | .P2 => 1 / 4

theorem crA_def :
    crA = fun pos ↦ match pos with | .P0 => 1 / 4 | .P1 => 1 / 2 | .P2 => 1 / 4 := by
  funext pos; cases pos <;> rfl

/-- Extreme vertex `(0.30, 0.45, 0.25)` of the `complexRobot` credal hull (`Fig. 1`). -/
noncomputable def crB : Position → ℝ | .P0 => 3 / 10 | .P1 => 9 / 20 | .P2 => 1 / 4

theorem crB_def :
    crB = fun pos ↦ match pos with | .P0 => 3 / 10 | .P1 => 9 / 20 | .P2 => 1 / 4 := by
  funext pos; cases pos <;> rfl

/-- Extreme vertex `(0.10, 0.50, 0.40)` of the `complexRobot` credal hull (`Fig. 1`). -/
noncomputable def crC : Position → ℝ | .P0 => 1 / 10 | .P1 => 1 / 2 | .P2 => 2 / 5

theorem crC_def :
    crC = fun pos ↦ match pos with | .P0 => 1 / 10 | .P1 => 1 / 2 | .P2 => 2 / 5 := by
  funext pos; cases pos <;> rfl

private noncomputable def crD : Position → ℝ | .P0 => 3 / 25 | .P1 => 12 / 25 | .P2 => 2 / 5
private noncomputable def crE : Position → ℝ | .P0 => 9 / 50 | .P1 => 21 / 50 | .P2 => 2 / 5

/-- Extreme vertex `(0.04, 0.32, 0.64)` of the `complexRobot` credal hull (`Fig. 1`). -/
noncomputable def crF : Position → ℝ | .P0 => 1 / 25 | .P1 => 8 / 25 | .P2 => 16 / 25

theorem crF_def :
    crF = fun pos ↦ match pos with | .P0 => 1 / 25 | .P1 => 8 / 25 | .P2 => 16 / 25 := by
  funext pos; cases pos <;> rfl

/-- Extreme vertex `(0.072, 0.288, 0.64)` of the `complexRobot` credal hull (`Fig. 1`). -/
noncomputable def crG : Position → ℝ | .P0 => 9 / 125 | .P1 => 36 / 125 | .P2 => 16 / 25

theorem crG_def :
    crG = fun pos ↦ match pos with | .P0 => 9 / 125 | .P1 => 36 / 125 | .P2 => 16 / 25 := by
  funext pos; cases pos <;> rfl

/-- Figure 1 discrepancy (`pearl.tex:264-286`): for `complexRobot`, `P(P2) ≤ 0.64` (unlike TikZ
coordinates reaching `0.96`), and among the 7 distinct distributions produced by the 16 extreme
valuations, `crD = (0.12, 0.48, 0.40)` and `crE = (0.18, 0.42, 0.40)` lie strictly inside the
convex hull, leaving **5** extreme supporting vertices `{crA, crB, crC, crF, crG}` rather than 6.
-/
theorem complexRobot_hull_five_vertices :
    (∀ v : KnightValuation, condProbOfImp complexRobot v .P2 ≤ 16 / 25) ∧
      credalSet complexRobot = convexHull ℝ {crA, crB, crC, crF, crG} ∧
      crA ∉ convexHull ℝ {crB, crC, crF, crG} ∧
      crB ∉ convexHull ℝ {crA, crC, crF, crG} ∧
      crC ∉ convexHull ℝ {crA, crB, crF, crG} ∧
      crF ∉ convexHull ℝ {crA, crB, crC, crG} ∧
      crG ∉ convexHull ℝ {crA, crB, crC, crF} := by
  let S5 : Set (Position → ℝ) := {crA, crB, crC, crF, crG}
  have hQ_mem : ((8 / 13 : ℝ) • crB + (5 / 13 : ℝ) • crG) ∈ convexHull ℝ S5 :=
    (convex_convexHull ℝ S5) (subset_convexHull ℝ S5 (by simp [S5]))
      (subset_convexHull ℝ S5 (by simp [S5])) (by norm_num) (by norm_num) (by norm_num)
  have hD_mem : crD ∈ convexHull ℝ S5 := by
    have hD_eq : (60 / 73 : ℝ) • crC + (13 / 73 : ℝ) •
        ((8 / 13 : ℝ) • crB + (5 / 13 : ℝ) • crG) = crD := by
      funext pos
      cases pos <;> simp [crB, crC, crD, crG] <;> norm_num
    rw [← hD_eq]
    exact (convex_convexHull ℝ S5) (subset_convexHull ℝ S5 (by simp [S5])) hQ_mem
      (by norm_num) (by norm_num) (by norm_num)
  have hE_mem : crE ∈ convexHull ℝ S5 := by
    have hE_eq : (21 / 73 : ℝ) • crC + (52 / 73 : ℝ) •
        ((8 / 13 : ℝ) • crB + (5 / 13 : ℝ) • crG) = crE := by
      funext pos
      cases pos <;> simp [crB, crC, crE, crG] <;> norm_num
    rw [← hE_eq]
    exact (convex_convexHull ℝ S5) (subset_convexHull ℝ S5 (by simp [S5])) hQ_mem
      (by norm_num) (by norm_num) (by norm_num)
  have hp2_le : ∀ v : KnightValuation, condProbOfImp complexRobot v .P2 ≤ 16 / 25 := by
    intro v
    simp only [condProbOfImp_def, totalMassOfImp_complexRobot, one_ne_zero, ↓reduceIte, div_one,
      massOfImp_complexRobot]
    cases v "move1.f" <;> cases v "move2.f" <;> norm_num
  have hsub : credalSet complexRobot = convexHull ℝ S5 := by
    apply le_antisymm
    · rw [credalSet_def]
      refine convexHull_min ?_ (convex_convexHull ℝ S5)
      rintro q ⟨v, _, rfl⟩
      have hq : condProbOfImp complexRobot v =
          if v "move1.f" then
            if v "move2.f" then (if v "move2.b" then crG else crF)
            else (if v "move2.b" then crE else crC)
          else
            if v "move2.f" then (if v "move2.b" then crD else crC)
            else (if v "move2.b" then crB else crA) := by
        funext pos
        simp only [condProbOfImp_def, totalMassOfImp_complexRobot, one_ne_zero, ↓reduceIte,
          div_one, massOfImp_complexRobot]
        cases pos <;> cases v "move1.f" <;> cases v "move2.f" <;> cases v "move2.b" <;>
          simp [crA, crB, crC, crD, crE, crF, crG] <;> norm_num
      rw [hq]
      split_ifs
      all_goals
        first
        | exact hD_mem
        | exact hE_mem
        | exact subset_convexHull ℝ S5 (by simp [S5])
    · refine convexHull_min ?_ (convex_credalSet complexRobot)
      rintro q (rfl | rfl | rfl | rfl | rfl)
      · have heq : condProbOfImp complexRobot (fun _ ↦ false) = crA := by
          funext pos
          simp only [condProbOfImp_def, totalMassOfImp_complexRobot, one_ne_zero, ↓reduceIte,
            div_one, massOfImp_complexRobot, crA]; cases pos <;> norm_num
        rw [← heq]
        exact condProbOfImp_mem_credalSet complexRobot
          (by rw [totalMassOfImp_complexRobot]; exact one_ne_zero)
      · have heq : condProbOfImp complexRobot (fun n ↦ decide (n = "move2.b")) = crB := by
          funext pos
          simp only [condProbOfImp_def, totalMassOfImp_complexRobot, one_ne_zero, ↓reduceIte,
            div_one, massOfImp_complexRobot, crB]; cases pos <;> norm_num
        rw [← heq]
        exact condProbOfImp_mem_credalSet complexRobot
          (by rw [totalMassOfImp_complexRobot]; exact one_ne_zero)
      · have heq : condProbOfImp complexRobot (fun n ↦ decide (n = "move1.f")) = crC := by
          funext pos
          simp only [condProbOfImp_def, totalMassOfImp_complexRobot, one_ne_zero, ↓reduceIte,
            div_one, massOfImp_complexRobot, crC]; cases pos <;> norm_num
        rw [← heq]
        exact condProbOfImp_mem_credalSet complexRobot
          (by rw [totalMassOfImp_complexRobot]; exact one_ne_zero)
      · have heq :
            condProbOfImp complexRobot (fun n ↦ decide (n = "move1.f" ∨ n = "move2.f")) = crF := by
          funext pos
          simp only [condProbOfImp_def, totalMassOfImp_complexRobot, one_ne_zero, ↓reduceIte,
            div_one, massOfImp_complexRobot, crF]; cases pos <;> norm_num
        rw [← heq]
        exact condProbOfImp_mem_credalSet complexRobot
          (by rw [totalMassOfImp_complexRobot]; exact one_ne_zero)
      · have heq : condProbOfImp complexRobot (fun _ ↦ true) = crG := by
          funext pos
          simp only [condProbOfImp_def, totalMassOfImp_complexRobot, one_ne_zero, ↓reduceIte,
            div_one, massOfImp_complexRobot, crG]; cases pos <;> norm_num
        rw [← heq]
        exact condProbOfImp_mem_credalSet complexRobot
          (by rw [totalMassOfImp_complexRobot]; exact one_ne_zero)
  refine ⟨hp2_le, hsub, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm
    have hs : ({crB, crC, crF, crG} : Set (Position → ℝ)) ⊆
        { q | 4 / 5 ≤ q .P0 + 2 * q .P2 } := by
      rintro q (rfl | rfl | rfl | rfl) <;> simp [crB, crC, crF, crG] <;> norm_num
    have hc : Convex ℝ { q : Position → ℝ | 4 / 5 ≤ q .P0 + 2 * q .P2 } := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      nlinarith
    have := convexHull_min hs hc hm
    simp [crA] at this; norm_num at this
  · intro hm
    have hs : ({crA, crC, crF, crG} : Set (Position → ℝ)) ⊆ { q | q .P0 ≤ 1 / 4 } := by
      rintro q (rfl | rfl | rfl | rfl) <;> simp [crA, crC, crF, crG] <;> norm_num
    have hc : Convex ℝ { q : Position → ℝ | q .P0 ≤ 1 / 4 } := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      nlinarith
    have := convexHull_min hs hc hm
    simp [crB] at this; norm_num at this
  · intro hm
    have hs : ({crA, crB, crF, crG} : Set (Position → ℝ)) ⊆
        { q | 37 / 25 ≤ 5 * q .P0 + 2 * q .P2 } := by
      rintro q (rfl | rfl | rfl | rfl) <;> simp [crA, crB, crF, crG] <;> norm_num
    have hc : Convex ℝ { q : Position → ℝ | 37 / 25 ≤ 5 * q .P0 + 2 * q .P2 } := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      nlinarith
    have := convexHull_min hs hc hm
    simp [crC] at this; norm_num at this
  · intro hm
    have hs : ({crA, crB, crC, crG} : Set (Position → ℝ)) ⊆ { q | 9 / 125 ≤ q .P0 } := by
      rintro q (rfl | rfl | rfl | rfl) <;> simp [crA, crB, crC, crG] <;> norm_num
    have hc : Convex ℝ { q : Position → ℝ | 9 / 125 ≤ q .P0 } := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      nlinarith
    have := convexHull_min hs hc hm
    simp [crF] at this; norm_num at this
  · intro hm
    have hs : ({crA, crB, crC, crF} : Set (Position → ℝ)) ⊆
        { q | q .P0 + q .P2 ≤ 17 / 25 } := by
      rintro q (rfl | rfl | rfl | rfl) <;> simp [crA, crB, crC, crF] <;> norm_num
    have hc : Convex ℝ { q : Position → ℝ | q .P0 + q .P2 ≤ 17 / 25 } := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      nlinarith
    have := convexHull_min hs hc hm
    simp [crG] at this; norm_num at this

@[simp] theorem crA_P0 : crA .P0 = 1 / 4 := by rfl
@[simp] theorem crA_P1 : crA .P1 = 1 / 2 := by rfl
@[simp] theorem crA_P2 : crA .P2 = 1 / 4 := by rfl
@[simp] theorem crB_P0 : crB .P0 = 3 / 10 := by rfl
@[simp] theorem crB_P1 : crB .P1 = 9 / 20 := by rfl
@[simp] theorem crB_P2 : crB .P2 = 1 / 4 := by rfl
@[simp] theorem crC_P0 : crC .P0 = 1 / 10 := by rfl
@[simp] theorem crC_P1 : crC .P1 = 1 / 2 := by rfl
@[simp] theorem crC_P2 : crC .P2 = 2 / 5 := by rfl
@[simp] theorem crF_P0 : crF .P0 = 1 / 25 := by rfl
@[simp] theorem crF_P1 : crF .P1 = 8 / 25 := by rfl
@[simp] theorem crF_P2 : crF .P2 = 16 / 25 := by rfl
@[simp] theorem crG_P0 : crG .P0 = 9 / 125 := by rfl
@[simp] theorem crG_P1 : crG .P1 = 36 / 125 := by rfl
@[simp] theorem crG_P2 : crG .P2 = 16 / 25 := by rfl

/-! ### 3. Correlation vs. Independence (§3.2, Fig. 2, Fig. 3, §5.3) -/

/-- Three-outcome type `{R, G, B}` (`§3.2`). -/
inductive Three where
  | R : Three
  | G : Three
  | B : Three
  deriving DecidableEq, Repr

/-- Correlated Knightian choice program `dependent :: Imp '["a1"] Three` (`§3.2`). -/
noncomputable def dependent : Imp ["a1"] Three :=
  bindG (g := ["a1"]) (flip (1 / 2)) fun x ↦
    if x then
      bindG (g := ["a1"]) (knight "a1") fun y ↦ Imp.impReturn (if y then .R else .G)
    else
      bindG (g := ["a1"]) (knight "a1") fun y ↦ Imp.impReturn (if y then .R else .B)

theorem dependent_def :
    dependent =
      bindG (g := ["a1"]) (flip (1 / 2)) fun x ↦
        if x then
          bindG (g := ["a1"]) (knight "a1") fun y ↦ Imp.impReturn (if y then .R else .G)
        else
          bindG (g := ["a1"]) (knight "a1") fun y ↦ Imp.impReturn (if y then .R else .B) := by
  rfl

private lemma merge_a1_a2 : mergeGrades ["a1"] ["a2"] = some ["a1", "a2"] := by
  have h : ("a1" : KnightName) < "a2" := by
    rw [String.lt_iff_toList_lt]; decide
  simp only [mergeGrades_cons_cons, mergeGrades_nil_left, h, ↓reduceIte, Option.map_some]

/-- Independent Knightian choice program `independent :: Imp '["a1", "a2"] Three` (`§3.2`). -/
noncomputable def independent : Imp ["a1", "a2"] Three :=
  bindG (g := ["a1", "a2"]) (flip (1 / 2)) fun x ↦
    bindG (g := ["a1", "a2"]) (knight "a1")
      (fun y1 ↦
        bindG (g := ["a2"]) (knight "a2") fun y2 ↦
          Imp.impReturn (if x then (if y1 then .R else .G) else (if y2 then .R else .B)))
      merge_a1_a2

theorem independent_def (h : mergeGrades ["a1"] ["a2"] = some ["a1", "a2"]) :
    independent =
      bindG (g := ["a1", "a2"]) (flip (1 / 2)) fun x ↦
        bindG (g := ["a1", "a2"]) (knight "a1")
          (fun y1 ↦
            bindG (g := ["a2"]) (knight "a2") fun y2 ↦
              Imp.impReturn (if x then (if y1 then .R else .G) else (if y2 then .R else .B)))
          h := by rfl

/-- Duplicate Knightian names on the same path are rejected at compile time (`§3.2`). -/
theorem duplicate_knight_name_rejected :
    mergeGrades ["a1"] ["a1"] = none := by
  simp [mergeGrades_cons_cons]

/-- Unnormalized probability mass of `dependent` under valuation `v` (`§3.2`). -/
theorem massOfImp_dependent (v : KnightValuation) (c : Three) :
    massOfImp dependent v c =
      match c with
      | .R => if v "a1" then 1 else 0
      | .G => if v "a1" then 0 else 1 / 2
      | .B => if v "a1" then 0 else 1 / 2 := by
  cases c <;> cases hv : v "a1" <;>
    simp [dependent, bindG, flip_def, knight_def, massOfImp_def, clamp01_inv_two, hv]
  · norm_num

/-- Total mass of `dependent` is `1` under every valuation (`§3.2`). -/
theorem totalMassOfImp_dependent (v : KnightValuation) :
    totalMassOfImp dependent v = 1 := by
  cases hv : v "a1" <;>
    simp [dependent, bindG, flip_def, knight_def, totalMassOfImp_def, clamp01_inv_two, hv]

/-- Unnormalized probability mass of `independent` under valuation `v` (`§3.2`). -/
theorem massOfImp_independent (v : KnightValuation) (c : Three) :
    massOfImp independent v c =
      match c with
      | .R => (if v "a1" then 1 / 2 else 0) + (if v "a2" then 1 / 2 else 0)
      | .G => if v "a1" then 0 else 1 / 2
      | .B => if v "a2" then 0 else 1 / 2 := by
  cases c <;> cases h1 : v "a1" <;> cases h2 : v "a2" <;>
    simp [independent, bindG, flip_def, knight_def, massOfImp_def, clamp01_inv_two, h1, h2] <;>
    norm_num

/-- Total mass of `independent` is `1` under every valuation (`§3.2`). -/
theorem totalMassOfImp_independent (v : KnightValuation) :
    totalMassOfImp independent v = 1 := by
  cases h1 : v "a1" <;> cases h2 : v "a2" <;>
    simp [independent, bindG, flip_def, knight_def, totalMassOfImp_def, clamp01_inv_two, h1, h2]

/-- Separating distribution `(1/2) R + (1/2) G` (`§3.2`). -/
noncomputable def midpointRG : Three → ℝ
  | .R => 1 / 2
  | .G => 1 / 2
  | .B => 0

theorem midpointRG_def :
    midpointRG = fun c ↦ match c with | .R => 1 / 2 | .G => 1 / 2 | .B => 0 := by
  funext c; cases c <;> rfl

/-- Extreme distribution `(1/2) R + (1/2) B` of `independent` (`§3.2`). -/
noncomputable def midpointRB : Three → ℝ
  | .R => 1 / 2
  | .G => 0
  | .B => 1 / 2

theorem midpointRB_def :
    midpointRB = fun c ↦ match c with | .R => 1 / 2 | .G => 0 | .B => 1 / 2 := by
  funext c; cases c <;> rfl

/-- Point-mass distribution `R` of `dependent` and `independent` (`§3.2`). -/
noncomputable def deltaR : Three → ℝ
  | .R => 1
  | .G => 0
  | .B => 0

theorem deltaR_def :
    deltaR = fun c ↦ match c with | .R => 1 | .G => 0 | .B => 0 := by
  funext c; cases c <;> rfl

/-- Midpoint distribution `(1/2) G + (1/2) B` of `dependent` and `independent` (`§3.2`). -/
noncomputable def midpointGB : Three → ℝ
  | .R => 0
  | .G => 1 / 2
  | .B => 1 / 2

theorem midpointGB_def :
    midpointGB = fun c ↦ match c with | .R => 0 | .G => 1 / 2 | .B => 1 / 2 := by
  funext c; cases c <;> rfl

/-- `midpointRG` belongs to `credalSet independent` (`§3.2`). -/
theorem midpointRG_mem_credalSet_independent :
    midpointRG ∈ credalSet independent := by
  let v : KnightValuation := fun n ↦ decide (n = "a2")
  have heq : condProbOfImp independent v = midpointRG := by
    funext c
    simp only [condProbOfImp_def, totalMassOfImp_independent, one_ne_zero, ↓reduceIte, div_one,
      massOfImp_independent, midpointRG, v]
    cases c <;> norm_num
  rw [← heq]
  exact condProbOfImp_mem_credalSet independent
    (by rw [totalMassOfImp_independent]; exact one_ne_zero)

/-- `midpointRG` does not belong to `credalSet dependent` (`§3.2`). -/
theorem midpointRG_not_mem_credalSet_dependent :
    midpointRG ∉ credalSet dependent := by
  intro hmem
  have hsub : { p : Three → ℝ | ∃ v : KnightValuation,
      totalMassOfImp dependent v ≠ 0 ∧ p = condProbOfImp dependent v } ⊆
      { p : Three → ℝ | p .G = p .B } := by
    rintro p ⟨v, _, rfl⟩
    simp [condProbOfImp_def, totalMassOfImp_dependent, massOfImp_dependent]
  rw [mem_credalSet_iff] at hmem
  have hhull := convexHull_min hsub (fun x hx y hy a b _ _ _ ↦ by
    change a * x .G + b * y .G = a * x .B + b * y .B
    simp only [Set.mem_ofPred_eq] at hx hy
    rw [hx, hy]) hmem
  simp [midpointRG] at hhull

/-- Strict inclusion `credalSet dependent ⊂ credalSet independent` (`§3.2`, `Fig. 2`). -/
theorem credalSet_dependent_ssubset_independent :
    credalSet dependent ⊂ credalSet independent := by
  refine ⟨?_, fun hsub ↦
    midpointRG_not_mem_credalSet_dependent (hsub midpointRG_mem_credalSet_independent)⟩
  rw [credalSet_def (m := dependent)]
  refine convexHull_min ?_ (convex_credalSet independent)
  rintro p ⟨v, _, rfl⟩
  let v' : KnightValuation := fun _ ↦ v "a1"
  have heq : condProbOfImp dependent v = condProbOfImp independent v' := by
    funext c
    simp only [condProbOfImp_def, totalMassOfImp_dependent, totalMassOfImp_independent,
      one_ne_zero, ↓reduceIte, div_one, massOfImp_dependent, massOfImp_independent, v']
    cases c <;> cases v "a1" <;> norm_num
  rw [heq]
  exact condProbOfImp_mem_credalSet independent
    (by rw [totalMassOfImp_independent]; exact one_ne_zero)

/-- Exact line-segment and quadrilateral characterizations (`§3.2`, `Fig. 2`) for `dependent` and
`independent`. -/
theorem dependent_and_independent_credalSets :
    credalSet dependent = convexHull ℝ {deltaR, midpointGB} ∧
      credalSet independent = convexHull ℝ {deltaR, midpointRG, midpointRB, midpointGB} := by
  constructor
  · rw [credalSet_def]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, _, rfl⟩
      cases h1 : v "a1"
      · right; funext c
        simp [condProbOfImp_def, totalMassOfImp_dependent, massOfImp_dependent, h1, midpointGB]
        cases c <;> rfl
      · left; funext c
        simp [condProbOfImp_def, totalMassOfImp_dependent, massOfImp_dependent, h1, deltaR]
        cases c <;> rfl
    · rintro (rfl | rfl)
      · refine ⟨fun _ ↦ true, by rw [totalMassOfImp_dependent]; exact one_ne_zero, ?_⟩
        funext c
        simp [condProbOfImp_def, totalMassOfImp_dependent, massOfImp_dependent, deltaR]
        cases c <;> rfl
      · refine ⟨fun _ ↦ false, by rw [totalMassOfImp_dependent]; exact one_ne_zero, ?_⟩
        funext c
        simp [condProbOfImp_def, totalMassOfImp_dependent, massOfImp_dependent, midpointGB]
        cases c <;> rfl
  · rw [credalSet_def]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, _, rfl⟩
      cases h1 : v "a1" <;> cases h2 : v "a2"
      · right; right; right; funext c
        simp [condProbOfImp_def, totalMassOfImp_independent, massOfImp_independent, h1, h2,
          midpointGB]; cases c <;> rfl
      · right; left; funext c
        simp [condProbOfImp_def, totalMassOfImp_independent, massOfImp_independent, h1, h2,
          midpointRG]; cases c <;> rfl
      · right; right; left; funext c
        simp [condProbOfImp_def, totalMassOfImp_independent, massOfImp_independent, h1, h2,
          midpointRB]; cases c <;> rfl
      · left; funext c
        simp [condProbOfImp_def, totalMassOfImp_independent, massOfImp_independent, h1, h2,
          deltaR]; cases c <;> norm_num
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨fun _ ↦ true, by rw [totalMassOfImp_independent]; exact one_ne_zero, ?_⟩
        funext c
        simp [condProbOfImp_def, totalMassOfImp_independent, massOfImp_independent, deltaR]
        cases c <;> norm_num
      · refine ⟨fun n ↦ decide (n = "a2"),
          by rw [totalMassOfImp_independent]; exact one_ne_zero, ?_⟩
        funext c
        simp [condProbOfImp_def, totalMassOfImp_independent, massOfImp_independent, midpointRG]
        cases c <;> rfl
      · refine ⟨fun n ↦ decide (n = "a1"),
          by rw [totalMassOfImp_independent]; exact one_ne_zero, ?_⟩
        funext c
        simp [condProbOfImp_def, totalMassOfImp_independent, massOfImp_independent, midpointRB]
        cases c <;> rfl
      · refine ⟨fun _ ↦ false, by rw [totalMassOfImp_independent]; exact one_ne_zero, ?_⟩
        funext c
        simp [condProbOfImp_def, totalMassOfImp_independent, massOfImp_independent, midpointGB]
        cases c <;> rfl

@[simp] theorem midpointRG_R : midpointRG .R = 1 / 2 := by rfl
@[simp] theorem midpointRG_G : midpointRG .G = 1 / 2 := by rfl
@[simp] theorem midpointRG_B : midpointRG .B = 0 := by rfl
@[simp] theorem midpointRB_R : midpointRB .R = 1 / 2 := by rfl
@[simp] theorem midpointRB_G : midpointRB .G = 0 := by rfl
@[simp] theorem midpointRB_B : midpointRB .B = 1 / 2 := by rfl
@[simp] theorem deltaR_R : deltaR .R = 1 := by rfl
@[simp] theorem deltaR_G : deltaR .G = 0 := by rfl
@[simp] theorem deltaR_B : deltaR .B = 0 := by rfl
@[simp] theorem midpointGB_R : midpointGB .R = 0 := by rfl
@[simp] theorem midpointGB_G : midpointGB .G = 1 / 2 := by rfl
@[simp] theorem midpointGB_B : midpointGB .B = 1 / 2 := by rfl

end Papers.arxiv_2607_20801
