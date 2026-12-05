module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beck-Tiefenbach, Robin Kaiser,
   "Stochastic Sandpiles with Uniform Toppling Rule on the Line", arXiv:2603.16304,
   https://arxiv.org/abs/2603.16304. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.TopplingDir.Basic

/-!
# Core Carriers and Uniform Toppling Rules on Finite Integer Intervals

Paper-local aliases inside `namespace Papers.arxiv_2603_16304` for the general finite-interval
uniform toppling sandpile carriers and laws defined in
`PaperLib.Probability.Martingale.TopplingDir.Basic`.

## Main declarations

* `IntervalSite`, `Config`, `Odom`: finite integer interval `[[a, b]]`, integer sandpile
  configurations `η : [[a, b]] → ℤ`, and odometer functions `u : [[a, b]] → ℕ`.
* `shiftSite`: order-preserving translation equivalence between `C_n = [[1, b - a + 1]]` and
  `[[a, b]]`.
* `fullConfig`, `deltaConfig`, `IsUnstableAt`, `IsStable`, `unstableSites`: full configuration
  `𝟙_{[[a, b]]}`, Dirac delta configurations `δ_i`, and stability predicates (`η v ≥ 2` unstable).
* `TopplingDir`, `TopplingDir.deltaL`, `TopplingDir.deltaR`, `TopplingDir.vec`, `topplingDirPMF`,
  `topplingDirMeasure`, `uniformTopplingLaw`: uniform toppling directions (left, right, both, each
  with probability `1 / 3`), boundary exit indicators `Δ_L`, `Δ_R`, and induced toppling law `L_v`.

## Source correspondence

* `paper.tex`:
  * Section 1 & Section 2 (`\label{sec:prelim}`, "Uniform Toppling Rules"
    and "Stochastic Sandpiles"): `IntervalSite`, `Config`, `Odom`, `fullConfig`, `deltaConfig`,
    `IsUnstableAt`, `IsStable`, `TopplingDir`, `uniformTopplingLaw`.
  * Section 3.1: boundary exit indicators `TopplingDir.deltaL`,
    `TopplingDir.deltaR`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_16304

/-! ### 1. Finite Integer Intervals, Configurations, and Odometers -/

section IntervalAndConfig

/-- The finite integer interval `[[a, b]] = {a, a + 1, ..., b}`. -/
abbrev IntervalSite (a b : ℤ) : Type :=
  ProbabilityTheory.UniformSandpile.IntervalSite a b

/-- A sandpile configuration `η : [[a, b]] → ℤ` assigning an integer particle count to each
site. -/
abbrev Config (a b : ℤ) : Type :=
  ProbabilityTheory.UniformSandpile.Config a b

/-- An odometer function `u : [[a, b]] → ℕ` counting topplings at each site. -/
abbrev Odom (a b : ℤ) : Type :=
  ProbabilityTheory.UniformSandpile.Odom a b

/-- The left endpoint `a` as an element of `IntervalSite a b` when `a ≤ b`. -/
abbrev leftSite {a b : ℤ} (hab : a ≤ b) : IntervalSite a b :=
  ProbabilityTheory.UniformSandpile.leftSite hab

/-- The right endpoint `b` as an element of `IntervalSite a b` when `a ≤ b`. -/
abbrev rightSite {a b : ℤ} (hab : a ≤ b) : IntervalSite a b :=
  ProbabilityTheory.UniformSandpile.rightSite hab

theorem leftSite_val {a b : ℤ} (hab : a ≤ b) : (leftSite hab).1 = a :=
  ProbabilityTheory.UniformSandpile.leftSite_val hab

theorem rightSite_val {a b : ℤ} (hab : a ≤ b) : (rightSite hab).1 = b :=
  ProbabilityTheory.UniformSandpile.rightSite_val hab

/-- When `a ≤ b`, `IntervalSite a b` is nonempty. -/
theorem nonempty_intervalSite {a b : ℤ} (hab : a ≤ b) : Nonempty (IntervalSite a b) :=
  ProbabilityTheory.UniformSandpile.nonempty_intervalSite hab

/-- The cardinality of `IntervalSite a b` as an integer is `b - a + 1` when `a ≤ b`. -/
theorem card_intervalSite_int {a b : ℤ} (hab : a ≤ b) :
    (Fintype.card (IntervalSite a b) : ℤ) = b - a + 1 :=
  ProbabilityTheory.UniformSandpile.card_intervalSite_int hab

/-- The cardinality of `IntervalSite a b` is strictly positive when `a ≤ b`. -/
theorem card_intervalSite_pos {a b : ℤ} (hab : a ≤ b) :
    0 < Fintype.card (IntervalSite a b) :=
  ProbabilityTheory.UniformSandpile.card_intervalSite_pos hab

/-- Order-preserving translation equivalence between `C_n = [[1, b - a + 1]]` and `[[a, b]]`. -/
abbrev shiftSite (a b : ℤ) : IntervalSite 1 (b - a + 1) ≃ IntervalSite a b :=
  ProbabilityTheory.UniformSandpile.shiftSite a b

theorem shiftSite_apply_val (a b : ℤ) (k : IntervalSite 1 (b - a + 1)) :
    (shiftSite a b k).1 = a + k.1 - 1 :=
  ProbabilityTheory.UniformSandpile.shiftSite_apply_val a b k

theorem shiftSite_symm_apply_val (a b : ℤ) (v : IntervalSite a b) :
    ((shiftSite a b).symm v).1 = v.1 - a + 1 :=
  ProbabilityTheory.UniformSandpile.shiftSite_symm_apply_val a b v

/-- The full configuration `𝟙_{[[a, b]]}` with `1` particle at every vertex of `[[a, b]]`. -/
abbrev fullConfig (a b : ℤ) : Config a b :=
  ProbabilityTheory.UniformSandpile.fullConfig a b

theorem fullConfig_def (a b : ℤ) : fullConfig a b = fun _ ↦ 1 :=
  ProbabilityTheory.UniformSandpile.fullConfig_def a b

theorem fullConfig_apply (a b : ℤ) (v : IntervalSite a b) :
    fullConfig a b v = 1 :=
  ProbabilityTheory.UniformSandpile.fullConfig_apply a b v

/-- The Dirac delta configuration `δ_i` on `[[a, b]]` for `i : ℤ` (zero when `i ∉ [[a, b]]`). -/
abbrev deltaConfig (a b : ℤ) (i : ℤ) : Config a b :=
  ProbabilityTheory.UniformSandpile.deltaConfig a b i

theorem deltaConfig_def (a b : ℤ) (i : ℤ) :
    deltaConfig a b i = fun j ↦ if j.1 = i then 1 else 0 :=
  ProbabilityTheory.UniformSandpile.deltaConfig_def a b i

theorem deltaConfig_apply (a b : ℤ) (i : ℤ) (j : IntervalSite a b) :
    deltaConfig a b i j = if j.1 = i then 1 else 0 :=
  ProbabilityTheory.UniformSandpile.deltaConfig_apply a b i j

/-- When `i ∉ [[a, b]]`, `δ_i` is identically zero on `[[a, b]]`. -/
theorem deltaConfig_eq_zero_of_notMem {a b i : ℤ} (hi : i ∉ Finset.Icc a b) :
    deltaConfig a b i = 0 :=
  ProbabilityTheory.UniformSandpile.deltaConfig_eq_zero_of_notMem hi

/-- Translation of `deltaConfig` along `shiftSite`. -/
theorem deltaConfig_comp_shiftSite (a b : ℤ) (i : ℤ) (k : IntervalSite 1 (b - a + 1)) :
    deltaConfig a b i (shiftSite a b k) = deltaConfig 1 (b - a + 1) (i - a + 1) k :=
  ProbabilityTheory.UniformSandpile.deltaConfig_comp_shiftSite a b i k

/-- A sandpile configuration `η` is unstable at `v` when `η v ≥ 2`. -/
abbrev IsUnstableAt {a b : ℤ} (η : Config a b) (v : IntervalSite a b) : Prop :=
  ProbabilityTheory.UniformSandpile.IsUnstableAt η v

theorem isUnstableAt_def {a b : ℤ} (η : Config a b) (v : IntervalSite a b) :
    IsUnstableAt η v ↔ 2 ≤ η v :=
  ProbabilityTheory.UniformSandpile.isUnstableAt_def η v

/-- A sandpile configuration `η` is stable when `η v ≤ 1` at every vertex `v`. -/
abbrev IsStable {a b : ℤ} (η : Config a b) : Prop :=
  ProbabilityTheory.UniformSandpile.IsStable η

theorem isStable_def {a b : ℤ} (η : Config a b) : IsStable η ↔ ∀ v, η v ≤ 1 :=
  ProbabilityTheory.UniformSandpile.isStable_def η

/-- The finite set of unstable vertices of `η`. -/
abbrev unstableSites {a b : ℤ} (η : Config a b) : Finset (IntervalSite a b) :=
  ProbabilityTheory.UniformSandpile.unstableSites η

theorem mem_unstableSites_iff {a b : ℤ} {η : Config a b} {v : IntervalSite a b} :
    v ∈ unstableSites η ↔ 2 ≤ η v :=
  ProbabilityTheory.UniformSandpile.mem_unstableSites_iff

theorem isStable_iff_unstableSites_eq_empty {a b : ℤ} (η : Config a b) :
    IsStable η ↔ unstableSites η = ∅ :=
  ProbabilityTheory.UniformSandpile.isStable_iff_unstableSites_eq_empty η

theorem not_isStable_iff_unstableSites_nonempty {a b : ℤ} (η : Config a b) :
    ¬ IsStable η ↔ (unstableSites η).Nonempty :=
  ProbabilityTheory.UniformSandpile.not_isStable_iff_unstableSites_nonempty η

/-- `fullConfig a b` is stable. -/
theorem isStable_fullConfig (a b : ℤ) : IsStable (fullConfig a b) :=
  ProbabilityTheory.UniformSandpile.isStable_fullConfig a b

/-- `fullConfig a b - deltaConfig a b j` is stable for every `j`. -/
theorem isStable_fullConfig_sub_deltaConfig (a b j : ℤ) :
    IsStable (fullConfig a b - deltaConfig a b j) :=
  ProbabilityTheory.UniformSandpile.isStable_fullConfig_sub_deltaConfig a b j

end IntervalAndConfig

/-! ### 2. Uniform Toppling Outcomes and Law `L_v` -/

section UniformToppling

/-- The three elementary outcomes of a uniform toppling at a vertex on the integer line:
send one particle left (`left`), one particle right (`right`), or one particle each way
(`both`). -/
abbrev TopplingDir : Type := ProbabilityTheory.UniformSandpile.TopplingDir

namespace TopplingDir

/-- Send one particle left. -/
abbrev left : TopplingDir := ProbabilityTheory.UniformSandpile.TopplingDir.left

/-- Send one particle right. -/
abbrev right : TopplingDir := ProbabilityTheory.UniformSandpile.TopplingDir.right

/-- Send one particle left and one particle right. -/
abbrev both : TopplingDir := ProbabilityTheory.UniformSandpile.TopplingDir.both

/-- No-confusion principle for `TopplingDir`. -/
noncomputable abbrev noConfusion {P : Sort*} {v₁ v₂ : TopplingDir} (h : v₁ = v₂) :
    ProbabilityTheory.UniformSandpile.TopplingDir.noConfusionType P v₁ v₂ :=
  ProbabilityTheory.UniformSandpile.TopplingDir.noConfusion h

/-- Bijection between `TopplingDir` and `Fin 3`. -/
abbrev toFin : TopplingDir → Fin 3 := ProbabilityTheory.UniformSandpile.TopplingDir.toFin

/-- Inverse map from `Fin 3` to `TopplingDir`. -/
abbrev ofFin : Fin 3 → TopplingDir := ProbabilityTheory.UniformSandpile.TopplingDir.ofFin

theorem left_inv_ofFin : Function.LeftInverse ofFin toFin :=
  ProbabilityTheory.UniformSandpile.TopplingDir.left_inv_ofFin

theorem right_inv_ofFin : Function.RightInverse ofFin toFin :=
  ProbabilityTheory.UniformSandpile.TopplingDir.right_inv_ofFin

/-- Equivalence `TopplingDir ≃ Fin 3`. -/
abbrev equivFin : TopplingDir ≃ Fin 3 := ProbabilityTheory.UniformSandpile.TopplingDir.equivFin

theorem card_topplingDir : Fintype.card TopplingDir = 3 :=
  ProbabilityTheory.UniformSandpile.TopplingDir.card_topplingDir

/-- Leftward emission indicator `Δ_L ∈ {0, 1}`: `1` iff a particle is sent to `v - 1`. -/
abbrev deltaL : TopplingDir → ℕ := ProbabilityTheory.UniformSandpile.TopplingDir.deltaL

/-- Rightward emission indicator `Δ_R ∈ {0, 1}`: `1` iff a particle is sent to `v + 1`. -/
abbrev deltaR : TopplingDir → ℕ := ProbabilityTheory.UniformSandpile.TopplingDir.deltaR

theorem deltaL_left : deltaL .left = 1 :=
  ProbabilityTheory.UniformSandpile.TopplingDir.deltaL_left

theorem deltaL_right : deltaL .right = 0 :=
  ProbabilityTheory.UniformSandpile.TopplingDir.deltaL_right

theorem deltaL_both : deltaL .both = 1 :=
  ProbabilityTheory.UniformSandpile.TopplingDir.deltaL_both

theorem deltaR_left : deltaR .left = 0 :=
  ProbabilityTheory.UniformSandpile.TopplingDir.deltaR_left

theorem deltaR_right : deltaR .right = 1 :=
  ProbabilityTheory.UniformSandpile.TopplingDir.deltaR_right

theorem deltaR_both : deltaR .both = 1 :=
  ProbabilityTheory.UniformSandpile.TopplingDir.deltaR_both

theorem deltaL_le_one (d : TopplingDir) : deltaL d ≤ 1 :=
  ProbabilityTheory.UniformSandpile.TopplingDir.deltaL_le_one d

theorem deltaR_le_one (d : TopplingDir) : deltaR d ≤ 1 :=
  ProbabilityTheory.UniformSandpile.TopplingDir.deltaR_le_one d

/-- The configuration increment vector in `ℤ^{[[a, b]]}` produced by toppling `v` in direction
`d`: `δ_{v-1} - δ_v`, `δ_{v+1} - δ_v`, or `δ_{v+1} + δ_{v-1} - 2δ_v`. -/
abbrev vec (a b : ℤ) (v : IntervalSite a b) : TopplingDir → Config a b :=
  ProbabilityTheory.UniformSandpile.TopplingDir.vec a b v

theorem vec_left (a b : ℤ) (v : IntervalSite a b) :
    vec a b v .left = deltaConfig a b (v.1 - 1) - deltaConfig a b v.1 :=
  ProbabilityTheory.UniformSandpile.TopplingDir.vec_left a b v

theorem vec_right (a b : ℤ) (v : IntervalSite a b) :
    vec a b v .right = deltaConfig a b (v.1 + 1) - deltaConfig a b v.1 :=
  ProbabilityTheory.UniformSandpile.TopplingDir.vec_right a b v

theorem vec_both (a b : ℤ) (v : IntervalSite a b) :
    vec a b v .both =
      deltaConfig a b (v.1 + 1) + deltaConfig a b (v.1 - 1) - 2 • deltaConfig a b v.1 :=
  ProbabilityTheory.UniformSandpile.TopplingDir.vec_both a b v

/-- Off-diagonal entries of `d.vec a b v` are nonnegative. -/
theorem vec_nonneg_of_ne {a b : ℤ} {v w : IntervalSite a b} (hvw : w ≠ v) (d : TopplingDir) :
    0 ≤ d.vec a b v w :=
  ProbabilityTheory.UniformSandpile.TopplingDir.vec_nonneg_of_ne hvw d

/-- Diagonal entry of `d.vec a b v` is at least `-2`. -/
theorem neg_two_le_vec_self {a b : ℤ} (v : IntervalSite a b) (d : TopplingDir) :
    -2 ≤ d.vec a b v v :=
  ProbabilityTheory.UniformSandpile.TopplingDir.neg_two_le_vec_self v d

/-- Diagonal entry of `d.vec a b v` is at most `-1`. -/
theorem vec_self_le_neg_one {a b : ℤ} (v : IntervalSite a b) (d : TopplingDir) :
    d.vec a b v v ≤ -1 :=
  ProbabilityTheory.UniformSandpile.TopplingDir.vec_self_le_neg_one v d

/-- Sum of `deltaConfig a b i` over `IntervalSite a b` is `1` if `i ∈ Icc a b` and `0`
otherwise. -/
theorem sum_deltaConfig (a b i : ℤ) :
    ∑ w : IntervalSite a b, deltaConfig a b i w = if i ∈ Finset.Icc a b then 1 else 0 :=
  ProbabilityTheory.UniformSandpile.TopplingDir.sum_deltaConfig a b i

/-- Global particle-mass balance of a single toppling at `v`: mass is conserved in the interior
and decreases by `Δ_L` at `a` and `Δ_R` at `b`. -/
theorem sum_vec {a b : ℤ} (_hab : a ≤ b) (v : IntervalSite a b) (d : TopplingDir) :
    ∑ w : IntervalSite a b, d.vec a b v w =
      -(if v.1 = a then (d.deltaL : ℤ) else 0) - (if v.1 = b then (d.deltaR : ℤ) else 0) :=
  ProbabilityTheory.UniformSandpile.TopplingDir.sum_vec v d

/-- When `a < b`, the three toppling vectors at `v` are pairwise distinct. -/
theorem vec_injective_of_lt {a b : ℤ} (hab : a < b) (v : IntervalSite a b) :
    Function.Injective (fun d : TopplingDir ↦ d.vec a b v) :=
  ProbabilityTheory.UniformSandpile.TopplingDir.vec_injective_of_lt hab v

/-- Translation equivariance of `TopplingDir.vec` along `shiftSite`. -/
theorem vec_comp_shiftSite (a b : ℤ) (k w : IntervalSite 1 (b - a + 1)) (d : TopplingDir) :
    d.vec a b (shiftSite a b k) (shiftSite a b w) = d.vec 1 (b - a + 1) k w :=
  ProbabilityTheory.UniformSandpile.TopplingDir.vec_comp_shiftSite a b k w d

end TopplingDir

/-- The uniform PMF on `TopplingDir` assigning `1 / 3` to each of `left`, `right`, `both`. -/
noncomputable abbrev topplingDirPMF : PMF TopplingDir :=
  ProbabilityTheory.UniformSandpile.topplingDirPMF

theorem topplingDirPMF_apply (d : TopplingDir) :
    topplingDirPMF d = 1 / 3 :=
  ProbabilityTheory.UniformSandpile.topplingDirPMF_apply d

/-- The uniform probability measure on `TopplingDir`. -/
noncomputable abbrev topplingDirMeasure : Measure TopplingDir :=
  ProbabilityTheory.UniformSandpile.topplingDirMeasure

theorem topplingDirMeasure_singleton (d : TopplingDir) :
    topplingDirMeasure {d} = 1 / 3 :=
  ProbabilityTheory.UniformSandpile.topplingDirMeasure_singleton d

theorem topplingDirMeasure_real_singleton (d : TopplingDir) :
    topplingDirMeasure.real {d} = 1 / 3 :=
  ProbabilityTheory.UniformSandpile.topplingDirMeasure_real_singleton d

/-- The uniform toppling distribution `L_v` on `ℤ^{[[a, b]]}` at vertex `v`. -/
noncomputable abbrev uniformTopplingLaw (a b : ℤ) (v : IntervalSite a b) : Measure (Config a b) :=
  ProbabilityTheory.UniformSandpile.uniformTopplingLaw a b v

theorem uniformTopplingLaw_def (a b : ℤ) (v : IntervalSite a b) :
    uniformTopplingLaw a b v = topplingDirMeasure.map (fun d ↦ d.vec a b v) :=
  ProbabilityTheory.UniformSandpile.uniformTopplingLaw_def a b v

/-- Explicit decomposition of `uniformTopplingLaw a b v` as the `(1/3, 1/3, 1/3)` mixture of
`δ_{v-1} - δ_v`, `δ_{v+1} - δ_v`, and `δ_{v+1} + δ_{v-1} - 2δ_v`. -/
theorem uniformTopplingLaw_eq_average (a b : ℤ) (v : IntervalSite a b) :
    uniformTopplingLaw a b v =
      (1 / 3 : ℝ≥0∞) • Measure.dirac (deltaConfig a b (v.1 - 1) - deltaConfig a b v.1) +
      (1 / 3 : ℝ≥0∞) • Measure.dirac (deltaConfig a b (v.1 + 1) - deltaConfig a b v.1) +
      (1 / 3 : ℝ≥0∞) • Measure.dirac
        (deltaConfig a b (v.1 + 1) + deltaConfig a b (v.1 - 1) - 2 • deltaConfig a b v.1) :=
  ProbabilityTheory.UniformSandpile.uniformTopplingLaw_eq_average a b v

end UniformToppling

end Papers.arxiv_2603_16304
