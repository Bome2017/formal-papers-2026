module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Araujo-Pardo, Cristina Dalfó,
   Mónica Reyes, "On the achromatic index of Johnson graphs $J(n,2)$", arXiv:2608.05056 (v1),
   https://arxiv.org/abs/2608.05056v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AchromaticIndex
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Lattice.Nat

import PaperLib.Combinatorics.SpectralGraph.JohnsonSpectrum
import PaperLib.Combinatorics.SimpleGraph.TokenGraph
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds for the Achromatic Index of $J(n, 2)$

Formalization of the upper-bound analysis for the achromatic index $\alpha_2(J(n, 2))$ of
Johnson graphs $J(n, 2)$ from Araujo-Pardo, Dalfó, and Reyes,
*On the achromatic index of Johnson graphs $J(n, 2)$* (`arXiv:2608.05056v1`, Subsection 2.2).

## Main declarations

- **Upper-bound functions and intersection point**:
  `Papers.arxiv_2608_05056.upperF`, `Papers.arxiv_2608_05056.upperG`,
  `Papers.arxiv_2608_05056.upperG_eq`, `Papers.arxiv_2608_05056.upperFReal`,
  `Papers.arxiv_2608_05056.upperGReal`, `Papers.arxiv_2608_05056.upperX0`,
  `Papers.arxiv_2608_05056.upperBoundU`, `Papers.arxiv_2608_05056.upperX0_eq_quadratic_root`,
  `Papers.arxiv_2608_05056.one_le_upperX0`, `Papers.arxiv_2608_05056.upperX0_pos`,
  `Papers.arxiv_2608_05056.one_le_floor_upperX0`,
  `Papers.arxiv_2608_05056.one_le_ceil_upperX0`,
  `Papers.arxiv_2608_05056.upperFReal_upperX0_eq_upperGReal`,
  `Papers.arxiv_2608_05056.upperFReal_eq_upperGReal_iff`.
- **General coloring bound**:
  `Papers.arxiv_2608_05056.exists_le_min_upperF_upperG_of_isCompletelyEdgeColorable`,
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_two_le_sSup`.
- **Optimization and main upper bound**:
  `Papers.arxiv_2608_05056.min_upperF_upperG_eq_upperG`,
  `Papers.arxiv_2608_05056.upperF_lt_upperG_of_upperX0_lt`,
  `Papers.arxiv_2608_05056.min_upperF_upperG_eq_upperF`,
  `Papers.arxiv_2608_05056.forall_min_upperF_upperG_le_upperBoundU`,
  `Papers.arxiv_2608_05056.max_min_upperF_upperG_eq_upperBoundU`,
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_two_le_upperBoundU`.
- **Table evaluations**:
  `Papers.arxiv_2608_05056.upperBoundU_eq_of_bracket`,
  `Papers.arxiv_2608_05056.floor_ceil_upperX0_of_strict_bracket`,
  `Papers.arxiv_2608_05056.upperBoundU_three` through
  `Papers.arxiv_2608_05056.upperBoundU_twelve`, and
  `Papers.arxiv_2608_05056.table_betterUpperBounds`.

## Source correspondence

Corresponds to `FINALOnlyJhonsonGraphs_250726_.tex`
(`arXiv:2608.05056v1`):
- Section 2 (`upperF`, `upperG`, `upperX0`, `upperBoundU`): lines 303–341.
- Subsection 2.2:
  - `\label{equuperbound}` (lines 1008–1033):
    `Papers.arxiv_2608_05056.exists_le_min_upperF_upperG_of_isCompletelyEdgeColorable`,
    `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_two_le_sSup`.
  - `\label{lem:op}` (lines 1035–1076):
    `Papers.arxiv_2608_05056.min_upperF_upperG_eq_upperG`,
    `Papers.arxiv_2608_05056.upperF_lt_upperG_of_upperX0_lt`,
    `Papers.arxiv_2608_05056.min_upperF_upperG_eq_upperF`,
    `Papers.arxiv_2608_05056.forall_min_upperF_upperG_le_upperBoundU`,
    `Papers.arxiv_2608_05056.max_min_upperF_upperG_eq_upperBoundU`.
  - `\label{x0}`, `\label{x0_simplified}` (lines 1078–1098):
    `Papers.arxiv_2608_05056.upperX0_eq_quadratic_root`,
    `Papers.arxiv_2608_05056.upperFReal_upperX0_eq_upperGReal`,
    `Papers.arxiv_2608_05056.upperFReal_eq_upperGReal_iff`,
    `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_two_le_upperBoundU`.
  - `\label{tab:betterupper-bounds}` (lines 1100–1139):
    `Papers.arxiv_2608_05056.upperBoundU_four` through
    `Papers.arxiv_2608_05056.upperBoundU_twelve`,
    `Papers.arxiv_2608_05056.table_betterUpperBounds` (together with
    `Papers.arxiv_2608_05056.upperBoundU_three`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_05056

open Finset SimpleGraph

/-! ### Upper-Bound Functions and Intersection Point -/

section UpperBoundDefs

/-- Edge-count upper bound `f(x) = ⌊(n choose 2) * (n - 2) / x⌋` on the number of colors in a
complete proper edge-coloring of `J(n, 2)` whose smallest color class has size `x`. -/
@[expose] def upperF (n x : ℕ) : ℕ := (n.choose 2 * (n - 2)) / x

/-- Definitional expansion of `upperF`. -/
lemma upperF_def (n x : ℕ) : upperF n x = (n.choose 2 * (n - 2)) / x := rfl

/-- Completeness upper bound `g(x) = 4 * n * x - 10 * x + 1` on the number of colors in a complete
proper edge-coloring of `J(n, 2)` with a color class of size `x`. -/
@[expose] def upperG (n x : ℕ) : ℕ := 4 * n * x - 10 * x + 1

/-- Definitional expansion of `upperG`. -/
lemma upperG_def (n x : ℕ) : upperG n x = 4 * n * x - 10 * x + 1 := rfl

/-- Algebraic identity `upperG n x = (4 * n - 10) * x + 1`. -/
theorem upperG_eq (n x : ℕ) :
    upperG n x = (4 * n - 10) * x + 1 ∧ upperG n x = 4 * n * x - 10 * x + 1 := by
  refine ⟨?_, rfl⟩
  rw [upperG_def, ← Nat.sub_mul]

/-- Continuous relaxation `F(x) = (n choose 2) * (n - 2) / x` of `upperF n x` on `ℝ`. -/
noncomputable def upperFReal (n : ℕ) (x : ℝ) : ℝ := ((n.choose 2 * (n - 2) : ℕ) : ℝ) / x

/-- Definitional expansion of `upperFReal`. -/
lemma upperFReal_def (n : ℕ) (x : ℝ) :
    upperFReal n x = ((n.choose 2 * (n - 2) : ℕ) : ℝ) / x := by rfl

/-- Continuous relaxation `g(x) = (4 * n - 10) * x + 1` of `upperG n x` on `ℝ`. -/
noncomputable def upperGReal (n : ℕ) (x : ℝ) : ℝ := (4 * (n : ℝ) - 10) * x + 1

/-- Definitional expansion of `upperGReal`. -/
lemma upperGReal_def (n : ℕ) (x : ℝ) :
    upperGReal n x = (4 * (n : ℝ) - 10) * x + 1 := by rfl

/-- Closed-form intersection point `x₀(n)` solving `upperFReal n x = upperGReal n x` for `3 ≤ n`. -/
noncomputable def upperX0 (n : ℕ) : ℝ :=
  -(1 : ℝ) / (8 * (n : ℝ) - 20) + (1 / 2) * Real.sqrt
    ((n : ℝ) ^ 2 / 2 - (n : ℝ) / 4 + 3 / 8 +
      (15 * (n : ℝ) / 4 - 73 / 8) / (4 * (n : ℝ) ^ 2 - 20 * (n : ℝ) + 25))

/-- Definitional expansion of `upperX0`. -/
lemma upperX0_def (n : ℕ) :
    upperX0 n = -(1 : ℝ) / (8 * (n : ℝ) - 20) + (1 / 2) * Real.sqrt
      ((n : ℝ) ^ 2 / 2 - (n : ℝ) / 4 + 3 / 8 +
        (15 * (n : ℝ) / 4 - 73 / 8) / (4 * (n : ℝ) ^ 2 - 20 * (n : ℝ) + 25)) := by rfl

/-- Optimized upper bound `U(n)` obtained by evaluating `min (upperF n x) (upperG n x)` at the
integer floor and ceiling of `upperX0 n`. -/
noncomputable def upperBoundU (n : ℕ) : ℕ :=
  max (min (upperF n ⌊upperX0 n⌋₊) (upperG n ⌊upperX0 n⌋₊))
    (min (upperF n ⌈upperX0 n⌉₊) (upperG n ⌈upperX0 n⌉₊))

/-- Definitional expansion of `upperBoundU`. -/
lemma upperBoundU_def (n : ℕ) :
    upperBoundU n = max (min (upperF n ⌊upperX0 n⌋₊) (upperG n ⌊upperX0 n⌋₊))
      (min (upperF n ⌈upperX0 n⌉₊) (upperG n ⌈upperX0 n⌉₊)) := by rfl

end UpperBoundDefs

/-! ### Algebraic Properties of `upperX0`, `upperFReal`, and `upperGReal` -/

section RealAnalysis

private lemma cast_edgeCount_johnson_eq {n : ℕ} (hn : 2 ≤ n) :
    ((n.choose 2 * (n - 2) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 := by
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have h2R : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have := congrArg (Nat.cast (R := ℝ)) h2
    push_cast [show 1 ≤ n by omega] at this
    exact this
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
  rw [show (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 by linarith]
  ring

private lemma four_n_sub_ten_pos {n : ℕ} (hn : 3 ≤ n) : (0 : ℝ) < 4 * (n : ℝ) - 10 := by
  have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma eight_n_sub_twenty_pos {n : ℕ} (hn : 3 ≤ n) : (0 : ℝ) < 8 * (n : ℝ) - 20 := by
  have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma four_n_sq_sub_twenty_n_add_25_pos {n : ℕ} (hn : 3 ≤ n) :
    (0 : ℝ) < 4 * (n : ℝ) ^ 2 - 20 * (n : ℝ) + 25 := by
  have h : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have heq : 4 * (n : ℝ) ^ 2 - 20 * (n : ℝ) + 25 = (2 * (n : ℝ) - 5) ^ 2 := by ring
  rw [heq]
  nlinarith

/-- Equivalence between the simplified radical formula `upperX0 n` and the standard quadratic root
formula `(-1 + √(1 + 4 * (4n - 10) * (n choose 2) * (n - 2))) / (8n - 20)` for `3 ≤ n`. -/
theorem upperX0_eq_quadratic_root {n : ℕ} (hn : 3 ≤ n) :
    upperX0 n =
      (-1 + Real.sqrt (1 + 4 * (4 * (n : ℝ) - 10) * ((n.choose 2 * (n - 2) : ℕ) : ℝ))) /
        (8 * (n : ℝ) - 20) := by
  have ha : (0 : ℝ) < 4 * (n : ℝ) - 10 := four_n_sub_ten_pos hn
  have h8 : (0 : ℝ) < 8 * (n : ℝ) - 20 := eight_n_sub_twenty_pos hn
  have hq : (0 : ℝ) < 4 * (n : ℝ) ^ 2 - 20 * (n : ℝ) + 25 := four_n_sq_sub_twenty_n_add_25_pos hn
  set R : ℝ :=
    (n : ℝ) ^ 2 / 2 - (n : ℝ) / 4 + 3 / 8 +
      (15 * (n : ℝ) / 4 - 73 / 8) / (4 * (n : ℝ) ^ 2 - 20 * (n : ℝ) + 25)
  set D : ℝ := 1 + 4 * (4 * (n : ℝ) - 10) * ((n.choose 2 * (n - 2) : ℕ) : ℝ)
  have hM : ((n.choose 2 * (n - 2) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 :=
    cast_edgeCount_johnson_eq (by omega)
  have h8q : (8 * (n : ℝ) - 20) ^ 2 = 16 * (4 * (n : ℝ) ^ 2 - 20 * (n : ℝ) + 25) := by ring
  have hRD : R / 4 = D / (8 * (n : ℝ) - 20) ^ 2 := by
    rw [div_eq_div_iff (by norm_num) (pow_ne_zero 2 h8.ne')]
    dsimp only [R, D]
    have hterm :
        (15 * (n : ℝ) / 4 - 73 / 8) / (4 * (n : ℝ) ^ 2 - 20 * (n : ℝ) + 25) *
            (16 * (4 * (n : ℝ) ^ 2 - 20 * (n : ℝ) + 25)) =
          16 * (15 * (n : ℝ) / 4 - 73 / 8) := by
      rw [mul_left_comm, div_mul_cancel₀ _ hq.ne']
    rw [hM, h8q, add_mul, hterm]
    ring
  have hD_nonneg : 0 ≤ D := by
    dsimp only [D]
    positivity
  have hsqrt :
      (1 / 2 : ℝ) * Real.sqrt R = Real.sqrt D / (8 * (n : ℝ) - 20) := by
    calc
      (1 / 2 : ℝ) * Real.sqrt R = Real.sqrt ((1 / 2 : ℝ) ^ 2) * Real.sqrt R := by
        rw [Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (R / 4) := by
        rw [← Real.sqrt_mul (by positivity)]
        ring_nf
      _ = Real.sqrt (D / (8 * (n : ℝ) - 20) ^ 2) := by rw [hRD]
      _ = Real.sqrt D / Real.sqrt ((8 * (n : ℝ) - 20) ^ 2) := Real.sqrt_div hD_nonneg _
      _ = Real.sqrt D / (8 * (n : ℝ) - 20) := by rw [Real.sqrt_sq h8.le]
  rw [upperX0_def]
  change -(1 : ℝ) / (8 * (n : ℝ) - 20) + (1 / 2 : ℝ) * Real.sqrt R = (-1 + Real.sqrt D) / _
  rw [hsqrt]
  ring

/-- For `3 ≤ n`, the intersection point satisfies `1 ≤ upperX0 n`. -/
theorem one_le_upperX0 {n : ℕ} (hn : 3 ≤ n) : 1 ≤ upperX0 n := by
  rw [upperX0_eq_quadratic_root hn]
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha : (0 : ℝ) < 4 * (n : ℝ) - 10 := four_n_sub_ten_pos hn
  have h8 : (0 : ℝ) < 8 * (n : ℝ) - 20 := eight_n_sub_twenty_pos hn
  have hM : ((n.choose 2 * (n - 2) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 :=
    cast_edgeCount_johnson_eq (by omega)
  have hM_ge : 4 * (n : ℝ) - 9 ≤ ((n.choose 2 * (n - 2) : ℕ) : ℝ) := by
    rw [hM]
    have hdiff :
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 - (4 * (n : ℝ) - 9) =
          ((n : ℝ) - 3) * ((n : ℝ) ^ 2 - 6) / 2 := by
      ring
    have hnonneg : 0 ≤ ((n : ℝ) - 3) * ((n : ℝ) ^ 2 - 6) / 2 := by
      have h1 : 0 ≤ (n : ℝ) - 3 := by linarith
      have h2 : 0 ≤ (n : ℝ) ^ 2 - 6 := by nlinarith
      positivity
    linarith
  have hsq_le :
      (1 + (8 * (n : ℝ) - 20)) ^ 2 ≤
        1 + 4 * (4 * (n : ℝ) - 10) * ((n.choose 2 * (n - 2) : ℕ) : ℝ) := by
    have hmul :
        (1 + (8 * (n : ℝ) - 20)) ^ 2 = 1 + 4 * (4 * (n : ℝ) - 10) * (4 * (n : ℝ) - 9) := by
      ring
    rw [hmul]
    gcongr
  have hle_sqrt :
      1 + (8 * (n : ℝ) - 20) ≤
        Real.sqrt (1 + 4 * (4 * (n : ℝ) - 10) * ((n.choose 2 * (n - 2) : ℕ) : ℝ)) :=
    Real.le_sqrt_of_sq_le hsq_le
  rw [le_div_iff₀ h8]
  linarith

/-- For `3 ≤ n`, `0 < upperX0 n`. -/
theorem upperX0_pos {n : ℕ} (hn : 3 ≤ n) : 0 < upperX0 n :=
  lt_of_lt_of_le zero_lt_one (one_le_upperX0 hn)

/-- For `3 ≤ n`, `1 ≤ ⌊upperX0 n⌋₊`. -/
theorem one_le_floor_upperX0 {n : ℕ} (hn : 3 ≤ n) : 1 ≤ ⌊upperX0 n⌋₊ :=
  (Nat.one_le_floor_iff _).2 (one_le_upperX0 hn)

/-- For `3 ≤ n`, `1 ≤ ⌈upperX0 n⌉₊`. -/
theorem one_le_ceil_upperX0 {n : ℕ} (hn : 3 ≤ n) : 1 ≤ ⌈upperX0 n⌉₊ :=
  Nat.one_le_ceil_iff.2 (upperX0_pos hn)

/-- Characterization of the unique positive solution to `upperFReal n x = upperGReal n x` for
`3 ≤ n`. -/
theorem upperFReal_eq_upperGReal_iff {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 0 < x) :
    upperFReal n x = upperGReal n x ↔ x = upperX0 n := by
  have ha : (0 : ℝ) < 4 * (n : ℝ) - 10 := four_n_sub_ten_pos hn
  have h8 : (0 : ℝ) < 8 * (n : ℝ) - 20 := eight_n_sub_twenty_pos hn
  set M : ℝ := ((n.choose 2 * (n - 2) : ℕ) : ℝ)
  set D : ℝ := 1 + 4 * (4 * (n : ℝ) - 10) * M
  have hD_nonneg : 0 ≤ D := by
    dsimp only [D, M]
    positivity
  have hpos_lin : 0 < 2 * (4 * (n : ℝ) - 10) * x + 1 := by positivity
  rw [upperFReal_def, upperGReal_def, upperX0_eq_quadratic_root hn]
  change M / x = (4 * (n : ℝ) - 10) * x + 1 ↔ x = (-1 + Real.sqrt D) / (8 * (n : ℝ) - 20)
  have hstep1 :
      M / x = (4 * (n : ℝ) - 10) * x + 1 ↔ (2 * (4 * (n : ℝ) - 10) * x + 1) ^ 2 = D := by
    rw [div_eq_iff hx.ne']
    constructor
    · intro h
      dsimp only [D]
      rw [h]
      ring
    · intro h
      have hdiff :
          4 * (4 * (n : ℝ) - 10) * (M - ((4 * (n : ℝ) - 10) * x + 1) * x) =
            D - (2 * (4 * (n : ℝ) - 10) * x + 1) ^ 2 := by
        dsimp only [D]
        ring
      rw [h, sub_self] at hdiff
      have hzero : M - ((4 * (n : ℝ) - 10) * x + 1) * x = 0 := by
        rcases mul_eq_zero.1 hdiff with h4a | hres
        · linarith
        · exact hres
      linarith
  have hstep2 :
      (2 * (4 * (n : ℝ) - 10) * x + 1) ^ 2 = D ↔
        2 * (4 * (n : ℝ) - 10) * x + 1 = Real.sqrt D := by
    constructor
    · intro h
      rw [← h, Real.sqrt_sq hpos_lin.le]
    · intro h
      rw [h, Real.sq_sqrt hD_nonneg]
  have hstep3 :
      2 * (4 * (n : ℝ) - 10) * x + 1 = Real.sqrt D ↔
        x = (-1 + Real.sqrt D) / (8 * (n : ℝ) - 20) := by
    rw [eq_div_iff h8.ne']
    constructor <;> intro h <;> linarith
  exact hstep1.trans (hstep2.trans hstep3)

/-- The continuous curves `upperFReal n` and `upperGReal n` intersect at `upperX0 n` when
`3 ≤ n`. -/
theorem upperFReal_upperX0_eq_upperGReal {n : ℕ} (hn : 3 ≤ n) :
    upperFReal n (upperX0 n) = upperGReal n (upperX0 n) :=
  (upperFReal_eq_upperGReal_iff hn (upperX0_pos hn)).2 rfl

end RealAnalysis

/-! ### General Edge-Coloring Upper Bound -/

section GeneralUpperBound

private lemma card_edgeFinset_johnsonGraph_fin_two (n : ℕ) :
    #(johnsonGraph (Fin n) 2).edgeFinset = n.choose 2 * (n - 2) := by
  classical
  have h1 : #(johnsonGraph (Fin n) 2).edgeFinset =
      #(tokenGraph (⊤ : SimpleGraph (Fin n)) 2).edgeFinset := by
    have heq : (johnsonGraph (Fin n) 2).edgeSet =
        (tokenGraph (⊤ : SimpleGraph (Fin n)) 2).edgeSet :=
      congrArg edgeSet (tokenGraph_top_eq_johnsonGraph (Fin n) 2).symm
    rw [← card_edgeSet, ← card_edgeSet, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      heq]
  rw [h1, card_edgeFinset_tokenGraph (⊤ : SimpleGraph (Fin n)) (k := 2) (by decide),
    Fintype.card_fin, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
    Nat.choose_one_right]
  ring

private lemma maxDegree_johnsonGraph_fin_two {n : ℕ} (hn : 2 ≤ n) :
    (johnsonGraph (Fin n) 2).maxDegree = 2 * (n - 2) := by
  have hcard : 0 < Fintype.card {s : Finset (Fin n) // s.card = 2} := by
    rw [card_finset_card_eq, Fintype.card_fin]
    exact Nat.choose_pos hn
  have hne : Nonempty {s : Finset (Fin n) // s.card = 2} := Fintype.card_pos_iff.1 hcard
  have hreg : (johnsonGraph (Fin n) 2).IsRegularOfDegree (2 * (n - 2)) := by
    simpa using (isRegularOfDegree_johnsonGraph (V := Fin n) 2)
  exact hreg.maxDegree_eq

/-- Every complete proper `t`-edge-coloring of `J(n, 2)` (`3 ≤ n`) yields a positive integer
color-class size `x ≥ 1` with `t ≤ min (upperF n x) (upperG n x)`. -/
theorem exists_le_min_upperF_upperG_of_isCompletelyEdgeColorable {n t : ℕ} (hn : 3 ≤ n)
    (ht : (johnsonGraph (Fin n) 2).IsCompletelyEdgeColorable t) :
    ∃ x : ℕ, 1 ≤ x ∧ t ≤ min (upperF n x) (upperG n x) := by
  let G := johnsonGraph (Fin n) 2
  obtain ⟨c, hc⟩ := (isCompletelyEdgeColorable_iff G t).1 ht
  have hsurj : Function.Surjective c :=
    ((isCompleteEdgeColoring_iff_forall_adj G c).1 hc).2.1
  have hedges : #G.edgeFinset = n.choose 2 * (n - 2) := card_edgeFinset_johnsonGraph_fin_two n
  have hedges_pos : 0 < #G.edgeFinset := by
    rw [hedges]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (by omega)
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.1 hedges_pos
  have ht_pos : 0 < t := Fin.pos (c ⟨e₀, mem_edgeFinset.1 he₀⟩)
  let sz : Fin t → ℕ := fun a ↦ Nat.card {e : G.edgeSet // c e = a}
  have hne_fin : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, ht_pos⟩, Finset.mem_univ _⟩
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin t)) sz hne_fin
  refine ⟨sz a₀, ?_, le_min ?_ ?_⟩
  · obtain ⟨e, he⟩ := hsurj a₀
    have hne_sub : Nonempty {e : G.edgeSet // c e = a₀} := ⟨⟨e, he⟩⟩
    exact Nat.card_pos
  · have hsum_edges : ∑ a : Fin t, sz a = #G.edgeFinset := by
      have h1 : ∑ a : Fin t, sz a = Nat.card (Σ a : Fin t, {e : G.edgeSet // c e = a}) :=
        (Nat.card_sigma (β := fun a : Fin t ↦ {e : G.edgeSet // c e = a})).symm
      have h2 : Nat.card (Σ a : Fin t, {e : G.edgeSet // c e = a}) = Nat.card G.edgeSet :=
        Nat.card_congr (Equiv.sigmaFiberEquiv c)
      rw [h1, h2, Nat.card_eq_fintype_card, G.card_edgeSet]
    have hmul_le : t * sz a₀ ≤ n.choose 2 * (n - 2) := by
      calc
        t * sz a₀ = ∑ _ : Fin t, sz a₀ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ a : Fin t, sz a := Finset.sum_le_sum fun a _ ↦ ha₀ a (Finset.mem_univ a)
        _ = #G.edgeFinset := hsum_edges
        _ = n.choose 2 * (n - 2) := hedges
    have hsz_pos : 0 < sz a₀ := by
      obtain ⟨e, he⟩ := hsurj a₀
      have hne_sub : Nonempty {e : G.edgeSet // c e = a₀} := ⟨⟨e, he⟩⟩
      exact Nat.card_pos
    rw [upperF_def]
    exact (Nat.le_div_iff_mul_le hsz_pos).2 hmul_le
  · have hdeg :
        Fintype.card (Fin t) - 1 ≤ 2 * (G.maxDegree - 1) * Nat.card {e : G.edgeSet // c e = a₀} :=
      IsCompleteEdgeColoring.card_sub_one_le_two_mul_maxDegree_sub_one_mul_colorClass hc a₀
    rw [Fintype.card_fin, maxDegree_johnsonGraph_fin_two (by omega)] at hdeg
    have hcoef : 2 * (2 * (n - 2) - 1) = 4 * n - 10 := by omega
    rw [hcoef] at hdeg
    have ht_le : t ≤ (4 * n - 10) * sz a₀ + 1 := by
      change t - 1 ≤ (4 * n - 10) * sz a₀ at hdeg
      omega
    exact ht_le.trans_eq (upperG_eq n (sz a₀)).1.symm

/-- For `3 ≤ n`, the achromatic index of `J(n, 2)` is bounded above by the supremum of
`min (upperF n x) (upperG n x)` over positive integers `x ≥ 1`. -/
theorem achromaticIndex_johnsonGraph_two_le_sSup {n : ℕ} (hn : 3 ≤ n) :
    (johnsonGraph (Fin n) 2).achromaticIndex ≤
      ((sSup {m : ℕ | ∃ x : ℕ, 1 ≤ x ∧ m = min (upperF n x) (upperG n x)} : ℕ) : ℕ∞) := by
  let S : Set ℕ := {m : ℕ | ∃ x : ℕ, 1 ≤ x ∧ m = min (upperF n x) (upperG n x)}
  have hbdd : BddAbove S := by
    refine ⟨n.choose 2 * (n - 2), ?_⟩
    rintro m ⟨x, _, rfl⟩
    exact (min_le_left _ _).trans (Nat.div_le_self _ x)
  rw [achromaticIndex_le_iff_forall_nat]
  intro t ht
  obtain ⟨x, hx, htx⟩ := exists_le_min_upperF_upperG_of_isCompletelyEdgeColorable hn ht
  exact htx.trans (le_csSup hbdd ⟨x, hx, rfl⟩)

end GeneralUpperBound

/-! ### Optimization Lemma and Main Upper Bound -/

section Optimization

private lemma upperFReal_antitone {n : ℕ} {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    upperFReal n y ≤ upperFReal n x := by
  rw [upperFReal_def, upperFReal_def]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hx hxy

private lemma upperFReal_strictAnti {n : ℕ} (hn : 3 ≤ n) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    upperFReal n y < upperFReal n x := by
  rw [upperFReal_def, upperFReal_def]
  have hM : (0 : ℝ) < ((n.choose 2 * (n - 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega)) (by omega)
  exact div_lt_div_of_pos_left hM hx hxy

private lemma upperGReal_monotone {n : ℕ} (hn : 3 ≤ n) {x y : ℝ} (hxy : x ≤ y) :
    upperGReal n x ≤ upperGReal n y := by
  have ha : (0 : ℝ) < 4 * (n : ℝ) - 10 := four_n_sub_ten_pos hn
  rw [upperGReal_def, upperGReal_def]
  linarith [mul_le_mul_of_nonneg_left hxy ha.le]

private lemma upperGReal_strictMono {n : ℕ} (hn : 3 ≤ n) {x y : ℝ} (hxy : x < y) :
    upperGReal n x < upperGReal n y := by
  have ha : (0 : ℝ) < 4 * (n : ℝ) - 10 := four_n_sub_ten_pos hn
  rw [upperGReal_def, upperGReal_def]
  linarith [mul_lt_mul_of_pos_left hxy ha]

private lemma upperGReal_natCast {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    upperGReal n (k : ℝ) = (upperG n k : ℝ) := by
  rw [upperGReal_def, (upperG_eq n k).1]
  have h10 : 10 ≤ 4 * n := by omega
  push_cast [h10]
  ring

private lemma upperG_le_upperF_of_le_upperX0 {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hkx : (k : ℝ) ≤ upperX0 n) : upperG n k ≤ upperF n k := by
  have hk_pos_R : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hGF : upperGReal n (k : ℝ) ≤ upperFReal n (k : ℝ) := by
    calc
      upperGReal n (k : ℝ) ≤ upperGReal n (upperX0 n) := upperGReal_monotone hn hkx
      _ = upperFReal n (upperX0 n) := (upperFReal_upperX0_eq_upperGReal hn).symm
      _ ≤ upperFReal n (k : ℝ) := upperFReal_antitone hk_pos_R hkx
  rw [upperGReal_natCast hn k, upperFReal_def, le_div_iff₀ hk_pos_R] at hGF
  have hnat : upperG n k * k ≤ n.choose 2 * (n - 2) := by exact_mod_cast hGF
  rw [upperF_def]
  exact (Nat.le_div_iff_mul_le hk).2 hnat

private lemma upperF_le_upperG_of_upperX0_le {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hxk : upperX0 n ≤ (k : ℝ)) : upperF n k ≤ upperG n k := by
  have hk_pos_R : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hFG : upperFReal n (k : ℝ) ≤ upperGReal n (k : ℝ) := by
    calc
      upperFReal n (k : ℝ) ≤ upperFReal n (upperX0 n) :=
        upperFReal_antitone (upperX0_pos hn) hxk
      _ = upperGReal n (upperX0 n) := upperFReal_upperX0_eq_upperGReal hn
      _ ≤ upperGReal n (k : ℝ) := upperGReal_monotone hn hxk
  rw [upperFReal_def, upperGReal_natCast hn k, div_le_iff₀ hk_pos_R] at hFG
  have hnat : n.choose 2 * (n - 2) ≤ upperG n k * k := by exact_mod_cast hFG
  rw [upperF_def]
  calc
    (n.choose 2 * (n - 2)) / k ≤ (upperG n k * k) / k := Nat.div_le_div_right hnat
    _ = upperG n k := Nat.mul_div_cancel _ hk

/-- For `3 ≤ n`, `1 ≤ x`, and `(x : ℝ) ≤ upperX0 n`, `min (upperF n x) (upperG n x) = upperG n x`.
-/
theorem min_upperF_upperG_eq_upperG {n x : ℕ} (hn : 3 ≤ n) (hx : 1 ≤ x)
    (hle : (x : ℝ) ≤ upperX0 n) :
    min (upperF n x) (upperG n x) = upperG n x :=
  min_eq_right (upperG_le_upperF_of_le_upperX0 hn hx hle)

/-- For `3 ≤ n`, `1 ≤ x`, and `upperX0 n < (x : ℝ)`, `upperF n x < upperG n x`. -/
theorem upperF_lt_upperG_of_upperX0_lt {n x : ℕ} (hn : 3 ≤ n) (hx : 1 ≤ x)
    (hlt : upperX0 n < (x : ℝ)) :
    upperF n x < upperG n x := by
  have hx_pos_R : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hFG : upperFReal n (x : ℝ) < upperGReal n (x : ℝ) := by
    calc
      upperFReal n (x : ℝ) < upperFReal n (upperX0 n) :=
        upperFReal_strictAnti hn (upperX0_pos hn) hlt
      _ = upperGReal n (upperX0 n) := upperFReal_upperX0_eq_upperGReal hn
      _ < upperGReal n (x : ℝ) := upperGReal_strictMono hn hlt
  rw [upperFReal_def, upperGReal_natCast hn x, div_lt_iff₀ hx_pos_R] at hFG
  have hnat : n.choose 2 * (n - 2) < x * upperG n x := by
    rw [mul_comm x]
    exact_mod_cast hFG
  rw [upperF_def]
  exact Nat.div_lt_of_lt_mul hnat

/-- For `3 ≤ n`, `1 ≤ x`, and `upperX0 n < (x : ℝ)`, `min (upperF n x) (upperG n x) = upperF n x`.
-/
theorem min_upperF_upperG_eq_upperF {n x : ℕ} (hn : 3 ≤ n) (hx : 1 ≤ x)
    (hlt : upperX0 n < (x : ℝ)) :
    min (upperF n x) (upperG n x) = upperF n x :=
  min_eq_left (upperF_lt_upperG_of_upperX0_lt hn hx hlt).le

/-- For `3 ≤ n` and every `x : ℕ`, `min (upperF n x) (upperG n x) ≤ upperBoundU n`. -/
theorem forall_min_upperF_upperG_le_upperBoundU {n : ℕ} (hn : 3 ≤ n) (x : ℕ) :
    min (upperF n x) (upperG n x) ≤ upperBoundU n := by
  rcases Nat.eq_zero_or_pos x with rfl | hx_pos
  · simp [upperF_def]
  · rcases le_or_gt (x : ℝ) (upperX0 n) with hle | hgt
    · have hx_le_fl : x ≤ ⌊upperX0 n⌋₊ := Nat.le_floor hle
      have hG_mono : upperG n x ≤ upperG n ⌊upperX0 n⌋₊ := by
        rw [(upperG_eq n x).1, (upperG_eq n ⌊upperX0 n⌋₊).1]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hx_le_fl) 1
      have hGF : upperG n ⌊upperX0 n⌋₊ ≤ upperF n ⌊upperX0 n⌋₊ :=
        upperG_le_upperF_of_le_upperX0 hn (one_le_floor_upperX0 hn)
          (Nat.floor_le (upperX0_pos hn).le)
      calc
        min (upperF n x) (upperG n x) ≤ upperG n x := min_le_right _ _
        _ ≤ upperG n ⌊upperX0 n⌋₊ := hG_mono
        _ = min (upperF n ⌊upperX0 n⌋₊) (upperG n ⌊upperX0 n⌋₊) :=
          (min_eq_right hGF).symm
        _ ≤ upperBoundU n := by rw [upperBoundU_def]; exact le_max_left _ _
    · have hce_le_x : ⌈upperX0 n⌉₊ ≤ x := Nat.ceil_le.2 hgt.le
      have hF_anti : upperF n x ≤ upperF n ⌈upperX0 n⌉₊ := by
        rw [upperF_def, upperF_def]
        exact Nat.div_le_div_left hce_le_x (one_le_ceil_upperX0 hn)
      have hFG : upperF n ⌈upperX0 n⌉₊ ≤ upperG n ⌈upperX0 n⌉₊ :=
        upperF_le_upperG_of_upperX0_le hn (one_le_ceil_upperX0 hn) (Nat.le_ceil _)
      calc
        min (upperF n x) (upperG n x) ≤ upperF n x := min_le_left _ _
        _ ≤ upperF n ⌈upperX0 n⌉₊ := hF_anti
        _ = min (upperF n ⌈upperX0 n⌉₊) (upperG n ⌈upperX0 n⌉₊) :=
          (min_eq_left hFG).symm
        _ ≤ upperBoundU n := by rw [upperBoundU_def]; exact le_max_right _ _

/-- For `3 ≤ n`, the supremum of `min (upperF n x) (upperG n x)` over `x ≥ 1` equals
`upperBoundU n`. -/
theorem max_min_upperF_upperG_eq_upperBoundU {n : ℕ} (hn : 3 ≤ n) :
    sSup {m : ℕ | ∃ x : ℕ, 1 ≤ x ∧ m = min (upperF n x) (upperG n x)} = upperBoundU n := by
  let S : Set ℕ := {m : ℕ | ∃ x : ℕ, 1 ≤ x ∧ m = min (upperF n x) (upperG n x)}
  have hfl : min (upperF n ⌊upperX0 n⌋₊) (upperG n ⌊upperX0 n⌋₊) ∈ S :=
    ⟨⌊upperX0 n⌋₊, one_le_floor_upperX0 hn, rfl⟩
  have hce : min (upperF n ⌈upperX0 n⌉₊) (upperG n ⌈upperX0 n⌉₊) ∈ S :=
    ⟨⌈upperX0 n⌉₊, one_le_ceil_upperX0 hn, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨upperBoundU n, ?_⟩
    rintro m ⟨x, _, rfl⟩
    exact forall_min_upperF_upperG_le_upperBoundU hn x
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨_, hfl⟩ fun m ⟨x, _, hm⟩ ↦ hm ▸ forall_min_upperF_upperG_le_upperBoundU hn x
  · rw [upperBoundU_def]
    exact max_le (le_csSup hbdd hfl) (le_csSup hbdd hce)

/-- Main upper bound: for every `n ≥ 3`, `(johnsonGraph (Fin n) 2).achromaticIndex ≤ upperBoundU n`.
-/
theorem achromaticIndex_johnsonGraph_two_le_upperBoundU {n : ℕ} (hn : 3 ≤ n) :
    (johnsonGraph (Fin n) 2).achromaticIndex ≤ (upperBoundU n : ℕ∞) := by
  have h := achromaticIndex_johnsonGraph_two_le_sSup hn
  rwa [max_min_upperF_upperG_eq_upperBoundU hn] at h

end Optimization

/-! ### Bracketing Helper and Exact Table Values -/

section TableValues

/-- Bracket characterization of `upperBoundU n`: whenever `k ≥ 1` satisfies
`(4 * n - 10) * k ^ 2 + k ≤ n.choose 2 * (n - 2) < (4 * n - 10) * (k + 1) ^ 2 + (k + 1)`,
`upperBoundU n` equals the maximum of `min (upperF n ·) (upperG n ·)` at `k` and `k + 1`. -/
theorem upperBoundU_eq_of_bracket {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (h1 : (4 * n - 10) * k ^ 2 + k ≤ n.choose 2 * (n - 2))
    (h2 : n.choose 2 * (n - 2) < (4 * n - 10) * (k + 1) ^ 2 + (k + 1)) :
    upperBoundU n =
      max (min (upperF n k) (upperG n k)) (min (upperF n (k + 1)) (upperG n (k + 1))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h10 : 10 ≤ 4 * n := by omega
  have hGF_k : upperGReal n (k : ℝ) ≤ upperFReal n (k : ℝ) := by
    rw [upperGReal_def, upperFReal_def, le_div_iff₀ hk_pos]
    have h1R : ((4 * (n : ℝ) - 10) * (k : ℝ) + 1) * (k : ℝ) ≤
        ((n.choose 2 * (n - 2) : ℕ) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).2 h1
      push_cast [h10] at this ⊢
      linarith
    exact h1R
  have hFG_k1 : upperFReal n ((k + 1 : ℕ) : ℝ) < upperGReal n ((k + 1 : ℕ) : ℝ) := by
    rw [upperFReal_def, upperGReal_def, div_lt_iff₀ hk1_pos]
    have h2R : ((n.choose 2 * (n - 2) : ℕ) : ℝ) <
        ((4 * (n : ℝ) - 10) * ((k + 1 : ℕ) : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) := by
      have := (Nat.cast_lt (α := ℝ)).2 h2
      push_cast [h10] at this ⊢
      linarith
    exact h2R
  have hk_le_x0 : (k : ℝ) ≤ upperX0 n := by
    by_contra hlt
    push Not at hlt
    have hlt_FG : upperFReal n (k : ℝ) < upperGReal n (k : ℝ) := by
      calc
        upperFReal n (k : ℝ) < upperFReal n (upperX0 n) :=
          upperFReal_strictAnti hn (upperX0_pos hn) hlt
        _ = upperGReal n (upperX0 n) := upperFReal_upperX0_eq_upperGReal hn
        _ < upperGReal n (k : ℝ) := upperGReal_strictMono hn hlt
    linarith
  have hx0_lt_k1 : upperX0 n < (k : ℝ) + 1 := by
    by_contra hle
    push Not at hle
    have hle' : ((k + 1 : ℕ) : ℝ) ≤ upperX0 n := by push_cast; exact hle
    have hle_GF : upperGReal n ((k + 1 : ℕ) : ℝ) ≤ upperFReal n ((k + 1 : ℕ) : ℝ) := by
      calc
        upperGReal n ((k + 1 : ℕ) : ℝ) ≤ upperGReal n (upperX0 n) := upperGReal_monotone hn hle'
        _ = upperFReal n (upperX0 n) := (upperFReal_upperX0_eq_upperGReal hn).symm
        _ ≤ upperFReal n ((k + 1 : ℕ) : ℝ) := upperFReal_antitone hk1_pos hle'
    linarith
  have hfl : ⌊upperX0 n⌋₊ = k :=
    (Nat.floor_eq_iff (upperX0_pos hn).le).2 ⟨hk_le_x0, hx0_lt_k1⟩
  rcases lt_or_eq_of_le hk_le_x0 with hlt | heq
  · have hce : ⌈upperX0 n⌉₊ = k + 1 := by
      rw [Nat.ceil_eq_iff (Nat.add_one_ne_zero k)]
      simpa using And.intro hlt hx0_lt_k1.le
    rw [upperBoundU_def, hfl, hce]
  · have hce : ⌈upperX0 n⌉₊ = k := by
      rw [← heq, Nat.ceil_natCast]
    have hU : upperBoundU n = min (upperF n k) (upperG n k) := by
      rw [upperBoundU_def, hfl, hce, max_self]
    have hle_k1 : min (upperF n (k + 1)) (upperG n (k + 1)) ≤ min (upperF n k) (upperG n k) := by
      rw [← hU]
      exact forall_min_upperF_upperG_le_upperBoundU hn (k + 1)
    exact hU.trans (max_eq_left hle_k1).symm

/-- Strict bracket characterization of `⌊upperX0 n⌋₊` and `⌈upperX0 n⌉₊`: whenever `k ≥ 1`
satisfies `(4 * n - 10) * k ^ 2 + k < n.choose 2 * (n - 2) < (4 * n - 10) * (k + 1) ^ 2 + (k + 1)`,
`⌊upperX0 n⌋₊ = k` and `⌈upperX0 n⌉₊ = k + 1`. -/
theorem floor_ceil_upperX0_of_strict_bracket {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (h1 : (4 * n - 10) * k ^ 2 + k < n.choose 2 * (n - 2))
    (h2 : n.choose 2 * (n - 2) < (4 * n - 10) * (k + 1) ^ 2 + (k + 1)) :
    ⌊upperX0 n⌋₊ = k ∧ ⌈upperX0 n⌉₊ = k + 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h10 : 10 ≤ 4 * n := by omega
  have hGF_k : upperGReal n (k : ℝ) < upperFReal n (k : ℝ) := by
    rw [upperGReal_def, upperFReal_def, lt_div_iff₀ hk_pos]
    have := (Nat.cast_lt (α := ℝ)).2 h1
    push_cast [h10] at this ⊢
    linarith
  have hFG_k1 : upperFReal n ((k + 1 : ℕ) : ℝ) < upperGReal n ((k + 1 : ℕ) : ℝ) := by
    rw [upperFReal_def, upperGReal_def, div_lt_iff₀ hk1_pos]
    have := (Nat.cast_lt (α := ℝ)).2 h2
    push_cast [h10] at this ⊢
    linarith
  have hk_lt_x0 : (k : ℝ) < upperX0 n := by
    by_contra hle
    push Not at hle
    have hle_FG : upperFReal n (k : ℝ) ≤ upperGReal n (k : ℝ) := by
      calc
        upperFReal n (k : ℝ) ≤ upperFReal n (upperX0 n) :=
          upperFReal_antitone (upperX0_pos hn) hle
        _ = upperGReal n (upperX0 n) := upperFReal_upperX0_eq_upperGReal hn
        _ ≤ upperGReal n (k : ℝ) := upperGReal_monotone hn hle
    linarith
  have hx0_lt_k1 : upperX0 n < (k : ℝ) + 1 := by
    by_contra hle
    push Not at hle
    have hle' : ((k + 1 : ℕ) : ℝ) ≤ upperX0 n := by push_cast; exact hle
    have hle_GF : upperGReal n ((k + 1 : ℕ) : ℝ) ≤ upperFReal n ((k + 1 : ℕ) : ℝ) := by
      calc
        upperGReal n ((k + 1 : ℕ) : ℝ) ≤ upperGReal n (upperX0 n) := upperGReal_monotone hn hle'
        _ = upperFReal n (upperX0 n) := (upperFReal_upperX0_eq_upperGReal hn).symm
        _ ≤ upperFReal n ((k + 1 : ℕ) : ℝ) := upperFReal_antitone hk1_pos hle'
    linarith
  refine ⟨(Nat.floor_eq_iff (upperX0_pos hn).le).2 ⟨hk_lt_x0.le, hx0_lt_k1⟩, ?_⟩
  rw [Nat.ceil_eq_iff (Nat.add_one_ne_zero k)]
  simpa using And.intro hk_lt_x0 hx0_lt_k1.le

private theorem upperBoundU_eval {n k u : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (h1 : (4 * n - 10) * k ^ 2 + k ≤ n.choose 2 * (n - 2))
    (h2 : n.choose 2 * (n - 2) < (4 * n - 10) * (k + 1) ^ 2 + (k + 1))
    (heq : max (min ((n.choose 2 * (n - 2)) / k) (4 * n * k - 10 * k + 1))
      (min ((n.choose 2 * (n - 2)) / (k + 1)) (4 * n * (k + 1) - 10 * (k + 1) + 1)) = u) :
    upperBoundU n = u := by
  rw [upperBoundU_eq_of_bracket hn hk h1 h2]
  simpa only [upperF_def, upperG_def] using heq

/-- Exact evaluation `upperBoundU 3 = 3`. -/
theorem upperBoundU_three : upperBoundU 3 = 3 :=
  upperBoundU_eval (n := 3) (k := 1) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact evaluation `upperBoundU 4 = 7`. -/
theorem upperBoundU_four : upperBoundU 4 = 7 :=
  upperBoundU_eval (n := 4) (k := 1) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact evaluation `upperBoundU 5 = 15`. -/
theorem upperBoundU_five : upperBoundU 5 = 15 :=
  upperBoundU_eval (n := 5) (k := 1) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact evaluation `upperBoundU 6 = 29`. -/
theorem upperBoundU_six : upperBoundU 6 = 29 :=
  upperBoundU_eval (n := 6) (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact evaluation `upperBoundU 7 = 37`. -/
theorem upperBoundU_seven : upperBoundU 7 = 37 :=
  upperBoundU_eval (n := 7) (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact evaluation `upperBoundU 8 = 56`. -/
theorem upperBoundU_eight : upperBoundU 8 = 56 :=
  upperBoundU_eval (n := 8) (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact evaluation `upperBoundU 9 = 79`. -/
theorem upperBoundU_nine : upperBoundU 9 = 79 :=
  upperBoundU_eval (n := 9) (k := 3) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact evaluation `upperBoundU 10 = 91`. -/
theorem upperBoundU_ten : upperBoundU 10 = 91 :=
  upperBoundU_eval (n := 10) (k := 3) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact evaluation `upperBoundU 11 = 123`. -/
theorem upperBoundU_eleven : upperBoundU 11 = 123 :=
  upperBoundU_eval (n := 11) (k := 3) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact evaluation `upperBoundU 12 = 153`. -/
theorem upperBoundU_twelve : upperBoundU 12 = 153 :=
  upperBoundU_eval (n := 12) (k := 4) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tableRow {n k f1 g1 f2 g2 u : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (h1 : (4 * n - 10) * k ^ 2 + k < n.choose 2 * (n - 2))
    (h2 : n.choose 2 * (n - 2) < (4 * n - 10) * (k + 1) ^ 2 + (k + 1))
    (hf1 : upperF n k = f1) (hg1 : upperG n k = g1)
    (hf2 : upperF n (k + 1) = f2) (hg2 : upperG n (k + 1) = g2) (hu : upperBoundU n = u) :
    ⌊upperX0 n⌋₊ = k ∧ ⌈upperX0 n⌉₊ = k + 1 ∧
      upperF n k = f1 ∧ upperG n k = g1 ∧ upperF n (k + 1) = f2 ∧ upperG n (k + 1) = g2 ∧
      upperBoundU n = u := by
  obtain ⟨hfl, hcl⟩ := floor_ceil_upperX0_of_strict_bracket hn hk h1 h2
  exact ⟨hfl, hcl, hf1, hg1, hf2, hg2, hu⟩

/-- Complete verification of every row `(n, ⌊x₀⌋, ⌈x₀⌉, f, g, min(f, g), U(n))` for `4 ≤ n ≤ 12` in
the upper-bound table. -/
theorem table_betterUpperBounds :
    (⌊upperX0 4⌋₊ = 1 ∧ ⌈upperX0 4⌉₊ = 2 ∧
      upperF 4 1 = 12 ∧ upperG 4 1 = 7 ∧ upperF 4 2 = 6 ∧ upperG 4 2 = 13 ∧
      upperBoundU 4 = 7) ∧
    (⌊upperX0 5⌋₊ = 1 ∧ ⌈upperX0 5⌉₊ = 2 ∧
      upperF 5 1 = 30 ∧ upperG 5 1 = 11 ∧ upperF 5 2 = 15 ∧ upperG 5 2 = 21 ∧
      upperBoundU 5 = 15) ∧
    (⌊upperX0 6⌋₊ = 2 ∧ ⌈upperX0 6⌉₊ = 3 ∧
      upperF 6 2 = 30 ∧ upperG 6 2 = 29 ∧ upperF 6 3 = 20 ∧ upperG 6 3 = 43 ∧
      upperBoundU 6 = 29) ∧
    (⌊upperX0 7⌋₊ = 2 ∧ ⌈upperX0 7⌉₊ = 3 ∧
      upperF 7 2 = 52 ∧ upperG 7 2 = 37 ∧ upperF 7 3 = 35 ∧ upperG 7 3 = 55 ∧
      upperBoundU 7 = 37) ∧
    (⌊upperX0 8⌋₊ = 2 ∧ ⌈upperX0 8⌉₊ = 3 ∧
      upperF 8 2 = 84 ∧ upperG 8 2 = 45 ∧ upperF 8 3 = 56 ∧ upperG 8 3 = 67 ∧
      upperBoundU 8 = 56) ∧
    (⌊upperX0 9⌋₊ = 3 ∧ ⌈upperX0 9⌉₊ = 4 ∧
      upperF 9 3 = 84 ∧ upperG 9 3 = 79 ∧ upperF 9 4 = 63 ∧ upperG 9 4 = 105 ∧
      upperBoundU 9 = 79) ∧
    (⌊upperX0 10⌋₊ = 3 ∧ ⌈upperX0 10⌉₊ = 4 ∧
      upperF 10 3 = 120 ∧ upperG 10 3 = 91 ∧ upperF 10 4 = 90 ∧ upperG 10 4 = 121 ∧
      upperBoundU 10 = 91) ∧
    (⌊upperX0 11⌋₊ = 3 ∧ ⌈upperX0 11⌉₊ = 4 ∧
      upperF 11 3 = 165 ∧ upperG 11 3 = 103 ∧ upperF 11 4 = 123 ∧ upperG 11 4 = 137 ∧
      upperBoundU 11 = 123) ∧
    (⌊upperX0 12⌋₊ = 4 ∧ ⌈upperX0 12⌉₊ = 5 ∧
      upperF 12 4 = 165 ∧ upperG 12 4 = 153 ∧ upperF 12 5 = 132 ∧ upperG 12 5 = 191 ∧
      upperBoundU 12 = 153) := by
  refine ⟨tableRow (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl upperBoundU_four,
    tableRow (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl upperBoundU_five,
    tableRow (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl upperBoundU_six,
    tableRow (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl upperBoundU_seven,
    tableRow (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl upperBoundU_eight,
    tableRow (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl upperBoundU_nine,
    tableRow (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl upperBoundU_ten,
    tableRow (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl upperBoundU_eleven,
    tableRow (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl upperBoundU_twelve⟩

end TableValues

end Papers.arxiv_2608_05056
