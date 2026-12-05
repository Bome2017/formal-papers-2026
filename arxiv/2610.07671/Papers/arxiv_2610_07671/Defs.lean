module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Evan Conway and James Harbour,
"The Area Asymptotics of (sn,n)-Dyck Paths", arXiv:2610.07671 (v1),
https://arxiv.org/abs/2610.07671v1. Original paper copyright (c) 2026 Evan Conway
and James Harbour, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.BoxedConvolution
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod

/-!
# $(sn, n)$-Dyck Paths, Planar Area, and First-Touchpoint Decomposition

This module formalizes the lattice-path carriers, row-abscissa coordinates, genuine two-dimensional
Lebesgue planar area, full-square count conversion, total and average area statistics, the
$(n, n)$ first-touchpoint decomposition, and concrete small-parameter benchmark evaluations for
Evan Conway and James Harbour, *The Area Asymptotics of $(sn, n)$-Dyck Paths*
(`arXiv:2610.07671v1`, Sections 1--2).

## Main declarations

- `Papers.arxiv_2610_07671.FussDyckPath`, `Papers.arxiv_2610_07671.SquareDyckPath`: lattice
  walks in `ℕ × ℕ` from `(0, 0)` to `(s * n, n)` with steps `(1, 0)` or `(0, 1)` staying weakly
  below `x = s * y`, and the `s = 1` specialization to `(n, n)`-Dyck paths.
- `Papers.arxiv_2610_07671.FussDyckPath.fst_add_snd_pts`,
  `Papers.arxiv_2610_07671.FussDyckPath.pts_fst_mono`,
  `Papers.arxiv_2610_07671.FussDyckPath.pts_snd_mono`,
  `Papers.arxiv_2610_07671.FussDyckPath.pts_fst_le`,
  `Papers.arxiv_2610_07671.FussDyckPath.pts_snd_le`: structural step-sum, monotonicity, and
  endpoint bounds.
- `Papers.arxiv_2610_07671.FussDyckPath.vertStepIdx`,
  `Papers.arxiv_2610_07671.FussDyckPath.vertX`,
  `Papers.arxiv_2610_07671.FussDyckPath.ofVertX`,
  `Papers.arxiv_2610_07671.FussDyckPath.vertXEquiv`,
  `Papers.arxiv_2610_07671.FussDyckPath.mem_range_pts_iff_vertX`: row-abscissa coordinates of
  vertical steps, characterization of visited lattice points, and equivalence with monotone bounded
  tuples.
- `Papers.arxiv_2610_07671.FussDyckPath.trace`,
  `Papers.arxiv_2610_07671.FussDyckPath.areaRegion`,
  `Papers.arxiv_2610_07671.FussDyckPath.area`,
  `Papers.arxiv_2610_07671.FussDyckPath.area_eq_sum_vertX`,
  `Papers.arxiv_2610_07671.FussDyckPath.fullSquares`,
  `Papers.arxiv_2610_07671.FussDyckPath.area_eq_fullSquares_add`,
  `Papers.arxiv_2610_07671.area_sub_half_eq_fullSquares`: polygonal trace in `ℝ × ℝ`, planar
  region between the path and `x = s * y`, 2D Lebesgue area, row-trapezoid summation formula, and
  full-square conversion.
- `Papers.arxiv_2610_07671.fussDyckTotalArea`, `Papers.arxiv_2610_07671.fussDyckAvgArea`:
  total area $A^s_n$ and average area $A^s_n / F^s_n$ over all $(sn, n)$-Dyck paths.
- `Papers.arxiv_2610_07671.FussDyckPath.IsTouchpoint`,
  `Papers.arxiv_2610_07671.firstTouchpointIdx`,
  `Papers.arxiv_2610_07671.firstTouchpointEquiv`,
  `Papers.arxiv_2610_07671.area_firstTouchpointEquiv_symm`,
  `Papers.arxiv_2610_07671.area_eq_firstTouchpoint`: diagonal touchpoints and the
  $(n + 1, n + 1)$ first-touchpoint decomposition bijection and area decomposition.

## Source correspondence

- Section 2.1 (`(n, n)`-Dyck paths, planar area, and full-square conversion):
  `Papers.arxiv_2610_07671.SquareDyckPath`,
  `Papers.arxiv_2610_07671.area_sub_half_eq_fullSquares`.
- Section 2.2 (`(sn, n)`-Dyck paths and planar area):
  `Papers.arxiv_2610_07671.FussDyckPath`, `Papers.arxiv_2610_07671.FussDyckPath.trace`,
  `Papers.arxiv_2610_07671.FussDyckPath.areaRegion`,
  `Papers.arxiv_2610_07671.FussDyckPath.area`,
  `Papers.arxiv_2610_07671.FussDyckPath.area_eq_sum_vertX`,
  `Papers.arxiv_2610_07671.fussDyckTotalArea`, `Papers.arxiv_2610_07671.fussDyckAvgArea`.
- Section 2.3 and `\label{fig:first_touchpoint_decomposition}`:
  `Papers.arxiv_2610_07671.FussDyckPath.IsTouchpoint`,
  `Papers.arxiv_2610_07671.firstTouchpointIdx`,
  `Papers.arxiv_2610_07671.firstTouchpointEquiv`,
  `Papers.arxiv_2610_07671.area_firstTouchpointEquiv_symm`,
  `Papers.arxiv_2610_07671.area_eq_firstTouchpoint`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07671

open PaperLib

/-! ### `(s * n, n)`-Dyck paths and basic structural properties -/

/-- An `(s * n, n)`-Dyck path: a lattice walk in `ℕ × ℕ` from `(0, 0)` to `(s * n, n)` with steps
`(1, 0)` or `(0, 1)` such that every visited lattice point `(x, y)` lies weakly below the line
`x = s * y`, i.e., `s * y ≤ x`. -/
@[ext]
structure FussDyckPath (s n : ℕ) where
  /-- Sequence of lattice points visited by the walk, indexed from `0` to `(s + 1) * n`. -/
  pts : Fin ((s + 1) * n + 1) → ℕ × ℕ
  /-- The walk starts at the origin `(0, 0)`. -/
  pts_zero : pts 0 = (0, 0)
  /-- The walk ends at `(s * n, n)`. -/
  pts_last : pts (Fin.last ((s + 1) * n)) = (s * n, n)
  /-- Each step is either `(1, 0)` or `(0, 1)`. -/
  step_valid : ∀ i : Fin ((s + 1) * n),
    (pts i.succ = ((pts i.castSucc).1 + 1, (pts i.castSucc).2)) ∨
      (pts i.succ = ((pts i.castSucc).1, (pts i.castSucc).2 + 1))
  /-- Every visited lattice point `(x, y)` lies weakly below the line `x = s * y`, i.e.,
  `s * y ≤ x`. -/
  under_line : ∀ i : Fin ((s + 1) * n + 1), s * (pts i).2 ≤ (pts i).1

/-- An `(n, n)`-Dyck path: a lattice walk in `ℕ × ℕ` from `(0, 0)` to `(n, n)` with steps `(1, 0)`
or `(0, 1)` staying weakly below the diagonal `x = y`. -/
abbrev SquareDyckPath (n : ℕ) : Type := FussDyckPath 1 n

namespace FussDyckPath

attribute [simp, grind =] pts_zero pts_last

/-- Decidable equality on `FussDyckPath s n` inherited from the finite point sequence `pts`. -/
instance instDecidableEq (s n : ℕ) : DecidableEq (FussDyckPath s n) :=
  fun P Q ↦ decidable_of_iff (P.pts = Q.pts) FussDyckPath.ext_iff.symm

/-- At index `i`, the coordinates of `P.pts i` sum to `i`. -/
theorem fst_add_snd_pts {s n : ℕ} (P : FussDyckPath s n) (i : Fin ((s + 1) * n + 1)) :
    (P.pts i).1 + (P.pts i).2 = i := by
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [Fin.val_castSucc] at ih
    rcases P.step_valid j with h | h <;> rw [h, Fin.val_succ] <;> dsimp <;> omega

/-- Each step increases the `x`-coordinate by at least `0`. -/
theorem pts_fst_castSucc_le_succ {s n : ℕ} (P : FussDyckPath s n) (i : Fin ((s + 1) * n)) :
    (P.pts i.castSucc).1 ≤ (P.pts i.succ).1 := by
  rcases P.step_valid i with h | h <;> simp [h]

/-- Each step increases the `x`-coordinate by at most `1`. -/
theorem pts_fst_succ_le_castSucc_add_one {s n : ℕ} (P : FussDyckPath s n)
    (i : Fin ((s + 1) * n)) : (P.pts i.succ).1 ≤ (P.pts i.castSucc).1 + 1 := by
  rcases P.step_valid i with h | h <;> simp [h]

/-- Each step increases the `y`-coordinate by at least `0`. -/
theorem pts_snd_castSucc_le_succ {s n : ℕ} (P : FussDyckPath s n) (i : Fin ((s + 1) * n)) :
    (P.pts i.castSucc).2 ≤ (P.pts i.succ).2 := by
  rcases P.step_valid i with h | h <;> simp [h]

/-- Each step increases the `y`-coordinate by at most `1`. -/
theorem pts_snd_succ_le_castSucc_add_one {s n : ℕ} (P : FussDyckPath s n)
    (i : Fin ((s + 1) * n)) : (P.pts i.succ).2 ≤ (P.pts i.castSucc).2 + 1 := by
  rcases P.step_valid i with h | h <;> simp [h]

/-- The `x`-coordinate along any `FussDyckPath` is monotone non-decreasing. -/
theorem pts_fst_mono {s n : ℕ} (P : FussDyckPath s n) : Monotone (fun i ↦ (P.pts i).1) :=
  Fin.monotone_iff_le_succ.2 P.pts_fst_castSucc_le_succ

/-- The `y`-coordinate along any `FussDyckPath` is monotone non-decreasing. -/
theorem pts_snd_mono {s n : ℕ} (P : FussDyckPath s n) : Monotone (fun i ↦ (P.pts i).2) :=
  Fin.monotone_iff_le_succ.2 P.pts_snd_castSucc_le_succ

/-- Every visited lattice point of `P : FussDyckPath s n` has `x`-coordinate at most `s * n`. -/
theorem pts_fst_le {s n : ℕ} (P : FussDyckPath s n) (i : Fin ((s + 1) * n + 1)) :
    (P.pts i).1 ≤ s * n := by
  simpa using P.pts_fst_mono (Fin.le_last i)

/-- Every visited lattice point of `P : FussDyckPath s n` has `y`-coordinate at most `n`. -/
theorem pts_snd_le {s n : ℕ} (P : FussDyckPath s n) (i : Fin ((s + 1) * n + 1)) :
    (P.pts i).2 ≤ n := by
  simpa using P.pts_snd_mono (Fin.le_last i)

/-- For `n = 0`, there is a unique `(s * 0, 0)`-Dyck path, consisting solely of `(0, 0)`. -/
instance instUniqueZeroRight (s : ℕ) : Unique (FussDyckPath s 0) where
  default :=
    { pts := fun _ ↦ (0, 0)
      pts_zero := rfl
      pts_last := by simp
      step_valid := fun i ↦ Fin.elim0 (Fin.cast (by simp) i)
      under_line := by simp }
  uniq P := by
    refine FussDyckPath.ext (funext fun i ↦ ?_)
    have hi : i = 0 := Fin.ext (by have h := i.isLt; simp at h; omega)
    subst hi
    exact P.pts_zero

/-- For `s = 0`, there is a unique `(0, n)`-Dyck path, climbing vertically from `(0, 0)` to
`(0, n)`. -/
instance instUniqueZeroLeft (n : ℕ) : Unique (FussDyckPath 0 n) where
  default :=
    { pts := fun i ↦ (0, i)
      pts_zero := rfl
      pts_last := by simp
      step_valid := fun i ↦ Or.inr (by simp [Fin.val_succ, Fin.val_castSucc])
      under_line := by simp }
  uniq P := by
    refine FussDyckPath.ext (funext fun i ↦ ?_)
    have hle := P.pts_fst_le i
    simp only [zero_mul, nonpos_iff_eq_zero] at hle
    have hsum := P.fst_add_snd_pts i
    exact Prod.ext hle (by dsimp; omega)

/-! ### Row-abscissa representation (`vertX` and `vertXEquiv`) -/

private lemma card_filter_fin_lt {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun r : Fin n ↦ (r : ℕ) < k).card = k := by
  have hbij : (Finset.univ.filter fun r : Fin n ↦ (r : ℕ) < k).card = (Finset.range k).card :=
    Finset.card_bij (fun r _ ↦ (r : ℕ))
      (fun r hr ↦ Finset.mem_range.2 (by simpa using hr))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.1 hm) hk⟩,
        by simp [Finset.mem_range.1 hm], rfl⟩)
  rw [hbij, Finset.card_range]

/-- Every `(s * n, n)`-Dyck path has a step index `i` stepping vertically from height `r` to
`(r : ℕ) + 1`. -/
theorem exists_vertStep {s n : ℕ} (P : FussDyckPath s n) (r : Fin n) :
    ∃ i : Fin ((s + 1) * n), (P.pts i.castSucc).2 = r ∧ (P.pts i.succ).2 = (r : ℕ) + 1 := by
  have hex : ∃ j : Fin ((s + 1) * n + 1), (r : ℕ) + 1 ≤ (P.pts j).2 :=
    ⟨Fin.last ((s + 1) * n), by simp [Nat.succ_le_of_lt r.isLt]⟩
  let j₀ := Fin.find (fun j : Fin ((s + 1) * n + 1) ↦ (r : ℕ) + 1 ≤ (P.pts j).2) hex
  have hj₀_spec : (r : ℕ) + 1 ≤ (P.pts j₀).2 := Fin.find_spec hex
  have hj₀_ne : j₀ ≠ 0 := fun h0 ↦ by rw [h0] at hj₀_spec; simp at hj₀_spec
  let i := j₀.pred hj₀_ne
  have hi_succ : i.succ = j₀ := Fin.succ_pred j₀ hj₀_ne
  have hlt : i.castSucc < j₀ := by rw [← hi_succ]; exact Fin.castSucc_lt_succ
  have hmin : ¬ ((r : ℕ) + 1 ≤ (P.pts i.castSucc).2) := Fin.find_min hex hlt
  have hstep := P.pts_snd_succ_le_castSucc_add_one i
  rw [hi_succ] at hstep
  exact ⟨i, by omega, by rw [hi_succ]; omega⟩

/-- The unique step index `i : Fin ((s + 1) * n)` at which `P` steps vertically from height `r`
to height `(r : ℕ) + 1`. -/
def vertStepIdx {s n : ℕ} (P : FussDyckPath s n) (r : Fin n) : Fin ((s + 1) * n) :=
  Fin.find (fun i : Fin ((s + 1) * n) ↦
    (P.pts i.castSucc).2 = r ∧ (P.pts i.succ).2 = (r : ℕ) + 1) (exists_vertStep P r)

theorem pts_vertStepIdx_castSucc_snd {s n : ℕ} (P : FussDyckPath s n) (r : Fin n) :
    (P.pts (P.vertStepIdx r).castSucc).2 = r :=
  (Fin.find_spec (exists_vertStep P r)).1

theorem pts_vertStepIdx_succ_snd {s n : ℕ} (P : FussDyckPath s n) (r : Fin n) :
    (P.pts (P.vertStepIdx r).succ).2 = (r : ℕ) + 1 :=
  (Fin.find_spec (exists_vertStep P r)).2

/-- Uniqueness of `vertStepIdx`: any step from height `r` to `r + 1` occurs at `P.vertStepIdx r`. -/
theorem eq_vertStepIdx_of_snd {s n : ℕ} (P : FussDyckPath s n) {r : Fin n}
    {i : Fin ((s + 1) * n)} (h₁ : (P.pts i.castSucc).2 = r)
    (h₂ : (P.pts i.succ).2 = (r : ℕ) + 1) : i = P.vertStepIdx r := by
  rcases lt_trichotomy i (P.vertStepIdx r) with hlt | rfl | hgt
  · have hm : (P.pts i.succ).2 ≤ (P.pts (P.vertStepIdx r).castSucc).2 :=
      P.pts_snd_mono (Fin.succ_le_castSucc_iff.2 hlt)
    rw [h₂, P.pts_vertStepIdx_castSucc_snd r] at hm; omega
  · rfl
  · have hm : (P.pts (P.vertStepIdx r).succ).2 ≤ (P.pts i.castSucc).2 :=
      P.pts_snd_mono (Fin.succ_le_castSucc_iff.2 hgt)
    rw [P.pts_vertStepIdx_succ_snd r, h₁] at hm; omega

/-- The `x`-coordinate at which `P : FussDyckPath s n` takes its vertical step `(0, 1)` from
`(x, r)` to `(x, r + 1)`. -/
def vertX {s n : ℕ} (P : FussDyckPath s n) (r : Fin n) : ℕ :=
  (P.pts (P.vertStepIdx r).castSucc).1

/-- Definitional unfolding of `FussDyckPath.vertX`. -/
theorem vertX_def {s n : ℕ} (P : FussDyckPath s n) (r : Fin n) :
    P.vertX r = (P.pts (P.vertStepIdx r).castSucc).1 := rfl

@[simp, grind =]
theorem pts_vertStepIdx_castSucc {s n : ℕ} (P : FussDyckPath s n) (r : Fin n) :
    P.pts (P.vertStepIdx r).castSucc = (P.vertX r, (r : ℕ)) :=
  Prod.ext rfl (P.pts_vertStepIdx_castSucc_snd r)

@[simp, grind =]
theorem pts_vertStepIdx_succ {s n : ℕ} (P : FussDyckPath s n) (r : Fin n) :
    P.pts (P.vertStepIdx r).succ = (P.vertX r, (r : ℕ) + 1) := by
  have hsnd := P.pts_vertStepIdx_succ_snd r
  rcases P.step_valid (P.vertStepIdx r) with h | h
  · rw [h, P.pts_vertStepIdx_castSucc_snd r] at hsnd; omega
  · rw [h, P.pts_vertStepIdx_castSucc r]

@[simp, grind =]
theorem val_vertStepIdx {s n : ℕ} (P : FussDyckPath s n) (r : Fin n) :
    (P.vertStepIdx r : ℕ) = P.vertX r + (r : ℕ) := by
  have hsum := P.fst_add_snd_pts (P.vertStepIdx r).castSucc
  rw [P.pts_vertStepIdx_castSucc r, Fin.val_castSucc] at hsum
  exact hsum.symm

/-- Vertical step indices are strictly increasing with height `r`. -/
theorem vertStepIdx_strictMono {s n : ℕ} (P : FussDyckPath s n) : StrictMono P.vertStepIdx := by
  intro r₁ r₂ hr
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have h₁ := P.pts_vertStepIdx_castSucc_snd r₁
    have h₂ := P.pts_vertStepIdx_castSucc_snd r₂
    rw [heq] at h₂; have := Fin.lt_def.1 hr; omega
  · have hm : (P.pts (P.vertStepIdx r₂).succ).2 ≤ (P.pts (P.vertStepIdx r₁).castSucc).2 :=
      P.pts_snd_mono (Fin.succ_le_castSucc_iff.2 hlt)
    rw [P.pts_vertStepIdx_succ_snd r₂, P.pts_vertStepIdx_castSucc_snd r₁] at hm
    have := Fin.lt_def.1 hr; omega

/-- The vertical-step `x`-coordinates `P.vertX` are monotone non-decreasing in row index `r`. -/
theorem vertX_mono {s n : ℕ} (P : FussDyckPath s n) : Monotone P.vertX :=
  fun _ _ hr ↦ P.pts_fst_mono
    (Fin.castSucc_le_castSucc_iff.2 (P.vertStepIdx_strictMono.monotone hr))

/-- Because `(P.vertX r, r + 1)` lies weakly below `x = s * y`, every row `r` satisfies
`s * (r + 1) ≤ P.vertX r`. -/
theorem mul_succ_le_vertX {s n : ℕ} (P : FussDyckPath s n) (r : Fin n) :
    s * ((r : ℕ) + 1) ≤ P.vertX r := by
  have h := P.under_line (P.vertStepIdx r).succ
  rwa [P.pts_vertStepIdx_succ r] at h

/-- Every vertical step `x`-coordinate `P.vertX r` is at most `s * n`. -/
theorem vertX_le {s n : ℕ} (P : FussDyckPath s n) (r : Fin n) :
    P.vertX r ≤ s * n :=
  P.pts_fst_le (P.vertStepIdx r).castSucc

/-- Along `P`, the `y`-coordinate at step `i` exceeds `(r : ℕ)` if and only if
`P.vertX r + r < i`. -/
theorem lt_pts_snd_iff_vertX_add_lt {s n : ℕ} (P : FussDyckPath s n)
    (i : Fin ((s + 1) * n + 1)) (r : Fin n) :
    (r : ℕ) < (P.pts i).2 ↔ P.vertX r + (r : ℕ) < (i : ℕ) := by
  rw [← P.val_vertStepIdx r]
  refine ⟨fun hr ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra! hle
    have hm : (P.pts i).2 ≤ (P.pts (P.vertStepIdx r).castSucc).2 :=
      P.pts_snd_mono (Fin.le_def.2 hle)
    rw [P.pts_vertStepIdx_castSucc_snd r] at hm; omega
  · have hm : (P.pts (P.vertStepIdx r).succ).2 ≤ (P.pts i).2 :=
      P.pts_snd_mono (Fin.le_def.2 (by rw [Fin.val_succ]; omega))
    rw [P.pts_vertStepIdx_succ_snd r] at hm; omega

/-- The height `(P.pts i).2` equals the number of rows `r : Fin n` whose vertical step occurs
strictly before step index `i`. -/
theorem pts_snd_eq_card_filter_vertX {s n : ℕ} (P : FussDyckPath s n)
    (i : Fin ((s + 1) * n + 1)) :
    (P.pts i).2 = (Finset.univ.filter fun r : Fin n ↦ P.vertX r + (r : ℕ) < (i : ℕ)).card := by
  have heq : (Finset.univ.filter fun r : Fin n ↦ P.vertX r + (r : ℕ) < (i : ℕ)) =
      Finset.univ.filter fun r : Fin n ↦ (r : ℕ) < (P.pts i).2 := by
    ext r; simp [P.lt_pts_snd_iff_vertX_add_lt i r]
  rw [heq, card_filter_fin_lt (P.pts i).2 (P.pts_snd_le i)]

/-- Two `(s * n, n)`-Dyck paths with identical vertical-step abscissas are equal. -/
theorem ext_vertX {s n : ℕ} {P Q : FussDyckPath s n} (h : ∀ r : Fin n, P.vertX r = Q.vertX r) :
    P = Q := by
  refine FussDyckPath.ext (funext fun i ↦ ?_)
  have hsnd : (P.pts i).2 = (Q.pts i).2 := by
    rw [P.pts_snd_eq_card_filter_vertX i, Q.pts_snd_eq_card_filter_vertX i]; simp_rw [h]
  have hp := P.fst_add_snd_pts i
  have hq := Q.fst_add_snd_pts i
  exact Prod.ext (by omega) hsnd

/-- The map `vertX` is injective on `FussDyckPath s n`. -/
theorem vertX_injective (s n : ℕ) : Function.Injective (@vertX s n) :=
  fun _ _ h ↦ ext_vertX (congrFun h)

/-- **Characterization of visited lattice points in terms of `vertX`**: a point `(x, y)` lies on
`P : FussDyckPath s n` if and only if `y ≤ n`, `P.vertX r ≤ x` for every row `r < y`,
`x ≤ P.vertX r` for every row `r ≥ y`, and `x ≤ s * n`. -/
theorem mem_range_pts_iff_vertX {s n : ℕ} (P : FussDyckPath s n) (x y : ℕ) :
    (x, y) ∈ Set.range P.pts ↔
      y ≤ n ∧ (∀ r : Fin n, (r : ℕ) < y → P.vertX r ≤ x) ∧
        (∀ r : Fin n, y ≤ (r : ℕ) → x ≤ P.vertX r) ∧ x ≤ s * n := by
  constructor
  · rintro ⟨i, hi⟩
    have hx : (P.pts i).1 = x := congrArg Prod.fst hi
    have hy : (P.pts i).2 = y := congrArg Prod.snd hi
    refine ⟨hy ▸ P.pts_snd_le i, ?_, ?_, hx ▸ P.pts_fst_le i⟩
    · intro r hr
      have hlt : P.vertX r + (r : ℕ) < (i : ℕ) := (P.lt_pts_snd_iff_vertX_add_lt i r).1 (hy ▸ hr)
      have hm : (P.pts (P.vertStepIdx r).succ).1 ≤ (P.pts i).1 :=
        P.pts_fst_mono (Fin.le_def.2 (by rw [Fin.val_succ, P.val_vertStepIdx r]; omega))
      rwa [P.pts_vertStepIdx_succ r, hx] at hm
    · intro r hr
      have hnlt : ¬ (P.vertX r + (r : ℕ) < (i : ℕ)) := by
        rw [← P.lt_pts_snd_iff_vertX_add_lt i r, hy]; omega
      have hm : (P.pts i).1 ≤ (P.pts (P.vertStepIdx r).castSucc).1 :=
        P.pts_fst_mono (Fin.le_def.2 (by rw [Fin.val_castSucc, P.val_vertStepIdx r]; omega))
      rwa [P.pts_vertStepIdx_castSucc r, hx] at hm
  · rintro ⟨hy, hlow, hhigh, hx⟩
    let j : Fin ((s + 1) * n + 1) := ⟨x + y, by
      have : (s + 1) * n = s * n + n := add_one_mul s n; omega⟩
    refine ⟨j, ?_⟩
    have hsum : (P.pts j).1 + (P.pts j).2 = x + y := P.fst_add_snd_pts j
    have hy' : (P.pts j).2 ≤ n := P.pts_snd_le j
    have heqy : (P.pts j).2 = y := by
      rcases lt_trichotomy (P.pts j).2 y with hlt | heq | hgt
      · let r : Fin n := ⟨(P.pts j).2, lt_of_lt_of_le hlt hy⟩
        have h1 : P.vertX r ≤ x := hlow r hlt
        have hnlt : ¬ (P.vertX r + (P.pts j).2 < x + y) := by
          change ¬ (P.vertX r + (r : ℕ) < (j : ℕ))
          rw [← P.lt_pts_snd_iff_vertX_add_lt j r]; exact Nat.lt_irrefl _
        omega
      · exact heq
      · let r : Fin n := ⟨y, lt_of_lt_of_le hgt hy'⟩
        have h1 : x ≤ P.vertX r := hhigh r le_rfl
        have h2 : P.vertX r + y < x + y := (P.lt_pts_snd_iff_vertX_add_lt j r).1 hgt
        omega
    exact Prod.ext (by omega) heqy

/-- Specialization of `mem_range_pts_iff_vertX` at height `(r : ℕ)` for `r : Fin n`. -/
theorem mem_range_pts_coe_iff_vertX {s n : ℕ} (P : FussDyckPath s n) (x : ℕ) (r : Fin n) :
    (x, (r : ℕ)) ∈ Set.range P.pts ↔
      (∀ r' : Fin n, r' < r → P.vertX r' ≤ x) ∧ x ≤ P.vertX r := by
  rw [P.mem_range_pts_iff_vertX]
  refine ⟨fun ⟨_, hlow, hhigh, _⟩ ↦ ⟨fun r' hr' ↦ hlow r' hr', hhigh r le_rfl⟩, ?_⟩
  rintro ⟨hlow, hhigh⟩
  exact ⟨le_of_lt r.isLt, fun r' hr' ↦ hlow r' hr',
    fun r' hr' ↦ le_trans hhigh (P.vertX_mono hr'), le_trans hhigh (P.vertX_le r)⟩

/-- Height at step `m` reconstructed from vertical-step abscissas `x : Fin n → ℕ`. -/
def heightOfVertX {n : ℕ} (x : Fin n → ℕ) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun r : Fin n ↦ x r + (r : ℕ) < m).card

private lemma heightOfVertX_le_self {n : ℕ} (x : Fin n → ℕ) (m : ℕ) :
    heightOfVertX x m ≤ m := by
  calc
    heightOfVertX x m ≤ (Finset.range m).card := by
      refine Finset.card_le_card_of_injOn (fun r : Fin n ↦ (r : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h)
      intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.coe_range, Set.mem_Iio]; omega
    _ = m := Finset.card_range m

private lemma heightOfVertX_succ_eq {n : ℕ} {x : Fin n → ℕ} (hx_mono : Monotone x) (m : ℕ) :
    heightOfVertX x (m + 1) = heightOfVertX x m ∨
      heightOfVertX x (m + 1) = heightOfVertX x m + 1 := by
  have hstrict : StrictMono (fun r : Fin n ↦ x r + (r : ℕ)) := fun r₁ r₂ hr ↦ by
    dsimp; have := hx_mono (le_of_lt hr); have := Fin.lt_def.1 hr; omega
  by_cases hex : ∃ r₀ : Fin n, x r₀ + (r₀ : ℕ) = m
  · rcases hex with ⟨r₀, hr₀⟩
    right
    have hfilt : (Finset.univ.filter fun r : Fin n ↦ x r + (r : ℕ) < m + 1) =
        insert r₀ (Finset.univ.filter fun r : Fin n ↦ x r + (r : ℕ) < m) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨fun hlt ↦ ?_, fun h ↦ by rcases h with rfl | hlt <;> omega⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hlt) with heq | hlt'
      · exact Or.inl (hstrict.injective (heq.trans hr₀.symm))
      · exact Or.inr hlt'
    have hnotmem : r₀ ∉ Finset.univ.filter (fun r : Fin n ↦ x r + (r : ℕ) < m) := by simp [hr₀]
    rw [heightOfVertX, heightOfVertX, hfilt, Finset.card_insert_of_notMem hnotmem]
  · left
    push Not at hex
    rw [heightOfVertX, heightOfVertX]
    congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hne := hex r; omega

private lemma heightOfVertX_at_vert {n : ℕ} {x : Fin n → ℕ} (hx_mono : Monotone x) (r : Fin n) :
    heightOfVertX x (x r + (r : ℕ)) = (r : ℕ) := by
  have hfilt : (Finset.univ.filter fun r' : Fin n ↦ x r' + (r' : ℕ) < x r + (r : ℕ)) =
      Finset.univ.filter (fun r' : Fin n ↦ (r' : ℕ) < (r : ℕ)) := by
    ext r'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ by have := hx_mono (Fin.le_def.2 (le_of_lt hlt)); omega⟩
    by_contra! hle; have := hx_mono (Fin.le_def.2 hle); omega
  rw [heightOfVertX, hfilt, card_filter_fin_lt (r : ℕ) (le_of_lt r.isLt)]

private lemma heightOfVertX_at_vert_succ {n : ℕ} {x : Fin n → ℕ} (hx_mono : Monotone x)
    (r : Fin n) : heightOfVertX x (x r + (r : ℕ) + 1) = (r : ℕ) + 1 := by
  have hfilt : (Finset.univ.filter fun r' : Fin n ↦ x r' + (r' : ℕ) < x r + (r : ℕ) + 1) =
      insert r (Finset.univ.filter fun r' : Fin n ↦ x r' + (r' : ℕ) < x r + (r : ℕ)) := by
    ext r'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    refine ⟨fun hlt ↦ ?_, fun h ↦ by rcases h with rfl | hlt <;> omega⟩
    rcases lt_trichotomy r' r with hlt' | rfl | hgt'
    · exact Or.inr (by have := hx_mono (le_of_lt hlt'); have := Fin.lt_def.1 hlt'; omega)
    · exact Or.inl rfl
    · have := hx_mono (le_of_lt hgt'); have := Fin.lt_def.1 hgt'; omega
  have hnotmem : r ∉ Finset.univ.filter (fun r' : Fin n ↦ x r' + (r' : ℕ) < x r + (r : ℕ)) := by
    simp
  rw [heightOfVertX, hfilt, Finset.card_insert_of_notMem hnotmem, ← heightOfVertX,
    heightOfVertX_at_vert hx_mono r]

/-- Construct a `FussDyckPath s n` from any monotone tuple `x : Fin n → ℕ` of vertical-step
`x`-coordinates satisfying `s * (r + 1) ≤ x r ≤ s * n` for all `r : Fin n`. -/
def ofVertX {s n : ℕ} (x : Fin n → ℕ) (hx_mono : Monotone x)
    (hx_low : ∀ r : Fin n, s * ((r : ℕ) + 1) ≤ x r)
    (hx_high : ∀ r : Fin n, x r ≤ s * n) : FussDyckPath s n where
  pts i := ((i : ℕ) - heightOfVertX x i, heightOfVertX x i)
  pts_zero := by simp [heightOfVertX]
  pts_last := by
    have hfilt : (Finset.univ.filter fun r : Fin n ↦ x r + (r : ℕ) < (s + 1) * n) =
        Finset.univ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (Nat.add_lt_add_of_le_of_lt (hx_high r) r.isLt).trans_eq (add_one_mul s n).symm
    have hcard : heightOfVertX x ((s + 1) * n) = n := by simp [heightOfVertX, hfilt]
    exact Prod.ext (by dsimp [Fin.last]; rw [hcard, add_one_mul]; omega)
      (by dsimp [Fin.last]; exact hcard)
  step_valid i := by
    have hle : heightOfVertX x i ≤ (i : ℕ) := heightOfVertX_le_self x i
    rcases heightOfVertX_succ_eq hx_mono i with h | h
    · exact Or.inl (Prod.ext (by dsimp; rw [h]; omega) h)
    · exact Or.inr (Prod.ext (by dsimp; rw [h]; omega) h)
  under_line i := by
    change s * heightOfVertX x i ≤ (i : ℕ) - heightOfVertX x i
    set k := heightOfVertX x i with hk_def
    rcases eq_or_ne k 0 with hk0 | hk0
    · simp [hk0]
    · have hkn : k ≤ n := by
        rw [hk_def]
        simpa [heightOfVertX] using Finset.card_filter_le (Finset.univ : Finset (Fin n))
          (fun r : Fin n ↦ x r + (r : ℕ) < (i : ℕ))
      let r : Fin n := ⟨k - 1, by omega⟩
      have hmem : r ∈ Finset.univ.filter (fun r' : Fin n ↦ x r' + (r' : ℕ) < (i : ℕ)) := by
        by_contra hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have hsub : (Finset.univ.filter fun r' : Fin n ↦ x r' + (r' : ℕ) < (i : ℕ)) ⊆
            Finset.univ.filter (fun r' : Fin n ↦ (r' : ℕ) < k - 1) := by
          intro r' hr'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
          by_contra! hle
          have hrr' : r ≤ r' := Fin.le_def.2 hle
          have := hx_mono hrr'; have hr_val : (r : ℕ) = k - 1 := rfl; omega
        have hle_card : k ≤ (Finset.univ.filter fun r' : Fin n ↦ (r' : ℕ) < k - 1).card :=
          Finset.card_le_card hsub
        rw [card_filter_fin_lt (k - 1) (by omega)] at hle_card; omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hlow : s * ((k - 1) + 1) ≤ x r := hx_low r
      have hr_val : (r : ℕ) = k - 1 := rfl
      rw [hr_val] at hmem
      have hki : s * k + k ≤ (i : ℕ) := by
        have hk1 : k - 1 + 1 = k := by omega
        rw [hk1] at hlow; omega
      omega

@[simp, grind =]
theorem vertX_ofVertX {s n : ℕ} (x : Fin n → ℕ) (hx_mono : Monotone x)
    (hx_low : ∀ r : Fin n, s * ((r : ℕ) + 1) ≤ x r)
    (hx_high : ∀ r : Fin n, x r ≤ s * n) (r : Fin n) :
    (ofVertX x hx_mono hx_low hx_high).vertX r = x r := by
  let P := ofVertX x hx_mono hx_low hx_high
  let idx : Fin ((s + 1) * n) := ⟨x r + (r : ℕ),
    (Nat.add_lt_add_of_le_of_lt (hx_high r) r.isLt).trans_eq (add_one_mul s n).symm⟩
  have h1 : (P.pts idx.castSucc).2 = r := heightOfVertX_at_vert hx_mono r
  have h2 : (P.pts idx.succ).2 = (r : ℕ) + 1 := heightOfVertX_at_vert_succ hx_mono r
  have heq : idx = P.vertStepIdx r := P.eq_vertStepIdx_of_snd h1 h2
  rw [vertX_def, ← heq]
  change x r + (r : ℕ) - heightOfVertX x (x r + (r : ℕ)) = x r
  rw [heightOfVertX_at_vert hx_mono r]
  omega

@[simp, grind =]
theorem ofVertX_vertX {s n : ℕ} (P : FussDyckPath s n) :
    ofVertX P.vertX P.vertX_mono P.mul_succ_le_vertX P.vertX_le = P :=
  ext_vertX fun r ↦ vertX_ofVertX _ _ _ _ r

/-- Equivalence between `(s * n, n)`-Dyck paths and monotone functions `x : Fin n → ℕ` satisfying
`s * (r + 1) ≤ x r ≤ s * n` for every row `r : Fin n`. -/
def vertXEquiv (s n : ℕ) :
    FussDyckPath s n ≃
      {x : Fin n → ℕ //
        Monotone x ∧ (∀ r : Fin n, s * ((r : ℕ) + 1) ≤ x r) ∧ ∀ r : Fin n, x r ≤ s * n} where
  toFun P := ⟨P.vertX, P.vertX_mono, P.mul_succ_le_vertX, P.vertX_le⟩
  invFun x := ofVertX x.1 x.2.1 x.2.2.1 x.2.2.2
  left_inv P := ofVertX_vertX P
  right_inv x := Subtype.ext (funext fun r ↦ vertX_ofVertX x.1 x.2.1 x.2.2.1 x.2.2.2 r)

@[simp]
theorem vertXEquiv_apply {s n : ℕ} (P : FussDyckPath s n) :
    vertXEquiv s n P = ⟨P.vertX, P.vertX_mono, P.mul_succ_le_vertX, P.vertX_le⟩ := rfl

@[simp]
theorem vertXEquiv_symm_apply {s n : ℕ}
    (x : {x : Fin n → ℕ //
      Monotone x ∧ (∀ r : Fin n, s * ((r : ℕ) + 1) ≤ x r) ∧ ∀ r : Fin n, x r ≤ s * n}) :
    (vertXEquiv s n).symm x = ofVertX x.1 x.2.1 x.2.2.1 x.2.2.2 := rfl

/-- Equivalence between `Fin (s * n + 1)`-valued and `ℕ`-valued bounded monotone row-abscissa
tuples. -/
def vertXFinEquiv (s n : ℕ) :
    {x : Fin n → Fin (s * n + 1) //
      Monotone x ∧ ∀ r : Fin n, s * ((r : ℕ) + 1) ≤ (x r : ℕ)} ≃
    {x : Fin n → ℕ //
      Monotone x ∧ (∀ r : Fin n, s * ((r : ℕ) + 1) ≤ x r) ∧ ∀ r : Fin n, x r ≤ s * n} where
  toFun x := ⟨fun r ↦ (x.1 r : ℕ), fun _ _ hr ↦ x.2.1 hr, x.2.2,
    fun r ↦ Nat.lt_succ_iff.1 (x.1 r).isLt⟩
  invFun x := ⟨fun r ↦ ⟨x.1 r, Nat.lt_succ_of_le (x.2.2.2 r)⟩,
    fun _ _ hr ↦ x.2.1 hr, x.2.2.1⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ Fin.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- Finite-type instance on `FussDyckPath s n` transported from bounded monotone row-abscissa
tuples. -/
instance instFintype (s n : ℕ) : Fintype (FussDyckPath s n) :=
  Fintype.ofEquiv _ ((vertXFinEquiv s n).trans (vertXEquiv s n).symm)

/-- For `n = 1`, there is a unique `(s, 1)`-Dyck path, taking `s` horizontal steps to `(s, 0)`
followed by one vertical step to `(s, 1)`. -/
instance instUniqueOneRight (s : ℕ) : Unique (FussDyckPath s 1) where
  default := ofVertX (fun _ ↦ s) monotone_const (by simp) (by simp)
  uniq P := by
    refine ext_vertX fun r ↦ ?_
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    have hlow := P.mul_succ_le_vertX 0
    have hhigh := P.vertX_le 0
    simp only [Fin.val_zero, zero_add, mul_one] at hlow hhigh
    rw [vertX_ofVertX]
    omega

/-! ### Genuine 2D geometric area and full-square conversion -/

/-- The polygonal curve in `ℝ × ℝ` traced by `P : FussDyckPath s n`, formed by its visited lattice
points together with all unit Euclidean step segments connecting consecutive vertices. -/
def trace {s n : ℕ} (P : FussDyckPath s n) : Set (ℝ × ℝ) :=
  (fun p : ℕ × ℕ ↦ ((p.1 : ℝ), (p.2 : ℝ))) '' Set.range P.pts ∪
    ⋃ i : Fin ((s + 1) * n),
      segment ℝ (((P.pts i.castSucc).1 : ℝ), ((P.pts i.castSucc).2 : ℝ))
        (((P.pts i.succ).1 : ℝ), ((P.pts i.succ).2 : ℝ))

/-- Definitional unfolding of `FussDyckPath.trace`. -/
theorem trace_def {s n : ℕ} (P : FussDyckPath s n) :
    P.trace =
      (fun p : ℕ × ℕ ↦ ((p.1 : ℝ), (p.2 : ℝ))) '' Set.range P.pts ∪
        ⋃ i : Fin ((s + 1) * n),
          segment ℝ (((P.pts i.castSucc).1 : ℝ), ((P.pts i.castSucc).2 : ℝ))
            (((P.pts i.succ).1 : ℝ), ((P.pts i.succ).2 : ℝ)) := rfl

/-- The planar region in `ℝ × ℝ` enclosed between the line `x = s * y` and the polygonal path
`P.trace`. -/
def areaRegion {s n : ℕ} (P : FussDyckPath s n) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (s : ℝ) * p.2 ≤ p.1 ∧ ∃ x_P : ℝ, (x_P, p.2) ∈ P.trace ∧ p.1 ≤ x_P}

/-- Definitional unfolding of `FussDyckPath.areaRegion`. -/
theorem areaRegion_def {s n : ℕ} (P : FussDyckPath s n) :
    P.areaRegion =
      {p : ℝ × ℝ | (s : ℝ) * p.2 ≤ p.1 ∧ ∃ x_P : ℝ, (x_P, p.2) ∈ P.trace ∧ p.1 ≤ x_P} := rfl

@[simp, grind =]
theorem mem_areaRegion_iff {s n : ℕ} (P : FussDyckPath s n) (p : ℝ × ℝ) :
    p ∈ P.areaRegion ↔ (s : ℝ) * p.2 ≤ p.1 ∧ ∃ x_P : ℝ, (x_P, p.2) ∈ P.trace ∧ p.1 ≤ x_P :=
  Iff.rfl

/-- The geometric area of `P : FussDyckPath s n`, defined as the two-dimensional Lebesgue measure
of `P.areaRegion` in `ℝ × ℝ`. -/
noncomputable def area {s n : ℕ} (P : FussDyckPath s n) : ℝ :=
  MeasureTheory.volume.real P.areaRegion

/-- Definitional unfolding of `FussDyckPath.area`. -/
theorem area_def {s n : ℕ} (P : FussDyckPath s n) :
    P.area = MeasureTheory.volume.real P.areaRegion := rfl

private def openRowStrip {s n : ℕ} (P : FussDyckPath s n) (r : Fin n) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 ∈ Set.Ioo (r : ℝ) ((r : ℝ) + 1) ∧ p.1 ∈ Set.Icc ((s : ℝ) * p.2) (P.vertX r : ℝ)}

private lemma measurableSet_openRowStrip {s n : ℕ} (P : FussDyckPath s n) (r : Fin n) :
    MeasurableSet (openRowStrip P r) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioo (r : ℝ) ((r : ℝ) + 1)} :=
    measurable_snd measurableSet_Ioo
  have h2 : MeasurableSet {p : ℝ × ℝ | (s : ℝ) * p.2 ≤ p.1} :=
    (isClosed_le (continuous_const.mul continuous_snd) continuous_fst).measurableSet
  have h3 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ (P.vertX r : ℝ)} :=
    (isClosed_le continuous_fst continuous_const).measurableSet
  convert (h1.inter h2).inter h3 using 1
  ext p
  simp [openRowStrip, Set.mem_Icc, and_assoc]

private lemma trace_snd_mem_Icc {s n : ℕ} (P : FussDyckPath s n) {p : ℝ × ℝ} (hp : p ∈ P.trace) :
    p.2 ∈ Set.Icc (0 : ℝ) (n : ℝ) := by
  rcases hp with ⟨_, ⟨i, rfl⟩, rfl⟩ | hp_seg
  · exact ⟨Nat.cast_nonneg _, Nat.cast_le.2 (P.pts_snd_le i)⟩
  · rw [Set.mem_iUnion] at hp_seg
    rcases hp_seg with ⟨i, hi⟩
    rw [segment_eq_image] at hi
    rcases hi with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hy1 : ((P.pts i.castSucc).2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (P.pts_snd_le _)
    have hy2 : ((P.pts i.succ).2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (P.pts_snd_le _)
    have hy10 : (0 : ℝ) ≤ ((P.pts i.castSucc).2 : ℝ) := Nat.cast_nonneg _
    have hy20 : (0 : ℝ) ≤ ((P.pts i.succ).2 : ℝ) := Nat.cast_nonneg _
    dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩

private lemma mem_trace_of_mem_Ioo {s n : ℕ} (P : FussDyckPath s n) (r : Fin n)
    {x y : ℝ} (hy : y ∈ Set.Ioo (r : ℝ) ((r : ℝ) + 1)) :
    (x, y) ∈ P.trace ↔ x = (P.vertX r : ℝ) := by
  constructor
  · intro htr
    rcases htr with ⟨q, _, hq⟩ | hp_seg
    · have hyq : (q.2 : ℝ) = y := congrArg Prod.snd hq
      have hlt1 : (r : ℕ) < q.2 := by exact_mod_cast (hyq ▸ hy.1)
      have hlt2 : q.2 < (r : ℕ) + 1 := by exact_mod_cast (hyq ▸ hy.2)
      omega
    · rw [Set.mem_iUnion] at hp_seg
      rcases hp_seg with ⟨i, hi⟩
      rw [segment_eq_image] at hi
      rcases hi with ⟨t, ⟨ht0, ht1⟩, hpt⟩
      have hx_eq : (1 - t) * ((P.pts i.castSucc).1 : ℝ) + t * ((P.pts i.succ).1 : ℝ) = x :=
        congrArg Prod.fst hpt
      have hy_eq : (1 - t) * ((P.pts i.castSucc).2 : ℝ) + t * ((P.pts i.succ).2 : ℝ) = y :=
        congrArg Prod.snd hpt
      rcases P.step_valid i with hstep | hstep
      · rw [hstep] at hy_eq
        dsimp only at hy_eq
        have hy_int : (((P.pts i.castSucc).2 : ℕ) : ℝ) = y := by linarith
        have hlt1 : (r : ℕ) < (P.pts i.castSucc).2 := by exact_mod_cast (hy_int ▸ hy.1)
        have hlt2 : (P.pts i.castSucc).2 < (r : ℕ) + 1 := by exact_mod_cast (hy_int ▸ hy.2)
        omega
      · have hsnd_succ : (P.pts i.succ).2 = (P.pts i.castSucc).2 + 1 := by rw [hstep]
        rw [hstep] at hx_eq hy_eq
        dsimp only at hx_eq hy_eq
        rw [Nat.cast_add, Nat.cast_one] at hy_eq
        have hy_low : ((P.pts i.castSucc).2 : ℝ) ≤ y := by nlinarith
        have hy_high : y ≤ ((P.pts i.castSucc).2 : ℝ) + 1 := by nlinarith
        have hnat1 : (P.pts i.castSucc).2 < (r : ℕ) + 1 := by
          exact_mod_cast lt_of_le_of_lt hy_low hy.2
        have hnat2 : (r : ℕ) < (P.pts i.castSucc).2 + 1 := by
          exact_mod_cast lt_of_lt_of_le hy.1 hy_high
        have hsnd_eq : (P.pts i.castSucc).2 = (r : ℕ) := by omega
        have hi_eq : i = P.vertStepIdx r :=
          P.eq_vertStepIdx_of_snd hsnd_eq (by omega)
        have hx_cast : (((P.pts i.castSucc).1 : ℕ) : ℝ) = x := by linarith
        rw [← hx_cast, hi_eq, ← vertX_def]
  · rintro rfl
    right
    rw [Set.mem_iUnion]
    refine ⟨P.vertStepIdx r, ?_⟩
    rw [P.pts_vertStepIdx_castSucc r, P.pts_vertStepIdx_succ r, segment_eq_image]
    refine ⟨y - (r : ℝ), ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    ext <;> dsimp <;> push_cast <;> ring

private lemma openRowStrip_subset_areaRegion {s n : ℕ} (P : FussDyckPath s n) (r : Fin n) :
    openRowStrip P r ⊆ P.areaRegion := by
  rintro ⟨x, y⟩ ⟨hy, hx1, hx2⟩
  exact ⟨hx1, (P.vertX r : ℝ), (P.mem_trace_of_mem_Ioo r hy).2 rfl, hx2⟩

private lemma areaRegion_subset_iUnion_openRowStrip_union_lines {s n : ℕ} (P : FussDyckPath s n) :
    P.areaRegion ⊆ (⋃ r : Fin n, openRowStrip P r) ∪
      ⋃ m ∈ Finset.range (n + 1), (Set.univ : Set ℝ) ×ˢ {(m : ℝ)} := by
  rintro ⟨x, y⟩ ⟨hsx, x_P, htr, hxxP⟩
  have hy_Icc : y ∈ Set.Icc (0 : ℝ) (n : ℝ) := P.trace_snd_mem_Icc htr
  let m := ⌊y⌋₊
  have hm_le_y : (m : ℝ) ≤ y := Nat.floor_le hy_Icc.1
  have hy_lt_succ : y < (m : ℝ) + 1 := Nat.lt_floor_add_one y
  have hm_le_n : m ≤ n := Nat.floor_le_of_le hy_Icc.2
  rcases eq_or_lt_of_le hm_le_y with hy_eq | hy_gt
  · right
    rw [Set.mem_iUnion₂]
    exact ⟨m, Finset.mem_range.2 (Nat.lt_succ_of_le hm_le_n), ⟨trivial, hy_eq.symm⟩⟩
  · left
    have hm_lt_n : m < n := by
      by_contra! hge
      have hmn : m = n := le_antisymm hm_le_n hge
      subst hmn
      linarith [hy_Icc.2]
    let r : Fin n := ⟨m, hm_lt_n⟩
    rw [Set.mem_iUnion]
    refine ⟨r, ⟨hy_gt, hy_lt_succ⟩, hsx, ?_⟩
    have hxP_eq : x_P = (P.vertX r : ℝ) :=
      (P.mem_trace_of_mem_Ioo r ⟨hy_gt, hy_lt_succ⟩).1 htr
    linarith

private lemma volume_openRowStrip {s n : ℕ} (P : FussDyckPath s n) (r : Fin n) :
    MeasureTheory.volume (openRowStrip P r) =
      ENNReal.ofReal ((P.vertX r : ℝ) - (s : ℝ) * ((r : ℝ) + 1 / 2)) := by
  let S := Set.Ioo (r : ℝ) ((r : ℝ) + 1)
  let g : ℝ → ℝ := fun y ↦ (P.vertX r : ℝ) - (s : ℝ) * y
  rw [MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_apply_symm (measurableSet_openRowStrip P r)]
  have hslice : ∀ y : ℝ,
      MeasureTheory.volume ((fun x : ℝ ↦ (x, y)) ⁻¹' openRowStrip P r) =
        S.indicator (fun y ↦ ENNReal.ofReal (g y)) y := by
    intro y
    by_cases hy : y ∈ S
    · have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' openRowStrip P r =
          Set.Icc ((s : ℝ) * y) (P.vertX r : ℝ) := by
        ext x; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hy, h⟩⟩
      rw [hpre, Set.indicator_of_mem hy, Real.volume_Icc]
    · have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' openRowStrip P r = ∅ := by
        ext x; exact ⟨fun h ↦ hy h.1, False.elim⟩
      rw [hpre, Set.indicator_of_notMem hy, MeasureTheory.measure_empty]
  simp_rw [hslice]
  rw [MeasureTheory.lintegral_indicator measurableSet_Ioo]
  have hg_cont : Continuous g := continuous_const.sub (continuous_const.mul continuous_id)
  have hg_ivl : IntervalIntegrable g MeasureTheory.volume (r : ℝ) ((r : ℝ) + 1) :=
    hg_cont.intervalIntegrable _ _
  have hg_int : MeasureTheory.IntegrableOn g S MeasureTheory.volume :=
    hg_ivl.1.mono_set Set.Ioo_subset_Ioc_self
  have hg_nonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict S] g := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with y hy
    have hlow : (s : ℝ) * ((r : ℝ) + 1) ≤ (P.vertX r : ℝ) := by
      exact_mod_cast P.mul_succ_le_vertX r
    have hsy : (s : ℝ) * y ≤ (s : ℝ) * ((r : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (le_of_lt hy.2) (Nat.cast_nonneg s)
    dsimp [g]; linarith
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : (r : ℝ) ≤ (r : ℝ) + 1)]
  have hderiv : ∀ y ∈ Set.uIcc (r : ℝ) ((r : ℝ) + 1),
      HasDerivAt (fun t : ℝ ↦ (P.vertX r : ℝ) * t - (s : ℝ) * (t ^ 2 / 2)) (g y) y := by
    intro y _
    have hd1 : HasDerivAt (fun t : ℝ ↦ (P.vertX r : ℝ) * t) (P.vertX r : ℝ) y := by
      simpa using (hasDerivAt_id y).const_mul (P.vertX r : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (s : ℝ) * (t ^ 2 / 2)) ((s : ℝ) * y) y := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y y := by
        convert (hasDerivAt_pow 2 y).div_const (2 : ℝ) using 1; ring
      exact hp.const_mul (s : ℝ)
    exact hd1.sub hd2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_ivl]
  congr 1; ring

/-- Exact `ℝ≥0∞` two-dimensional Lebesgue volume of `P.areaRegion` as the sum of row trapezoid
volumes. -/
theorem volume_areaRegion_eq {s n : ℕ} (P : FussDyckPath s n) :
    MeasureTheory.volume P.areaRegion =
      ∑ r : Fin n, ENNReal.ofReal ((P.vertX r : ℝ) - (s : ℝ) * ((r : ℝ) + 1 / 2)) := by
  let U := ⋃ r : Fin n, openRowStrip P r
  let H := ⋃ m ∈ Finset.range (n + 1), (Set.univ : Set ℝ) ×ˢ {(m : ℝ)}
  have hH_zero : MeasureTheory.volume H = 0 := by
    rw [← nonpos_iff_eq_zero]
    refine (MeasureTheory.measure_biUnion_finset_le _ _).trans ?_
    have hline : ∀ m ∈ Finset.range (n + 1),
        MeasureTheory.volume ((Set.univ : Set ℝ) ×ˢ {(m : ℝ)}) = 0 := by
      intro m _
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
        Real.volume_singleton, mul_zero]
    simp [Finset.sum_eq_zero hline]
  have hle1 : MeasureTheory.volume U ≤ MeasureTheory.volume P.areaRegion :=
    MeasureTheory.measure_mono (Set.iUnion_subset (openRowStrip_subset_areaRegion P))
  have hle2 : MeasureTheory.volume P.areaRegion ≤ MeasureTheory.volume U := by
    calc
      MeasureTheory.volume P.areaRegion ≤ MeasureTheory.volume (U ∪ H) :=
        MeasureTheory.measure_mono (areaRegion_subset_iUnion_openRowStrip_union_lines P)
      _ ≤ MeasureTheory.volume U + MeasureTheory.volume H :=
        MeasureTheory.measure_union_le U H
      _ = MeasureTheory.volume U := by rw [hH_zero, add_zero]
  have hdisj : Pairwise fun r₁ r₂ : Fin n ↦ Disjoint (openRowStrip P r₁) (openRowStrip P r₂) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    intro p hp1 hp2
    rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
    · have hle : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast Fin.lt_def.1 hlt
      linarith [hp1.1.2, hp2.1.1]
    · exact hne heq
    · have hle : (r₂ : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast Fin.lt_def.1 hgt
      linarith [hp2.1.2, hp1.1.1]
  rw [le_antisymm hle2 hle1,
    MeasureTheory.measure_iUnion hdisj (measurableSet_openRowStrip P), tsum_fintype]
  exact Finset.sum_congr rfl fun r _ ↦ volume_openRowStrip P r

/-- The 2D Lebesgue volume of `P.areaRegion` is strictly finite (`< ⊤`). -/
theorem volume_areaRegion_lt_top {s n : ℕ} (P : FussDyckPath s n) :
    MeasureTheory.volume P.areaRegion < ⊤ := by
  rw [P.volume_areaRegion_eq]
  exact ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.ofReal_lt_top

/-- **Row-trapezoid formula for the geometric area**: the 2D Lebesgue area between
`P : FussDyckPath s n` and the line `x = s * y` equals
`∑ r : Fin n, (P.vertX r - s * (r + 1 / 2))`. -/
theorem area_eq_sum_vertX {s n : ℕ} (P : FussDyckPath s n) :
    P.area = ∑ r : Fin n, ((P.vertX r : ℝ) - (s : ℝ) * ((r : ℝ) + 1 / 2)) := by
  rw [area_def, MeasureTheory.measureReal_def, P.volume_areaRegion_eq,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun r _ ↦ ENNReal.toReal_ofReal ?_
  have hlow : (s : ℝ) * ((r : ℝ) + 1) ≤ (P.vertX r : ℝ) := by
    exact_mod_cast P.mul_succ_le_vertX r
  have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  linarith

/-- The area of every `(s * n, n)`-Dyck path is non-negative. -/
theorem area_nonneg {s n : ℕ} (P : FussDyckPath s n) : 0 ≤ P.area :=
  MeasureTheory.measureReal_nonneg

@[simp]
theorem area_zero_right {s : ℕ} (P : FussDyckPath s 0) : P.area = 0 := by
  simp [P.area_eq_sum_vertX]

@[simp]
theorem area_zero_left {n : ℕ} (P : FussDyckPath 0 n) : P.area = 0 := by
  rw [P.area_eq_sum_vertX]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hle := P.vertX_le r
  simp only [zero_mul, nonpos_iff_eq_zero] at hle
  simp [hle]

theorem area_one_right {s : ℕ} (P : FussDyckPath s 1) : P.area = (s : ℝ) / 2 := by
  have hP : P = default := Subsingleton.elim P default
  subst hP
  rw [area_eq_sum_vertX, Fin.sum_univ_one]
  change ((ofVertX (fun _ : Fin 1 ↦ s) monotone_const (by simp) (by simp)).vertX 0 : ℝ) -
      (s : ℝ) * (((0 : Fin 1) : ℝ) + 1 / 2) = (s : ℝ) / 2
  rw [vertX_ofVertX]
  simp only [Fin.val_zero, Nat.cast_zero, zero_add]
  ring

/-- The number of full unit grid squares lying strictly to the right of `x = s * (r + 1)` and to
the left of `P` across all rows `r : Fin n`. -/
def fullSquares {s n : ℕ} (P : FussDyckPath s n) : ℕ :=
  ∑ r : Fin n, (P.vertX r - s * ((r : ℕ) + 1))

/-- Definitional unfolding of `FussDyckPath.fullSquares`. -/
theorem fullSquares_def {s n : ℕ} (P : FussDyckPath s n) :
    P.fullSquares = ∑ r : Fin n, (P.vertX r - s * ((r : ℕ) + 1)) := rfl

/-- Conversion between the geometric area `P.area` and the full-square count `P.fullSquares`:
the boundary triangles/trapezoids adjacent to `x = s * y` contribute `(s * n) / 2`. -/
theorem area_eq_fullSquares_add {s n : ℕ} (P : FussDyckPath s n) :
    P.area = (P.fullSquares : ℝ) + (s : ℝ) * (n : ℝ) / 2 := by
  rw [P.area_eq_sum_vertX, P.fullSquares_def, Nat.cast_sum]
  have hrow : ∀ r : Fin n,
      (P.vertX r : ℝ) - (s : ℝ) * ((r : ℝ) + 1 / 2) =
        (((P.vertX r - s * ((r : ℕ) + 1) : ℕ) : ℝ)) + (s : ℝ) / 2 := by
    intro r
    rw [Nat.cast_sub (P.mul_succ_le_vertX r)]
    push_cast; ring
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-! ### Touchpoints on `x = s * y` -/

/-- A lattice point `Z : ℕ × ℕ` is a touchpoint of `P : FussDyckPath s n` if `Z` is visited by
`P`, is distinct from the origin `(0, 0)`, and lies on the boundary line `x = s * y`. -/
def IsTouchpoint {s n : ℕ} (P : FussDyckPath s n) (Z : ℕ × ℕ) : Prop :=
  Z ∈ Set.range P.pts ∧ Z ≠ (0, 0) ∧ Z.1 = s * Z.2

/-- Definitional unfolding of `FussDyckPath.IsTouchpoint`. -/
theorem isTouchpoint_def {s n : ℕ} (P : FussDyckPath s n) (Z : ℕ × ℕ) :
    P.IsTouchpoint Z = (Z ∈ Set.range P.pts ∧ Z ≠ (0, 0) ∧ Z.1 = s * Z.2) := rfl

@[simp, grind =]
theorem isTouchpoint_iff {s n : ℕ} (P : FussDyckPath s n) (Z : ℕ × ℕ) :
    P.IsTouchpoint Z ↔ Z ∈ Set.range P.pts ∧ Z ≠ (0, 0) ∧ Z.1 = s * Z.2 := Iff.rfl

end FussDyckPath

/-- For an `(n, n)`-Dyck path `P : SquareDyckPath n`, subtracting the `n` diagonal half-squares
`n / 2` from the geometric area `P.area` yields the full-square count `P.fullSquares`. -/
theorem area_sub_half_eq_fullSquares {n : ℕ} (P : SquareDyckPath n) :
    P.area - (n : ℝ) / 2 = (P.fullSquares : ℝ) := by
  have h := P.area_eq_fullSquares_add
  simp only [Nat.cast_one, one_mul] at h
  linarith

/-! ### Total area `fussDyckTotalArea` and average area `fussDyckAvgArea` -/

/-- Total geometric area $A^s_n = \sum_{P \in D^s_n} \mathrm{area}(P)$ over all `(s * n, n)`-Dyck
paths. -/
noncomputable def fussDyckTotalArea (s n : ℕ) : ℝ :=
  ∑ P : FussDyckPath s n, P.area

/-- Definitional formula for `fussDyckTotalArea`. -/
theorem fussDyckTotalArea_def (s n : ℕ) :
    fussDyckTotalArea s n = ∑ P : FussDyckPath s n, P.area := rfl

@[simp]
theorem fussDyckTotalArea_zero_right (s : ℕ) : fussDyckTotalArea s 0 = 0 := by
  simp [fussDyckTotalArea_def]

@[simp]
theorem fussDyckTotalArea_zero_left (n : ℕ) : fussDyckTotalArea 0 n = 0 := by
  simp [fussDyckTotalArea_def]

/-- For `n = 1`, the unique `(s, 1)`-Dyck path has area `s / 2`, so `fussDyckTotalArea s 1 = s / 2`.
-/
theorem fussDyckTotalArea_one_right (s : ℕ) : fussDyckTotalArea s 1 = (s : ℝ) / 2 := by
  rw [fussDyckTotalArea_def, Fintype.sum_unique, FussDyckPath.area_one_right]

/-- Total area `fussDyckTotalArea s n` is non-negative for all `s, n ∈ ℕ`. -/
theorem fussDyckTotalArea_nonneg (s n : ℕ) : 0 ≤ fussDyckTotalArea s n :=
  Finset.sum_nonneg fun P _ ↦ P.area_nonneg

/-- Average area $A^s_n / F^s_n$ of an `(s * n, n)`-Dyck path, where
$F^s_n = \mathrm{fussCatalan}(s, n)$ is strictly positive for all `s, n ∈ ℕ`
(`Nat.fussCatalan_pos`). -/
noncomputable def fussDyckAvgArea (s n : ℕ) : ℝ :=
  fussDyckTotalArea s n / (Nat.fussCatalan s n : ℝ)

/-- Definitional formula for `fussDyckAvgArea`. -/
theorem fussDyckAvgArea_def (s n : ℕ) :
    fussDyckAvgArea s n = fussDyckTotalArea s n / (Nat.fussCatalan s n : ℝ) := rfl

@[simp]
theorem fussDyckAvgArea_zero_right (s : ℕ) : fussDyckAvgArea s 0 = 0 := by
  simp [fussDyckAvgArea_def]

@[simp]
theorem fussDyckAvgArea_zero_left (n : ℕ) : fussDyckAvgArea 0 n = 0 := by
  simp [fussDyckAvgArea_def]

/-- For `n = 1`, the average area equals `s / 2`. -/
theorem fussDyckAvgArea_one_right (s : ℕ) : fussDyckAvgArea s 1 = (s : ℝ) / 2 := by
  have h1 : Nat.fussCatalan s 1 = 1 := by
    rw [Nat.fussCatalan_def, mul_one, mul_one, Nat.choose_one_right, Nat.div_self (by omega)]
  rw [fussDyckAvgArea_def, fussDyckTotalArea_one_right, h1, Nat.cast_one, div_one]

/-- Average area `fussDyckAvgArea s n` is non-negative for all `s, n ∈ ℕ`. -/
theorem fussDyckAvgArea_nonneg (s n : ℕ) : 0 ≤ fussDyckAvgArea s n :=
  div_nonneg (fussDyckTotalArea_nonneg s n) (Nat.cast_nonneg _)

/-! ### Touchpoints and first-touchpoint decomposition for `(n + 1, n + 1)`-Dyck paths -/

/-- For an `(n, n)`-Dyck path `P : SquareDyckPath n`, `Z` is a touchpoint iff `Z` lies on `P`,
`Z ≠ (0, 0)`, and `Z.1 = Z.2`. -/
theorem isTouchpoint_squareDyckPath_iff {n : ℕ} (P : SquareDyckPath n) (Z : ℕ × ℕ) :
    P.IsTouchpoint Z ↔ Z ∈ Set.range P.pts ∧ Z ≠ (0, 0) ∧ Z.1 = Z.2 := by
  simp [FussDyckPath.isTouchpoint_iff]

/-- For `P : SquareDyckPath (n + 1)` and `k : Fin (n + 1)`, the diagonal point `(k + 1, k + 1)` is
a touchpoint of `P` if and only if `P.vertX k = k + 1`. -/
theorem isTouchpoint_diag_succ_iff_vertX {n : ℕ} (P : SquareDyckPath (n + 1)) (k : Fin (n + 1)) :
    P.IsTouchpoint ((k : ℕ) + 1, (k : ℕ) + 1) ↔ P.vertX k = (k : ℕ) + 1 := by
  rw [isTouchpoint_squareDyckPath_iff, P.mem_range_pts_iff_vertX]
  refine ⟨fun ⟨⟨_, hlow, _⟩, _, _⟩ ↦ ?_, fun hk ↦ ?_⟩
  · have h1 : P.vertX k ≤ (k : ℕ) + 1 := hlow k (Nat.lt_succ_self _)
    have h2 : (k : ℕ) + 1 ≤ P.vertX k := by simpa using P.mul_succ_le_vertX k
    omega
  · have hbound : (k : ℕ) + 1 ≤ n + 1 := k.isLt
    refine ⟨⟨hbound, fun r hr ↦ hk ▸ P.vertX_mono (Fin.le_def.2 (Nat.lt_succ_iff.1 hr)),
      fun r hr ↦ ?_, by simpa using hbound⟩, by simp, rfl⟩
    have h2 : (r : ℕ) + 1 ≤ P.vertX r := by simpa using P.mul_succ_le_vertX r
    omega

/-- Every `(n + 1, n + 1)`-Dyck path has at least one diagonal touchpoint `(k + 1, k + 1)`. -/
theorem exists_touchpoint_squareDyckPath {n : ℕ} (P : SquareDyckPath (n + 1)) :
    ∃ k : Fin (n + 1), P.vertX k = (k : ℕ) + 1 := by
  refine ⟨Fin.last n, ?_⟩
  have h1 : n + 1 ≤ P.vertX (Fin.last n) := by simpa using P.mul_succ_le_vertX (Fin.last n)
  have h2 : P.vertX (Fin.last n) ≤ n + 1 := by simpa using P.vertX_le (Fin.last n)
  simpa using le_antisymm h2 h1

/-- Index `k : Fin (n + 1)` of the first diagonal touchpoint `(k + 1, k + 1)` of
`P : SquareDyckPath (n + 1)`. -/
def firstTouchpointIdx {n : ℕ} (P : SquareDyckPath (n + 1)) : Fin (n + 1) :=
  Fin.find (fun k : Fin (n + 1) ↦ P.vertX k = (k : ℕ) + 1) (exists_touchpoint_squareDyckPath P)

@[simp]
theorem vertX_firstTouchpointIdx {n : ℕ} (P : SquareDyckPath (n + 1)) :
    P.vertX (firstTouchpointIdx P) = (firstTouchpointIdx P : ℕ) + 1 :=
  Fin.find_spec (exists_touchpoint_squareDyckPath P)

/-- The point `(firstTouchpointIdx P + 1, firstTouchpointIdx P + 1)` is a touchpoint of `P`. -/
theorem isTouchpoint_firstTouchpointIdx {n : ℕ} (P : SquareDyckPath (n + 1)) :
    P.IsTouchpoint ((firstTouchpointIdx P : ℕ) + 1, (firstTouchpointIdx P : ℕ) + 1) :=
  (isTouchpoint_diag_succ_iff_vertX P (firstTouchpointIdx P)).2 (vertX_firstTouchpointIdx P)

/-- Minimality of the first touchpoint: every touchpoint `Z` of `P : SquareDyckPath (n + 1)` has
coordinates at least `(firstTouchpointIdx P : ℕ) + 1`. -/
theorem firstTouchpointIdx_succ_le_of_isTouchpoint {n : ℕ} (P : SquareDyckPath (n + 1))
    {Z : ℕ × ℕ} (hZ : P.IsTouchpoint Z) : (firstTouchpointIdx P : ℕ) + 1 ≤ Z.1 := by
  rcases (isTouchpoint_squareDyckPath_iff P Z).1 hZ with ⟨⟨i, rfl⟩, hne, hdiag⟩
  have hy_pos : 0 < (P.pts i).2 := by
    by_contra! h0; rw [Nat.le_zero] at h0; exact hne (Prod.ext (by omega) h0)
  have hy_le : (P.pts i).2 ≤ n + 1 := P.pts_snd_le i
  let k : Fin (n + 1) := ⟨(P.pts i).2 - 1, by omega⟩
  have hZk : P.pts i = ((k : ℕ) + 1, (k : ℕ) + 1) :=
    Prod.ext (by dsimp [k]; omega) (by dsimp [k]; omega)
  have hk_touch : P.vertX k = (k : ℕ) + 1 :=
    (isTouchpoint_diag_succ_iff_vertX P k).1 (hZk ▸ hZ)
  have hle : (firstTouchpointIdx P : ℕ) ≤ (k : ℕ) :=
    Fin.le_def.1 (Fin.find_le_of_pos (exists_touchpoint_squareDyckPath P) hk_touch)
  dsimp [k] at hle
  omega

theorem two_add_le_vertX_of_lt_firstTouchpointIdx {n : ℕ} (P : SquareDyckPath (n + 1))
    {r : Fin (n + 1)} (hr : r < firstTouchpointIdx P) : (r : ℕ) + 2 ≤ P.vertX r := by
  have hne : P.vertX r ≠ (r : ℕ) + 1 := Fin.find_min (exists_touchpoint_squareDyckPath P) hr
  have hle : (r : ℕ) + 1 ≤ P.vertX r := by simpa using P.mul_succ_le_vertX r
  omega

/-- Auxiliary left-subpath extraction at any index `m` equal to `firstTouchpointIdx P`. -/
def firstTouchpointLeftAt {n : ℕ} (P : SquareDyckPath (n + 1)) (m : Fin (n + 1))
    (hm : m = firstTouchpointIdx P) : SquareDyckPath m :=
  FussDyckPath.ofVertX
    (fun i : Fin m ↦ P.vertX ⟨i, lt_trans i.isLt m.isLt⟩ - 1)
    (fun _ _ hi ↦ Nat.sub_le_sub_right (P.vertX_mono (Fin.le_def.2 hi)) 1)
    (fun i ↦ by
      have hlt : (⟨i, lt_trans i.isLt m.isLt⟩ : Fin (n + 1)) < firstTouchpointIdx P :=
        hm ▸ Fin.lt_def.2 i.isLt
      have h := two_add_le_vertX_of_lt_firstTouchpointIdx P hlt
      dsimp at h; omega)
    (fun i ↦ by
      have hle : (⟨i, lt_trans i.isLt m.isLt⟩ : Fin (n + 1)) ≤ firstTouchpointIdx P :=
        hm ▸ Fin.le_def.2 (le_of_lt i.isLt)
      have hm1 := P.vertX_mono hle
      rw [vertX_firstTouchpointIdx P, ← hm] at hm1
      omega)

/-- Auxiliary right-subpath extraction starting after height `m : Fin (n + 1)`. -/
def firstTouchpointRightAt {n : ℕ} (P : SquareDyckPath (n + 1)) (m : Fin (n + 1)) :
    SquareDyckPath (n - (m : ℕ)) :=
  FussDyckPath.ofVertX
    (fun j : Fin (n - (m : ℕ)) ↦ P.vertX ⟨(m : ℕ) + 1 + j, by omega⟩ - ((m : ℕ) + 1))
    (fun _ _ hj ↦ Nat.sub_le_sub_right
      (P.vertX_mono (Fin.le_def.2 (by have := Fin.le_def.1 hj; dsimp; omega))) _)
    (fun j ↦ by
      have h := P.mul_succ_le_vertX ⟨(m : ℕ) + 1 + j, by omega⟩
      simp only [one_mul] at h; omega)
    (fun j ↦ by
      have h := P.vertX_le ⟨(m : ℕ) + 1 + j, by omega⟩
      simp only [one_mul] at h; omega)

/-- The subpath `P₂ : SquareDyckPath (firstTouchpointIdx P)` before the first touchpoint of `P`,
obtained by translating the segment from `(1, 0)` to `(k + 1, k)` by `(-1, 0)`. -/
def firstTouchpointLeft {n : ℕ} (P : SquareDyckPath (n + 1)) :
    SquareDyckPath (firstTouchpointIdx P) :=
  firstTouchpointLeftAt P (firstTouchpointIdx P) rfl

/-- The subpath `P₄ : SquareDyckPath (n - firstTouchpointIdx P)` after the first touchpoint of `P`,
obtained by translating the segment from `(k + 1, k + 1)` to `(n + 1, n + 1)` by
`(-(k + 1), -(k + 1))`. -/
def firstTouchpointRight {n : ℕ} (P : SquareDyckPath (n + 1)) :
    SquareDyckPath (n - (firstTouchpointIdx P : ℕ)) :=
  firstTouchpointRightAt P (firstTouchpointIdx P)

@[simp]
theorem vertX_firstTouchpointLeft {n : ℕ} (P : SquareDyckPath (n + 1))
    (i : Fin (firstTouchpointIdx P)) :
    (firstTouchpointLeft P).vertX i =
      P.vertX ⟨i, lt_trans i.isLt (firstTouchpointIdx P).isLt⟩ - 1 := by
  unfold firstTouchpointLeft firstTouchpointLeftAt
  exact FussDyckPath.vertX_ofVertX _ _ _ _ i

@[simp]
theorem vertX_firstTouchpointRight {n : ℕ} (P : SquareDyckPath (n + 1))
    (j : Fin (n - (firstTouchpointIdx P : ℕ))) :
    (firstTouchpointRight P).vertX j =
      P.vertX ⟨(firstTouchpointIdx P : ℕ) + 1 + j, by omega⟩ -
        ((firstTouchpointIdx P : ℕ) + 1) := by
  unfold firstTouchpointRight firstTouchpointRightAt
  exact FussDyckPath.vertX_ofVertX _ _ _ _ j

/-- Bound helper for reassembling vertical-step abscissas past `k`. -/
theorem sub_succ_lt_of_not_le {n : ℕ} {k r : Fin (n + 1)} (h1 : ¬ (r : ℕ) < (k : ℕ))
    (h2 : ¬ (r : ℕ) = (k : ℕ)) : (r : ℕ) - ((k : ℕ) + 1) < n - (k : ℕ) := by
  have := r.isLt; have := k.isLt; omega

/-- Row-abscissa function of the path reassembled from `(k, P₂, P₄)`. -/
def ofFirstTouchpointFun {n : ℕ} (k : Fin (n + 1)) (P₂ : SquareDyckPath k)
    (P₄ : SquareDyckPath (n - (k : ℕ))) (r : Fin (n + 1)) : ℕ :=
  if hr : (r : ℕ) < (k : ℕ) then P₂.vertX ⟨r, hr⟩ + 1
  else if h2 : (r : ℕ) = (k : ℕ) then (k : ℕ) + 1
  else P₄.vertX ⟨(r : ℕ) - ((k : ℕ) + 1), sub_succ_lt_of_not_le hr h2⟩ + ((k : ℕ) + 1)

theorem ofFirstTouchpointFun_mono {n : ℕ} (k : Fin (n + 1)) (P₂ : SquareDyckPath k)
    (P₄ : SquareDyckPath (n - (k : ℕ))) : Monotone (ofFirstTouchpointFun k P₂ P₄) := by
  intro r₁ r₂ hr; have hr_val : (r₁ : ℕ) ≤ (r₂ : ℕ) := Fin.le_def.1 hr
  dsimp only [ofFirstTouchpointFun]; split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · exact Nat.add_le_add_right (P₂.vertX_mono (Fin.le_def.2 hr_val)) 1
  · have := P₂.vertX_le ⟨r₁, h1⟩; simp only [one_mul] at this; omega
  · have := P₂.vertX_le ⟨r₁, h1⟩; simp only [one_mul] at this; omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact Nat.add_le_add_right (P₄.vertX_mono (Fin.le_def.2 (by dsimp; omega))) _

theorem ofFirstTouchpointFun_low {n : ℕ} (k : Fin (n + 1)) (P₂ : SquareDyckPath k)
    (P₄ : SquareDyckPath (n - (k : ℕ))) (r : Fin (n + 1)) :
    1 * ((r : ℕ) + 1) ≤ ofFirstTouchpointFun k P₂ P₄ r := by
  dsimp only [ofFirstTouchpointFun]; simp only [one_mul]; split_ifs with h1 h2
  · have := P₂.mul_succ_le_vertX ⟨r, h1⟩; simp only [one_mul] at this; omega
  · omega
  · have := P₄.mul_succ_le_vertX ⟨(r : ℕ) - ((k : ℕ) + 1), sub_succ_lt_of_not_le h1 h2⟩
    simp only [one_mul] at this; omega

theorem ofFirstTouchpointFun_high {n : ℕ} (k : Fin (n + 1)) (P₂ : SquareDyckPath k)
    (P₄ : SquareDyckPath (n - (k : ℕ))) (r : Fin (n + 1)) :
    ofFirstTouchpointFun k P₂ P₄ r ≤ 1 * (n + 1) := by
  dsimp only [ofFirstTouchpointFun]; simp only [one_mul]; split_ifs with h1 h2
  · have := P₂.vertX_le ⟨r, h1⟩; simp only [one_mul] at this; have := k.isLt; omega
  · exact k.isLt
  · have := P₄.vertX_le ⟨(r : ℕ) - ((k : ℕ) + 1), sub_succ_lt_of_not_le h1 h2⟩
    simp only [one_mul] at this; have := k.isLt; omega

/-- Reassemble an `(n + 1, n + 1)`-Dyck path with first touchpoint `(k + 1, k + 1)` from a pair
`(P₂, P₄) : SquareDyckPath k × SquareDyckPath (n - k)`. -/
def ofFirstTouchpoint {n : ℕ} (k : Fin (n + 1)) (P₂ : SquareDyckPath k)
    (P₄ : SquareDyckPath (n - (k : ℕ))) : SquareDyckPath (n + 1) :=
  FussDyckPath.ofVertX (ofFirstTouchpointFun k P₂ P₄) (ofFirstTouchpointFun_mono k P₂ P₄)
    (ofFirstTouchpointFun_low k P₂ P₄) (ofFirstTouchpointFun_high k P₂ P₄)

@[simp]
theorem firstTouchpointIdx_ofFirstTouchpoint {n : ℕ} (k : Fin (n + 1)) (P₂ : SquareDyckPath k)
    (P₄ : SquareDyckPath (n - (k : ℕ))) :
    firstTouchpointIdx (ofFirstTouchpoint k P₂ P₄) = k := by
  rw [firstTouchpointIdx, Fin.find_eq_iff]
  refine ⟨by simp [ofFirstTouchpoint, ofFirstTouchpointFun], fun r hr ↦ ?_⟩
  have hr_lt : (r : ℕ) < (k : ℕ) := Fin.lt_def.1 hr
  simp only [ofFirstTouchpoint, FussDyckPath.vertX_ofVertX, ofFirstTouchpointFun, hr_lt,
    ↓reduceDIte]
  have hlow := P₂.mul_succ_le_vertX ⟨r, hr_lt⟩; simp only [one_mul] at hlow; omega

private lemma firstTouchpointLeftAt_ofFirstTouchpoint {n : ℕ} (k : Fin (n + 1))
    (P₂ : SquareDyckPath k) (P₄ : SquareDyckPath (n - (k : ℕ)))
    (hk : k = firstTouchpointIdx (ofFirstTouchpoint k P₂ P₄)) :
    firstTouchpointLeftAt (ofFirstTouchpoint k P₂ P₄) k hk = P₂ := by
  refine FussDyckPath.ext_vertX fun i ↦ ?_
  simp only [firstTouchpointLeftAt, ofFirstTouchpoint, ofFirstTouchpointFun,
    FussDyckPath.vertX_ofVertX, i.isLt, ↓reduceDIte, add_tsub_cancel_right]

private lemma firstTouchpointRightAt_ofFirstTouchpoint {n : ℕ} (k : Fin (n + 1))
    (P₂ : SquareDyckPath k) (P₄ : SquareDyckPath (n - (k : ℕ))) :
    firstTouchpointRightAt (ofFirstTouchpoint k P₂ P₄) k = P₄ := by
  refine FussDyckPath.ext_vertX fun j ↦ ?_
  have hj1 : ¬ ((k : ℕ) + 1 + (j : ℕ) < (k : ℕ)) := by omega
  have hj2 : ¬ ((k : ℕ) + 1 + (j : ℕ) = (k : ℕ)) := by omega
  simp only [firstTouchpointRightAt, ofFirstTouchpoint, ofFirstTouchpointFun,
    FussDyckPath.vertX_ofVertX, hj1, hj2, ↓reduceDIte, add_tsub_cancel_right]
  exact congrArg P₄.vertX (Fin.ext (by dsimp; omega))

/-- **First-touchpoint decomposition equivalence**: every `(n + 1, n + 1)`-Dyck path decomposes
uniquely at its first diagonal touchpoint `(k + 1, k + 1)` into a `(k, k)`-Dyck path `P₂` and an
`(n - k, n - k)`-Dyck path `P₄`. -/
def firstTouchpointEquiv (n : ℕ) :
    SquareDyckPath (n + 1) ≃
      Σ k : Fin (n + 1), SquareDyckPath k × SquareDyckPath (n - (k : ℕ)) where
  toFun P := ⟨firstTouchpointIdx P, (firstTouchpointLeft P, firstTouchpointRight P)⟩
  invFun t := ofFirstTouchpoint t.1 t.2.1 t.2.2
  left_inv P := by
    refine FussDyckPath.ext_vertX fun r ↦ ?_
    simp only [ofFirstTouchpoint, ofFirstTouchpointFun, FussDyckPath.vertX_ofVertX]
    split_ifs with h1 h2
    · rw [vertX_firstTouchpointLeft]; dsimp only; rw [Fin.eta]
      have hlow := two_add_le_vertX_of_lt_firstTouchpointIdx P (Fin.lt_def.2 h1); omega
    · rw [Fin.ext h2, vertX_firstTouchpointIdx P]
    · rw [vertX_firstTouchpointRight]; dsimp only
      have hgt : (firstTouchpointIdx P : ℕ) < (r : ℕ) := by omega
      have hidx : (⟨(firstTouchpointIdx P : ℕ) + 1 + ((r : ℕ) - ((firstTouchpointIdx P : ℕ) + 1)),
          by omega⟩ : Fin (n + 1)) = r := Fin.ext (by dsimp; omega)
      rw [hidx]; have hm := P.vertX_mono (Fin.le_def.2 (le_of_lt hgt))
      rw [vertX_firstTouchpointIdx P] at hm; omega
  right_inv := by
    rintro ⟨k, P₂, P₄⟩
    let Q := ofFirstTouchpoint k P₂ P₄
    have hsub : ∀ (m : Fin (n + 1)) (hm : m = firstTouchpointIdx Q),
        (⟨m, (firstTouchpointLeftAt Q m hm, firstTouchpointRightAt Q m)⟩ :
          Σ m : Fin (n + 1), SquareDyckPath m × SquareDyckPath (n - (m : ℕ))) =
        ⟨firstTouchpointIdx Q, (firstTouchpointLeft Q, firstTouchpointRight Q)⟩ := by
      rintro m rfl; rfl
    have hk_eq : k = firstTouchpointIdx Q := (firstTouchpointIdx_ofFirstTouchpoint k P₂ P₄).symm
    exact (hsub k hk_eq).symm.trans (by
      rw [firstTouchpointLeftAt_ofFirstTouchpoint, firstTouchpointRightAt_ofFirstTouchpoint])

@[simp]
theorem firstTouchpointEquiv_apply {n : ℕ} (P : SquareDyckPath (n + 1)) :
    firstTouchpointEquiv n P =
      ⟨firstTouchpointIdx P, (firstTouchpointLeft P, firstTouchpointRight P)⟩ := rfl

@[simp]
theorem firstTouchpointEquiv_symm_apply {n : ℕ}
    (t : Σ k : Fin (n + 1), SquareDyckPath k × SquareDyckPath (n - (k : ℕ))) :
    (firstTouchpointEquiv n).symm t = ofFirstTouchpoint t.1 t.2.1 t.2.2 := rfl

/-- **Area under the first-touchpoint decomposition** (reassembled form): for any `k : Fin (n + 1)`,
`P₂ : SquareDyckPath k`, and `P₄ : SquareDyckPath (n - k)`, the reassembled path has area
`(k + 1 / 2) + P₂.area + P₄.area`. -/
theorem area_firstTouchpointEquiv_symm {n : ℕ} (k : Fin (n + 1)) (P₂ : SquareDyckPath k)
    (P₄ : SquareDyckPath (n - (k : ℕ))) :
    ((firstTouchpointEquiv n).symm ⟨k, (P₂, P₄)⟩).area =
      ((k : ℝ) + 1 / 2) + P₂.area + P₄.area := by
  let P := ofFirstTouchpoint k P₂ P₄
  change P.area = ((k : ℝ) + 1 / 2) + P₂.area + P₄.area
  rw [P.area_eq_sum_vertX, P₂.area_eq_sum_vertX, P₄.area_eq_sum_vertX]
  simp only [Nat.cast_one, one_mul]
  let f : ℕ → ℝ := fun m ↦
    if hr : m < n + 1 then (P.vertX ⟨m, hr⟩ : ℝ) - ((m : ℝ) + 1 / 2) else 0
  have hsum_P : (∑ r : Fin (n + 1), ((P.vertX r : ℝ) - ((r : ℝ) + 1 / 2))) =
      ∑ m ∈ Finset.range (n + 1), f m := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [f, r.isLt, ↓reduceDIte]
  have hsplit : (∑ m ∈ Finset.range (n + 1), f m) =
      (∑ m ∈ Finset.range (k : ℕ), f m) + f (k : ℕ) +
        ∑ j ∈ Finset.range (n - (k : ℕ)), f ((k : ℕ) + 1 + j) := by
    have hn_eq : n + 1 = ((k : ℕ) + 1) + (n - (k : ℕ)) := by have := k.isLt; omega
    conv_lhs => rw [hn_eq]
    rw [Finset.sum_range_add, Finset.sum_range_succ]
  rw [hsum_P, hsplit]
  have hleft : (∑ m ∈ Finset.range (k : ℕ), f m) =
      (k : ℝ) + ∑ i : Fin k, ((P₂.vertX i : ℝ) - ((i : ℝ) + 1 / 2)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hterm : ∀ i : Fin k, f (i : ℕ) = 1 + ((P₂.vertX i : ℝ) - ((i : ℝ) + 1 / 2)) := by
      intro i
      have hi1 : (i : ℕ) < n + 1 := lt_trans i.isLt k.isLt
      have hi2 : (i : ℕ) < (k : ℕ) := i.isLt
      simp only [f, hi1, ↓reduceDIte, P, ofFirstTouchpoint, ofFirstTouchpointFun,
        FussDyckPath.vertX_ofVertX, hi2, Nat.cast_add, Nat.cast_one]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hmid : f (k : ℕ) = 1 / 2 := by
    simp only [f, k.isLt, ↓reduceDIte, P, ofFirstTouchpoint, ofFirstTouchpointFun,
      FussDyckPath.vertX_ofVertX, lt_irrefl]
    push_cast; ring
  have hright : (∑ j ∈ Finset.range (n - (k : ℕ)), f ((k : ℕ) + 1 + j)) =
      ∑ j : Fin (n - (k : ℕ)), ((P₄.vertX j : ℝ) - ((j : ℝ) + 1 / 2)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 : (k : ℕ) + 1 + (j : ℕ) < n + 1 := by omega
    have hj_not_lt : ¬ ((k : ℕ) + 1 + (j : ℕ) < (k : ℕ)) := by omega
    have hj_ne : ¬ ((k : ℕ) + 1 + (j : ℕ) = (k : ℕ)) := by omega
    simp only [f, hj1, ↓reduceDIte, P, ofFirstTouchpoint, ofFirstTouchpointFun,
      FussDyckPath.vertX_ofVertX, hj_not_lt, hj_ne]
    have hj_fin : (⟨(k : ℕ) + 1 + (j : ℕ) - ((k : ℕ) + 1),
        sub_succ_lt_of_not_le (r := ⟨(k : ℕ) + 1 + (j : ℕ), hj1⟩) hj_not_lt hj_ne⟩ :
        Fin (n - (k : ℕ))) = j :=
      Fin.ext (by dsimp; omega)
    rw [hj_fin]; push_cast; ring
  rw [hleft, hmid, hright]; ring

/-- **Area under the first-touchpoint decomposition**: for every `P : SquareDyckPath (n + 1)` with
`firstTouchpointEquiv n P = ⟨k, (P₂, P₄)⟩`, one has
`P.area = (k + 1 / 2) + P₂.area + P₄.area`. -/
theorem area_eq_firstTouchpoint {n : ℕ} (P : SquareDyckPath (n + 1)) :
    P.area = (((firstTouchpointEquiv n P).1 : ℝ) + 1 / 2) +
      (firstTouchpointEquiv n P).2.1.area + (firstTouchpointEquiv n P).2.2.area := by
  conv_lhs => rw [← (firstTouchpointEquiv n).symm_apply_apply P]
  rcases firstTouchpointEquiv n P with ⟨k, P₂, P₄⟩
  exact area_firstTouchpointEquiv_symm k P₂ P₄

end Papers.arxiv_2610_07671
