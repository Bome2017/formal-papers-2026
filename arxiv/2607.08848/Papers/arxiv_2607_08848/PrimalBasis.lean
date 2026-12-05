module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Thomas F. Eibert,
   Francesco P. Andriulli, and Simon B. Adrian, "An Explicit Higher-Order Dual Basis for a
   Multiplicatively Calderón Preconditioned Electric Field Integral Equation",
   arXiv:2607.08848 (v1), https://arxiv.org/abs/2607.08848v1. Original paper copyright (c) 2026
   the authors, retained under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/);
   legal code and Section 5 disclaimer of warranties (work provided without warranties):
   https://creativecommons.org/licenses/by/4.0/legalcode. Modifications: mathematical
   statements, constructions, and proofs formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.CurrySchoenberg

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Higher-Order Primal Divergence-Conforming B-Spline Basis and Refined Greville Space

Formalizes Section III.A (Primal Basis) and Section III.B up to `\eqref{Nref}` (Greville mesh,
local loops, and refined parametric space) of Hofmann, Eibert, Andriulli, and Adrian
(`arXiv:2607.08848v1`) on `[0, 1]^2`:
1. **Open unit knot vectors (`IsOpenUnitKnot`, `HasStrictInternalMultBound`, `uniformOpenKnot`)**:
   `(p + 1)`-clamped monotone knot sequences on `[0, 1]` with internal multiplicity `≤ p`, disproof
   of the literal `p - 1` bound at `p = 1` (`N ≥ 3`), boundary collapse at `0` and `N`, interior
   nonvanishing and unit-integral normalization (`1 ≤ i ≤ N - 1`), `activeCurryCount N = N - 1`
   (`\eqref{nu}`), and canonical equidistant open knots `uniformOpenKnot`.
2. **Primal divergence-conforming parametric basis (`primalBasisU`, `primalBasisV`, `PrimalDof`,
   `primalBasis`, `clampedPrimalBasis`)**: vector fields (`\eqref{fu}`, `\eqref{fv}`), outward
   normal-trace vanishing on `∂([0, 1]^2)`, `$L^2$` divergence `primalBasisDiv` with zero net
   charge over `[0, 1]^2`, and local loops `primalLoopMatrix` with stream-function curl formula,
   exact pointwise solenoidality, and column linear independence.
3. **Greville mesh and refined parametric basis (`grevilleVertex`, `refinedBasisCount`,
   `refinedCurryCount`, `RefinedDof`, `refinedBasis`, `refinedBasisDiv`)**: Greville vertices,
   `\bar N = 2 N - 1` (`\eqref{Nref}`), `\bar n = 2 N - 2 = 2 n`, `\bar N = 2 n + 1`, universal
   derivative agreement of `refinedBasisDiv` including boundary half-splines, and net-charge
   integrals (`-1`, `+1`, and `0`) on `[0, 1]^2`.

## Main declarations
* `Papers.arxiv_2607_08848.IsOpenUnitKnot`,
  `Papers.arxiv_2607_08848.HasStrictInternalMultBound`,
  `Papers.arxiv_2607_08848.not_exists_openUnitKnot_p_one_of_strictInternalMult`,
  `Papers.arxiv_2607_08848.activeCurryCount`, `Papers.arxiv_2607_08848.uniformOpenKnot`,
  `Papers.arxiv_2607_08848.isOpenUnitKnot_uniformOpenKnot`
* `Papers.arxiv_2607_08848.primalBasisU`, `Papers.arxiv_2607_08848.primalBasisV`,
  `Papers.arxiv_2607_08848.PrimalDof`, `Papers.arxiv_2607_08848.primalBasis`,
  `Papers.arxiv_2607_08848.clampedPrimalBasis`, `Papers.arxiv_2607_08848.primalDivU`,
  `Papers.arxiv_2607_08848.primalDivV`, `Papers.arxiv_2607_08848.primalBasisDiv`,
  `Papers.arxiv_2607_08848.integral_primalBasisDiv_eq_zero`,
  `Papers.arxiv_2607_08848.primalLoopMatrix`, `Papers.arxiv_2607_08848.primalLoopStream`,
  `Papers.arxiv_2607_08848.clampedPrimalLoopStream`,
  `Papers.arxiv_2607_08848.sum_primalLoopMatrix_smul_primalBasis_eq_curl`,
  `Papers.arxiv_2607_08848.sum_primalLoopMatrix_mul_primalBasisDiv_eq_zero`,
  `Papers.arxiv_2607_08848.linearIndependent_primalLoopMatrix_col`
* `Papers.arxiv_2607_08848.grevilleVertex`, `Papers.arxiv_2607_08848.refinedBasisCount`,
  `Papers.arxiv_2607_08848.refinedCurryCount`, `Papers.arxiv_2607_08848.RefinedDof`,
  `Papers.arxiv_2607_08848.refinedBasis`, `Papers.arxiv_2607_08848.refinedBasisDiv`,
  `Papers.arxiv_2607_08848.deriv_refinedBasis_eq_refinedBasisDiv`,
  `Papers.arxiv_2607_08848.integral_refinedBasisDiv_uDir`,
  `Papers.arxiv_2607_08848.integral_refinedBasisDiv_vDir`,
  `Papers.arxiv_2607_08848.quadratic_five_primalBasis_witness`

## Source correspondence
* Section III.A, `\eqref{fu}`–`\eqref{nu}`: `IsOpenUnitKnot`, `HasStrictInternalMultBound`,
  `not_exists_openUnitKnot_p_one_of_strictInternalMult`, `IsOpenUnitKnot.currySchoenberg_zero`,
  `IsOpenUnitKnot.currySchoenberg_num`, `IsOpenUnitKnot.exists_mem_Ico_currySchoenberg_ne_zero`,
  `IsOpenUnitKnot.integral_currySchoenberg_eq_one`, `activeCurryCount`,
  `IsOpenUnitKnot.card_active_currySchoenberg_eq`, `uniformOpenKnot`,
  `isOpenUnitKnot_uniformOpenKnot`, `primalBasisU`, `primalBasisV`, `PrimalDof`, `primalBasis`,
  `clampedPrimalBasis`, `card_primalDof`, `primalBasis_normal_left_eq_zero`,
  `primalBasis_normal_right_eq_zero`, `primalBasis_normal_bottom_eq_zero`,
  `primalBasis_normal_top_eq_zero`, `clampedPrimalBasis_normal_left_eq_zero`,
  `clampedPrimalBasis_normal_right_eq_zero`, `clampedPrimalBasis_normal_bottom_eq_zero`,
  `clampedPrimalBasis_normal_top_eq_zero`, `deriv_primalBasisU`, `deriv_primalBasisV`,
  `deriv_primalBasis_eq_primalBasisDiv`, `integral_primalBasisDiv_eq_zero`.
* Section III.B up to `\eqref{Nref}`: `grevilleVertex`, `IsOpenUnitKnot.strictMonoOn_greville`,
  `primalLoopMatrix`, `sum_primalLoopMatrix_smul_primalBasis_eq_curl`,
  `sum_primalLoopMatrix_mul_primalBasisDiv_eq_zero`, `linearIndependent_primalLoopMatrix_col`,
  `refinedBasisCount`, `refinedCurryCount`, `refinedCurryCount_eq_two_mul_sub_two`,
  `refinedCurryCount_eq_two_mul_activeCurryCount`,
  `refinedBasisCount_eq_two_mul_activeCurryCount_add_one`, `RefinedDof`, `refinedBasis`,
  `refinedBasisDiv`, `deriv_refinedBasis_eq_refinedBasisDiv`,
  `integral_refinedBasisDiv_uDir`, `integral_refinedBasisDiv_vDir`.

## Formalization Notes
* **Internal-knot multiplicity bound at `p = 1` (Section III.A)**: Section III.A states internal
  knot multiplicity `≤ p - 1` while defining the basis for `p ≥ 1` and evaluating `p = 1` across
  `N ∈ {2, …, 75}`. At `p = 1`, `p - 1 = 0` forbids internal knots in `(0, 1)`, refuting existence
  for `N ≥ 3` (`not_exists_openUnitKnot_p_one_of_strictInternalMult`). `IsOpenUnitKnot` enforces
  multiplicity `≤ p` (`k i < k (i + p)` for `1 ≤ i ≤ N - 1`), under which `\eqref{nu}` and all
  Section III identities hold for every `p ≥ 1` and `N ≥ p + 1`.
-/

@[expose] public section
open Finset MeasureTheory
open scoped BigOperators
namespace Papers.arxiv_2607_08848

/-! ### 1. Open Unit Knot Vectors and Internal-Multiplicity Analysis -/

/-- Open `(p + 1)`-clamped knot sequence `k : ℕ → ℝ` on `[0, 1]` for `N` degree-`p` B-splines
(`1 ≤ p`, `p + 1 ≤ N`) with internal knot multiplicity `≤ p` (`k i < k (i + p)` for
`1 ≤ i ≤ N - 1`). -/
def IsOpenUnitKnot (k : ℕ → ℝ) (p N : ℕ) : Prop :=
  1 ≤ p ∧ p + 1 ≤ N ∧ Monotone k ∧ (∀ j ≤ p, k j = 0) ∧ (∀ j, N ≤ j → k j = 1) ∧
    (∀ i, 1 ≤ i → i ≤ N - 1 → k i < k (i + p))
theorem isOpenUnitKnot_def (k : ℕ → ℝ) (p N : ℕ) : IsOpenUnitKnot k p N ↔
    1 ≤ p ∧ p + 1 ≤ N ∧ Monotone k ∧ (∀ j ≤ p, k j = 0) ∧ (∀ j, N ≤ j → k j = 1) ∧
      (∀ i, 1 ≤ i → i ≤ N - 1 → k i < k (i + p)) := Iff.rfl
@[simp, grind =] theorem isOpenUnitKnot_iff (k : ℕ → ℝ) (p N : ℕ) : IsOpenUnitKnot k p N ↔
    1 ≤ p ∧ p + 1 ≤ N ∧ Monotone k ∧ (∀ j ≤ p, k j = 0) ∧ (∀ j, N ≤ j → k j = 1) ∧
      (∀ i, 1 ≤ i → i ≤ N - 1 → k i < k (i + p)) := Iff.rfl

/-- `$C^1$` condition bounding knot multiplicity in `(0, 1)` by `p - 1` on `0, …, N + p`. -/
def HasStrictInternalMultBound (k : ℕ → ℝ) (p N : ℕ) : Prop :=
  ∀ x ∈ Set.Ioo (0 : ℝ) 1, ((Finset.range (N + p + 1)).filter (fun j ↦ k j = x)).card ≤ p - 1
theorem hasStrictInternalMultBound_def (k : ℕ → ℝ) (p N : ℕ) : HasStrictInternalMultBound k p N ↔
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, ((Finset.range (N + p + 1)).filter (fun j ↦ k j = x)).card ≤ p - 1 :=
  Iff.rfl
@[simp, grind =] theorem hasStrictInternalMultBound_iff (k : ℕ → ℝ) (p N : ℕ) :
    HasStrictInternalMultBound k p N ↔ ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ((Finset.range (N + p + 1)).filter (fun j ↦ k j = x)).card ≤ p - 1 := Iff.rfl

/-- Effective number `N - 1` of active degree-`(p - 1)` Curry–Schoenberg splines (`\eqref{nu}`). -/
def activeCurryCount (N : ℕ) : ℕ := N - 1
theorem activeCurryCount_def (N : ℕ) : activeCurryCount N = N - 1 := rfl
@[simp, grind =] theorem activeCurryCount_apply (N : ℕ) : activeCurryCount N = N - 1 := rfl

section OpenUnitKnotAPI
variable {k : ℕ → ℝ} {p N : ℕ}

/-- Degree lower bound `1 ≤ p` from `IsOpenUnitKnot k p N`. -/
theorem IsOpenUnitKnot.one_le_deg (hk : IsOpenUnitKnot k p N) : 1 ≤ p := hk.1
/-- Spline-count lower bound `p + 1 ≤ N` from `IsOpenUnitKnot k p N`. -/
theorem IsOpenUnitKnot.deg_succ_le (hk : IsOpenUnitKnot k p N) : p + 1 ≤ N := hk.2.1
/-- Positivity `0 < p` from `IsOpenUnitKnot k p N`. -/
theorem IsOpenUnitKnot.deg_pos (hk : IsOpenUnitKnot k p N) : 0 < p := hk.one_le_deg
/-- Lower bound `2 ≤ N` on the number of B-splines in `IsOpenUnitKnot k p N`. -/
theorem IsOpenUnitKnot.two_le_num (hk : IsOpenUnitKnot k p N) : 2 ≤ N := by
  have := hk.one_le_deg; have := hk.deg_succ_le; omega
/-- Lower bound `1 ≤ N` on the number of B-splines in `IsOpenUnitKnot k p N`. -/
theorem IsOpenUnitKnot.one_le_num (hk : IsOpenUnitKnot k p N) : 1 ≤ N :=
  Nat.one_le_of_lt hk.two_le_num
/-- Knot monotonicity from `IsOpenUnitKnot k p N`. -/
theorem IsOpenUnitKnot.monotone (hk : IsOpenUnitKnot k p N) : Monotone k := hk.2.2.1
/-- Left-endpoint clamping `k j = 0` for `j ≤ p`. -/
theorem IsOpenUnitKnot.left_clamped (hk : IsOpenUnitKnot k p N) {j : ℕ} (hj : j ≤ p) : k j = 0 :=
  hk.2.2.2.1 j hj
/-- Right-endpoint clamping `k j = 1` for `N ≤ j`. -/
theorem IsOpenUnitKnot.right_clamped (hk : IsOpenUnitKnot k p N) {j : ℕ} (hj : N ≤ j) : k j = 1 :=
  hk.2.2.2.2.1 j hj
/-- Strict `p`-step knot separation `k i < k (i + p)` for `1 ≤ i ≤ N - 1`. -/
theorem IsOpenUnitKnot.knot_lt_add_deg (hk : IsOpenUnitKnot k p N) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ N - 1) : k i < k (i + p) := hk.2.2.2.2.2 i hi1 hi2
/-- Every knot value of `IsOpenUnitKnot k p N` lies in `Set.Icc (0 : ℝ) 1`. -/
theorem IsOpenUnitKnot.mem_Icc (hk : IsOpenUnitKnot k p N) (j : ℕ) : k j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hk.left_clamped (Nat.zero_le p) ▸ hk.monotone (Nat.zero_le j), ?_⟩
  rcases le_or_gt N j with hj | hj
  · exact (hk.right_clamped hj).le
  · exact hk.right_clamped le_rfl ▸ hk.monotone hj.le
/-- Strict `(p + 1)`-step knot separation `k i < k (i + p + 1)` for every `i < N`. -/
theorem IsOpenUnitKnot.knot_lt_add_succ (hk : IsOpenUnitKnot k p N) {i : ℕ} (hi : i < N) :
    k i < k (i + p + 1) := by
  have hp := hk.one_le_deg; have hN := hk.deg_succ_le
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
  · rw [hk.left_clamped (Nat.zero_le p), Nat.zero_add]
    exact (hk.left_clamped hp).symm.trans_lt
      (by simpa [Nat.add_comm] using hk.knot_lt_add_deg le_rfl (by omega))
  · exact (hk.knot_lt_add_deg hi_pos (by omega)).trans_le (hk.monotone (Nat.le_succ _))

/-- Under `IsOpenUnitKnot k p N`, every internal knot `x ∈ (0, 1)` has multiplicity at most `p`. -/
theorem IsOpenUnitKnot.card_internal_knot_le_deg (hk : IsOpenUnitKnot k p N) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ((Finset.range (N + p + 1)).filter (fun j ↦ k j = x)).card ≤ p := by
  have hp := hk.one_le_deg; set S := (Finset.range (N + p + 1)).filter (fun j ↦ k j = x)
  rcases S.eq_empty_or_nonempty with hEmpty | hne
  · simp [hEmpty]
  · have hi_eq : k (S.min' hne) = x := (Finset.mem_filter.mp (S.min'_mem hne)).2
    have hr_eq : k (S.max' hne) = x := (Finset.mem_filter.mp (S.max'_mem hne)).2
    have hi_le_r : S.min' hne ≤ S.max' hne := S.min'_le _ (S.max'_mem hne)
    have hi_gt_p : p < S.min' hne := by
      by_contra hle; push Not at hle; linarith [hk.left_clamped hle, hx.1]
    have hi_lt_N : S.min' hne < N := by
      by_contra hge; push Not at hge; linarith [hk.right_clamped hge, hx.2]
    have hcard : S.card ≤ S.max' hne + 1 - S.min' hne := by
      simpa [Nat.card_Icc] using
        Finset.card_le_card (fun j hj ↦ Finset.mem_Icc.mpr ⟨S.min'_le j hj, S.le_max' j hj⟩)
    have hlt_ip : S.max' hne < S.min' hne + p := by
      by_contra hge; push Not at hge
      linarith [hk.monotone hge, hk.knot_lt_add_deg (i := S.min' hne) (by omega) (by omega)]
    omega

/-- Every `BSpline.IsSimpleOpenKnot k p m 0 1` (`1 ≤ p`) defines an `IsOpenUnitKnot`. -/
theorem isOpenUnitKnot_of_isSimpleOpenKnot {m : ℕ} (hp : 1 ≤ p)
    (hk : BSpline.IsSimpleOpenKnot k p m 0 1) : IsOpenUnitKnot k p (BSpline.numBasis p m) := by
  rw [BSpline.isSimpleOpenKnot_iff] at hk; rcases hk with ⟨hm, _, hmono, hleft, hstrict, hright⟩
  rw [BSpline.numBasis_def]; refine ⟨hp, by omega, hmono, hleft, hright, fun i hi1 hi2 ↦ ?_⟩
  exact (hmono (le_max_right p i)).trans_lt ((hstrict ⟨le_max_left _ _, max_le (by omega)
    (by omega)⟩ ⟨le_min (by omega) (by omega), min_le_right _ _⟩ (by omega)).trans_le
    (hmono (min_le_left _ _)))
/-- Specialization of `isOpenUnitKnot_of_isSimpleOpenKnot` to `m = N + p + 1`. -/
theorem isOpenUnitKnot_of_isSimpleOpenKnot_add (hp : 1 ≤ p)
    (hk : BSpline.IsSimpleOpenKnot k p (N + p + 1) 0 1) : IsOpenUnitKnot k p N := by
  have h := isOpenUnitKnot_of_isSimpleOpenKnot hp hk
  rwa [BSpline.numBasis_def, show N + p + 1 - p - 1 = N by omega] at h

/-- When `p = 1` and `3 ≤ N`, any `IsOpenUnitKnot k 1 N` violates `HasStrictInternalMultBound`. -/
theorem not_hasStrictInternalMultBound_of_isOpenUnitKnot_p_one {N : ℕ} (hN : 3 ≤ N)
    {k : ℕ → ℝ} (hk : IsOpenUnitKnot k 1 N) : ¬ HasStrictInternalMultBound k 1 N := by
  intro hstrict
  have hk2_mem : k 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hk.left_clamped le_rfl ▸ hk.knot_lt_add_deg le_rfl (by omega),
     (hk.knot_lt_add_deg (by omega) (by omega)).trans_le (hk.mem_Icc 3).2⟩
  have hpos : 1 ≤ ((Finset.range (N + 1 + 1)).filter (fun j ↦ k j = k 2)).card :=
    Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩⟩
  have hzero := hstrict (k 2) hk2_mem; omega
/-- **Disproof of literal `p - 1` internal-knot multiplicity at `p = 1` (`3 ≤ N`)**: no knot
sequence simultaneously satisfies `IsOpenUnitKnot k 1 N` and `HasStrictInternalMultBound k 1 N`. -/
theorem not_exists_openUnitKnot_p_one_of_strictInternalMult {N : ℕ} (hN : 3 ≤ N) :
    ¬ ∃ k : ℕ → ℝ, IsOpenUnitKnot k 1 N ∧ HasStrictInternalMultBound k 1 N :=
  fun ⟨_, hk, hstrict⟩ ↦ not_hasStrictInternalMultBound_of_isOpenUnitKnot_p_one hN hk hstrict

/-- Left-boundary collapse `BSpline.currySchoenberg k (p - 1) 0 = 0` on `IsOpenUnitKnot k p N`. -/
theorem IsOpenUnitKnot.currySchoenberg_zero (hk : IsOpenUnitKnot k p N) :
    BSpline.currySchoenberg k (p - 1) 0 = 0 :=
  BSpline.currySchoenberg_zero_of_clamped_left (by rw [Nat.sub_add_cancel hk.one_le_deg,
    hk.left_clamped (Nat.zero_le p), hk.left_clamped le_rfl])
/-- Right-tail collapse `BSpline.currySchoenberg k (p - 1) j = 0` for all `N ≤ j`. -/
theorem IsOpenUnitKnot.currySchoenberg_of_ge (hk : IsOpenUnitKnot k p N) {j : ℕ} (hj : N ≤ j) :
    BSpline.currySchoenberg k (p - 1) j = 0 :=
  BSpline.currySchoenberg_eq_zero_of_knot_eq
    ((hk.right_clamped hj).trans (hk.right_clamped (by omega)).symm)
/-- Right-boundary collapse `BSpline.currySchoenberg k (p - 1) N = 0` on `IsOpenUnitKnot k p N`. -/
theorem IsOpenUnitKnot.currySchoenberg_num (hk : IsOpenUnitKnot k p N) :
    BSpline.currySchoenberg k (p - 1) N = 0 := hk.currySchoenberg_of_ge le_rfl
/-- Strict knot-span positivity `k i < k (i + (p - 1) + 1)` for `1 ≤ i ≤ N - 1`. -/
theorem IsOpenUnitKnot.currySchoenberg_knot_lt (hk : IsOpenUnitKnot k p N) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ N - 1) : k i < k (i + (p - 1) + 1) := by
  have hp := hk.one_le_deg
  simpa [show i + (p - 1) + 1 = i + p by omega] using hk.knot_lt_add_deg hi1 hi2
/-- Interior nonvanishing on `Set.Ico (0 : ℝ) 1` for `1 ≤ i ≤ N - 1` under `IsOpenUnitKnot`. -/
theorem IsOpenUnitKnot.exists_mem_Ico_currySchoenberg_ne_zero (hk : IsOpenUnitKnot k p N) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ N - 1) :
    ∃ x ∈ Set.Ico (0 : ℝ) 1, BSpline.currySchoenberg k (p - 1) i x ≠ 0 := by
  obtain ⟨x, hx⟩ := (BSpline.exists_currySchoenberg_ne_zero_iff hk.monotone (p - 1) i).mpr
    (hk.currySchoenberg_knot_lt hi1 hi2)
  have hmem := BSpline.mem_Ico_of_currySchoenberg_ne_zero hk.monotone hx
  exact ⟨x, ⟨(hk.mem_Icc i).1.trans hmem.1, hmem.2.trans_le (hk.mem_Icc _).2⟩, hx⟩
/-- Unit-integral normalization over `[0, 1]` for `1 ≤ i ≤ N - 1` under `IsOpenUnitKnot`. -/
theorem IsOpenUnitKnot.integral_currySchoenberg_eq_one (hk : IsOpenUnitKnot k p N) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ N - 1) :
    ∫ x in (0 : ℝ)..1, BSpline.currySchoenberg k (p - 1) i x = 1 := by
  simpa [hk.left_clamped (Nat.zero_le p), hk.right_clamped le_rfl] using
    BSpline.integral_currySchoenberg_open_eq_one hk.monotone
      ((hk.right_clamped le_rfl).trans (hk.right_clamped (by omega)).symm)
      (fun m hm1 hm2 ↦ hk.currySchoenberg_knot_lt hm1 hm2) hi1 hi2

/-- Integral over `[0, 1]` of `b_s^{p-1} - b_{s+1}^{p-1}` (`s < N`) on `IsOpenUnitKnot`: `-1` at
`s = 0`, `+1` at `s = N - 1`, and `0` for `1 ≤ s ≤ N - 2`. -/
theorem IsOpenUnitKnot.integral_currySchoenberg_sub_succ (hk : IsOpenUnitKnot k p N) {s : ℕ}
    (hs : s < N) : (∫ x in (0 : ℝ)..1,
      (BSpline.currySchoenberg k (p - 1) s x - BSpline.currySchoenberg k (p - 1) (s + 1) x)) =
      if s = 0 then -1 else if s = N - 1 then 1 else 0 := by
  have hN2 := hk.two_le_num
  rw [intervalIntegral.integral_sub
    (BSpline.intervalIntegrable_currySchoenberg hk.monotone (p - 1) s 0 1)
    (BSpline.intervalIntegrable_currySchoenberg hk.monotone (p - 1) (s + 1) 0 1)]
  split_ifs with hs0 hsN
  · rw [hs0, hk.currySchoenberg_zero, zero_add,
      hk.integral_currySchoenberg_eq_one le_rfl (by omega)]; simp
  · rw [hsN, show N - 1 + 1 = N by omega, hk.currySchoenberg_num,
      hk.integral_currySchoenberg_eq_one (by omega) le_rfl]; simp
  · rw [hk.integral_currySchoenberg_eq_one (by omega) (by omega),
      hk.integral_currySchoenberg_eq_one (by omega) (by omega), sub_self]

/-- Characterization of active Curry–Schoenberg indices among `i ≤ N` on `IsOpenUnitKnot k p N`. -/
theorem IsOpenUnitKnot.exists_currySchoenberg_ne_zero_iff (hk : IsOpenUnitKnot k p N) {i : ℕ}
    (hi : i ≤ N) : (∃ x, BSpline.currySchoenberg k (p - 1) i x ≠ 0) ↔ i ∈ Finset.Icc 1 (N - 1) :=
  BSpline.exists_currySchoenberg_ne_zero_iff_mem_Icc hk.monotone
    (by rw [Nat.sub_add_cancel hk.one_le_deg, hk.left_clamped (Nat.zero_le p),
      hk.left_clamped le_rfl])
    ((hk.right_clamped le_rfl).trans (hk.right_clamped (by omega)).symm)
    (fun m hm1 hm2 ↦ hk.currySchoenberg_knot_lt hm1 hm2) hi

/-- **Effective Curry–Schoenberg count (`\eqref{nu}`)**: under `IsOpenUnitKnot k p N`, exactly
`activeCurryCount N = N - 1` of `BSpline.currySchoenberg k (p - 1) i` (`0 ≤ i ≤ N`) are nonzero. -/
theorem IsOpenUnitKnot.card_active_currySchoenberg_eq (hk : IsOpenUnitKnot k p N)
    [DecidablePred fun i ↦ ∃ x, BSpline.currySchoenberg k (p - 1) i x ≠ 0] :
    ((Finset.range (N + 1)).filter
      (fun i ↦ ∃ x, BSpline.currySchoenberg k (p - 1) i x ≠ 0)).card = activeCurryCount N := by
  have hcongr : ((Finset.range (N + 1)).filter
      (fun i ↦ ∃ x, BSpline.currySchoenberg k (p - 1) i x ≠ 0)) =
      (Finset.range (N + 1)).filter (fun i ↦ k i < k (i + (p - 1) + 1)) := by
    ext i; simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦ BSpline.exists_currySchoenberg_ne_zero_iff hk.monotone (p - 1) i
  rw [hcongr, activeCurryCount_def]
  exact BSpline.card_active_currySchoenberg_eq hk.one_le_num
    (by rw [Nat.sub_add_cancel hk.one_le_deg, hk.left_clamped (Nat.zero_le p),
      hk.left_clamped le_rfl])
    ((hk.right_clamped le_rfl).trans (hk.right_clamped (by omega)).symm)
    (fun m hm1 hm2 ↦ hk.currySchoenberg_knot_lt hm1 hm2)
end OpenUnitKnotAPI

/-- Canonical uniform open `(p + 1)`-clamped knot vector on `[0, 1]` for `N` degree-`p` B-splines:
`0` on `{0, …, p}`, steps by `1 / (N - p)` on `{p + 1, …, N - 1}`, and `1` on `{N, …}`. -/
noncomputable def uniformOpenKnot (p N j : ℕ) : ℝ :=
  if j ≤ p then 0 else if N ≤ j then 1 else ((j - p : ℕ) : ℝ) / ((N - p : ℕ) : ℝ)
theorem uniformOpenKnot_def (p N j : ℕ) : uniformOpenKnot p N j =
    if j ≤ p then 0 else if N ≤ j then 1 else ((j - p : ℕ) : ℝ) / ((N - p : ℕ) : ℝ) := rfl
@[simp, grind =] theorem uniformOpenKnot_apply (p N j : ℕ) : uniformOpenKnot p N j =
    if j ≤ p then 0 else if N ≤ j then 1 else ((j - p : ℕ) : ℝ) / ((N - p : ℕ) : ℝ) := rfl
/-- Left-clamped values `uniformOpenKnot p N j = 0` for `j ≤ p`. -/
theorem uniformOpenKnot_of_le (p N : ℕ) {j : ℕ} (hj : j ≤ p) : uniformOpenKnot p N j = 0 :=
  by simp [uniformOpenKnot, hj]
/-- Right-clamped values `uniformOpenKnot p N j = 1` for `N ≤ j` when `p + 1 ≤ N`. -/
theorem uniformOpenKnot_of_ge {p N : ℕ} (hN : p + 1 ≤ N) {j : ℕ} (hj : N ≤ j) :
    uniformOpenKnot p N j = 1 := by simp [uniformOpenKnot, show ¬ j ≤ p by omega, hj]
/-- Linear-ramp formula `((j - p) : ℝ) / ((N - p) : ℝ)` on `Set.Icc p N` when `p + 1 ≤ N`. -/
theorem uniformOpenKnot_eq_div_on_Icc {p N j : ℕ} (hN : p + 1 ≤ N) (hj : j ∈ Set.Icc p N) :
    uniformOpenKnot p N j = ((j - p : ℕ) : ℝ) / ((N - p : ℕ) : ℝ) := by
  rcases hj with ⟨hj1, hj2⟩; rw [uniformOpenKnot_def]; split_ifs with h1 h2
  · simp [le_antisymm h1 hj1]
  · have hjN : j = N := le_antisymm hj2 h2
    subst hjN; exact (div_self (Nat.cast_ne_zero.mpr (by omega))).symm
  · rfl
/-- Bridge `uniformOpenKnot p N = BSpline.clampedUniformKnot (N - 1) p 0 1` when `p + 1 ≤ N`. -/
theorem uniformOpenKnot_eq_clampedUniformKnot {p N : ℕ} (hN : p + 1 ≤ N) :
    uniformOpenKnot p N = BSpline.clampedUniformKnot (N - 1) p 0 1 := by
  ext j; rw [uniformOpenKnot_def, BSpline.clampedUniformKnot_def,
    show N - 1 + 1 = N by omega, show N - 1 - p + 1 = N - p by omega]; split_ifs <;> ring
/-- Monotonicity of `uniformOpenKnot p N` when `p + 1 ≤ N`. -/
theorem monotone_uniformOpenKnot {p N : ℕ} (hN : p + 1 ≤ N) : Monotone (uniformOpenKnot p N) := by
  rw [uniformOpenKnot_eq_clampedUniformKnot hN]
  exact BSpline.monotone_clampedUniformKnot (N - 1) p zero_le_one
/-- `uniformOpenKnot p N` is a simple open knot sequence on `[0, 1]` with `m = N + p + 1`. -/
theorem isSimpleOpenKnot_uniformOpenKnot {p N : ℕ} (hN : p + 1 ≤ N) :
    BSpline.IsSimpleOpenKnot (uniformOpenKnot p N) p (N + p + 1) 0 1 := by
  rw [BSpline.isSimpleOpenKnot_iff, show N + p + 1 - p - 1 = N by omega]
  refine ⟨by omega, zero_lt_one, monotone_uniformOpenKnot hN,
    fun j hj ↦ uniformOpenKnot_of_le p N hj, ?_, fun j hj ↦ uniformOpenKnot_of_ge hN hj⟩
  intro i hi j hj hij; rw [uniformOpenKnot_eq_div_on_Icc hN hi, uniformOpenKnot_eq_div_on_Icc hN hj]
  rcases hi with ⟨hi1, _⟩
  exact div_lt_div_of_pos_right (by exact_mod_cast (by omega : i - p < j - p))
    (Nat.cast_pos.mpr (by omega))
/-- `uniformOpenKnot p N` satisfies `IsOpenUnitKnot` for all `1 ≤ p` and `p + 1 ≤ N`. -/
theorem isOpenUnitKnot_uniformOpenKnot {p N : ℕ} (hp : 1 ≤ p) (hN : p + 1 ≤ N) :
    IsOpenUnitKnot (uniformOpenKnot p N) p N :=
  isOpenUnitKnot_of_isSimpleOpenKnot_add hp (isSimpleOpenKnot_uniformOpenKnot hN)
/-- For `2 ≤ p` and `p + 1 ≤ N`, `uniformOpenKnot p N` satisfies `HasStrictInternalMultBound`. -/
theorem hasStrictInternalMultBound_uniformOpenKnot {p N : ℕ} (hp : 2 ≤ p) (hN : p + 1 ≤ N) :
    HasStrictInternalMultBound (uniformOpenKnot p N) p N := by
  intro x hx
  have hmem_Icc : ∀ {m : ℕ}, uniformOpenKnot p N m = x → m ∈ Set.Icc p N := fun {m} hm ↦
    ⟨by by_contra hlt; push Not at hlt; linarith [uniformOpenKnot_of_le p N hlt.le, hx.1],
     by by_contra hgt; push Not at hgt; linarith [uniformOpenKnot_of_ge hN hgt.le, hx.2]⟩
  have hstrict := ((BSpline.isSimpleOpenKnot_iff _ _ _ _ _).mp
    (isSimpleOpenKnot_uniformOpenKnot hN)).2.2.2.2.1
  rw [show N + p + 1 - p - 1 = N by omega] at hstrict
  have hsub : ((Finset.range (N + p + 1)).filter (fun j ↦ uniformOpenKnot p N j = x)).card ≤ 1 :=
    Finset.card_le_one.mpr fun i hi j hj ↦
      hstrict.injOn (hmem_Icc (Finset.mem_filter.mp hi).2) (hmem_Icc (Finset.mem_filter.mp hj).2)
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  omega

/-! ### 2. Primal Divergence-Conforming Parametric Basis and Local Loops -/

/-- Parametric `$u$`-directed primal vector basis function (`\eqref{fu}`, 0-based `i, j`). -/
noncomputable def primalBasisU (ku kv : ℕ → ℝ) (pu pv i j : ℕ) (uv : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![BSpline.basis ku pu i (uv 0) * BSpline.currySchoenberg kv (pv - 1) j (uv 1), 0]
theorem primalBasisU_def (ku kv : ℕ → ℝ) (pu pv i j : ℕ) (uv : Fin 2 → ℝ) :
    primalBasisU ku kv pu pv i j uv =
      ![BSpline.basis ku pu i (uv 0) * BSpline.currySchoenberg kv (pv - 1) j (uv 1), 0] := rfl
@[simp, grind =] theorem primalBasisU_zero (ku kv : ℕ → ℝ) (pu pv i j : ℕ) (uv : Fin 2 → ℝ) :
    primalBasisU ku kv pu pv i j uv 0 =
      BSpline.basis ku pu i (uv 0) * BSpline.currySchoenberg kv (pv - 1) j (uv 1) := rfl
@[simp, grind =] theorem primalBasisU_one (ku kv : ℕ → ℝ) (pu pv i j : ℕ) (uv : Fin 2 → ℝ) :
    primalBasisU ku kv pu pv i j uv 1 = 0 := rfl

/-- Parametric `$v$`-directed primal vector basis function (`\eqref{fv}`, 0-based `i, j`). -/
noncomputable def primalBasisV (ku kv : ℕ → ℝ) (pu pv i j : ℕ) (uv : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![0, BSpline.currySchoenberg ku (pu - 1) i (uv 0) * BSpline.basis kv pv j (uv 1)]
theorem primalBasisV_def (ku kv : ℕ → ℝ) (pu pv i j : ℕ) (uv : Fin 2 → ℝ) :
    primalBasisV ku kv pu pv i j uv =
      ![0, BSpline.currySchoenberg ku (pu - 1) i (uv 0) * BSpline.basis kv pv j (uv 1)] := rfl
@[simp, grind =] theorem primalBasisV_zero (ku kv : ℕ → ℝ) (pu pv i j : ℕ) (uv : Fin 2 → ℝ) :
    primalBasisV ku kv pu pv i j uv 0 = 0 := rfl
@[simp, grind =] theorem primalBasisV_one (ku kv : ℕ → ℝ) (pu pv i j : ℕ) (uv : Fin 2 → ℝ) :
    primalBasisV ku kv pu pv i j uv 1 =
      BSpline.currySchoenberg ku (pu - 1) i (uv 0) * BSpline.basis kv pv j (uv 1) := rfl

/-- Single-patch primal degree-of-freedom index (`\eqref{fu}`–`\eqref{fv}`), shifted by `+1` from
1-based indices (`uDir`: `2 ≤ i_paper ≤ Nu - 1`, `2 ≤ j_paper ≤ Nv`; `vDir`: `2 ≤ i_paper ≤ Nu`,
`2 ≤ j_paper ≤ Nv - 1`). -/
inductive PrimalDof (Nu Nv : ℕ) : Type
  /-- `$u$`-directed primal degree of freedom `(i.val + 1, j.val + 1)`. -/
  | uDir (i : Fin (Nu - 2)) (j : Fin (Nv - 1))
  /-- `$v$`-directed primal degree of freedom `(i.val + 1, j.val + 1)`. -/
  | vDir (i : Fin (Nu - 1)) (j : Fin (Nv - 2))
  deriving DecidableEq

/-- Canonical equivalence with `(Fin (Nu - 2) × Fin (Nv - 1)) ⊕ (Fin (Nu - 1) × Fin (Nv - 2))`. -/
def PrimalDof.sumEquiv (Nu Nv : ℕ) :
    PrimalDof Nu Nv ≃ (Fin (Nu - 2) × Fin (Nv - 1)) ⊕ (Fin (Nu - 1) × Fin (Nv - 2)) where
  toFun | .uDir i j => .inl (i, j) | .vDir i j => .inr (i, j)
  invFun | .inl ij => .uDir ij.1 ij.2 | .inr ij => .vDir ij.1 ij.2
  left_inv d := by cases d <;> rfl
  right_inv s := by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
@[simp, grind =] theorem PrimalDof.sumEquiv_uDir {Nu Nv : ℕ} (i : Fin (Nu - 2)) (j : Fin (Nv - 1)) :
    PrimalDof.sumEquiv Nu Nv (.uDir i j) = .inl (i, j) := rfl
@[simp, grind =] theorem PrimalDof.sumEquiv_vDir {Nu Nv : ℕ} (i : Fin (Nu - 1)) (j : Fin (Nv - 2)) :
    PrimalDof.sumEquiv Nu Nv (.vDir i j) = .inr (i, j) := rfl
@[simp, grind =] theorem PrimalDof.sumEquiv_symm_inl {Nu Nv : ℕ}
    (ij : Fin (Nu - 2) × Fin (Nv - 1)) :
    (PrimalDof.sumEquiv Nu Nv).symm (.inl ij) = .uDir ij.1 ij.2 := rfl
@[simp, grind =] theorem PrimalDof.sumEquiv_symm_inr {Nu Nv : ℕ}
    (ij : Fin (Nu - 1) × Fin (Nv - 2)) :
    (PrimalDof.sumEquiv Nu Nv).symm (.inr ij) = .vDir ij.1 ij.2 := rfl
/-- Finite enumeration instance on `PrimalDof Nu Nv`. -/
instance instFintypePrimalDof (Nu Nv : ℕ) : Fintype (PrimalDof Nu Nv) :=
  Fintype.ofEquiv _ (PrimalDof.sumEquiv Nu Nv).symm
/-- Total number `(Nu - 2) * (Nv - 1) + (Nu - 1) * (Nv - 2)` of single-patch primal basis DOFs. -/
@[simp, grind =] theorem card_primalDof (Nu Nv : ℕ) :
    Fintype.card (PrimalDof Nu Nv) = (Nu - 2) * (Nv - 1) + (Nu - 1) * (Nv - 2) := by
  simp [Fintype.card_congr (PrimalDof.sumEquiv Nu Nv)]
/-- Sum-splitting over `PrimalDof Nu Nv` into `$u$`-directed and `$v$`-directed double sums. -/
theorem PrimalDof.sum_univ {Nu Nv : ℕ} {M : Type*} [AddCommMonoid M] (f : PrimalDof Nu Nv → M) :
    ∑ d : PrimalDof Nu Nv, f d = (∑ i : Fin (Nu - 2), ∑ j : Fin (Nv - 1), f (.uDir i j)) +
      (∑ i : Fin (Nu - 1), ∑ j : Fin (Nv - 2), f (.vDir i j)) := by
  rw [← Equiv.sum_comp (PrimalDof.sumEquiv Nu Nv).symm, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]; rfl

/-- Unified parametric primal vector basis family `d ↦ \hat{\mathbf{f}}_d`. -/
noncomputable def primalBasis (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (d : PrimalDof Nu Nv) : (Fin 2 → ℝ) → (Fin 2 → ℝ) := match d with
  | .uDir i j => primalBasisU ku kv pu pv (i.val + 1) (j.val + 1)
  | .vDir i j => primalBasisV ku kv pu pv (i.val + 1) (j.val + 1)
theorem primalBasis_def (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ} (d : PrimalDof Nu Nv) :
    primalBasis ku kv pu pv d = match d with
      | .uDir i j => primalBasisU ku kv pu pv (i.val + 1) (j.val + 1)
      | .vDir i j => primalBasisV ku kv pu pv (i.val + 1) (j.val + 1) := rfl
@[simp, grind =] theorem primalBasis_uDir (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (i : Fin (Nu - 2)) (j : Fin (Nv - 1)) :
    primalBasis ku kv pu pv (.uDir i j) = primalBasisU ku kv pu pv (i.val + 1) (j.val + 1) := rfl
@[simp, grind =] theorem primalBasis_vDir (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (i : Fin (Nu - 1)) (j : Fin (Nv - 2)) :
    primalBasis ku kv pu pv (.vDir i j) = primalBasisV ku kv pu pv (i.val + 1) (j.val + 1) := rfl

/-- Closed-interval clamped extension of `primalBasis` using `BSpline.clampedBasis`. -/
noncomputable def clampedPrimalBasis (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (d : PrimalDof Nu Nv) (uv : Fin 2 → ℝ) : Fin 2 → ℝ := match d with
  | .uDir i j => ![BSpline.clampedBasis ku pu (Nu - 1) (i.val + 1) (uv 0) *
      BSpline.currySchoenberg kv (pv - 1) (j.val + 1) (uv 1), 0]
  | .vDir i j => ![0, BSpline.currySchoenberg ku (pu - 1) (i.val + 1) (uv 0) *
      BSpline.clampedBasis kv pv (Nv - 1) (j.val + 1) (uv 1)]
theorem clampedPrimalBasis_def (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (d : PrimalDof Nu Nv) (uv : Fin 2 → ℝ) : clampedPrimalBasis ku kv pu pv d uv = match d with
      | .uDir i j => ![BSpline.clampedBasis ku pu (Nu - 1) (i.val + 1) (uv 0) *
          BSpline.currySchoenberg kv (pv - 1) (j.val + 1) (uv 1), 0]
      | .vDir i j => ![0, BSpline.currySchoenberg ku (pu - 1) (i.val + 1) (uv 0) *
          BSpline.clampedBasis kv pv (Nv - 1) (j.val + 1) (uv 1)] := rfl
@[simp, grind =] theorem clampedPrimalBasis_uDir_zero (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (i : Fin (Nu - 2)) (j : Fin (Nv - 1)) (uv : Fin 2 → ℝ) :
    clampedPrimalBasis ku kv pu pv (.uDir i j) uv 0 =
      BSpline.clampedBasis ku pu (Nu - 1) (i.val + 1) (uv 0) *
        BSpline.currySchoenberg kv (pv - 1) (j.val + 1) (uv 1) := rfl
@[simp, grind =] theorem clampedPrimalBasis_uDir_one (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (i : Fin (Nu - 2)) (j : Fin (Nv - 1)) (uv : Fin 2 → ℝ) :
    clampedPrimalBasis ku kv pu pv (.uDir i j) uv 1 = 0 := rfl
@[simp, grind =] theorem clampedPrimalBasis_vDir_zero (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (i : Fin (Nu - 1)) (j : Fin (Nv - 2)) (uv : Fin 2 → ℝ) :
    clampedPrimalBasis ku kv pu pv (.vDir i j) uv 0 = 0 := rfl
@[simp, grind =] theorem clampedPrimalBasis_vDir_one (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (i : Fin (Nu - 1)) (j : Fin (Nv - 2)) (uv : Fin 2 → ℝ) :
    clampedPrimalBasis ku kv pu pv (.vDir i j) uv 1 =
      BSpline.currySchoenberg ku (pu - 1) (i.val + 1) (uv 0) *
        BSpline.clampedBasis kv pv (Nv - 1) (j.val + 1) (uv 1) := rfl

section BoundaryNormalTrace
private lemma basis_eval_zero_of_clamped_left {k : ℕ → ℝ} (hk : Monotone k) {p : ℕ}
    (hleft : ∀ j ≤ p, k j = 0) (hlt : 0 < k (p + 1)) :
    ∀ {q : ℕ}, q ≤ p → ∀ {i : ℕ}, p - q + 1 ≤ i → BSpline.basis k q i 0 = 0
  | 0, _, i, hi => BSpline.basis_eq_zero_of_lt hk (hlt.trans_le (hk (by omega)))
  | q + 1, hqp, i, hi => by
      rw [BSpline.basis_succ_apply]
      have h2 := basis_eval_zero_of_clamped_left hk hleft hlt (Nat.le_of_succ_le hqp)
        (i := i + 1) (by omega)
      have h1 : (if k (i + q + 1) = k i then 0
          else (0 - k i) / (k (i + q + 1) - k i) * BSpline.basis k q i 0) = 0 := by
        rcases eq_or_lt_of_le hi with rfl | hgt
        · rw [hleft _ (by omega : p - (q + 1) + 1 ≤ p)]; simp
        · rw [basis_eval_zero_of_clamped_left hk hleft hlt (Nat.le_of_succ_le hqp) (by omega)]
          simp
      rw [h1, h2]; simp
/-- On `IsOpenUnitKnot k p N`, every Cox–de Boor B-spline with `1 ≤ i` vanishes at `x = 0`. -/
theorem IsOpenUnitKnot.basis_eval_zero {k : ℕ → ℝ} {p N : ℕ} (hk : IsOpenUnitKnot k p N)
    {i : ℕ} (hi : 1 ≤ i) : BSpline.basis k p i 0 = 0 := by
  have hp1_pos : 0 < k (p + 1) := by
    have hlt := hk.knot_lt_add_succ (Nat.zero_lt_of_lt hk.two_le_num)
    rwa [hk.left_clamped (Nat.zero_le p), Nat.zero_add] at hlt
  exact basis_eval_zero_of_clamped_left hk.monotone (fun _ hj ↦ hk.left_clamped hj) hp1_pos
    le_rfl (by omega)
/-- On `IsOpenUnitKnot k p N`, every Cox–de Boor B-spline vanishes at `x = 1`. -/
theorem IsOpenUnitKnot.basis_eval_one {k : ℕ → ℝ} {p N : ℕ} (hk : IsOpenUnitKnot k p N)
    (i : ℕ) : BSpline.basis k p i 1 = 0 :=
  BSpline.basis_eq_zero_of_le hk.monotone (hk.mem_Icc (i + p + 1)).2
/-- On `IsOpenUnitKnot k p N`, `BSpline.clampedBasis k p (N - 1) i 0 = 0` for `1 ≤ i`. -/
theorem IsOpenUnitKnot.clampedBasis_eval_zero {k : ℕ → ℝ} {p N : ℕ} (hk : IsOpenUnitKnot k p N)
    {i : ℕ} (hi : 1 ≤ i) : BSpline.clampedBasis k p (N - 1) i 0 = 0 := by
  have h01 : (0 : ℝ) < k (N - 1 + 1) := by
    rw [Nat.sub_add_cancel hk.one_le_num, hk.right_clamped le_rfl]; exact zero_lt_one
  rw [BSpline.clampedBasis_eq_basis_of_lt k p (N - 1) i h01]; exact hk.basis_eval_zero hi
/-- On `IsOpenUnitKnot k p N`, `BSpline.clampedBasis k p (N - 1) i 1 = 0` for `i < N - 1`. -/
theorem IsOpenUnitKnot.clampedBasis_eval_one {k : ℕ → ℝ} {p N : ℕ} (hk : IsOpenUnitKnot k p N)
    {i : ℕ} (hi : i < N - 1) : BSpline.clampedBasis k p (N - 1) i 1 = 0 := by
  have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hk.one_le_num
  have hlt : k p < k (N - 1 + 1) := by
    rw [hN1, hk.left_clamped le_rfl, hk.right_clamped le_rfl]; exact zero_lt_one
  rw [show (1 : ℝ) = k (N - 1 + 1) by rw [hN1, hk.right_clamped le_rfl],
    BSpline.clampedBasis_right hlt i, ite_eq_right hi.ne]
/-- Left-boundary normal-trace vanishing for `primalBasisU` (`1 ≤ i`) at `u = 0`. -/
theorem primalBasisU_left_eq_zero {ku kv : ℕ → ℝ} {pu pv Nu : ℕ} (hku : IsOpenUnitKnot ku pu Nu)
    {i : ℕ} (hi : 1 ≤ i) (j : ℕ) (v : ℝ) : primalBasisU ku kv pu pv i j ![0, v] 0 = 0 := by
  simp [hku.basis_eval_zero hi]
/-- Right-boundary normal-trace vanishing for `primalBasisU` at `u = 1`. -/
theorem primalBasisU_right_eq_zero {ku kv : ℕ → ℝ} {pu pv Nu : ℕ} (hku : IsOpenUnitKnot ku pu Nu)
    (i j : ℕ) (v : ℝ) : primalBasisU ku kv pu pv i j ![1, v] 0 = 0 := by simp [hku.basis_eval_one i]
/-- Outward normal component of `primalBasis` vanishes along `u = 0`. -/
theorem primalBasis_normal_left_eq_zero {ku kv : ℕ → ℝ} {pu pv Nu Nv : ℕ}
    (hku : IsOpenUnitKnot ku pu Nu) (d : PrimalDof Nu Nv) (v : ℝ) :
    primalBasis ku kv pu pv d ![0, v] 0 = 0 := by
  cases d <;> [exact primalBasisU_left_eq_zero hku (Nat.le_add_left 1 _) _ v; rfl]
/-- Outward normal component of `primalBasis` vanishes along `u = 1`. -/
theorem primalBasis_normal_right_eq_zero {ku kv : ℕ → ℝ} {pu pv Nu Nv : ℕ}
    (hku : IsOpenUnitKnot ku pu Nu) (d : PrimalDof Nu Nv) (v : ℝ) :
    primalBasis ku kv pu pv d ![1, v] 0 = 0 := by
  cases d <;> [exact primalBasisU_right_eq_zero hku _ _ v; rfl]
/-- Outward normal component of `primalBasis` vanishes along `v = 0`. -/
theorem primalBasis_normal_bottom_eq_zero {ku kv : ℕ → ℝ} {pu pv Nu Nv : ℕ}
    (hkv : IsOpenUnitKnot kv pv Nv) (d : PrimalDof Nu Nv) (u : ℝ) :
    primalBasis ku kv pu pv d ![u, 0] 1 = 0 := by
  cases d <;> [rfl; simp [hkv.basis_eval_zero (Nat.le_add_left 1 _)]]
/-- Outward normal component of `primalBasis` vanishes along `v = 1`. -/
theorem primalBasis_normal_top_eq_zero {ku kv : ℕ → ℝ} {pu pv Nu Nv : ℕ}
    (hkv : IsOpenUnitKnot kv pv Nv) (d : PrimalDof Nu Nv) (u : ℝ) :
    primalBasis ku kv pu pv d ![u, 1] 1 = 0 := by
  cases d <;> [rfl; simp [hkv.basis_eval_one _]]
/-- Outward normal component of `clampedPrimalBasis` vanishes along `u = 0`. -/
theorem clampedPrimalBasis_normal_left_eq_zero {ku kv : ℕ → ℝ} {pu pv Nu Nv : ℕ}
    (hku : IsOpenUnitKnot ku pu Nu) (d : PrimalDof Nu Nv) (v : ℝ) :
    clampedPrimalBasis ku kv pu pv d ![0, v] 0 = 0 := by
  cases d <;> [simp [hku.clampedBasis_eval_zero (Nat.le_add_left 1 _)]; rfl]
/-- Outward normal component of `clampedPrimalBasis` vanishes along `u = 1`. -/
theorem clampedPrimalBasis_normal_right_eq_zero {ku kv : ℕ → ℝ} {pu pv Nu Nv : ℕ}
    (hku : IsOpenUnitKnot ku pu Nu) (d : PrimalDof Nu Nv) (v : ℝ) :
    clampedPrimalBasis ku kv pu pv d ![1, v] 0 = 0 := by
  cases d with
  | uDir i _ => simp [hku.clampedBasis_eval_one (by omega : i.val + 1 < Nu - 1)]
  | vDir _ _ => rfl
/-- Outward normal component of `clampedPrimalBasis` vanishes along `v = 0`. -/
theorem clampedPrimalBasis_normal_bottom_eq_zero {ku kv : ℕ → ℝ} {pu pv Nu Nv : ℕ}
    (hkv : IsOpenUnitKnot kv pv Nv) (d : PrimalDof Nu Nv) (u : ℝ) :
    clampedPrimalBasis ku kv pu pv d ![u, 0] 1 = 0 := by
  cases d <;> [rfl; simp [hkv.clampedBasis_eval_zero (Nat.le_add_left 1 _)]]
/-- Outward normal component of `clampedPrimalBasis` vanishes along `v = 1`. -/
theorem clampedPrimalBasis_normal_top_eq_zero {ku kv : ℕ → ℝ} {pu pv Nu Nv : ℕ}
    (hkv : IsOpenUnitKnot kv pv Nv) (d : PrimalDof Nu Nv) (u : ℝ) :
    clampedPrimalBasis ku kv pu pv d ![u, 1] 1 = 0 := by
  cases d with
  | uDir _ _ => rfl
  | vDir _ j => simp [hkv.clampedBasis_eval_one (by omega : j.val + 1 < Nv - 1)]
end BoundaryNormalTrace

/-! #### Exact Parametric Divergence and Zero Net Charge -/

/-- Piecewise-polynomial parametric divergence density of `primalBasisU`. -/
noncomputable def primalDivU (ku kv : ℕ → ℝ) (pu pv i j : ℕ) (uv : Fin 2 → ℝ) : ℝ :=
  (BSpline.currySchoenberg ku (pu - 1) i (uv 0) -
    BSpline.currySchoenberg ku (pu - 1) (i + 1) (uv 0)) *
    BSpline.currySchoenberg kv (pv - 1) j (uv 1)
theorem primalDivU_def (ku kv : ℕ → ℝ) (pu pv i j : ℕ) (uv : Fin 2 → ℝ) :
    primalDivU ku kv pu pv i j uv = (BSpline.currySchoenberg ku (pu - 1) i (uv 0) -
      BSpline.currySchoenberg ku (pu - 1) (i + 1) (uv 0)) *
      BSpline.currySchoenberg kv (pv - 1) j (uv 1) := rfl
@[simp, grind =] theorem primalDivU_apply (ku kv : ℕ → ℝ) (pu pv i j : ℕ) (uv : Fin 2 → ℝ) :
    primalDivU ku kv pu pv i j uv = (BSpline.currySchoenberg ku (pu - 1) i (uv 0) -
      BSpline.currySchoenberg ku (pu - 1) (i + 1) (uv 0)) *
      BSpline.currySchoenberg kv (pv - 1) j (uv 1) := rfl

/-- Piecewise-polynomial parametric divergence density of `primalBasisV`. -/
noncomputable def primalDivV (ku kv : ℕ → ℝ) (pu pv i j : ℕ) (uv : Fin 2 → ℝ) : ℝ :=
  BSpline.currySchoenberg ku (pu - 1) i (uv 0) * (BSpline.currySchoenberg kv (pv - 1) j (uv 1) -
    BSpline.currySchoenberg kv (pv - 1) (j + 1) (uv 1))
theorem primalDivV_def (ku kv : ℕ → ℝ) (pu pv i j : ℕ) (uv : Fin 2 → ℝ) :
    primalDivV ku kv pu pv i j uv = BSpline.currySchoenberg ku (pu - 1) i (uv 0) *
      (BSpline.currySchoenberg kv (pv - 1) j (uv 1) -
        BSpline.currySchoenberg kv (pv - 1) (j + 1) (uv 1)) := rfl
@[simp, grind =] theorem primalDivV_apply (ku kv : ℕ → ℝ) (pu pv i j : ℕ) (uv : Fin 2 → ℝ) :
    primalDivV ku kv pu pv i j uv = BSpline.currySchoenberg ku (pu - 1) i (uv 0) *
      (BSpline.currySchoenberg kv (pv - 1) j (uv 1) -
        BSpline.currySchoenberg kv (pv - 1) (j + 1) (uv 1)) := rfl

/-- Piecewise-polynomial `$L^2$` parametric divergence density of `primalBasis ku kv pu pv d`. -/
noncomputable def primalBasisDiv (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (d : PrimalDof Nu Nv) : (Fin 2 → ℝ) → ℝ := match d with
  | .uDir i j => primalDivU ku kv pu pv (i.val + 1) (j.val + 1)
  | .vDir i j => primalDivV ku kv pu pv (i.val + 1) (j.val + 1)
theorem primalBasisDiv_def (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ} (d : PrimalDof Nu Nv) :
    primalBasisDiv ku kv pu pv d = match d with
      | .uDir i j => primalDivU ku kv pu pv (i.val + 1) (j.val + 1)
      | .vDir i j => primalDivV ku kv pu pv (i.val + 1) (j.val + 1) := rfl
@[simp, grind =] theorem primalBasisDiv_uDir (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (i : Fin (Nu - 2)) (j : Fin (Nv - 1)) :
    primalBasisDiv ku kv pu pv (.uDir i j) = primalDivU ku kv pu pv (i.val + 1) (j.val + 1) := rfl
@[simp, grind =] theorem primalBasisDiv_vDir (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (i : Fin (Nu - 1)) (j : Fin (Nv - 2)) :
    primalBasisDiv ku kv pu pv (.vDir i j) = primalDivV ku kv pu pv (i.val + 1) (j.val + 1) := rfl

/-- Global right-hand `$u$`-derivative of `primalBasisU` at every point `(u, v)` (`1 ≤ pu`). -/
theorem hasDerivWithinAt_Ici_primalBasisU {ku : ℕ → ℝ} (hku : Monotone ku) (kv : ℕ → ℝ)
    {pu : ℕ} (hpu : 1 ≤ pu) (pv i j : ℕ) (u v : ℝ) :
    HasDerivWithinAt (fun u' ↦ primalBasisU ku kv pu pv i j ![u', v] 0)
      (primalDivU ku kv pu pv i j ![u, v]) (Set.Ici u) u := by
  simpa [Nat.sub_add_cancel hpu] using
    (BSpline.hasDerivWithinAt_Ici_basis_succ_eq_sub_currySchoenberg hku (pu - 1) i u).mul_const
      (BSpline.currySchoenberg kv (pv - 1) j v)
/-- Global right-hand `$v$`-derivative of `primalBasisV` at every point `(u, v)` (`1 ≤ pv`). -/
theorem hasDerivWithinAt_Ici_primalBasisV (ku : ℕ → ℝ) {kv : ℕ → ℝ} (hkv : Monotone kv)
    (pu : ℕ) {pv : ℕ} (hpv : 1 ≤ pv) (i j : ℕ) (u v : ℝ) :
    HasDerivWithinAt (fun v' ↦ primalBasisV ku kv pu pv i j ![u, v'] 1)
      (primalDivV ku kv pu pv i j ![u, v]) (Set.Ici v) v := by
  simpa [Nat.sub_add_cancel hpv] using
    (BSpline.hasDerivWithinAt_Ici_basis_succ_eq_sub_currySchoenberg hkv (pv - 1) j v).const_mul
      (BSpline.currySchoenberg ku (pu - 1) i u)
/-- Two-sided `HasDerivAt` formula for `primalBasisU` away from knots of `ku` (`1 ≤ pu`). -/
theorem hasDerivAt_primalBasisU {ku : ℕ → ℝ} (hku : Monotone ku) (kv : ℕ → ℝ)
    {pu : ℕ} (hpu : 1 ≤ pu) (pv i j : ℕ) {u : ℝ} (hu : ∀ m, u ≠ ku m) (v : ℝ) :
    HasDerivAt (fun u' ↦ primalBasisU ku kv pu pv i j ![u', v] 0)
      ((BSpline.currySchoenberg ku (pu - 1) i u - BSpline.currySchoenberg ku (pu - 1) (i + 1) u) *
        BSpline.currySchoenberg kv (pv - 1) j v) u := by
  simpa [Nat.sub_add_cancel hpu] using
    (BSpline.hasDerivAt_basis_succ_eq_sub_currySchoenberg hku (p := pu - 1) (i := i)
      (fun m _ ↦ hu m)).mul_const (BSpline.currySchoenberg kv (pv - 1) j v)
/-- Pointwise `deriv` formula for `primalBasisU` away from knots of `ku` (`1 ≤ pu`). -/
theorem deriv_primalBasisU {ku : ℕ → ℝ} (hku : Monotone ku) (kv : ℕ → ℝ)
    {pu : ℕ} (hpu : 1 ≤ pu) (pv i j : ℕ) {u : ℝ} (hu : ∀ m, u ≠ ku m) (v : ℝ) :
    deriv (fun u' ↦ primalBasisU ku kv pu pv i j ![u', v] 0) u =
      (BSpline.currySchoenberg ku (pu - 1) i u - BSpline.currySchoenberg ku (pu - 1) (i + 1) u) *
        BSpline.currySchoenberg kv (pv - 1) j v :=
  (hasDerivAt_primalBasisU hku kv hpu pv i j hu v).deriv
/-- Two-sided `HasDerivAt` formula for `primalBasisV` away from knots of `kv` (`1 ≤ pv`). -/
theorem hasDerivAt_primalBasisV (ku : ℕ → ℝ) {kv : ℕ → ℝ} (hkv : Monotone kv)
    (pu : ℕ) {pv : ℕ} (hpv : 1 ≤ pv) (i j : ℕ) (u : ℝ) {v : ℝ} (hv : ∀ m, v ≠ kv m) :
    HasDerivAt (fun v' ↦ primalBasisV ku kv pu pv i j ![u, v'] 1)
      (BSpline.currySchoenberg ku (pu - 1) i u *
        (BSpline.currySchoenberg kv (pv - 1) j v - BSpline.currySchoenberg kv (pv - 1) (j + 1) v))
      v := by
  simpa [Nat.sub_add_cancel hpv] using
    (BSpline.hasDerivAt_basis_succ_eq_sub_currySchoenberg hkv (p := pv - 1) (i := j)
      (fun m _ ↦ hv m)).const_mul (BSpline.currySchoenberg ku (pu - 1) i u)
/-- Pointwise `deriv` formula for `primalBasisV` away from knots of `kv` (`1 ≤ pv`). -/
theorem deriv_primalBasisV (ku : ℕ → ℝ) {kv : ℕ → ℝ} (hkv : Monotone kv)
    (pu : ℕ) {pv : ℕ} (hpv : 1 ≤ pv) (i j : ℕ) (u : ℝ) {v : ℝ} (hv : ∀ m, v ≠ kv m) :
    deriv (fun v' ↦ primalBasisV ku kv pu pv i j ![u, v'] 1) v =
      BSpline.currySchoenberg ku (pu - 1) i u *
        (BSpline.currySchoenberg kv (pv - 1) j v - BSpline.currySchoenberg kv (pv - 1) (j + 1) v) :=
  (hasDerivAt_primalBasisV ku hkv pu hpv i j u hv).deriv
/-- Away from knot lines, `\partial_u \hat{f}_{d,0} + \partial_v \hat{f}_{d,1}` equals
`primalBasisDiv`. -/
theorem deriv_primalBasis_eq_primalBasisDiv {ku kv : ℕ → ℝ} (hku : Monotone ku)
    (hkv : Monotone kv) {pu pv : ℕ} (hpu : 1 ≤ pu) (hpv : 1 ≤ pv) {Nu Nv : ℕ}
    (d : PrimalDof Nu Nv) {u v : ℝ} (hu : ∀ m, u ≠ ku m) (hv : ∀ m, v ≠ kv m) :
    deriv (fun u' ↦ primalBasis ku kv pu pv d ![u', v] 0) u +
      deriv (fun v' ↦ primalBasis ku kv pu pv d ![u, v'] 1) v =
      primalBasisDiv ku kv pu pv d ![u, v] := by
  cases d with
  | uDir i j =>
      simp only [primalBasis_uDir, primalBasisDiv_uDir, primalBasisU_one, deriv_const, add_zero]
      exact deriv_primalBasisU hku kv hpu pv (i.val + 1) (j.val + 1) hu v
  | vDir i j =>
      simp only [primalBasis_vDir, primalBasisDiv_vDir, primalBasisV_zero, deriv_const, zero_add]
      exact deriv_primalBasisV ku hkv pu hpv (i.val + 1) (j.val + 1) u hv
/-- **Zero net charge of every primal basis function** over `[0, 1]^2`. -/
theorem integral_primalBasisDiv_eq_zero {ku kv : ℕ → ℝ} {pu pv Nu Nv : ℕ}
    (hku : IsOpenUnitKnot ku pu Nu) (hkv : IsOpenUnitKnot kv pv Nv) (d : PrimalDof Nu Nv) :
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, primalBasisDiv ku kv pu pv d ![u, v] = 0 := by
  cases d with
  | uDir i j =>
      simp only [primalBasisDiv_uDir, primalDivU_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      simp_rw [intervalIntegral.integral_const_mul,
        hkv.integral_currySchoenberg_eq_one (i := j.val + 1) (by omega) (by omega), mul_one]
      rw [hku.integral_currySchoenberg_sub_succ (by omega : i.val + 1 < Nu),
        ite_eq_right (by omega), ite_eq_right (by omega)]
  | vDir i j =>
      simp only [primalBasisDiv_vDir, primalDivV_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsub : (∫ v in (0 : ℝ)..1, (BSpline.currySchoenberg kv (pv - 1) (j.val + 1) v -
          BSpline.currySchoenberg kv (pv - 1) (j.val + 2) v)) = 0 := by
        rw [hkv.integral_currySchoenberg_sub_succ (by omega : j.val + 1 < Nv),
          ite_eq_right (by omega), ite_eq_right (by omega)]
      simp_rw [intervalIntegral.integral_const_mul, hsub, mul_zero, intervalIntegral.integral_zero]

/-! #### Primal Local Loop Functions and Loop Mapping Matrix `Λ` -/

/-- Universal four-term algebraic cancellation of Curry–Schoenberg difference products around any
index cell `(s, t) : ℕ × ℕ` (valid everywhere on `Fin 2 → ℝ`, including knots and boundaries). -/
theorem primalDivU_sub_sub_primalDivV_add_eq_zero (ku kv : ℕ → ℝ) (pu pv s t : ℕ)
    (uv : Fin 2 → ℝ) : primalDivU ku kv pu pv s t uv - primalDivU ku kv pu pv s (t + 1) uv -
      primalDivV ku kv pu pv s t uv + primalDivV ku kv pu pv (s + 1) t uv = 0 := by
  simp only [primalDivU_apply, primalDivV_apply]; ring

/-- Local loop mapping matrix `\mathbf{\Lambda}` (`PrimalDof Nu Nv` by
`Fin (Nu - 2) × Fin (Nv - 2)`) setting `+1` on `uDir a ⟨b.val, _⟩`, `-1` on
`uDir a ⟨b.val + 1, _⟩`, `-1` on `vDir ⟨a.val, _⟩ b`, and `+1` on `vDir ⟨a.val + 1, _⟩ b`. -/
def primalLoopMatrix (Nu Nv : ℕ) :
    Matrix (PrimalDof Nu Nv) (Fin (Nu - 2) × Fin (Nv - 2)) ℝ :=
  Matrix.of fun d ab ↦ match d with
    | .uDir i j =>
        if i = ab.1 then if j.val = ab.2.val then 1 else if j.val = ab.2.val + 1 then -1 else 0
        else 0
    | .vDir i j =>
        if j = ab.2 then if i.val = ab.1.val then -1 else if i.val = ab.1.val + 1 then 1 else 0
        else 0
theorem primalLoopMatrix_def (Nu Nv : ℕ) (d : PrimalDof Nu Nv)
    (ab : Fin (Nu - 2) × Fin (Nv - 2)) : primalLoopMatrix Nu Nv d ab = match d with
      | .uDir i j =>
          if i = ab.1 then if j.val = ab.2.val then 1 else if j.val = ab.2.val + 1 then -1 else 0
          else 0
      | .vDir i j =>
          if j = ab.2 then if i.val = ab.1.val then -1 else if i.val = ab.1.val + 1 then 1 else 0
          else 0 := rfl
@[simp, grind =] theorem primalLoopMatrix_uDir (Nu Nv : ℕ) (i : Fin (Nu - 2)) (j : Fin (Nv - 1))
    (ab : Fin (Nu - 2) × Fin (Nv - 2)) : primalLoopMatrix Nu Nv (.uDir i j) ab =
      if i = ab.1 then if j.val = ab.2.val then 1 else if j.val = ab.2.val + 1 then -1 else 0
      else 0 := rfl
@[simp, grind =] theorem primalLoopMatrix_vDir (Nu Nv : ℕ) (i : Fin (Nu - 1)) (j : Fin (Nv - 2))
    (ab : Fin (Nu - 2) × Fin (Nv - 2)) : primalLoopMatrix Nu Nv (.vDir i j) ab =
      if j = ab.2 then if i.val = ab.1.val then -1 else if i.val = ab.1.val + 1 then 1 else 0
      else 0 := rfl

/-- Reduction of `∑ d, primalLoopMatrix Nu Nv d ab • g d` to the four-edge loop combination. -/
theorem sum_primalLoopMatrix_smul {Nu Nv : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ab : Fin (Nu - 2) × Fin (Nv - 2)) (g : PrimalDof Nu Nv → E) :
    ∑ d : PrimalDof Nu Nv, primalLoopMatrix Nu Nv d ab • g d =
      g (.uDir ab.1 ⟨ab.2.val, by omega⟩) - g (.uDir ab.1 ⟨ab.2.val + 1, by omega⟩) -
        g (.vDir ⟨ab.1.val, by omega⟩ ab.2) + g (.vDir ⟨ab.1.val + 1, by omega⟩ ab.2) := by
  rcases ab with ⟨a, b⟩
  let b0 : Fin (Nv - 1) := ⟨b.val, by omega⟩; let b1 : Fin (Nv - 1) := ⟨b.val + 1, by omega⟩
  let a0 : Fin (Nu - 1) := ⟨a.val, by omega⟩; let a1 : Fin (Nu - 1) := ⟨a.val + 1, by omega⟩
  have hb01 : b0 ≠ b1 := fun h ↦ by have := congrArg Fin.val h; dsimp [b0, b1] at this; omega
  have ha01 : a0 ≠ a1 := fun h ↦ by have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
  rw [PrimalDof.sum_univ]
  have hu : (∑ i : Fin (Nu - 2), ∑ j : Fin (Nv - 1),
      primalLoopMatrix Nu Nv (.uDir i j) (a, b) • g (.uDir i j)) =
      g (.uDir a b0) - g (.uDir a b1) := by
    rw [Fintype.sum_eq_single a fun i hi ↦ by simp [hi],
      ← Finset.sum_subset (Finset.subset_univ ({b0, b1} : Finset (Fin (Nv - 1)))) fun j _ hj ↦ by
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [show j.val ≠ b.val from fun hv ↦ hj.1 (Fin.ext hv),
          show j.val ≠ b.val + 1 from fun hv ↦ hj.2 (Fin.ext hv)],
      Finset.sum_pair hb01]; simp [b0, b1, sub_eq_add_neg]
  have hv : (∑ i : Fin (Nu - 1), ∑ j : Fin (Nv - 2),
      primalLoopMatrix Nu Nv (.vDir i j) (a, b) • g (.vDir i j)) =
      -g (.vDir a0 b) + g (.vDir a1 b) := by
    rw [Finset.sum_comm, Fintype.sum_eq_single b fun j hj ↦ by simp [hj],
      ← Finset.sum_subset (Finset.subset_univ ({a0, a1} : Finset (Fin (Nu - 1)))) fun i _ hi ↦ by
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [show i.val ≠ a.val from fun hv ↦ hi.1 (Fin.ext hv),
          show i.val ≠ a.val + 1 from fun hv ↦ hi.2 (Fin.ext hv)],
      Finset.sum_pair ha01]; simp [a0, a1]
  rw [hu, hv]; abel

/-- Tensor-product B-spline stream function `\psi_{a,b}(u, v) = B_{a+1}^{p_u}(u) B_{b+1}^{p_v}(v)`
for the local loop at `ab`. -/
noncomputable def primalLoopStream (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (ab : Fin (Nu - 2) × Fin (Nv - 2)) (uv : Fin 2 → ℝ) : ℝ :=
  BSpline.basis ku pu (ab.1.val + 1) (uv 0) * BSpline.basis kv pv (ab.2.val + 1) (uv 1)
theorem primalLoopStream_def (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (ab : Fin (Nu - 2) × Fin (Nv - 2)) (uv : Fin 2 → ℝ) : primalLoopStream ku kv pu pv ab uv =
      BSpline.basis ku pu (ab.1.val + 1) (uv 0) * BSpline.basis kv pv (ab.2.val + 1) (uv 1) := rfl
@[simp, grind =] theorem primalLoopStream_apply (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (ab : Fin (Nu - 2) × Fin (Nv - 2)) (uv : Fin 2 → ℝ) : primalLoopStream ku kv pu pv ab uv =
      BSpline.basis ku pu (ab.1.val + 1) (uv 0) * BSpline.basis kv pv (ab.2.val + 1) (uv 1) := rfl
/-- Closed-interval clamped extension of `primalLoopStream` on `[0, 1]^2`. -/
noncomputable def clampedPrimalLoopStream (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (ab : Fin (Nu - 2) × Fin (Nv - 2)) (uv : Fin 2 → ℝ) : ℝ :=
  BSpline.clampedBasis ku pu (Nu - 1) (ab.1.val + 1) (uv 0) *
    BSpline.clampedBasis kv pv (Nv - 1) (ab.2.val + 1) (uv 1)
theorem clampedPrimalLoopStream_def (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (ab : Fin (Nu - 2) × Fin (Nv - 2)) (uv : Fin 2 → ℝ) :
    clampedPrimalLoopStream ku kv pu pv ab uv =
      BSpline.clampedBasis ku pu (Nu - 1) (ab.1.val + 1) (uv 0) *
        BSpline.clampedBasis kv pv (Nv - 1) (ab.2.val + 1) (uv 1) := rfl
@[simp, grind =] theorem clampedPrimalLoopStream_apply (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (ab : Fin (Nu - 2) × Fin (Nv - 2)) (uv : Fin 2 → ℝ) :
    clampedPrimalLoopStream ku kv pu pv ab uv =
      BSpline.clampedBasis ku pu (Nu - 1) (ab.1.val + 1) (uv 0) *
        BSpline.clampedBasis kv pv (Nv - 1) (ab.2.val + 1) (uv 1) := rfl
/-- `clampedPrimalLoopStream` vanishes identically along all four sides of `∂([0, 1]^2)`. -/
theorem clampedPrimalLoopStream_boundary_eq_zero {ku kv : ℕ → ℝ} {pu pv Nu Nv : ℕ}
    (hku : IsOpenUnitKnot ku pu Nu) (hkv : IsOpenUnitKnot kv pv Nv)
    (ab : Fin (Nu - 2) × Fin (Nv - 2)) (t : ℝ) :
    clampedPrimalLoopStream ku kv pu pv ab ![0, t] = 0 ∧
      clampedPrimalLoopStream ku kv pu pv ab ![1, t] = 0 ∧
      clampedPrimalLoopStream ku kv pu pv ab ![t, 0] = 0 ∧
      clampedPrimalLoopStream ku kv pu pv ab ![t, 1] = 0 :=
  ⟨by simp [hku.clampedBasis_eval_zero (Nat.le_add_left 1 ab.1.val)],
   by simp [hku.clampedBasis_eval_one (by omega : ab.1.val + 1 < Nu - 1)],
   by simp [hkv.clampedBasis_eval_zero (Nat.le_add_left 1 ab.2.val)],
   by simp [hkv.clampedBasis_eval_one (by omega : ab.2.val + 1 < Nv - 1)]⟩

/-- **Surface-curl representation of primal local loops**: away from knot lines, the local loop
equals `![∂_v ψ, -∂_u ψ]` for the stream function `primalLoopStream`. -/
theorem sum_primalLoopMatrix_smul_primalBasis_eq_curl {ku kv : ℕ → ℝ} (hku : Monotone ku)
    (hkv : Monotone kv) {pu pv : ℕ} (hpu : 1 ≤ pu) (hpv : 1 ≤ pv) {Nu Nv : ℕ}
    (ab : Fin (Nu - 2) × Fin (Nv - 2)) {u v : ℝ} (hu : ∀ m, u ≠ ku m) (hv : ∀ m, v ≠ kv m) :
    ∑ d : PrimalDof Nu Nv, primalLoopMatrix Nu Nv d ab • primalBasis ku kv pu pv d ![u, v] =
      ![BSpline.basis ku pu (ab.1.val + 1) u * deriv (BSpline.basis kv pv (ab.2.val + 1)) v,
        -deriv (BSpline.basis ku pu (ab.1.val + 1)) u * BSpline.basis kv pv (ab.2.val + 1) v] := by
  have hdu : deriv (BSpline.basis ku pu (ab.1.val + 1)) u =
      BSpline.currySchoenberg ku (pu - 1) (ab.1.val + 1) u -
        BSpline.currySchoenberg ku (pu - 1) (ab.1.val + 2) u := by
    simpa [Nat.sub_add_cancel hpu] using BSpline.deriv_basis_succ_eq_sub_currySchoenberg hku
      (p := pu - 1) (i := ab.1.val + 1) (fun m _ ↦ hu m)
  have hdv : deriv (BSpline.basis kv pv (ab.2.val + 1)) v =
      BSpline.currySchoenberg kv (pv - 1) (ab.2.val + 1) v -
        BSpline.currySchoenberg kv (pv - 1) (ab.2.val + 2) v := by
    simpa [Nat.sub_add_cancel hpv] using BSpline.deriv_basis_succ_eq_sub_currySchoenberg hkv
      (p := pv - 1) (i := ab.2.val + 1) (fun m _ ↦ hv m)
  rw [sum_primalLoopMatrix_smul ab (fun d ↦ primalBasis ku kv pu pv d ![u, v]), hdu, hdv]
  ext c; fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.sub_apply, primalBasis_uDir,
      primalBasis_vDir, primalBasisU_zero, primalBasisU_one, primalBasisV_zero, primalBasisV_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- **Exact pointwise solenoidality of primal local loops** for all `uv : Fin 2 → ℝ`. -/
theorem sum_primalLoopMatrix_mul_primalBasisDiv_eq_zero (ku kv : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (ab : Fin (Nu - 2) × Fin (Nv - 2)) (uv : Fin 2 → ℝ) :
    ∑ d : PrimalDof Nu Nv, primalLoopMatrix Nu Nv d ab * primalBasisDiv ku kv pu pv d uv = 0 := by
  have h := sum_primalLoopMatrix_smul ab (fun d ↦ primalBasisDiv ku kv pu pv d uv)
  simp only [smul_eq_mul, primalBasisDiv_uDir, primalBasisDiv_vDir] at h; rw [h]
  exact primalDivU_sub_sub_primalDivV_add_eq_zero ku kv pu pv (ab.1.val + 1) (ab.2.val + 1) uv

/-- **Linear independence of the columns of `primalLoopMatrix Nu Nv`**. -/
theorem linearIndependent_primalLoopMatrix_col (Nu Nv : ℕ) :
    LinearIndependent ℝ (fun ab : Fin (Nu - 2) × Fin (Nv - 2) ↦ fun d : PrimalDof Nu Nv ↦
      primalLoopMatrix Nu Nv d ab) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hrow : ∀ (a : Fin (Nu - 2)) (k : ℕ) (hk : k < Nv - 2), c (a, ⟨k, hk⟩) = 0 := by
    intro a k; induction k with
    | zero =>
        intro hk; have hd := congr_fun hc (.uDir a ⟨0, by omega⟩)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Fintype.sum_prod_type, primalLoopMatrix_uDir] at hd
        rw [Fintype.sum_eq_single a (fun i hi ↦ by simp [Ne.symm hi]),
          Fintype.sum_eq_single ⟨0, hk⟩ (fun b hb ↦ by
            simp [show (0 : ℕ) ≠ b.val from fun h ↦ hb (Fin.ext h.symm)])] at hd
        simpa using hd
    | succ m ih =>
        intro hk; have hm : m < Nv - 2 := Nat.lt_of_succ_lt hk
        have hd := congr_fun hc (.uDir a ⟨m + 1, by omega⟩)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Fintype.sum_prod_type, primalLoopMatrix_uDir] at hd
        let bm : Fin (Nv - 2) := ⟨m, hm⟩; let bm1 : Fin (Nv - 2) := ⟨m + 1, hk⟩
        have hbm_ne : bm ≠ bm1 := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [bm, bm1] at hv; omega
        rw [Fintype.sum_eq_single a (fun i hi ↦ by simp [Ne.symm hi]),
          ← Finset.sum_subset (Finset.subset_univ ({bm, bm1} : Finset (Fin (Nv - 2))))
            (fun b _ hb ↦ by
              rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
              simp [show m + 1 ≠ b.val from fun hv ↦ hb.2 (Fin.ext hv.symm),
                show m ≠ b.val from fun hv ↦ hb.1 (Fin.ext hv.symm)]),
          Finset.sum_pair hbm_ne] at hd
        have hcm : c (a, bm) = 0 := ih hm
        simp only [bm, bm1, Nat.succ_ne_self, ↓reduceIte, hcm, zero_mul, zero_add, mul_one] at hd
        exact hd
  exact fun ⟨a, b⟩ ↦ hrow a b.val b.isLt

/-- Injectivity of `Matrix.mulVec (primalLoopMatrix Nu Nv)`. -/
theorem primalLoopMatrix_mulVec_injective (Nu Nv : ℕ) :
    Function.Injective (primalLoopMatrix Nu Nv).mulVec := by
  intro x y hxy
  have hzero : (primalLoopMatrix Nu Nv).mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hcomb : ∑ ab : Fin (Nu - 2) × Fin (Nv - 2),
      (x - y) ab • (fun d ↦ primalLoopMatrix Nu Nv d ab) = 0 := by
    ext d; simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun hzero d
  exact funext fun ab ↦ sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp (linearIndependent_primalLoopMatrix_col Nu Nv) (x - y)
      hcomb ab)

/-! ### 3. Greville Mesh and Refined Parametric Basis (Section III.B up to `\eqref{Nref}`) -/

/-- Parametric Greville mesh vertex `(\gamma_i^u, \gamma_j^v)` of `\mathscr{M}_{\mathrm{G}}`. -/
noncomputable def grevilleVertex (ku kv : ℕ → ℝ) (pu pv i j : ℕ) : Fin 2 → ℝ :=
  ![BSpline.greville ku pu i, BSpline.greville kv pv j]
theorem grevilleVertex_def (ku kv : ℕ → ℝ) (pu pv i j : ℕ) :
    grevilleVertex ku kv pu pv i j = ![BSpline.greville ku pu i, BSpline.greville kv pv j] := rfl
@[simp, grind =] theorem grevilleVertex_zero (ku kv : ℕ → ℝ) (pu pv i j : ℕ) :
    grevilleVertex ku kv pu pv i j 0 = BSpline.greville ku pu i := rfl
@[simp, grind =] theorem grevilleVertex_one (ku kv : ℕ → ℝ) (pu pv i j : ℕ) :
    grevilleVertex ku kv pu pv i j 1 = BSpline.greville kv pv j := rfl
/-- Left-boundary Greville site `BSpline.greville k p 0 = 0` on `IsOpenUnitKnot k p N`. -/
theorem IsOpenUnitKnot.greville_zero {k : ℕ → ℝ} {p N : ℕ} (hk : IsOpenUnitKnot k p N) :
    BSpline.greville k p 0 = 0 := BSpline.greville_clamped_left fun _ hj ↦ hk.left_clamped hj
/-- Right-boundary Greville site `BSpline.greville k p (N - 1) = 1` on `IsOpenUnitKnot k p N`. -/
theorem IsOpenUnitKnot.greville_last {k : ℕ → ℝ} {p N : ℕ} (hk : IsOpenUnitKnot k p N) :
    BSpline.greville k p (N - 1) = 1 :=
  BSpline.greville_clamped_right hk.deg_pos hk.one_le_num fun _ hj _ ↦ hk.right_clamped hj
/-- Strict monotonicity of all `N` Greville abscissae on `Set.Iio N` under `IsOpenUnitKnot`. -/
theorem IsOpenUnitKnot.strictMonoOn_greville {k : ℕ → ℝ} {p N : ℕ} (hk : IsOpenUnitKnot k p N) :
    StrictMonoOn (BSpline.greville k p) (Set.Iio N) := by
  intro i₁ hi₁ i₂ hi₂ hlt; rw [Set.mem_Iio] at hi₁ hi₂
  have hstep : k (i₁ + 1) < k (i₁ + p + 1) := by
    simpa [Nat.add_right_comm] using hk.knot_lt_add_deg (Nat.succ_pos i₁) (by omega)
  exact (BSpline.greville_strictMono_of_lt hk.deg_pos hstep).trans_le
    (BSpline.greville_monotone hk.monotone p (Nat.succ_le_of_lt hlt))
/-- Interior Greville abscissae (`1 ≤ i ≤ N - 2`) lie strictly inside `Set.Ioo (0 : ℝ) 1`. -/
theorem IsOpenUnitKnot.greville_mem_Ioo {k : ℕ → ℝ} {p N : ℕ} (hk : IsOpenUnitKnot k p N)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ N - 2) : BSpline.greville k p i ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨hk.greville_zero ▸ hk.strictMonoOn_greville (Set.mem_Iio.mpr hk.one_le_num)
      (Set.mem_Iio.mpr (by omega)) hi1,
   hk.greville_last ▸ hk.strictMonoOn_greville (Set.mem_Iio.mpr (by omega))
      (Set.mem_Iio.mpr (Nat.sub_lt hk.one_le_num Nat.one_pos)) (by omega)⟩

/-- Number `\bar N = 2 N - 1` of B-splines on the refined knot vector (`\eqref{Nref}`). -/
def refinedBasisCount (N : ℕ) : ℕ := 2 * N - 1
theorem refinedBasisCount_def (N : ℕ) : refinedBasisCount N = 2 * N - 1 := rfl
@[simp, grind =] theorem refinedBasisCount_apply (N : ℕ) : refinedBasisCount N = 2 * N - 1 := rfl
/-- Effective number `\bar n = \bar N - 1` of active refined Curry–Schoenberg splines. -/
def refinedCurryCount (N : ℕ) : ℕ := refinedBasisCount N - 1
theorem refinedCurryCount_def (N : ℕ) : refinedCurryCount N = refinedBasisCount N - 1 := rfl
@[simp, grind =] theorem refinedCurryCount_apply (N : ℕ) :
    refinedCurryCount N = refinedBasisCount N - 1 := rfl
/-- Refined Curry–Schoenberg spline count formula `\bar n = 2 N - 2` (Section III.B). -/
theorem refinedCurryCount_eq_two_mul_sub_two (N : ℕ) : refinedCurryCount N = 2 * N - 2 := by
  rw [refinedCurryCount_def, refinedBasisCount_def]; omega
/-- Doubling relation `\bar n = 2 n` between refined and primal active Curry–Schoenberg counts. -/
theorem refinedCurryCount_eq_two_mul_activeCurryCount (N : ℕ) :
    refinedCurryCount N = 2 * activeCurryCount N := by
  rw [refinedCurryCount_eq_two_mul_sub_two, activeCurryCount_def]; omega
/-- Section III.B spline-sharing identity `\bar N = 2 n + 1` for `1 ≤ N`. -/
theorem refinedBasisCount_eq_two_mul_activeCurryCount_add_one {N : ℕ} (hN : 1 ≤ N) :
    refinedBasisCount N = 2 * activeCurryCount N + 1 := by
  rw [refinedBasisCount_def, activeCurryCount_def]; omega
/-- Preservation of the spline-count lower bound `p + 1 ≤ refinedBasisCount N` when `p + 1 ≤ N`. -/
theorem deg_succ_le_refinedBasisCount {p N : ℕ} (hN : p + 1 ≤ N) : p + 1 ≤ refinedBasisCount N := by
  rw [refinedBasisCount_def]; omega

/-- Cartesian degree-of-freedom index for the refined parametric vector basis `\hat{\mathbf{g}}`:
`uDir s t` is 0-based `(s.val, t.val + 1)` and `vDir s t` is 0-based `(s.val + 1, t.val)`. -/
inductive RefinedDof (NbarU NbarV : ℕ) : Type
  /-- `$u$`-directed refined degree of freedom `(s.val, t.val + 1)`. -/
  | uDir (s : Fin NbarU) (t : Fin (NbarV - 1))
  /-- `$v$`-directed refined degree of freedom `(s.val + 1, t.val)`. -/
  | vDir (s : Fin (NbarU - 1)) (t : Fin NbarV)
  deriving DecidableEq

/-- Canonical equivalence with `(Fin NbarU × Fin (NbarV - 1)) ⊕ (Fin (NbarU - 1) × Fin NbarV)`. -/
def RefinedDof.sumEquiv (NbarU NbarV : ℕ) : RefinedDof NbarU NbarV ≃
    (Fin NbarU × Fin (NbarV - 1)) ⊕ (Fin (NbarU - 1) × Fin NbarV) where
  toFun | .uDir s t => .inl (s, t) | .vDir s t => .inr (s, t)
  invFun | .inl st => .uDir st.1 st.2 | .inr st => .vDir st.1 st.2
  left_inv r := by cases r <;> rfl
  right_inv s := by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
@[simp, grind =] theorem RefinedDof.sumEquiv_uDir {NbarU NbarV : ℕ}
    (s : Fin NbarU) (t : Fin (NbarV - 1)) :
    RefinedDof.sumEquiv NbarU NbarV (.uDir s t) = .inl (s, t) := rfl
@[simp, grind =] theorem RefinedDof.sumEquiv_vDir {NbarU NbarV : ℕ}
    (s : Fin (NbarU - 1)) (t : Fin NbarV) :
    RefinedDof.sumEquiv NbarU NbarV (.vDir s t) = .inr (s, t) := rfl
@[simp, grind =] theorem RefinedDof.sumEquiv_symm_inl {NbarU NbarV : ℕ}
    (st : Fin NbarU × Fin (NbarV - 1)) :
    (RefinedDof.sumEquiv NbarU NbarV).symm (.inl st) = .uDir st.1 st.2 := rfl
@[simp, grind =] theorem RefinedDof.sumEquiv_symm_inr {NbarU NbarV : ℕ}
    (st : Fin (NbarU - 1) × Fin NbarV) :
    (RefinedDof.sumEquiv NbarU NbarV).symm (.inr st) = .vDir st.1 st.2 := rfl
/-- Finite enumeration instance on `RefinedDof NbarU NbarV`. -/
instance instFintypeRefinedDof (NbarU NbarV : ℕ) : Fintype (RefinedDof NbarU NbarV) :=
  Fintype.ofEquiv _ (RefinedDof.sumEquiv NbarU NbarV).symm
/-- Total number `NbarU * (NbarV - 1) + (NbarU - 1) * NbarV` of refined basis functions. -/
@[simp, grind =] theorem card_refinedDof (NbarU NbarV : ℕ) :
    Fintype.card (RefinedDof NbarU NbarV) = NbarU * (NbarV - 1) + (NbarU - 1) * NbarV := by
  simp [Fintype.card_congr (RefinedDof.sumEquiv NbarU NbarV)]
/-- Sum-splitting over `RefinedDof NbarU NbarV` into `$u$`-directed and `$v$`-directed sums. -/
theorem RefinedDof.sum_univ {NbarU NbarV : ℕ} {M : Type*} [AddCommMonoid M]
    (f : RefinedDof NbarU NbarV → M) :
    ∑ r : RefinedDof NbarU NbarV, f r = (∑ s : Fin NbarU, ∑ t : Fin (NbarV - 1), f (.uDir s t)) +
      (∑ s : Fin (NbarU - 1), ∑ t : Fin NbarV, f (.vDir s t)) := by
  rw [← Equiv.sum_comp (RefinedDof.sumEquiv NbarU NbarV).symm, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]; rfl

/-- Refined parametric vector basis family `r ↦ \hat{\mathbf{g}}_r` on `(kbarU, kbarV)`. -/
noncomputable def refinedBasis (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {NbarU NbarV : ℕ}
    (r : RefinedDof NbarU NbarV) : (Fin 2 → ℝ) → (Fin 2 → ℝ) := match r with
  | .uDir s t => primalBasisU kbarU kbarV pu pv s.val (t.val + 1)
  | .vDir s t => primalBasisV kbarU kbarV pu pv (s.val + 1) t.val
theorem refinedBasis_def (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {NbarU NbarV : ℕ}
    (r : RefinedDof NbarU NbarV) : refinedBasis kbarU kbarV pu pv r = match r with
      | .uDir s t => primalBasisU kbarU kbarV pu pv s.val (t.val + 1)
      | .vDir s t => primalBasisV kbarU kbarV pu pv (s.val + 1) t.val := rfl
@[simp, grind =] theorem refinedBasis_uDir (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {NbarU NbarV : ℕ}
    (s : Fin NbarU) (t : Fin (NbarV - 1)) :
    refinedBasis kbarU kbarV pu pv (.uDir s t) =
      primalBasisU kbarU kbarV pu pv s.val (t.val + 1) := rfl
@[simp, grind =] theorem refinedBasis_vDir (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {NbarU NbarV : ℕ}
    (s : Fin (NbarU - 1)) (t : Fin NbarV) :
    refinedBasis kbarU kbarV pu pv (.vDir s t) =
      primalBasisV kbarU kbarV pu pv (s.val + 1) t.val := rfl

/-- Piecewise-polynomial `$L^2$` parametric divergence density of `refinedBasis` across all indices
`r : RefinedDof NbarU NbarV` (including boundary half-splines). -/
noncomputable def refinedBasisDiv (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {NbarU NbarV : ℕ}
    (r : RefinedDof NbarU NbarV) : (Fin 2 → ℝ) → ℝ := match r with
  | .uDir s t => primalDivU kbarU kbarV pu pv s.val (t.val + 1)
  | .vDir s t => primalDivV kbarU kbarV pu pv (s.val + 1) t.val
theorem refinedBasisDiv_def (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {NbarU NbarV : ℕ}
    (r : RefinedDof NbarU NbarV) : refinedBasisDiv kbarU kbarV pu pv r = match r with
      | .uDir s t => primalDivU kbarU kbarV pu pv s.val (t.val + 1)
      | .vDir s t => primalDivV kbarU kbarV pu pv (s.val + 1) t.val := rfl
@[simp, grind =] theorem refinedBasisDiv_uDir (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {NbarU NbarV : ℕ}
    (s : Fin NbarU) (t : Fin (NbarV - 1)) :
    refinedBasisDiv kbarU kbarV pu pv (.uDir s t) =
      primalDivU kbarU kbarV pu pv s.val (t.val + 1) := rfl
@[simp, grind =] theorem refinedBasisDiv_vDir (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {NbarU NbarV : ℕ}
    (s : Fin (NbarU - 1)) (t : Fin NbarV) :
    refinedBasisDiv kbarU kbarV pu pv (.vDir s t) =
      primalDivV kbarU kbarV pu pv (s.val + 1) t.val := rfl

/-- **Exact `$u$`-derivative formula for `refinedBasis` across all `s : Fin NbarU`** (including
`s.val = 0` and `s.val = NbarU - 1`) away from knots of `kbarU`. -/
theorem deriv_refinedBasis_uDir {kbarU : ℕ → ℝ} (hkU : Monotone kbarU) (kbarV : ℕ → ℝ)
    {pu : ℕ} (hpu : 1 ≤ pu) (pv : ℕ) {NbarU NbarV : ℕ} (s : Fin NbarU) (t : Fin (NbarV - 1))
    {u : ℝ} (hu : ∀ m, u ≠ kbarU m) (v : ℝ) :
    deriv (fun u' ↦ refinedBasis kbarU kbarV pu pv (.uDir s t) ![u', v] 0) u =
      refinedBasisDiv kbarU kbarV pu pv (.uDir s t) ![u, v] :=
  deriv_primalBasisU hkU kbarV hpu pv s.val (t.val + 1) hu v
/-- **Exact `$v$`-derivative formula for `refinedBasis` across all `t : Fin NbarV`** (including
`t.val = 0` and `t.val = NbarV - 1`) away from knots of `kbarV`. -/
theorem deriv_refinedBasis_vDir (kbarU : ℕ → ℝ) {kbarV : ℕ → ℝ} (hkV : Monotone kbarV)
    (pu : ℕ) {pv : ℕ} (hpv : 1 ≤ pv) {NbarU NbarV : ℕ} (s : Fin (NbarU - 1)) (t : Fin NbarV)
    (u : ℝ) {v : ℝ} (hv : ∀ m, v ≠ kbarV m) :
    deriv (fun v' ↦ refinedBasis kbarU kbarV pu pv (.vDir s t) ![u, v'] 1) v =
      refinedBasisDiv kbarU kbarV pu pv (.vDir s t) ![u, v] :=
  deriv_primalBasisV kbarU hkV pu hpv (s.val + 1) t.val u hv
/-- **Universal pointwise divergence agreement for `refinedBasis`** across all `r : RefinedDof`
away from knot lines of `kbarU` and `kbarV`. -/
theorem deriv_refinedBasis_eq_refinedBasisDiv {kbarU kbarV : ℕ → ℝ} (hkU : Monotone kbarU)
    (hkV : Monotone kbarV) {pu pv : ℕ} (hpu : 1 ≤ pu) (hpv : 1 ≤ pv) {NbarU NbarV : ℕ}
    (r : RefinedDof NbarU NbarV) {u v : ℝ} (hu : ∀ m, u ≠ kbarU m) (hv : ∀ m, v ≠ kbarV m) :
    deriv (fun u' ↦ refinedBasis kbarU kbarV pu pv r ![u', v] 0) u +
      deriv (fun v' ↦ refinedBasis kbarU kbarV pu pv r ![u, v'] 1) v =
      refinedBasisDiv kbarU kbarV pu pv r ![u, v] := by
  cases r with
  | uDir s t =>
      simp only [refinedBasis_uDir, primalBasisU_one, deriv_const, add_zero]
      exact deriv_refinedBasis_uDir hkU kbarV hpu pv s t hu v
  | vDir s t =>
      simp only [refinedBasis_vDir, primalBasisV_zero, deriv_const, zero_add]
      exact deriv_refinedBasis_vDir kbarU hkV pu hpv s t u hv

/-- Left-boundary simplification of `refinedBasisDiv` at `s.val = 0` on `IsOpenUnitKnot kbarU`. -/
theorem refinedBasisDiv_uDir_of_val_eq_zero {kbarU : ℕ → ℝ} (kbarV : ℕ → ℝ)
    {pu pv NbarU NbarV : ℕ} (hkU : IsOpenUnitKnot kbarU pu NbarU) {s : Fin NbarU} (hs : s.val = 0)
    (t : Fin (NbarV - 1)) (uv : Fin 2 → ℝ) : refinedBasisDiv kbarU kbarV pu pv (.uDir s t) uv =
      -BSpline.currySchoenberg kbarU (pu - 1) 1 (uv 0) *
        BSpline.currySchoenberg kbarV (pv - 1) (t.val + 1) (uv 1) := by
  rw [refinedBasisDiv_uDir, primalDivU_apply, hs, congr_fun hkU.currySchoenberg_zero (uv 0),
    Pi.zero_apply, zero_sub, neg_mul]
/-- Right-boundary simplification of `refinedBasisDiv` at `s.val = NbarU - 1` on
`IsOpenUnitKnot kbarU`. -/
theorem refinedBasisDiv_uDir_of_val_eq_last {kbarU : ℕ → ℝ} (kbarV : ℕ → ℝ)
    {pu pv NbarU NbarV : ℕ} (hkU : IsOpenUnitKnot kbarU pu NbarU) {s : Fin NbarU}
    (hs : s.val = NbarU - 1) (t : Fin (NbarV - 1)) (uv : Fin 2 → ℝ) :
    refinedBasisDiv kbarU kbarV pu pv (.uDir s t) uv =
      BSpline.currySchoenberg kbarU (pu - 1) (NbarU - 1) (uv 0) *
        BSpline.currySchoenberg kbarV (pv - 1) (t.val + 1) (uv 1) := by
  rw [refinedBasisDiv_uDir, primalDivU_apply, hs, Nat.sub_add_cancel hkU.one_le_num,
    congr_fun hkU.currySchoenberg_num (uv 0), Pi.zero_apply, sub_zero]
/-- Net-charge integral of `$u$`-directed `refinedBasisDiv` over `[0, 1]^2` (`-1`, `+1`, or `0`). -/
theorem integral_refinedBasisDiv_uDir {kbarU kbarV : ℕ → ℝ} {pu pv NbarU NbarV : ℕ}
    (hkU : IsOpenUnitKnot kbarU pu NbarU) (hkV : IsOpenUnitKnot kbarV pv NbarV)
    (s : Fin NbarU) (t : Fin (NbarV - 1)) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      refinedBasisDiv kbarU kbarV pu pv (.uDir s t) ![u, v]) =
      if s.val = 0 then -1 else if s.val = NbarU - 1 then 1 else 0 := by
  simp only [refinedBasisDiv_uDir, primalDivU_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [intervalIntegral.integral_const_mul,
    hkV.integral_currySchoenberg_eq_one (i := t.val + 1) (by omega) (by omega), mul_one]
  exact hkU.integral_currySchoenberg_sub_succ s.isLt
/-- Net-charge integral of `$v$`-directed `refinedBasisDiv` over `[0, 1]^2` (`-1`, `+1`, or `0`). -/
theorem integral_refinedBasisDiv_vDir {kbarU kbarV : ℕ → ℝ} {pu pv NbarU NbarV : ℕ}
    (hkU : IsOpenUnitKnot kbarU pu NbarU) (hkV : IsOpenUnitKnot kbarV pv NbarV)
    (s : Fin (NbarU - 1)) (t : Fin NbarV) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      refinedBasisDiv kbarU kbarV pu pv (.vDir s t) ![u, v]) =
      if t.val = 0 then -1 else if t.val = NbarV - 1 then 1 else 0 := by
  simp only [refinedBasisDiv_vDir, primalDivV_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [intervalIntegral.integral_const_mul, hkV.integral_currySchoenberg_sub_succ t.isLt,
    intervalIntegral.integral_mul_const,
    hkU.integral_currySchoenberg_eq_one (i := s.val + 1) (by omega) (by omega), one_mul]

/-- **Concrete Section III benchmark (`p_u = p_v = 2`, `N_u = N_v = 5`, `\bar N = 9`)**. -/
theorem quadratic_five_primalBasis_witness :
    let ku := uniformOpenKnot 2 5; let kbar := uniformOpenKnot 2 9
    IsOpenUnitKnot ku 2 5 ∧ HasStrictInternalMultBound ku 2 5 ∧
      IsOpenUnitKnot kbar 2 9 ∧ HasStrictInternalMultBound kbar 2 9 ∧
      activeCurryCount 5 = 4 ∧ Fintype.card (PrimalDof 5 5) = 24 ∧
      refinedBasisCount 5 = 9 ∧ refinedCurryCount 5 = 8 ∧
      Fintype.card (RefinedDof 9 9) = 144 ∧
      (∀ d : PrimalDof 5 5,
        ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, primalBasisDiv ku ku 2 2 d ![u, v] = 0) := by
  have hku : IsOpenUnitKnot (uniformOpenKnot 2 5) 2 5 :=
    isOpenUnitKnot_uniformOpenKnot (by decide) (by decide)
  refine ⟨hku, hasStrictInternalMultBound_uniformOpenKnot (by decide) (by decide),
    isOpenUnitKnot_uniformOpenKnot (by decide) (by decide),
    hasStrictInternalMultBound_uniformOpenKnot (by decide) (by decide),
    by decide, by simp, by decide, by decide, by simp,
    fun d ↦ integral_primalBasisDiv_eq_zero hku hku d⟩
end Papers.arxiv_2607_08848
