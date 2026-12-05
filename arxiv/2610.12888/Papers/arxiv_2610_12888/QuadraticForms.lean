module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Sun, "Numerical Smoothness and Error
   Analysis for Evolution Equations", arXiv:2610.12888v1, https://arxiv.org/abs/2610.12888v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert
public import PaperLib.LinearAlgebra.QuadraticForm.CompactComparison
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots

/-!
# Spatial Smoothness Indicator, Jump Quadratic Form, and Polynomial Scaling

Formalization of Chapter 2, Sections 2.2–2.3 (spatial smoothness indicator, positive-definite
jump quadratic form `Q(D⁰, ..., Dᵖ)`, central-cell jump lower bound `(\ref{jpL})`, and `L¹`/`L²`
piecewise-polynomial coercivity scaling `C₁₂ᵖ`) of Tong Sun, *Numerical Smoothness and Error
Analysis for Evolution Equations* (`arXiv:2610.12888`).

## Main declarations

- `PiecewisePoly`, `evalPiecewisePoly`, `evalPiecewisePoly_eq_on_Ioo`, `midNode`,
  `rightDerivTrace`, `leftDerivTrace`, `derivJump`, `scaledDerivJump`, `cellIndicatorD`,
  `SpatialSmoothnessIndicator`, `spatialSmoothnessIndicator`,
  `IsNumericallyWp1InftySmooth`, `IsNumericallyHp1Smooth`, `IsNumericallyWp1OneSmooth`
- `jumpPoly`, `polyToLp`, `polySubspace`, `halfJumpFn`, `halfJumpLp`, `jumpProjResidual`,
  `jumpQuadForm`, `jumpQuadForm_le_split`, `jumpQuadForm_eq_min`, `jumpQuadForm_eq_iInf`,
  `jumpQuadForm_posDef`, `exists_pos_mul_sum_sq_le_jumpQuadForm`
- `centralCell_sq_le_integral`
- `exists_l1_l2_splitPoly_coercivity`, `mul_sqrt_h_le_l1_splitPoly`,
  `exists_l1_l2_splitPoly_coercivity_scaled`

## Source correspondence

- `chapter02.tex`, lines 123–171, 192–211, 239–260, and 285–292.

-/

namespace Papers.arxiv_2610_12888

public section
noncomputable section

open scoped Polynomial InnerProductSpace

/-! ### Uniform-Mesh Piecewise Polynomials and Midpoint Partition -/

/-- The space `P_h` of piecewise polynomials of degree at most `p` on an `N`-cell uniform
partition of `[a, b]`, represented by one element of `Polynomial.degreeLE ℝ p` per cell. -/
abbrev PiecewisePoly (p N : ℕ) : Type := Fin N → Polynomial.degreeLE ℝ p

/-- Evaluate a piecewise polynomial `uR : PiecewisePoly p N` at `x : ℝ` with respect to the
uniform partition `a = x_0, x_1, ..., x_N = b` (`1 ≤ N`). On each half-open cell `[x_i, x_{i+1})`
it agrees with `(uR i).1.eval x`; at the right endpoint `x_N` it agrees with `(uR ⟨N - 1, _⟩)`. -/
def evalPiecewisePoly (a b : ℝ) {p N : ℕ} (hN : 1 ≤ N)
    (uR : PiecewisePoly p N) (x : ℝ) : ℝ := by
  classical
  exact
    if h : ∃ i : Fin N,
        Real.uniformMeshNode a b N i.1 ≤ x ∧ x < Real.uniformMeshNode a b N (i.1 + 1) then
      (uR (Classical.choose h)).1.eval x
    else if x = Real.uniformMeshNode a b N N then
      (uR ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩).1.eval x
    else 0

private lemma uniformMesh_Ico_disjoint {a b : ℝ} {N : ℕ} {i j : Fin N} {x : ℝ}
    (hi : Real.uniformMeshNode a b N i.1 ≤ x ∧ x < Real.uniformMeshNode a b N (i.1 + 1))
    (hj : Real.uniformMeshNode a b N j.1 ≤ x ∧ x < Real.uniformMeshNode a b N (j.1 + 1)) :
    i = j := by
  have hord : ∀ {u v : Fin N}, u.1 < v.1 →
      Real.uniformMeshNode a b N u.1 ≤ x ∧ x < Real.uniformMeshNode a b N (u.1 + 1) →
      Real.uniformMeshNode a b N v.1 ≤ x ∧ x < Real.uniformMeshNode a b N (v.1 + 1) →
      False := by
    intro u v huv hu hv
    by_cases hab : a ≤ b
    · linarith [Real.uniformMeshNode_mono hab N (Nat.succ_le_of_lt huv), hu.2, hv.1]
    · have hstep : Real.uniformMeshStep a b N < 0 := by
        rw [Real.uniformMeshStep_def]
        exact div_neg_of_neg_of_pos (sub_neg.mpr (lt_of_not_ge hab))
          (Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le u.1) u.isLt))
      linarith [Real.uniformMeshNode_succ_sub a b N u.1, hu.1, hu.2]
  rcases Nat.lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact (hord hlt hi hj).elim
  · exact Fin.ext heq
  · exact (hord hgt hj hi).elim

/-- On each half-open cell `[x_i, x_{i+1})`, `evalPiecewisePoly a b hN uR x` equals
`(uR i).1.eval x`. -/
theorem evalPiecewisePoly_eq_on_Ico {a b : ℝ} {p N : ℕ} (hN : 1 ≤ N)
    (uR : PiecewisePoly p N) (i : Fin N) {x : ℝ}
    (hx : x ∈ Set.Ico (Real.uniformMeshNode a b N i.1) (Real.uniformMeshNode a b N (i.1 + 1))) :
    evalPiecewisePoly a b hN uR x = (uR i).1.eval x := by
  classical
  unfold evalPiecewisePoly
  have hex : ∃ j : Fin N,
      Real.uniformMeshNode a b N j.1 ≤ x ∧ x < Real.uniformMeshNode a b N (j.1 + 1) :=
    ⟨i, hx.1, hx.2⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  rw [uniformMesh_Ico_disjoint (Classical.choose_spec hex) ⟨hx.1, hx.2⟩]

/-- On each open cell `(x_i, x_{i+1})`, `evalPiecewisePoly a b hN uR x` equals
`(uR i).1.eval x`. -/
theorem evalPiecewisePoly_eq_on_Ioo {a b : ℝ} {p N : ℕ} (hN : 1 ≤ N)
    (uR : PiecewisePoly p N) (i : Fin N) {x : ℝ}
    (hx : x ∈ Set.Ioo (Real.uniformMeshNode a b N i.1) (Real.uniformMeshNode a b N (i.1 + 1))) :
    evalPiecewisePoly a b hN uR x = (uR i).1.eval x :=
  evalPiecewisePoly_eq_on_Ico hN uR i ⟨hx.1.le, hx.2⟩

/-- The dual-cell **midpoint node** `x_{i + 1/2} = (x_i + x_{i+1}) / 2` of a uniform mesh. -/
def midNode (a b : ℝ) (N i : ℕ) : ℝ :=
  (Real.uniformMeshNode a b N i + Real.uniformMeshNode a b N (i + 1)) / 2

/-- Definitional unfolding of `midNode`. -/
theorem midNode_def (a b : ℝ) (N i : ℕ) :
    midNode a b N i =
      (Real.uniformMeshNode a b N i + Real.uniformMeshNode a b N (i + 1)) / 2 := by
  unfold midNode; rfl

/-- Expressing `midNode a b N i` (`x_{i + 1/2}`) as `x_i + h / 2`. -/
theorem midNode_eq_add_half_step (a b : ℝ) (N i : ℕ) :
    midNode a b N i = Real.uniformMeshNode a b N i + Real.uniformMeshStep a b N / 2 := by
  rw [midNode_def]; linarith [Real.uniformMeshNode_succ_sub a b N i]

/-- Expressing `midNode a b N (i - 1)` (`x_{i - 1/2}`) as `x_i - h / 2` when `1 ≤ i`. -/
theorem midNode_pred_eq_sub_half_step (a b : ℝ) (N : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    midNode a b N (i - 1) =
      Real.uniformMeshNode a b N i - Real.uniformMeshStep a b N / 2 := by
  rw [midNode_eq_add_half_step]; linarith [Real.uniformMeshNode_sub_pred a b N hi]

/-- Adjacent midpoint nodes `x_{i + 1/2}` and `x_{i - 1/2}` are separated by one step `h`. -/
theorem midNode_sub_midNode_pred (a b : ℝ) (N : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    midNode a b N i - midNode a b N (i - 1) = Real.uniformMeshStep a b N := by
  rw [midNode_eq_add_half_step, midNode_pred_eq_sub_half_step a b N hi]; ring

/-- Strictly increasing order `x_i < x_{i + 1/2}` when `a < b` and `1 ≤ N`. -/
theorem uniformMeshNode_lt_midNode {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) (i : ℕ) :
    Real.uniformMeshNode a b N i < midNode a b N i := by
  rw [midNode_eq_add_half_step]; linarith [Real.uniformMeshStep_pos hab hN]

/-- Strictly increasing order `x_{i + 1/2} < x_{i+1}` when `a < b` and `1 ≤ N`. -/
theorem midNode_lt_uniformMeshNode_succ {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) (i : ℕ) :
    midNode a b N i < Real.uniformMeshNode a b N (i + 1) := by
  rw [midNode_eq_add_half_step]
  linarith [Real.uniformMeshNode_succ_sub a b N i, Real.uniformMeshStep_pos hab hN]

/-- Strictly increasing order `x_{i - 1/2} < x_i` when `a < b`, `1 ≤ N`, and `1 ≤ i`. -/
theorem midNode_pred_lt_uniformMeshNode {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {i : ℕ} (hi : 1 ≤ i) :
    midNode a b N (i - 1) < Real.uniformMeshNode a b N i := by
  simpa [Nat.sub_add_cancel hi] using midNode_lt_uniformMeshNode_succ hab hN (i - 1)

/-- Strictly increasing order `x_{i - 1} < x_{i - 1/2}` when `a < b` and `1 ≤ N`. -/
theorem uniformMeshNode_pred_lt_midNode_pred {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (i : ℕ) :
    Real.uniformMeshNode a b N (i - 1) < midNode a b N (i - 1) :=
  uniformMeshNode_lt_midNode hab hN (i - 1)

/-- Strict monotonicity of midpoint nodes `x_{i + 1/2} < x_{j + 1/2}` for `i < j`. -/
theorem midNode_strictMono {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {i j : ℕ} (hij : i < j) :
    midNode a b N i < midNode a b N j := by
  rw [midNode_eq_add_half_step, midNode_eq_add_half_step]
  linarith [Real.uniformMeshNode_strictMono hab hN hij]

/-- Monotonicity of midpoint nodes `x_{i + 1/2} ≤ x_{j + 1/2}` for `i ≤ j`. -/
theorem midNode_mono {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {i j : ℕ} (hij : i ≤ j) :
    midNode a b N i ≤ midNode a b N j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (midNode_strictMono hab hN hlt).le

/-- The first midpoint `x_{1/2}` lies strictly to the right of `a`. -/
theorem a_lt_midNode_zero {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) :
    a < midNode a b N 0 := by
  simpa [Real.uniformMeshNode_zero] using uniformMeshNode_lt_midNode hab hN 0

/-- The last midpoint `x_{N - 1/2}` lies strictly to the left of `b`. -/
theorem midNode_pred_lt_b {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) :
    midNode a b N (N - 1) < b := by
  have hlt := midNode_lt_uniformMeshNode_succ hab hN (N - 1)
  rwa [Nat.sub_add_cancel hN, Real.uniformMeshNode_self a b (by omega)] at hlt

/-- Every central dual cell `(x_{i - 1/2}, x_{i + 1/2})` (`i < N`) is contained in `(a, b)`. -/
theorem Ioo_midNode_subset_Ioo {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {i : ℕ} (hiN : i < N) :
    Set.Ioo (midNode a b N (i - 1)) (midNode a b N i) ⊆ Set.Ioo a b := by
  intro x hx
  have hleft : a < midNode a b N (i - 1) :=
    (a_lt_midNode_zero hab hN).trans_le (midNode_mono hab hN (Nat.zero_le (i - 1)))
  have hright : midNode a b N i < b :=
    (midNode_mono hab hN (by omega)).trans_lt (midNode_pred_lt_b hab hN)
  exact ⟨lt_trans hleft hx.1, lt_trans hx.2 hright⟩

/-- The open central dual cells `(x_{i - 1/2}, x_{i + 1/2})` for `1 ≤ i < N` are pairwise
disjoint. -/
theorem pairwiseDisjoint_Ioo_midNode {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) :
    (Finset.Ico 1 N : Set ℕ).PairwiseDisjoint
      fun i ↦ Set.Ioo (midNode a b N (i - 1)) (midNode a b N i) := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [hxi.2, hxj.1, midNode_mono hab hN (by omega : i ≤ j - 1)]
  · linarith [hxj.2, hxi.1, midNode_mono hab hN (by omega : j ≤ i - 1)]

/-- Left half-cell inclusion `(x_{i - 1/2}, x_i) ⊆ (x_{i - 1}, x_i)`. -/
theorem Ioo_midNode_left_subset_Ioo {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) (i : ℕ) :
    Set.Ioo (midNode a b N (i - 1)) (Real.uniformMeshNode a b N i) ⊆
      Set.Ioo (Real.uniformMeshNode a b N (i - 1)) (Real.uniformMeshNode a b N i) :=
  fun _ hx ↦ ⟨lt_trans (uniformMeshNode_pred_lt_midNode_pred hab hN i) hx.1, hx.2⟩

/-- Right half-cell inclusion `(x_i, x_{i + 1/2}) ⊆ (x_i, x_{i + 1})`. -/
theorem Ioo_midNode_right_subset_Ioo {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) (i : ℕ) :
    Set.Ioo (Real.uniformMeshNode a b N i) (midNode a b N i) ⊆
      Set.Ioo (Real.uniformMeshNode a b N i) (Real.uniformMeshNode a b N (i + 1)) :=
  fun _ hx ↦ ⟨hx.1, lt_trans hx.2 (midNode_lt_uniformMeshNode_succ hab hN i)⟩

/-- Split the integral over `(x_{i - 1/2}, x_{i + 1/2})` at the interior grid node `x_i`. -/
theorem integral_Ioo_midNode_split {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {i : ℕ} (hi1 : 1 ≤ i) {f : ℝ → ℝ}
    (hfL : MeasureTheory.IntegrableOn f
      (Set.Ioo (midNode a b N (i - 1)) (Real.uniformMeshNode a b N i)))
    (hfR : MeasureTheory.IntegrableOn f
      (Set.Ioo (Real.uniformMeshNode a b N i) (midNode a b N i))) :
    ∫ x in Set.Ioo (midNode a b N (i - 1)) (midNode a b N i), f x =
      (∫ x in Set.Ioo (midNode a b N (i - 1)) (Real.uniformMeshNode a b N i), f x) +
        (∫ x in Set.Ioo (Real.uniformMeshNode a b N i) (midNode a b N i), f x) := by
  have h1 := (midNode_pred_lt_uniformMeshNode hab hN hi1).le
  have h2 := (uniformMeshNode_lt_midNode hab hN i).le
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (h1.trans h2),
    ← intervalIntegral.integral_of_le h1, ← intervalIntegral.integral_of_le h2]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1).mpr
      (hfL.congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc.symm))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2).mpr
      (hfR.congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc.symm))).symm

/-- Lower bound of an integral of a nonnegative function on `(a, b)` by the sum of its integrals
over the central dual cells `(x_{i - 1/2}, x_{i + 1/2})` for `1 ≤ i < N`. -/
theorem sum_integral_Ioo_midNode_le_integral_Ioo {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {f : ℝ → ℝ} (hf : MeasureTheory.IntegrableOn f (Set.Ioo a b))
    (hf_nonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ f x) :
    ∑ i ∈ Finset.Ico 1 N,
        (∫ x in Set.Ioo (midNode a b N (i - 1)) (midNode a b N i), f x) ≤
      ∫ x in Set.Ioo a b, f x := by
  have hbi : ∫ x in ⋃ i ∈ Finset.Ico 1 N, Set.Ioo (midNode a b N (i - 1)) (midNode a b N i), f x =
      ∑ i ∈ Finset.Ico 1 N,
        ∫ x in Set.Ioo (midNode a b N (i - 1)) (midNode a b N i), f x :=
    MeasureTheory.integral_biUnion_finset (Finset.Ico 1 N) (fun _ _ ↦ measurableSet_Ioo)
      (pairwiseDisjoint_Ioo_midNode hab hN) fun i hi ↦
        hf.mono_set (Ioo_midNode_subset_Ioo hab hN (Finset.mem_Ico.mp hi).2)
  have hsub : (⋃ i ∈ Finset.Ico 1 N, Set.Ioo (midNode a b N (i - 1)) (midNode a b N i)) ⊆
      Set.Ioo a b :=
    Set.iUnion₂_subset fun i hi ↦ Ioo_midNode_subset_Ioo hab hN (Finset.mem_Ico.mp hi).2
  rw [← hbi]
  refine MeasureTheory.setIntegral_mono_set hf
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall hf_nonneg))
    (MeasureTheory.ae_subset.mpr ?_)
  rw [Set.sdiff_eq_empty.mpr hsub, MeasureTheory.measure_empty]

/-- Partition of `[a, b)` into the boundary half-cells `[a, x_{1/2})` and `[x_{N - 1/2}, b)`
together with the interior central dual cells `[x_{i - 1/2}, x_{i + 1/2})` for `1 ≤ i < N`. -/
theorem Ico_eq_Ico_midNode_biUnion {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) :
    Set.Ico a b =
      Set.Ico a (midNode a b N 0) ∪
        (⋃ i ∈ Finset.Ico 1 N, Set.Ico (midNode a b N (i - 1)) (midNode a b N i)) ∪
        Set.Ico (midNode a b N (N - 1)) b := by
  ext x
  simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_Ico, Set.mem_Ico]
  constructor
  · rintro ⟨hax, hxb⟩
    by_cases h0 : x < midNode a b N 0
    · exact Or.inl (Or.inl ⟨hax, h0⟩)
    · by_cases hlast : midNode a b N (N - 1) ≤ x
      · exact Or.inr ⟨hlast, hxb⟩
      · refine Or.inl (Or.inr ?_)
        push Not at h0 hlast
        have hex : ∃ i, 1 ≤ i ∧ i < N ∧ x < midNode a b N i := by
          refine ⟨N - 1, ?_, Nat.sub_lt hN zero_lt_one, hlast⟩
          by_contra! hlt
          have hN1 : N = 1 := by omega
          subst hN1; simp only [Nat.sub_self] at hlast; linarith
        classical
        let i := Nat.find hex
        have hispec := Nat.find_spec hex
        refine ⟨i, ⟨hispec.1, hispec.2.1⟩, ?_, hispec.2.2⟩
        by_cases hi1 : i = 1
        · simpa [hi1] using h0
        · have hprev := Nat.find_min hex (Nat.sub_lt hispec.1 zero_lt_one)
          by_contra! hlt
          exact hprev ⟨by omega, by omega, hlt⟩
  · rintro ((⟨hax, hx0⟩ | ⟨i, ⟨hi1, hiN⟩, hx1, hx2⟩) | ⟨hxN, hxb⟩)
    · exact ⟨hax, lt_trans hx0
        ((midNode_mono hab hN (Nat.zero_le (N - 1))).trans_lt (midNode_pred_lt_b hab hN))⟩
    · exact ⟨(a_lt_midNode_zero hab hN).le.trans
        ((midNode_mono hab hN (Nat.zero_le (i - 1))).trans hx1),
        lt_trans hx2 ((midNode_mono hab hN (by omega)).trans_lt (midNode_pred_lt_b hab hN))⟩
    · exact ⟨(a_lt_midNode_zero hab hN).le.trans
        ((midNode_mono hab hN (Nat.zero_le (N - 1))).trans hxN), hxb⟩

/-! ### Spatial Smoothness Indicator `Sᵖ = (ℳ, 𝒟)` -/

/-- Right-hand `k`-th derivative trace `M_i^k = (d^k / dx^k) u^R(x_i^+)` at cell `i : Fin N`. -/
def rightDerivTrace (a b : ℝ) {p N : ℕ} (uR : PiecewisePoly p N) (i : Fin N) (k : ℕ) : ℝ :=
  ((Polynomial.derivative^[k]) (uR i).1).eval (Real.uniformMeshNode a b N i.1)

/-- Definitional unfolding of `rightDerivTrace`. -/
theorem rightDerivTrace_def (a b : ℝ) {p N : ℕ} (uR : PiecewisePoly p N) (i : Fin N) (k : ℕ) :
    rightDerivTrace a b uR i k =
      ((Polynomial.derivative^[k]) (uR i).1).eval (Real.uniformMeshNode a b N i.1) := by
  unfold rightDerivTrace; rfl

/-- Left-hand `k`-th derivative trace `L_i^k = (d^k / dx^k) u^R(x_i^-)` at an interior grid node
`i < N` (for `1 ≤ i`, the cell index is `i - 1`). -/
def leftDerivTrace (a b : ℝ) {p N : ℕ} (uR : PiecewisePoly p N)
    (i : ℕ) (hiN : i < N) (k : ℕ) : ℝ :=
  ((Polynomial.derivative^[k]) (uR ⟨i - 1, Nat.lt_of_le_of_lt (Nat.sub_le i 1) hiN⟩).1).eval
    (Real.uniformMeshNode a b N i)

/-- Definitional unfolding of `leftDerivTrace`. -/
theorem leftDerivTrace_def (a b : ℝ) {p N : ℕ} (uR : PiecewisePoly p N)
    (i : ℕ) (hiN : i < N) (k : ℕ) :
    leftDerivTrace a b uR i hiN k =
      ((Polynomial.derivative^[k])
        (uR ⟨i - 1, Nat.lt_of_le_of_lt (Nat.sub_le i 1) hiN⟩).1).eval
        (Real.uniformMeshNode a b N i) := by
  unfold leftDerivTrace; rfl

/-- Unscaled `k`-th derivative jump `J_i^k = M_i^k - L_i^k` across an interior grid node
`i < N` (for `1 ≤ i`). -/
def derivJump (a b : ℝ) {p N : ℕ} (uR : PiecewisePoly p N)
    (i : ℕ) (hiN : i < N) (k : ℕ) : ℝ :=
  rightDerivTrace a b uR ⟨i, hiN⟩ k - leftDerivTrace a b uR i hiN k

/-- Definitional unfolding of `derivJump`. -/
theorem derivJump_def (a b : ℝ) {p N : ℕ} (uR : PiecewisePoly p N)
    (i : ℕ) (hiN : i < N) (k : ℕ) :
    derivJump a b uR i hiN k =
      rightDerivTrace a b uR ⟨i, hiN⟩ k - leftDerivTrace a b uR i hiN k := by
  unfold derivJump; rfl

/-- Scaled `k`-th derivative jump `D_i^k = J_i^k / h^{p + 1 - k}` across an interior grid node
`i < N` (for `1 ≤ i`). -/
def scaledDerivJump (a b : ℝ) {p N : ℕ} (uR : PiecewisePoly p N)
    (i : ℕ) (hiN : i < N) (k : ℕ) : ℝ :=
  derivJump a b uR i hiN k / (Real.uniformMeshStep a b N) ^ (p + 1 - k)

/-- Definitional unfolding of `scaledDerivJump`. -/
theorem scaledDerivJump_def (a b : ℝ) {p N : ℕ} (uR : PiecewisePoly p N)
    (i : ℕ) (hiN : i < N) (k : ℕ) :
    scaledDerivJump a b uR i hiN k =
      derivJump a b uR i hiN k / (Real.uniformMeshStep a b N) ^ (p + 1 - k) := by
  unfold scaledDerivJump; rfl

/-- The vector `D_i = (D_i^0, ..., D_i^p)` of scaled derivative jumps at interior node `x_i`. -/
def cellIndicatorD (a b : ℝ) {p N : ℕ} (uR : PiecewisePoly p N)
    (i : ℕ) (hiN : i < N) : Fin (p + 1) → ℝ :=
  fun k ↦ scaledDerivJump a b uR i hiN k.1

/-- Coordinate evaluation of `cellIndicatorD`. -/
@[simp]
theorem cellIndicatorD_apply (a b : ℝ) {p N : ℕ} (uR : PiecewisePoly p N)
    (i : ℕ) (hiN : i < N) (k : Fin (p + 1)) :
    cellIndicatorD a b uR i hiN k = scaledDerivJump a b uR i hiN k.1 := by
  unfold cellIndicatorD; rfl

/-- The **spatial smoothness indicator** `S^p = (ℳ, 𝒟)` for a degree-`p` piecewise polynomial on
an `N`-cell partition, storing `M_i^k` (`0 ≤ i < N`) and `D_i^k` (`1 ≤ i < N`, indexed by
`j : Fin (N - 1)` corresponding to `i = j + 1`). -/
structure SpatialSmoothnessIndicator (p N : ℕ) where
  /-- Right-hand derivative traces `M_i^k` at `x_i^+` for `0 ≤ i < N` and `0 ≤ k ≤ p`. -/
  M : Fin N → Fin (p + 1) → ℝ
  /-- Scaled derivative jumps `D_i^k` at interior node `x_{j + 1}` for `0 ≤ j < N - 1`. -/
  D : Fin (N - 1) → Fin (p + 1) → ℝ

/-- Construct the spatial smoothness indicator `S^p = (ℳ, 𝒟)` of `uR : PiecewisePoly p N`. -/
def spatialSmoothnessIndicator (a b : ℝ) {p N : ℕ}
    (uR : PiecewisePoly p N) : SpatialSmoothnessIndicator p N where
  M i k := rightDerivTrace a b uR i k.1
  D j k := cellIndicatorD a b uR (j.1 + 1) (by omega) k

/-- Evaluation of the `M` field of `spatialSmoothnessIndicator`. -/
@[simp]
theorem spatialSmoothnessIndicator_M (a b : ℝ) {p N : ℕ}
    (uR : PiecewisePoly p N) (i : Fin N) (k : Fin (p + 1)) :
    (spatialSmoothnessIndicator a b uR).M i k = rightDerivTrace a b uR i k.1 := by
  unfold spatialSmoothnessIndicator; rfl

/-- Evaluation of the `D` field of `spatialSmoothnessIndicator`. -/
@[simp]
theorem spatialSmoothnessIndicator_D (a b : ℝ) {p N : ℕ}
    (uR : PiecewisePoly p N) (j : Fin (N - 1)) (k : Fin (p + 1)) :
    (spatialSmoothnessIndicator a b uR).D j k =
      cellIndicatorD a b uR (j.1 + 1) (by omega) k := by
  unfold spatialSmoothnessIndicator; rfl

/-- A piecewise polynomial `uR` is **numerically `W^{p+1}_∞`-smooth** if there exists a constant
`M_∞` bounding all components `|M_i^k|` and `|D_i^k|` of `S^p`. -/
def IsNumericallyWp1InftySmooth (a b : ℝ) {p N : ℕ} (uR : PiecewisePoly p N) : Prop :=
  ∃ M_infty : ℝ,
    (∀ i : Fin N, ∀ k : Fin (p + 1), |(spatialSmoothnessIndicator a b uR).M i k| ≤ M_infty) ∧
    (∀ j : Fin (N - 1), ∀ k : Fin (p + 1), |(spatialSmoothnessIndicator a b uR).D j k| ≤ M_infty)

/-- Definitional unfolding of `IsNumericallyWp1InftySmooth`. -/
theorem isNumericallyWp1InftySmooth_def (a b : ℝ) {p N : ℕ} (uR : PiecewisePoly p N) :
    IsNumericallyWp1InftySmooth a b uR ↔
      ∃ M_infty : ℝ,
        (∀ i : Fin N, ∀ k : Fin (p + 1), |(spatialSmoothnessIndicator a b uR).M i k| ≤ M_infty) ∧
        (∀ j : Fin (N - 1), ∀ k : Fin (p + 1),
          |(spatialSmoothnessIndicator a b uR).D j k| ≤ M_infty) := by
  unfold IsNumericallyWp1InftySmooth; exact Iff.rfl

/-- A piecewise polynomial `uR` is **numerically `H^{p+1}`-smooth** if there exists `M_2` such
that `∑_{i=1}^{N-1} h ∑_{k=0}^p (D_i^k)^2 ≤ M_2^2`. -/
def IsNumericallyHp1Smooth (a b : ℝ) {p N : ℕ} (uR : PiecewisePoly p N) : Prop :=
  ∃ M_2 : ℝ,
    ∑ j : Fin (N - 1),
        Real.uniformMeshStep a b N *
          ∑ k : Fin (p + 1), ((spatialSmoothnessIndicator a b uR).D j k) ^ 2 ≤
      M_2 ^ 2

/-- Definitional unfolding of `IsNumericallyHp1Smooth`. -/
theorem isNumericallyHp1Smooth_def (a b : ℝ) {p N : ℕ} (uR : PiecewisePoly p N) :
    IsNumericallyHp1Smooth a b uR ↔
      ∃ M_2 : ℝ,
        ∑ j : Fin (N - 1),
            Real.uniformMeshStep a b N *
              ∑ k : Fin (p + 1), ((spatialSmoothnessIndicator a b uR).D j k) ^ 2 ≤
          M_2 ^ 2 := by
  unfold IsNumericallyHp1Smooth; exact Iff.rfl

/-- A piecewise polynomial `uR` is **numerically `W^{p+1}_1`-smooth** if there exists `M_1` such
that `∑_{i=1}^{N-1} h ∑_{k=0}^p |D_i^k| ≤ M_1`. -/
def IsNumericallyWp1OneSmooth (a b : ℝ) {p N : ℕ} (uR : PiecewisePoly p N) : Prop :=
  ∃ M_1 : ℝ,
    ∑ j : Fin (N - 1),
        Real.uniformMeshStep a b N *
          ∑ k : Fin (p + 1), |(spatialSmoothnessIndicator a b uR).D j k| ≤
      M_1

/-- Definitional unfolding of `IsNumericallyWp1OneSmooth`. -/
theorem isNumericallyWp1OneSmooth_def (a b : ℝ) {p N : ℕ} (uR : PiecewisePoly p N) :
    IsNumericallyWp1OneSmooth a b uR ↔
      ∃ M_1 : ℝ,
        ∑ j : Fin (N - 1),
            Real.uniformMeshStep a b N *
              ∑ k : Fin (p + 1), |(spatialSmoothnessIndicator a b uR).D j k| ≤
          M_1 := by
  unfold IsNumericallyWp1OneSmooth; exact Iff.rfl

/-! ### Positive-Definite Jump Quadratic Form `Q(D⁰, ..., Dᵖ)` -/

/-- Canonical linear equivalence identifying coefficient tuples `Fin (p + 1) → ℝ` with
`Polynomial.degreeLE ℝ p`. -/
def coeffToDegLE (p : ℕ) : (Fin (p + 1) → ℝ) ≃ₗ[ℝ] Polynomial.degreeLE ℝ p where
  toFun c :=
    ⟨∑ k : Fin (p + 1), c k • Polynomial.X ^ k.1, by
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
      rw [Polynomial.mem_degreeLE]
      exact (Polynomial.degree_X_pow_le k.1).trans
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2))⟩
  map_add' c₁ c₂ := by ext j; simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by ext j; simp [Finset.smul_sum, smul_smul]
  invFun q k := q.1.coeff k.1
  left_inv c := by
    ext j
    dsimp only
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [(Fin.val_ne_of_ne hkj).symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  right_inv q := by
    ext j
    dsimp only
    have hdeg : q.1.natDegree < p + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp q.2))
    conv_rhs => rw [Polynomial.as_sum_range' q.1 (p + 1) hdeg]
    rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : k.1 = j
    · subst h; simp
    · simp [Polynomial.coeff_monomial, Ne.symm h]

/-- Coefficient extraction for `coeffToDegLE`. -/
@[simp]
theorem coeffToDegLE_apply (p : ℕ) (c : Fin (p + 1) → ℝ) :
    (coeffToDegLE p c).1 = ∑ k : Fin (p + 1), c k • Polynomial.X ^ k.1 := by
  unfold coeffToDegLE; rfl

scoped instance instFiniteDimensionalDegLE (p : ℕ) :
    FiniteDimensional ℝ (Polynomial.degreeLE ℝ p) :=
  (coeffToDegLE p).finiteDimensional

private lemma poly_continuous (P : ℝ[X]) : Continuous fun x : ℝ ↦ P.eval x := by
  induction P using Polynomial.induction_on with
  | C a => simpa using (continuous_const : Continuous fun _ : ℝ ↦ a)
  | add p q hp hq =>
    have hadd : Continuous fun x : ℝ ↦ p.eval x + q.eval x := hp.add hq
    simpa [Polynomial.eval_add] using hadd
  | monomial n a _ =>
    have h1 : Continuous fun x : ℝ ↦ a * x ^ (n + 1) :=
      continuous_const.mul (continuous_pow (n + 1))
    simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X] using h1

private lemma memLp_bounded_on_Ioo {f : ℝ → ℝ}
    (hf_meas : MeasureTheory.AEStronglyMeasurable f
      (MeasureTheory.volume.restrict (Set.Ioo (-1 / 2 : ℝ) (1 / 2))))
    (hf_bdd : ∃ C : ℝ, ∀ ξ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), |f ξ| ≤ C) :
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) := by
  obtain ⟨C, hC⟩ := hf_bdd
  refine MeasureTheory.memLp_of_bounded (a := -C) (b := C) ?_ hf_meas 2
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
  exact Filter.Eventually.of_forall fun ξ hξ ↦ abs_le.mp (hC ξ hξ)

private lemma continuous_memLp_on_Ioo {f : ℝ → ℝ} (hf : Continuous f) :
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) := by
  refine memLp_bounded_on_Ioo hf.aestronglyMeasurable ?_
  have hK : IsCompact (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun ξ hξ ↦ by simpa [Real.norm_eq_abs] using hC ξ (Set.Ioo_subset_Icc_self hξ)⟩

private lemma continuous_integrableOn_Ioo {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    MeasureTheory.IntegrableOn f (Set.Ioo a b) :=
  hf.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private def compAffineDegLE {p : ℕ} (q : Polynomial.degreeLE ℝ p) (h x₀ : ℝ) :
    Polynomial.degreeLE ℝ p :=
  ⟨q.1.comp (Polynomial.C h * Polynomial.X + Polynomial.C x₀), by
    rw [Polynomial.mem_degreeLE]
    refine Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr ?_)
    have hlin : (Polynomial.C h * Polynomial.X + Polynomial.C x₀).natDegree ≤ 1 :=
      Polynomial.natDegree_le_of_degree_le
        ((Polynomial.degree_add_le _ _).trans
          (max_le (Polynomial.degree_C_mul_X_le h) (Polynomial.degree_C_le.trans (by simp))))
    calc
      (q.1.comp (Polynomial.C h * Polynomial.X + Polynomial.C x₀)).natDegree
          ≤ q.1.natDegree * (Polynomial.C h * Polynomial.X + Polynomial.C x₀).natDegree :=
        Polynomial.natDegree_comp_le
      _ ≤ q.1.natDegree * 1 := Nat.mul_le_mul_left _ hlin
      _ = q.1.natDegree := mul_one _
      _ ≤ p := Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp q.2)⟩

private lemma compAffineDegLE_eval {p : ℕ} (q : Polynomial.degreeLE ℝ p) (h x₀ ξ : ℝ) :
    (compAffineDegLE q h x₀).1.eval ξ = q.1.eval (x₀ + h * ξ) := by
  simp [compAffineDegLE, Polynomial.eval_comp, add_comm]

/-- The jump polynomial `(1 / 2) ∑_{k=0}^p (D k / k!) ξ^k`. -/
def jumpPoly (p : ℕ) (D : Fin (p + 1) → ℝ) : ℝ[X] :=
  (1 / 2 : ℝ) • ∑ k : Fin (p + 1), (D k / (k.1.factorial : ℝ)) • Polynomial.X ^ k.1

/-- Definitional unfolding of `jumpPoly`. -/
theorem jumpPoly_def (p : ℕ) (D : Fin (p + 1) → ℝ) :
    jumpPoly p D =
      (1 / 2 : ℝ) • ∑ k : Fin (p + 1), (D k / (k.1.factorial : ℝ)) • Polynomial.X ^ k.1 := by
  unfold jumpPoly; rfl

/-- Additivity of `jumpPoly` in `D`. -/
theorem jumpPoly_add (p : ℕ) (D₁ D₂ : Fin (p + 1) → ℝ) :
    jumpPoly p (D₁ + D₂) = jumpPoly p D₁ + jumpPoly p D₂ := by
  simp only [jumpPoly_def, Pi.add_apply, add_div, add_smul, Finset.sum_add_distrib, smul_add]

/-- Homogeneity of `jumpPoly` in `D`. -/
theorem jumpPoly_smul (p : ℕ) (c : ℝ) (D : Fin (p + 1) → ℝ) :
    jumpPoly p (c • D) = c • jumpPoly p D := by
  simp only [jumpPoly_def, Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← smul_smul,
    ← Finset.smul_sum]
  rw [smul_comm]

/-- Pointwise evaluation of `jumpPoly`. -/
@[simp]
theorem jumpPoly_eval (p : ℕ) (D : Fin (p + 1) → ℝ) (ξ : ℝ) :
    (jumpPoly p D).eval ξ =
      (1 / 2 : ℝ) * ∑ k : Fin (p + 1), (D k / (k.1.factorial : ℝ)) * ξ ^ k.1 := by
  simp [jumpPoly_def, Polynomial.eval_smul, Polynomial.eval_finsetSum]

/-- Coefficient formula for `jumpPoly` at `j : Fin (p + 1)`. -/
@[simp]
theorem jumpPoly_coeff (p : ℕ) (D : Fin (p + 1) → ℝ) (j : Fin (p + 1)) :
    (jumpPoly p D).coeff j.1 = (1 / 2 : ℝ) * (D j / (j.1.factorial : ℝ)) := by
  rw [jumpPoly_def, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [(Fin.val_ne_of_ne hkj).symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Embedding of `Polynomial.degreeLE ℝ p` into `L²(-1/2, 1/2)`. -/
def polyToLp (p : ℕ) :
    Polynomial.degreeLE ℝ p →ₗ[ℝ]
      MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) where
  toFun q :=
    MeasureTheory.MemLp.toLp (fun ξ ↦ q.1.eval ξ) (continuous_memLp_on_Ioo (poly_continuous q.1))
  map_add' q₁ q₂ := by
    refine MeasureTheory.Lp.ext ?_
    have h1 :=
      MeasureTheory.MemLp.coeFn_toLp (continuous_memLp_on_Ioo (poly_continuous (q₁ + q₂).1))
    have h2 := MeasureTheory.MemLp.coeFn_toLp (continuous_memLp_on_Ioo (poly_continuous q₁.1))
    have h3 := MeasureTheory.MemLp.coeFn_toLp (continuous_memLp_on_Ioo (poly_continuous q₂.1))
    have hadd := MeasureTheory.Lp.coeFn_add
      (MeasureTheory.MemLp.toLp _ (continuous_memLp_on_Ioo (poly_continuous q₁.1)))
      (MeasureTheory.MemLp.toLp _ (continuous_memLp_on_Ioo (poly_continuous q₂.1)))
    filter_upwards [h1, h2, h3, hadd] with ξ hξ1 hξ2 hξ3 hξadd
    simp only [Pi.add_apply] at hξadd
    rw [hξ1, hξadd, hξ2, hξ3]; simp
  map_smul' c q := by
    refine MeasureTheory.Lp.ext ?_
    have h1 :=
      MeasureTheory.MemLp.coeFn_toLp (continuous_memLp_on_Ioo (poly_continuous (c • q).1))
    have h2 := MeasureTheory.MemLp.coeFn_toLp (continuous_memLp_on_Ioo (poly_continuous q.1))
    have hsm := MeasureTheory.Lp.coeFn_smul c
      (MeasureTheory.MemLp.toLp _ (continuous_memLp_on_Ioo (poly_continuous q.1)))
    filter_upwards [h1, h2, hsm] with ξ hξ1 hξ2 hξsm
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hξsm ⊢
    rw [hξ1, hξsm, hξ2]; simp [Polynomial.eval_smul]

/-- Almost-everywhere representative of `polyToLp p q` on `(-1/2, 1/2)`. -/
theorem polyToLp_coeFn_ae (p : ℕ) (q : Polynomial.degreeLE ℝ p) :
    (polyToLp p q : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (-1 / 2 : ℝ) (1 / 2))]
      fun ξ ↦ q.1.eval ξ :=
  MeasureTheory.MemLp.coeFn_toLp (continuous_memLp_on_Ioo (poly_continuous q.1))

/-- The finite-dimensional subspace of `L²(-1/2, 1/2)` spanned by polynomials of degree `≤ p`. -/
def polySubspace (p : ℕ) :
    Submodule ℝ
      (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (-1 / 2 : ℝ) (1 / 2)))) :=
  LinearMap.range (polyToLp p)

scoped instance instFiniteDimensionalPolySubspace (p : ℕ) :
    FiniteDimensional ℝ (polySubspace p) :=
  LinearMap.finiteDimensional_range (polyToLp p)

/-- The piecewise polynomial function on `ℝ` equal to `-jumpPoly p D` for `ξ < 0` and
`+jumpPoly p D` for `ξ ≥ 0`. -/
def halfJumpFn (p : ℕ) (D : Fin (p + 1) → ℝ) (ξ : ℝ) : ℝ :=
  if ξ < 0 then -(jumpPoly p D).eval ξ else (jumpPoly p D).eval ξ

/-- Definitional unfolding of `halfJumpFn`. -/
theorem halfJumpFn_def (p : ℕ) (D : Fin (p + 1) → ℝ) (ξ : ℝ) :
    halfJumpFn p D ξ = if ξ < 0 then -(jumpPoly p D).eval ξ else (jumpPoly p D).eval ξ := by
  unfold halfJumpFn; rfl

private lemma halfJumpFn_add (p : ℕ) (D₁ D₂ : Fin (p + 1) → ℝ) :
    halfJumpFn p (D₁ + D₂) = halfJumpFn p D₁ + halfJumpFn p D₂ := by
  ext ξ; simp only [halfJumpFn_def, Pi.add_apply, jumpPoly_add, Polynomial.eval_add]
  split_ifs <;> ring

private lemma halfJumpFn_smul (p : ℕ) (c : ℝ) (D : Fin (p + 1) → ℝ) :
    halfJumpFn p (c • D) = c • halfJumpFn p D := by
  ext ξ
  simp only [halfJumpFn_def, Pi.smul_apply, smul_eq_mul, jumpPoly_smul, Polynomial.eval_smul]
  split_ifs <;> ring

private lemma halfJumpFn_memLp (p : ℕ) (D : Fin (p + 1) → ℝ) :
    MeasureTheory.MemLp (halfJumpFn p D) 2
      (MeasureTheory.volume.restrict (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) := by
  have hcont := poly_continuous (jumpPoly p D)
  have hmeas : Measurable (halfJumpFn p D) :=
    Measurable.ite measurableSet_Iio hcont.measurable.neg hcont.measurable
  refine memLp_bounded_on_Ioo hmeas.aestronglyMeasurable ?_
  have hK : IsCompact (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨C, fun ξ hξ ↦ ?_⟩
  have hle := hC ξ (Set.Ioo_subset_Icc_self hξ)
  rw [Real.norm_eq_abs] at hle
  rw [halfJumpFn_def]
  split_ifs
  · simpa [abs_neg] using hle
  · exact hle

/-- The linear map embedding `D : Fin (p + 1) → ℝ` as the piecewise polynomial `halfJumpFn p D`
in `L²(-1/2, 1/2)`. -/
def halfJumpLp (p : ℕ) :
    (Fin (p + 1) → ℝ) →ₗ[ℝ]
      MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) where
  toFun D := MeasureTheory.MemLp.toLp (halfJumpFn p D) (halfJumpFn_memLp p D)
  map_add' D₁ D₂ := by
    refine MeasureTheory.Lp.ext ?_
    have h1 := MeasureTheory.MemLp.coeFn_toLp (halfJumpFn_memLp p (D₁ + D₂))
    have h2 := MeasureTheory.MemLp.coeFn_toLp (halfJumpFn_memLp p D₁)
    have h3 := MeasureTheory.MemLp.coeFn_toLp (halfJumpFn_memLp p D₂)
    have hadd := MeasureTheory.Lp.coeFn_add
      (MeasureTheory.MemLp.toLp _ (halfJumpFn_memLp p D₁))
      (MeasureTheory.MemLp.toLp _ (halfJumpFn_memLp p D₂))
    filter_upwards [h1, h2, h3, hadd] with ξ hξ1 hξ2 hξ3 hξadd
    simp only [Pi.add_apply] at hξadd
    rw [hξ1, hξadd, hξ2, hξ3, halfJumpFn_add]; rfl
  map_smul' c D := by
    refine MeasureTheory.Lp.ext ?_
    have h1 := MeasureTheory.MemLp.coeFn_toLp (halfJumpFn_memLp p (c • D))
    have h2 := MeasureTheory.MemLp.coeFn_toLp (halfJumpFn_memLp p D)
    have hsm := MeasureTheory.Lp.coeFn_smul c
      (MeasureTheory.MemLp.toLp _ (halfJumpFn_memLp p D))
    filter_upwards [h1, h2, hsm] with ξ hξ1 hξ2 hξsm
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hξsm ⊢
    rw [hξ1, hξsm, hξ2, halfJumpFn_smul]; rfl

/-- Almost-everywhere representative of `halfJumpLp p D` on `(-1/2, 1/2)`. -/
theorem halfJumpLp_coeFn_ae (p : ℕ) (D : Fin (p + 1) → ℝ) :
    (halfJumpLp p D : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (-1 / 2 : ℝ) (1 / 2))]
      halfJumpFn p D :=
  MeasureTheory.MemLp.coeFn_toLp (halfJumpFn_memLp p D)

/-- Orthogonal projection residual of `halfJumpLp p D` onto `polySubspace p`
in `L²(-1/2, 1/2)`. -/
def jumpProjResidual (p : ℕ) :
    (Fin (p + 1) → ℝ) →ₗ[ℝ]
      MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) :=
  (LinearMap.id - (polySubspace p).starProjection.toLinearMap).comp (halfJumpLp p)

/-- Evaluation formula for `jumpProjResidual`. -/
@[simp]
theorem jumpProjResidual_apply (p : ℕ) (D : Fin (p + 1) → ℝ) :
    jumpProjResidual p D =
      halfJumpLp p D - (polySubspace p).starProjection (halfJumpLp p D) := by
  unfold jumpProjResidual; rfl

/-- The positive-definite quadratic form `Q(D⁰, ..., Dᵖ)` of Chapter 2, Section 2.3, defined via
the squared `L²(-1/2, 1/2)` norm of the orthogonal projection residual onto `polySubspace p`. -/
def jumpQuadForm (p : ℕ) : QuadraticForm ℝ (Fin (p + 1) → ℝ) :=
  let B : LinearMap.BilinForm ℝ (Fin (p + 1) → ℝ) :=
    { toFun := fun D₁ ↦
        { toFun := fun D₂ ↦ ⟪jumpProjResidual p D₁, jumpProjResidual p D₂⟫_ℝ
          map_add' := fun D₂ D₃ ↦ by rw [map_add, inner_add_right]
          map_smul' := fun c D₂ ↦ by
            rw [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun D₁ D₂ ↦ by ext D₃; simp [map_add, inner_add_left]
      map_smul' := fun c D₁ ↦ by ext D₃; simp [map_smul, inner_smul_left] }
  B.toQuadraticMap

/-- Evaluation formula `jumpQuadForm p D = ‖jumpProjResidual p D‖ ^ 2`. -/
@[simp]
theorem jumpQuadForm_apply (p : ℕ) (D : Fin (p + 1) → ℝ) :
    jumpQuadForm p D = ‖jumpProjResidual p D‖ ^ 2 := by
  simp only [jumpQuadForm, LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact real_inner_self_eq_norm_sq _

/-- Exact split-interval formula for `‖halfJumpLp p D - polyToLp p vHat‖ ^ 2`. -/
theorem norm_sq_halfJumpLp_sub_polyToLp (p : ℕ) (D : Fin (p + 1) → ℝ)
    (vHat : Polynomial.degreeLE ℝ p) :
    ‖halfJumpLp p D - polyToLp p vHat‖ ^ 2 =
      (∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, (vHat.1.eval ξ + (jumpPoly p D).eval ξ) ^ 2) +
        (∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), (vHat.1.eval ξ - (jumpPoly p D).eval ξ) ^ 2) := by
  let μ := MeasureTheory.volume.restrict (Set.Ioo (-1 / 2 : ℝ) (1 / 2))
  let diff := halfJumpLp p D - polyToLp p vHat
  have hinner : ‖diff‖ ^ 2 = ∫ ξ, (diff ξ) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hae : (fun ξ ↦ (diff ξ) ^ 2) =ᵐ[μ] fun ξ ↦ (vHat.1.eval ξ - halfJumpFn p D ξ) ^ 2 := by
    filter_upwards [MeasureTheory.Lp.coeFn_sub (halfJumpLp p D) (polyToLp p vHat),
      halfJumpLp_coeFn_ae p D, polyToLp_coeFn_ae p vHat] with ξ hξ1 hξ2 hξ3
    simp only [diff, Pi.sub_apply] at hξ1 ⊢
    rw [hξ1, hξ2, hξ3]; ring
  rw [hinner, MeasureTheory.integral_congr_ae hae]
  have hset_ae : Set.Ioo (-1 / 2 : ℝ) (1 / 2) =ᵐ[MeasureTheory.volume]
      Set.Ioo (-1 / 2 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) (1 / 2) := by
    have hsub : Set.Ioo (-1 / 2 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) (1 / 2) ⊆
        Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
      rintro ξ (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, lt_trans h2 (by norm_num)⟩
      · exact ⟨lt_trans (by norm_num) h1, h2⟩
    have hdiff : Set.Ioo (-1 / 2 : ℝ) (1 / 2) \
        (Set.Ioo (-1 / 2 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) (1 / 2)) ⊆ ({(0 : ℝ)} : Set ℝ) := by
      intro ξ ⟨hξ, hnot⟩
      rw [Set.mem_singleton_iff]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot (Or.inl ⟨hξ.1, hlt⟩)
      · exact hnot (Or.inr ⟨hgt, hξ.2⟩)
    rw [MeasureTheory.ae_eq_set]
    exact ⟨MeasureTheory.measure_mono_null hdiff (MeasureTheory.measure_singleton (0 : ℝ)),
      by rw [Set.sdiff_eq_empty.mpr hsub, MeasureTheory.measure_empty]⟩
  have hIntL : MeasureTheory.IntegrableOn (fun ξ ↦ (vHat.1.eval ξ - halfJumpFn p D ξ) ^ 2)
      (Set.Ioo (-1 / 2 : ℝ) 0) :=
    (continuous_integrableOn_Ioo
      (((poly_continuous vHat.1).add (poly_continuous (jumpPoly p D))).pow 2)
      (-1 / 2) 0).congr_fun (fun ξ hξ ↦ by simp [halfJumpFn_def, hξ.2]) measurableSet_Ioo
  have hIntR : MeasureTheory.IntegrableOn (fun ξ ↦ (vHat.1.eval ξ - halfJumpFn p D ξ) ^ 2)
      (Set.Ioo (0 : ℝ) (1 / 2)) :=
    (continuous_integrableOn_Ioo
      (((poly_continuous vHat.1).sub (poly_continuous (jumpPoly p D))).pow 2)
      0 (1 / 2)).congr_fun (fun ξ hξ ↦ by simp [halfJumpFn_def, not_lt.mpr hξ.1.le])
      measurableSet_Ioo
  have hdisj : Disjoint (Set.Ioo (-1 / 2 : ℝ) 0) (Set.Ioo (0 : ℝ) (1 / 2)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  rw [MeasureTheory.setIntegral_congr_set hset_ae,
    MeasureTheory.setIntegral_union hdisj measurableSet_Ioo hIntL hIntR]
  congr 1
  · exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ by
      simp [halfJumpFn_def, hξ.2, sub_neg_eq_add]
  · exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ by
      simp [halfJumpFn_def, not_lt.mpr hξ.1.le]

/-- Upper bound for `jumpQuadForm p D` by the split `L²` objective evaluated at any polynomial
`vHat ∈ Polynomial.degreeLE ℝ p`. -/
theorem jumpQuadForm_le_split (p : ℕ) (D : Fin (p + 1) → ℝ)
    (vHat : Polynomial.degreeLE ℝ p) :
    jumpQuadForm p D ≤
      (∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, (vHat.1.eval ξ + (jumpPoly p D).eval ξ) ^ 2) +
        (∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), (vHat.1.eval ξ - (jumpPoly p D).eval ξ) ^ 2) := by
  rw [jumpQuadForm_apply, jumpProjResidual_apply, ← norm_sq_halfJumpLp_sub_polyToLp p D vHat]
  let y := halfJumpLp p D
  let U := polySubspace p
  let w := polyToLp p vHat
  have hw : w ∈ U := LinearMap.mem_range.mpr ⟨vHat, rfl⟩
  have hsplit : y - w = (y - U.starProjection y) + (U.starProjection y - w) := by abel
  have hortho : ⟪y - U.starProjection y, U.starProjection y - w⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero y _ (U.sub_mem (U.starProjection_apply_mem y) hw)
  change ‖y - U.starProjection y‖ ^ 2 ≤ ‖y - w‖ ^ 2
  rw [hsplit, norm_add_sq_real, hortho]
  nlinarith [sq_nonneg ‖U.starProjection y - w‖]

/-- Attainment of the minimum in `jumpQuadForm`: there exists `vHat ∈ Polynomial.degreeLE ℝ p`
realizing `jumpQuadForm p D`. -/
theorem jumpQuadForm_eq_min (p : ℕ) (D : Fin (p + 1) → ℝ) :
    ∃ vHat : Polynomial.degreeLE ℝ p,
      (∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, (vHat.1.eval ξ + (jumpPoly p D).eval ξ) ^ 2) +
          (∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), (vHat.1.eval ξ - (jumpPoly p D).eval ξ) ^ 2) =
        jumpQuadForm p D := by
  obtain ⟨vHat, hvHat⟩ := LinearMap.mem_range.mp
    (Submodule.starProjection_apply_mem (polySubspace p) (halfJumpLp p D))
  exact ⟨vHat, by
    rw [← norm_sq_halfJumpLp_sub_polyToLp p D vHat, hvHat, ← jumpProjResidual_apply,
      ← jumpQuadForm_apply]⟩

/-- Variational characterization of `jumpQuadForm p D` as an infimum over
`Polynomial.degreeLE ℝ p`. -/
theorem jumpQuadForm_eq_iInf (p : ℕ) (D : Fin (p + 1) → ℝ) :
    jumpQuadForm p D =
      ⨅ vHat : Polynomial.degreeLE ℝ p,
        ((∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, (vHat.1.eval ξ + (jumpPoly p D).eval ξ) ^ 2) +
          (∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), (vHat.1.eval ξ - (jumpPoly p D).eval ξ) ^ 2)) := by
  refine le_antisymm (le_ciInf fun vHat ↦ jumpQuadForm_le_split p D vHat) ?_
  obtain ⟨vHat, hvHat⟩ := jumpQuadForm_eq_min p D
  rw [← hvHat]
  refine ciInf_le ⟨0, ?_⟩ vHat
  rintro _ ⟨q, rfl⟩
  exact add_nonneg
    (MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
    (MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)

private lemma continuous_eq_zero_on_Ioo_of_integral_sq_eq_zero {f : ℝ → ℝ} (hf : Continuous f)
    {c d : ℝ} (hint : ∫ ξ in Set.Ioo c d, (f ξ) ^ 2 = 0) :
    ∀ ξ ∈ Set.Ioo c d, f ξ = 0 := by
  have hae : (fun ξ ↦ (f ξ) ^ 2) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo c d)] 0 :=
    (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (continuous_integrableOn_Ioo (hf.pow 2) c d)).mp hint
  intro ξ hξ
  by_contra hne
  have hU_pos : 0 < MeasureTheory.volume (f ⁻¹' {0}ᶜ ∩ Set.Ioo c d) :=
    ((hf.isOpen_preimage _ isClosed_singleton.isOpen_compl).inter isOpen_Ioo).measure_pos
      MeasureTheory.volume ⟨ξ, hne, hξ⟩
  have hae' : MeasureTheory.volume ({x | f x ^ 2 ≠ 0} ∩ Set.Ioo c d) = 0 := by
    have hmeas : MeasurableSet {x | f x ^ 2 ≠ 0} :=
      (hf.pow 2).measurable (measurableSet_singleton 0).compl
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff] at hae
    simp only [Pi.zero_apply] at hae
    rwa [MeasureTheory.Measure.restrict_apply hmeas] at hae
  have hsub : f ⁻¹' {0}ᶜ ∩ Set.Ioo c d ⊆ {x | f x ^ 2 ≠ 0} ∩ Set.Ioo c d :=
    fun _ ⟨hx0, hxI⟩ ↦ ⟨pow_ne_zero 2 hx0, hxI⟩
  exact hU_pos.ne' (MeasureTheory.measure_mono_null hsub hae')

private lemma poly_eq_zero_of_eq_zero_on_Ioo {P : ℝ[X]} {c d : ℝ} (hcd : c < d)
    (hP : ∀ ξ ∈ Set.Ioo c d, P.eval ξ = 0) : P = 0 :=
  Polynomial.eq_zero_of_infinite_isRoot P ((Set.Ioo_infinite hcd).mono fun ξ hξ ↦ hP ξ hξ)

/-- Positive definiteness of the jump quadratic form `jumpQuadForm p` (Lemma in Section 2.3). -/
theorem jumpQuadForm_posDef (p : ℕ) : (jumpQuadForm p).PosDef := by
  intro D hD
  refine lt_of_le_of_ne (by rw [jumpQuadForm_apply]; exact sq_nonneg _) ?_
  intro hzero
  obtain ⟨vHat, hvHat⟩ := jumpQuadForm_eq_min p D
  rw [← hzero] at hvHat
  have hL_nonneg :
      0 ≤ ∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, (vHat.1.eval ξ + (jumpPoly p D).eval ξ) ^ 2 :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hR_nonneg :
      0 ≤ ∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), (vHat.1.eval ξ - (jumpPoly p D).eval ξ) ^ 2 :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hL_zero : ∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, ((vHat.1 + jumpPoly p D).eval ξ) ^ 2 = 0 := by
    have heq : ∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, ((vHat.1 + jumpPoly p D).eval ξ) ^ 2 =
        ∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, (vHat.1.eval ξ + (jumpPoly p D).eval ξ) ^ 2 := by
      simp [Polynomial.eval_add]
    linarith
  have hR_zero : ∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), ((vHat.1 - jumpPoly p D).eval ξ) ^ 2 = 0 := by
    have heq : ∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), ((vHat.1 - jumpPoly p D).eval ξ) ^ 2 =
        ∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), (vHat.1.eval ξ - (jumpPoly p D).eval ξ) ^ 2 := by
      simp [Polynomial.eval_sub]
    linarith
  have hpolyL : vHat.1 + jumpPoly p D = 0 :=
    poly_eq_zero_of_eq_zero_on_Ioo (by norm_num : (-1 / 2 : ℝ) < 0)
      (continuous_eq_zero_on_Ioo_of_integral_sq_eq_zero
        (poly_continuous (vHat.1 + jumpPoly p D)) hL_zero)
  have hpolyR : vHat.1 - jumpPoly p D = 0 :=
    poly_eq_zero_of_eq_zero_on_Ioo (by norm_num : (0 : ℝ) < 1 / 2)
      (continuous_eq_zero_on_Ioo_of_integral_sq_eq_zero
        (poly_continuous (vHat.1 - jumpPoly p D)) hR_zero)
  have hjump : jumpPoly p D = 0 := by
    have h2 : (2 : ℝ) • jumpPoly p D = (vHat.1 + jumpPoly p D) - (vHat.1 - jumpPoly p D) := by
      rw [two_smul]; abel
    rw [hpolyL, hpolyR, sub_zero] at h2
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  apply hD
  ext j
  have hcoeff := congr_arg (fun P : ℝ[X] ↦ P.coeff j.1) hjump
  rw [jumpPoly_coeff, Polynomial.coeff_zero] at hcoeff
  have hdiv : D j / (j.1.factorial : ℝ) = 0 := (mul_eq_zero.mp hcoeff).resolve_left (by norm_num)
  exact (div_eq_zero_iff.mp hdiv).resolve_right
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.1))

private def sumSqQuadForm (p : ℕ) : QuadraticForm ℝ (Fin (p + 1) → ℝ) :=
  let B : LinearMap.BilinForm ℝ (Fin (p + 1) → ℝ) :=
    { toFun := fun D₁ ↦
        { toFun := fun D₂ ↦ ∑ k : Fin (p + 1), D₁ k * D₂ k
          map_add' := fun D₂ D₃ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c D₂ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm,
              ← Finset.mul_sum] }
      map_add' := fun D₁ D₂ ↦ by ext D₃; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c D₁ ↦ by ext D₃; simp [mul_assoc, Finset.mul_sum] }
  B.toQuadraticMap

private lemma sumSqQuadForm_apply (p : ℕ) (D : Fin (p + 1) → ℝ) :
    sumSqQuadForm p D = ∑ k : Fin (p + 1), (D k) ^ 2 := by
  simp only [sumSqQuadForm, LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact Finset.sum_congr rfl fun k _ ↦ (sq (D k)).symm

private lemma sumSqQuadForm_posDef (p : ℕ) : (sumSqQuadForm p).PosDef := by
  intro D hD
  rw [sumSqQuadForm_apply]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
  intro hzero
  have hzero' := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (D k)).mp hzero.symm
  apply hD; ext k; exact sq_eq_zero_iff.mp (hzero' k (Finset.mem_univ k))

/-- Coercivity of `jumpQuadForm p`: there exists `c > 0` such that
`c * ∑ k : Fin (p + 1), (D k)^2 ≤ jumpQuadForm p D` for all `D`. -/
theorem exists_pos_mul_sum_sq_le_jumpQuadForm (p : ℕ) :
    ∃ c > 0, ∀ D : Fin (p + 1) → ℝ, c * ∑ k : Fin (p + 1), (D k) ^ 2 ≤ jumpQuadForm p D := by
  obtain ⟨c, hc, _, _, hcmp⟩ :=
    QuadraticForm.exists_pos_mul_le_of_posDef (sumSqQuadForm_posDef p) (jumpQuadForm_posDef p)
  exact ⟨c, hc, fun D ↦ by rw [← sumSqQuadForm_apply p D]; exact (hcmp D).1⟩

/-! ### Central-Cell Jump Lower Bound `(\ref{jpL})` -/

private lemma poly_taylor_expansion (P : ℝ[X]) (p : ℕ) (hdeg : P.degree ≤ p) (x₀ x : ℝ) :
    P.eval x =
      ∑ k : Fin (p + 1),
        (((Polynomial.derivative^[k.1]) P).eval x₀ / (k.1.factorial : ℝ)) * (x - x₀) ^ k.1 := by
  have hnat : P.natDegree ≤ p := Polynomial.natDegree_le_of_degree_le hdeg
  have htd : (Polynomial.taylor x₀ P).natDegree ≤ p := by
    rw [Polynomial.taylor_apply]
    have hlin : (Polynomial.X + Polynomial.C x₀).natDegree ≤ 1 :=
      Polynomial.natDegree_le_of_degree_le
        ((Polynomial.degree_add_le _ _).trans (max_le Polynomial.degree_X_le
          (Polynomial.degree_C_le.trans (by simp))))
    calc
      (P.comp (Polynomial.X + Polynomial.C x₀)).natDegree
          ≤ P.natDegree * (Polynomial.X + Polynomial.C x₀).natDegree :=
        Polynomial.natDegree_comp_le
      _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ hlin
      _ = P.natDegree := mul_one _
      _ ≤ p := hnat
  have hsum := congr_arg (fun Q : ℝ[X] ↦ Q.eval x) (Polynomial.sum_taylor_eq P x₀)
  rw [Polynomial.sum_over_range' (Polynomial.taylor x₀ P) (fun _ ↦ by simp) (p + 1)
    (Nat.lt_succ_of_le htd), Polynomial.eval_finsetSum] at hsum
  rw [← hsum]
  conv_rhs =>
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      ((Polynomial.derivative^[k]) P).eval x₀ / (k.factorial : ℝ) * (x - x₀) ^ k) (p + 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.taylor_coeff]
  have hderiv : ((Polynomial.derivative^[k]) P).eval x₀ =
      (k.factorial : ℝ) * ((Polynomial.hasseDeriv k P).eval x₀) := by
    have hfn := congr_arg (Polynomial.eval x₀)
      (congr_fun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) k) P)
    simpa [LinearMap.smul_apply, smul_eq_mul, Polynomial.eval_smul] using hfn.symm
  rw [hderiv, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

private lemma integral_Ioo_affine_comp (f : ℝ → ℝ)
    {c d x₀ h : ℝ} (hcd : c ≤ d) (hh : 0 < h) :
    ∫ x in Set.Ioo (x₀ + h * c) (x₀ + h * d), f x = h * ∫ ξ in Set.Ioo c d, f (x₀ + h * ξ) := by
  have hle : x₀ + h * c ≤ x₀ + h * d := by nlinarith
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hcd]
  have hsub := intervalIntegral.integral_comp_mul_add f hh.ne' x₀ (a := c) (b := d)
  simp only [smul_eq_mul, add_comm (h * _)] at hsub
  rw [hsub]
  field_simp [hh.ne']

private lemma integral_Ioo_sub_half (f : ℝ → ℝ) (x₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ x in Set.Ioo (x₀ - h / 2) x₀, f x =
      h * ∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, f (x₀ + h * ξ) := by
  have hsub := integral_Ioo_affine_comp f (c := -1 / 2) (d := 0) (x₀ := x₀) (by norm_num) hh
  have hL : x₀ + h * (-1 / 2 : ℝ) = x₀ - h / 2 := by ring
  have hR : x₀ + h * (0 : ℝ) = x₀ := by ring
  rwa [hL, hR] at hsub

private lemma integral_Ioo_add_half (f : ℝ → ℝ) (x₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ x in Set.Ioo x₀ (x₀ + h / 2), f x =
      h * ∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), f (x₀ + h * ξ) := by
  have hsub := integral_Ioo_affine_comp f (c := 0) (d := 1 / 2) (x₀ := x₀) (by norm_num) hh
  have hL : x₀ + h * (0 : ℝ) = x₀ := by ring
  have hR : x₀ + h * (1 / 2 : ℝ) = x₀ + h / 2 := by ring
  rwa [hL, hR] at hsub

private lemma poly_avg_taylor_diff {p : ℕ} (P : Polynomial.degreeLE ℝ p) (x_i h ξ : ℝ)
    (Q D : Fin (p + 1) → ℝ) (sgn : ℝ)
    (hdiff : ∀ k : Fin (p + 1),
      ((Polynomial.derivative^[k.1]) P.1).eval x_i - Q k =
        sgn * ((1 / 2 : ℝ) * (D k * h ^ (p + 1 - k.1)))) :
    P.1.eval (x_i + h * ξ) -
        (∑ k : Fin (p + 1), (Q k / (k.1.factorial : ℝ)) * (h * ξ) ^ k.1) =
      sgn * (h ^ (p + 1) * (jumpPoly p D).eval ξ) := by
  rw [poly_taylor_expansion P.1 p (Polynomial.mem_degreeLE.mp P.2) x_i (x_i + h * ξ),
    ← Finset.sum_sub_distrib, jumpPoly_eval]
  have hterm : ∀ k : Fin (p + 1),
      (((Polynomial.derivative^[k.1]) P.1).eval x_i / (k.1.factorial : ℝ)) *
          (x_i + h * ξ - x_i) ^ k.1 -
        (Q k / (k.1.factorial : ℝ)) * (h * ξ) ^ k.1 =
      sgn * (h ^ (p + 1) * ((1 / 2 : ℝ) * ((D k / (k.1.factorial : ℝ)) * ξ ^ k.1))) := by
    intro k
    have hhk : h ^ (p + 1 - k.1) * h ^ k.1 = h ^ (p + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [show x_i + h * ξ - x_i = h * ξ by ring, mul_pow, ← sub_mul, ← sub_div, hdiff k]
    calc
      sgn * (1 / 2 * (D k * h ^ (p + 1 - k.1))) / (k.1.factorial : ℝ) * (h ^ k.1 * ξ ^ k.1)
          = sgn * (1 / 2 * (D k / (k.1.factorial : ℝ)) * (h ^ (p + 1 - k.1) * h ^ k.1) *
              ξ ^ k.1) := by ring
      _ = sgn * (h ^ (p + 1) * ((1 / 2 : ℝ) * ((D k / (k.1.factorial : ℝ)) * ξ ^ k.1))) := by
        rw [hhk]; ring
  simp_rw [hterm, ← Finset.mul_sum]

/-- Central-cell jump lower bound `(\ref{jpL})` (Chapter 2, Section 2.3): for every interior
grid node `1 ≤ i < N` and every polynomial `v ∈ Polynomial.degreeLE ℝ p`,
`h^{2p+3} Q(D_i) ≤ ∫_{x_{i-1/2}}^{x_{i+1/2}} (v(x) - u^R(x))^2 dx`. -/
theorem centralCell_sq_le_integral {a b : ℝ} (hab : a < b) {p N : ℕ} (hN : 1 ≤ N)
    (uR : PiecewisePoly p N) {i : ℕ} (hi1 : 1 ≤ i) (hiN : i < N)
    (v : Polynomial.degreeLE ℝ p) :
    (Real.uniformMeshStep a b N) ^ (2 * p + 3) *
        jumpQuadForm p (cellIndicatorD a b uR i hiN) ≤
      ∫ x in Set.Ioo (midNode a b N (i - 1)) (midNode a b N i),
        (v.1.eval x - evalPiecewisePoly a b hN uR x) ^ 2 := by
  let h := Real.uniformMeshStep a b N
  have hh : 0 < h := Real.uniformMeshStep_pos hab hN
  let x_i := Real.uniformMeshNode a b N i
  let iL : Fin N := ⟨i - 1, Nat.lt_of_le_of_lt (Nat.sub_le i 1) hiN⟩
  let iR : Fin N := ⟨i, hiN⟩
  let PL := (uR iL).1
  let PR := (uR iR).1
  have hAeL : ∀ x ∈ Set.Ioo (midNode a b N (i - 1)) x_i,
      evalPiecewisePoly a b hN uR x = PL.eval x := by
    intro x hx
    have hx' : x ∈ Set.Ioo (Real.uniformMeshNode a b N iL.1)
        (Real.uniformMeshNode a b N (iL.1 + 1)) := by
      simpa [iL, Nat.sub_add_cancel hi1] using Ioo_midNode_left_subset_Ioo hab hN i hx
    exact evalPiecewisePoly_eq_on_Ioo hN uR iL hx'
  have hAeR : ∀ x ∈ Set.Ioo x_i (midNode a b N i),
      evalPiecewisePoly a b hN uR x = PR.eval x := fun x hx ↦
    evalPiecewisePoly_eq_on_Ioo hN uR iR (Ioo_midNode_right_subset_Ioo hab hN i hx)
  have hIntL : MeasureTheory.IntegrableOn
      (fun x ↦ (v.1.eval x - evalPiecewisePoly a b hN uR x) ^ 2)
      (Set.Ioo (midNode a b N (i - 1)) x_i) :=
    (continuous_integrableOn_Ioo (((poly_continuous v.1).sub (poly_continuous PL)).pow 2)
      _ _).congr_fun (fun x hx ↦ by simp only [Pi.sub_apply, Pi.pow_apply, hAeL x hx])
      measurableSet_Ioo
  have hIntR : MeasureTheory.IntegrableOn
      (fun x ↦ (v.1.eval x - evalPiecewisePoly a b hN uR x) ^ 2)
      (Set.Ioo x_i (midNode a b N i)) :=
    (continuous_integrableOn_Ioo (((poly_continuous v.1).sub (poly_continuous PR)).pow 2)
      _ _).congr_fun (fun x hx ↦ by simp only [Pi.sub_apply, Pi.pow_apply, hAeR x hx])
      measurableSet_Ioo
  rw [integral_Ioo_midNode_split hab hN hi1 hIntL hIntR]
  have hcongrL :
      ∫ x in Set.Ioo (midNode a b N (i - 1)) x_i,
        (v.1.eval x - evalPiecewisePoly a b hN uR x) ^ 2 =
      ∫ x in Set.Ioo (x_i - h / 2) x_i, (v.1.eval x - PL.eval x) ^ 2 := by
    rw [midNode_pred_eq_sub_half_step a b N hi1]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [← midNode_pred_eq_sub_half_step a b N hi1] at hx; rw [hAeL x hx]
  have hcongrR :
      ∫ x in Set.Ioo x_i (midNode a b N i),
        (v.1.eval x - evalPiecewisePoly a b hN uR x) ^ 2 =
      ∫ x in Set.Ioo x_i (x_i + h / 2), (v.1.eval x - PR.eval x) ^ 2 := by
    rw [midNode_eq_add_half_step]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [← midNode_eq_add_half_step] at hx; rw [hAeR x hx]
  rw [hcongrL, hcongrR,
    integral_Ioo_sub_half (fun x ↦ (v.1.eval x - PL.eval x) ^ 2) x_i hh,
    integral_Ioo_add_half (fun x ↦ (v.1.eval x - PR.eval x) ^ 2) x_i hh]
  let Q : Fin (p + 1) → ℝ := fun k ↦
    (rightDerivTrace a b uR iR k.1 + leftDerivTrace a b uR i hiN k.1) / 2
  let w : Polynomial.degreeLE ℝ p :=
    ⟨∑ k : Fin (p + 1), (Q k / (k.1.factorial : ℝ)) • (Polynomial.X - Polynomial.C x_i) ^ k.1, by
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
      rw [Polynomial.mem_degreeLE]
      refine Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr ?_)
      have hlin : (Polynomial.X - Polynomial.C x_i).natDegree ≤ 1 :=
        Polynomial.natDegree_le_of_degree_le (Polynomial.degree_X_sub_C_le x_i)
      calc
        ((Polynomial.X - Polynomial.C x_i) ^ k.1).natDegree
            ≤ k.1 * (Polynomial.X - Polynomial.C x_i).natDegree := Polynomial.natDegree_pow_le
        _ ≤ k.1 * 1 := Nat.mul_le_mul_left _ hlin
        _ = k.1 := mul_one _
        _ ≤ p := Nat.lt_succ_iff.mp k.2⟩
  let vHat : Polynomial.degreeLE ℝ p := (h ^ (p + 1))⁻¹ • compAffineDegLE (v - w) h x_i
  have hvHat_eq : ∀ ξ : ℝ, v.1.eval (x_i + h * ξ) - w.1.eval (x_i + h * ξ) =
      h ^ (p + 1) * vHat.1.eval ξ := by
    intro ξ
    simp only [vHat, SetLike.val_smul, Polynomial.eval_smul, smul_eq_mul, compAffineDegLE_eval,
      Submodule.coe_sub, Polynomial.eval_sub]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hh.ne'), one_mul]
  have hw_eval : ∀ ξ : ℝ, w.1.eval (x_i + h * ξ) =
      ∑ k : Fin (p + 1), (Q k / (k.1.factorial : ℝ)) * (h * ξ) ^ k.1 := fun ξ ↦ by
    simp [w, Polynomial.eval_finsetSum, Polynomial.eval_smul]
  have hJ : ∀ k : Fin (p + 1), cellIndicatorD a b uR i hiN k * h ^ (p + 1 - k.1) =
      derivJump a b uR i hiN k.1 := fun k ↦ by
    rw [cellIndicatorD_apply, scaledDerivJump_def, div_mul_cancel₀ _ (pow_ne_zero _ hh.ne')]
  have hPL_taylor : ∀ ξ : ℝ, PL.eval (x_i + h * ξ) - w.1.eval (x_i + h * ξ) =
      -(h ^ (p + 1) * (jumpPoly p (cellIndicatorD a b uR i hiN)).eval ξ) := fun ξ ↦ by
    rw [hw_eval ξ]
    simpa using poly_avg_taylor_diff (uR iL) x_i h ξ Q (cellIndicatorD a b uR i hiN) (-1)
      fun k ↦ by
        rw [hJ k]; change leftDerivTrace a b uR i hiN k.1 - Q k = _
        simp only [Q, derivJump_def]; ring
  have hPR_taylor : ∀ ξ : ℝ, PR.eval (x_i + h * ξ) - w.1.eval (x_i + h * ξ) =
      h ^ (p + 1) * (jumpPoly p (cellIndicatorD a b uR i hiN)).eval ξ := fun ξ ↦ by
    rw [hw_eval ξ]
    simpa using poly_avg_taylor_diff (uR iR) x_i h ξ Q (cellIndicatorD a b uR i hiN) 1
      fun k ↦ by
        rw [hJ k]; change rightDerivTrace a b uR iR k.1 - Q k = _
        simp only [Q, derivJump_def]; ring
  have hpow2 : (h ^ (p + 1)) ^ 2 = h ^ (2 * p + 2) := by rw [← pow_mul]; congr 1; ring
  have hsqL : ∀ ξ : ℝ, (v.1.eval (x_i + h * ξ) - PL.eval (x_i + h * ξ)) ^ 2 =
      h ^ (2 * p + 2) *
        (vHat.1.eval ξ + (jumpPoly p (cellIndicatorD a b uR i hiN)).eval ξ) ^ 2 := fun ξ ↦ by
    have hs : v.1.eval (x_i + h * ξ) - PL.eval (x_i + h * ξ) =
        (v.1.eval (x_i + h * ξ) - w.1.eval (x_i + h * ξ)) -
          (PL.eval (x_i + h * ξ) - w.1.eval (x_i + h * ξ)) := by ring
    rw [hs, hvHat_eq, hPL_taylor, ← hpow2]; ring
  have hsqR : ∀ ξ : ℝ, (v.1.eval (x_i + h * ξ) - PR.eval (x_i + h * ξ)) ^ 2 =
      h ^ (2 * p + 2) *
        (vHat.1.eval ξ - (jumpPoly p (cellIndicatorD a b uR i hiN)).eval ξ) ^ 2 := fun ξ ↦ by
    have hs : v.1.eval (x_i + h * ξ) - PR.eval (x_i + h * ξ) =
        (v.1.eval (x_i + h * ξ) - w.1.eval (x_i + h * ξ)) -
          (PR.eval (x_i + h * ξ) - w.1.eval (x_i + h * ξ)) := by ring
    rw [hs, hvHat_eq, hPR_taylor, ← hpow2]; ring
  simp_rw [hsqL, hsqR, MeasureTheory.integral_const_mul]
  have hp : h * h ^ (2 * p + 2) = h ^ (2 * p + 3) := by rw [← pow_succ']
  rw [← mul_add, ← mul_add, ← mul_assoc, hp]
  exact mul_le_mul_of_nonneg_left
    (jumpQuadForm_le_split p (cellIndicatorD a b uR i hiN) vHat) (pow_nonneg hh.le _)

/-! ### `L¹`/`L²` Piecewise-Polynomial Coercivity Scaling `C_{12}^p` -/

private lemma continuous_l1_poly_on_Ioo (p : ℕ) (c d : ℝ) (hc : -1 ≤ c) (hcd : c ≤ d)
    (hd : d ≤ 1) :
    Continuous fun a : Fin (p + 1) → ℝ ↦
      ∫ ξ in Set.Ioo c d, |(coeffToDegLE p a).1.eval ξ| := by
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := (p + 1 : ℝ) * (d - c + 1)
  have hM_pos : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM_pos, fun a ha ↦ ?_⟩
  have hsub_eq :
      (∫ ξ in Set.Ioo c d, |(coeffToDegLE p a).1.eval ξ|) -
        (∫ ξ in Set.Ioo c d, |(coeffToDegLE p a₀).1.eval ξ|) =
      ∫ ξ in Set.Ioo c d,
        (|(coeffToDegLE p a).1.eval ξ| - |(coeffToDegLE p a₀).1.eval ξ|) :=
    (MeasureTheory.integral_sub
      (continuous_integrableOn_Ioo (poly_continuous _).abs c d)
      (continuous_integrableOn_Ioo (poly_continuous _).abs c d)).symm
  have hbound : ∀ ξ ∈ Set.Ioo c d,
      ‖|(coeffToDegLE p a).1.eval ξ| - |(coeffToDegLE p a₀).1.eval ξ|‖ ≤
        (p + 1 : ℝ) * dist a a₀ := by
    intro ξ hξ
    have htri : |(|(coeffToDegLE p a).1.eval ξ| - |(coeffToDegLE p a₀).1.eval ξ|)| ≤
        |(coeffToDegLE p (a - a₀)).1.eval ξ| := by
      rw [map_sub, Submodule.coe_sub, Polynomial.eval_sub]
      exact abs_abs_sub_abs_le _ _
    have hξ_abs : |ξ| ≤ 1 := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have hsum_bound : |(coeffToDegLE p (a - a₀)).1.eval ξ| ≤ (p + 1 : ℝ) * dist a a₀ := by
      rw [coeffToDegLE_apply, Polynomial.eval_finsetSum]
      calc
        |∑ k : Fin (p + 1), ((a - a₀) k • Polynomial.X ^ k.1).eval ξ|
            ≤ ∑ k : Fin (p + 1), |((a - a₀) k • Polynomial.X ^ k.1).eval ξ| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin (p + 1), dist a a₀ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow, Polynomial.eval_X,
            abs_mul, abs_pow]
          calc
            |a k - a₀ k| * |ξ| ^ k.1 ≤ |a k - a₀ k| * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hξ_abs) (abs_nonneg _)
            _ = |(a - a₀) k| := by simp
            _ ≤ dist a a₀ := by rw [dist_eq_norm]; exact norm_le_pi_norm (a - a₀) k
        _ = (p + 1 : ℝ) * dist a a₀ := by simp
    simpa [Real.norm_eq_abs] using htri.trans hsum_bound
  have hnorm_le :
      |(∫ ξ in Set.Ioo c d, |(coeffToDegLE p a).1.eval ξ|) -
        (∫ ξ in Set.Ioo c d, |(coeffToDegLE p a₀).1.eval ξ|)| ≤
        ((p + 1 : ℝ) * dist a a₀) * (d - c) := by
    rw [hsub_eq, ← Real.norm_eq_abs]
    calc
      ‖∫ ξ in Set.Ioo c d, (|(coeffToDegLE p a).1.eval ξ| - |(coeffToDegLE p a₀).1.eval ξ|)‖
          ≤ ((p + 1 : ℝ) * dist a a₀) * MeasureTheory.volume.real (Set.Ioo c d) :=
        MeasureTheory.norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top hbound
      _ = ((p + 1 : ℝ) * dist a a₀) * (d - c) := by
        rw [MeasureTheory.measureReal_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]
  rw [Real.dist_eq]
  have h1 : (p + 1 : ℝ) * (d - c) < M := by dsimp [M]; nlinarith
  calc
    |(∫ ξ in Set.Ioo c d, |(coeffToDegLE p a).1.eval ξ|) -
        (∫ ξ in Set.Ioo c d, |(coeffToDegLE p a₀).1.eval ξ|)|
        ≤ ((p + 1 : ℝ) * (d - c)) * dist a a₀ := by linarith [hnorm_le]
    _ ≤ M * dist a a₀ := mul_le_mul_of_nonneg_right h1.le dist_nonneg
    _ < M * (ε / M) := mul_lt_mul_of_pos_left ha hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

private lemma continuous_l2_sq_poly_on_Ioo (p : ℕ) (c d : ℝ) :
    Continuous fun a : Fin (p + 1) → ℝ ↦
      ∫ ξ in Set.Ioo c d, ((coeffToDegLE p a).1.eval ξ) ^ 2 := by
  let I : Fin (p + 1) → Fin (p + 1) → ℝ := fun j k ↦ ∫ ξ in Set.Ioo c d, ξ ^ j.1 * ξ ^ k.1
  have hformula : ∀ a : Fin (p + 1) → ℝ,
      ∫ ξ in Set.Ioo c d, ((coeffToDegLE p a).1.eval ξ) ^ 2 =
        ∑ j : Fin (p + 1), ∑ k : Fin (p + 1), a j * a k * I j k := by
    intro a
    have hpoly : ∀ ξ : ℝ, ((coeffToDegLE p a).1.eval ξ) ^ 2 =
        ∑ j : Fin (p + 1), ∑ k : Fin (p + 1), a j * a k * (ξ ^ j.1 * ξ ^ k.1) := by
      intro ξ
      rw [sq, coeffToDegLE_apply, Polynomial.eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow, Polynomial.eval_X]; ring
    simp_rw [hpoly]
    rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦
      continuous_integrableOn_Ioo (by fun_prop) c d]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦
      continuous_integrableOn_Ioo (by fun_prop) c d]
    exact Finset.sum_congr rfl fun k _ ↦
      MeasureTheory.integral_const_mul (a j * a k) (fun ξ ↦ ξ ^ j.1 * ξ ^ k.1)
  exact (by fun_prop : Continuous fun a : Fin (p + 1) → ℝ ↦
    ∑ j : Fin (p + 1), ∑ k : Fin (p + 1), a j * a k * I j k).congr fun a ↦ (hformula a).symm

/-- Existence of the `L¹`/`L²` piecewise-polynomial coercivity constant `C_{12}^p > 0` on the
reference intervals `(-1/2, 0)` and `(0, 1/2)` (Chapter 2, Section 2.3). -/
theorem exists_l1_l2_splitPoly_coercivity (p : ℕ) :
    ∃ C₁₂ > 0, ∀ P₁ P₂ : Polynomial.degreeLE ℝ p,
      C₁₂ * Real.sqrt
          ((∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, (P₁.1.eval ξ) ^ 2) +
            (∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), (P₂.1.eval ξ) ^ 2)) ≤
        (∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, |P₁.1.eval ξ|) +
          (∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), |P₂.1.eval ξ|) := by
  let V := (Fin (p + 1) → ℝ) × (Fin (p + 1) → ℝ)
  let f₁ : V → ℝ := fun v ↦
    (∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, |(coeffToDegLE p v.1).1.eval ξ|) +
      (∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), |(coeffToDegLE p v.2).1.eval ξ|)
  let f₂ : V → ℝ := fun v ↦
    Real.sqrt
      ((∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, ((coeffToDegLE p v.1).1.eval ξ) ^ 2) +
        (∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), ((coeffToDegLE p v.2).1.eval ξ) ^ 2))
  have hf₁_cont : Continuous f₁ :=
    ((continuous_l1_poly_on_Ioo p (-1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)).comp
      continuous_fst).add
      ((continuous_l1_poly_on_Ioo p 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)).comp
        continuous_snd)
  have hf₂_cont : Continuous f₂ :=
    (((continuous_l2_sq_poly_on_Ioo p (-1 / 2) 0).comp continuous_fst).add
      ((continuous_l2_sq_poly_on_Ioo p 0 (1 / 2)).comp continuous_snd)).sqrt
  have hS_ne : (Metric.sphere (0 : V) 1).Nonempty := by
    let v₀ : V := (fun _ ↦ 1, fun _ ↦ 0)
    have hv₀ : v₀ ≠ 0 := fun h ↦ by
      simpa [v₀] using congr_fun (congr_arg Prod.fst h) ⟨0, Nat.succ_pos p⟩
    exact ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]⟩
  obtain ⟨u₁, hu₁, hmin⟩ :=
    (isCompact_sphere (0 : V) 1).exists_isMinOn hS_ne hf₁_cont.continuousOn
  obtain ⟨u₂, _, hmax⟩ :=
    (isCompact_sphere (0 : V) 1).exists_isMaxOn hS_ne hf₂_cont.continuousOn
  have hm₁_pos : 0 < f₁ u₁ := by
    refine lt_of_le_of_ne (add_nonneg
      (MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)
      (MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)) ?_
    intro hzero
    have hL_nonneg : 0 ≤ ∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, |(coeffToDegLE p u₁.1).1.eval ξ| :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
    have hR_nonneg : 0 ≤ ∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), |(coeffToDegLE p u₁.2).1.eval ξ| :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
    have hL_zero : ∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, |(coeffToDegLE p u₁.1).1.eval ξ| = 0 := by
      dsimp [f₁] at hzero; linarith
    have hR_zero : ∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), |(coeffToDegLE p u₁.2).1.eval ξ| = 0 := by
      dsimp [f₁] at hzero; linarith
    have hsq_of_abs_zero : ∀ {q : Polynomial.degreeLE ℝ p} {c d : ℝ},
        (∫ ξ in Set.Ioo c d, |q.1.eval ξ| = 0) →
        ∫ ξ in Set.Ioo c d, (q.1.eval ξ) ^ 2 = 0 := by
      intro q c d hq
      have hae : (fun ξ ↦ |q.1.eval ξ|) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo c d)] 0 :=
        (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (continuous_integrableOn_Ioo (poly_continuous q.1).abs c d)).mp hq
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      filter_upwards [hae] with ξ hξ
      simp only [Pi.zero_apply, abs_eq_zero] at hξ
      simp [hξ]
    have hp1 : coeffToDegLE p u₁.1 = 0 := Subtype.ext <|
      poly_eq_zero_of_eq_zero_on_Ioo (by norm_num : (-1 / 2 : ℝ) < 0)
        (continuous_eq_zero_on_Ioo_of_integral_sq_eq_zero
          (poly_continuous (coeffToDegLE p u₁.1).1) (hsq_of_abs_zero hL_zero))
    have hp2 : coeffToDegLE p u₁.2 = 0 := Subtype.ext <|
      poly_eq_zero_of_eq_zero_on_Ioo (by norm_num : (0 : ℝ) < 1 / 2)
        (continuous_eq_zero_on_Ioo_of_integral_sq_eq_zero
          (poly_continuous (coeffToDegLE p u₁.2).1) (hsq_of_abs_zero hR_zero))
    have hu₁_zero : u₁ = 0 := Prod.ext
      ((coeffToDegLE p).injective (hp1.trans (map_zero _).symm))
      ((coeffToDegLE p).injective (hp2.trans (map_zero _).symm))
    have hnorm : ‖u₁‖ = 1 := by simpa [Metric.mem_sphere] using hu₁
    simp [hu₁_zero] at hnorm
  let M : ℝ := f₂ u₂ + 1
  have hM_pos : 0 < M := by have hf₂_nonneg : 0 ≤ f₂ u₂ := Real.sqrt_nonneg _; dsimp [M]; linarith
  have hf₁_smul : ∀ {r : ℝ}, 0 ≤ r → ∀ v : V, f₁ (r • v) = r * f₁ v := by
    intro r hr v
    dsimp only [f₁]
    change (∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, |(coeffToDegLE p (r • v.1)).1.eval ξ|) +
        (∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), |(coeffToDegLE p (r • v.2)).1.eval ξ|) =
      r * ((∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, |(coeffToDegLE p v.1).1.eval ξ|) +
        (∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), |(coeffToDegLE p v.2).1.eval ξ|))
    simp only [map_smul, SetLike.val_smul, Polynomial.eval_smul, smul_eq_mul, abs_mul,
      abs_of_nonneg hr, MeasureTheory.integral_const_mul]
    ring
  have hf₂_smul : ∀ {r : ℝ}, 0 ≤ r → ∀ v : V, f₂ (r • v) = r * f₂ v := by
    intro r hr v
    dsimp only [f₂]
    change Real.sqrt
        ((∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, ((coeffToDegLE p (r • v.1)).1.eval ξ) ^ 2) +
          (∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), ((coeffToDegLE p (r • v.2)).1.eval ξ) ^ 2)) =
      r * Real.sqrt
        ((∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, ((coeffToDegLE p v.1).1.eval ξ) ^ 2) +
          (∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), ((coeffToDegLE p v.2).1.eval ξ) ^ 2))
    simp only [map_smul, SetLike.val_smul, Polynomial.eval_smul, smul_eq_mul, mul_pow,
      MeasureTheory.integral_const_mul]
    rw [← mul_add, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  refine ⟨f₁ u₁ / M, div_pos hm₁_pos hM_pos, fun P₁ P₂ ↦ ?_⟩
  let v : V := ((coeffToDegLE p).symm P₁, (coeffToDegLE p).symm P₂)
  rw [← (coeffToDegLE p).apply_symm_apply P₁, ← (coeffToDegLE p).apply_symm_apply P₂]
  change f₁ u₁ / M * f₂ v ≤ f₁ v
  by_cases hv : v = 0
  · simp [hv, f₁, f₂]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : V := ‖v‖⁻¹ • v
    have hu_mem : u ∈ Metric.sphere (0 : V) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']
    have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnv.ne']
    have hratio : f₁ u₁ / M * f₂ u ≤ f₁ u := by
      have hle : f₂ u ≤ f₂ u₂ := hmax hu_mem
      calc
        f₁ u₁ / M * f₂ u ≤ f₁ u₁ / M * M :=
          mul_le_mul_of_nonneg_left (by dsimp [M]; linarith)
            (div_nonneg hm₁_pos.le hM_pos.le)
        _ = f₁ u₁ := div_mul_cancel₀ _ hM_pos.ne'
        _ ≤ f₁ u := hmin hu_mem
    conv_lhs => rw [hv_eq]
    conv_rhs => rw [hv_eq]
    rw [hf₂_smul hnv.le u, hf₁_smul hnv.le u]
    calc
      f₁ u₁ / M * (‖v‖ * f₂ u) = ‖v‖ * (f₁ u₁ / M * f₂ u) := by ring
      _ ≤ ‖v‖ * f₁ u := mul_le_mul_of_nonneg_left hratio hnv.le

/-- Scaled `L¹`/`L²` coercivity on the split cell `(x_i - h / 2, x_i) ∪ (x_i, x_i + h / 2)` for
any `h > 0` and any `C₁₂` satisfying the reference-interval bound. -/
theorem mul_sqrt_h_le_l1_splitPoly {p : ℕ} {C₁₂ : ℝ}
    (hC : ∀ Q₁ Q₂ : Polynomial.degreeLE ℝ p,
      C₁₂ * Real.sqrt
          ((∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, (Q₁.1.eval ξ) ^ 2) +
            (∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), (Q₂.1.eval ξ) ^ 2)) ≤
        (∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, |Q₁.1.eval ξ|) +
          (∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), |Q₂.1.eval ξ|))
    (x_i : ℝ) {h : ℝ} (hh : 0 < h) (P₁ P₂ : Polynomial.degreeLE ℝ p) :
    C₁₂ * Real.sqrt h * Real.sqrt
        ((∫ x in Set.Ioo (x_i - h / 2) x_i, (P₁.1.eval x) ^ 2) +
          (∫ x in Set.Ioo x_i (x_i + h / 2), (P₂.1.eval x) ^ 2)) ≤
      (∫ x in Set.Ioo (x_i - h / 2) x_i, |P₁.1.eval x|) +
        (∫ x in Set.Ioo x_i (x_i + h / 2), |P₂.1.eval x|) := by
  let Q₁ := compAffineDegLE P₁ h x_i
  let Q₂ := compAffineDegLE P₂ h x_i
  have hL2_1 : ∫ x in Set.Ioo (x_i - h / 2) x_i, (P₁.1.eval x) ^ 2 =
      h * ∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, (Q₁.1.eval ξ) ^ 2 := by
    dsimp only [Q₁]
    rw [integral_Ioo_sub_half (fun x ↦ (P₁.1.eval x) ^ 2) x_i hh]
    simp_rw [compAffineDegLE_eval P₁ h x_i]
  have hL2_2 : ∫ x in Set.Ioo x_i (x_i + h / 2), (P₂.1.eval x) ^ 2 =
      h * ∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), (Q₂.1.eval ξ) ^ 2 := by
    dsimp only [Q₂]
    rw [integral_Ioo_add_half (fun x ↦ (P₂.1.eval x) ^ 2) x_i hh]
    simp_rw [compAffineDegLE_eval P₂ h x_i]
  have hL1_1 : ∫ x in Set.Ioo (x_i - h / 2) x_i, |P₁.1.eval x| =
      h * ∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, |Q₁.1.eval ξ| := by
    dsimp only [Q₁]
    rw [integral_Ioo_sub_half (fun x ↦ |P₁.1.eval x|) x_i hh]
    simp_rw [compAffineDegLE_eval P₁ h x_i]
  have hL1_2 : ∫ x in Set.Ioo x_i (x_i + h / 2), |P₂.1.eval x| =
      h * ∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), |Q₂.1.eval ξ| := by
    dsimp only [Q₂]
    rw [integral_Ioo_add_half (fun x ↦ |P₂.1.eval x|) x_i hh]
    simp_rw [compAffineDegLE_eval P₂ h x_i]
  rw [hL2_1, hL2_2, hL1_1, hL1_2, ← mul_add, ← mul_add, Real.sqrt_mul hh.le]
  calc
    C₁₂ * Real.sqrt h *
        (Real.sqrt h * Real.sqrt
          ((∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, (Q₁.1.eval ξ) ^ 2) +
            (∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), (Q₂.1.eval ξ) ^ 2)))
        = (Real.sqrt h * Real.sqrt h) *
            (C₁₂ * Real.sqrt
              ((∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, (Q₁.1.eval ξ) ^ 2) +
                (∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), (Q₂.1.eval ξ) ^ 2))) := by ring
    _ = h * (C₁₂ * Real.sqrt
          ((∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, (Q₁.1.eval ξ) ^ 2) +
            (∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), (Q₂.1.eval ξ) ^ 2))) := by
      rw [Real.mul_self_sqrt hh.le]
    _ ≤ h * ((∫ ξ in Set.Ioo (-1 / 2 : ℝ) 0, |Q₁.1.eval ξ|) +
          (∫ ξ in Set.Ioo (0 : ℝ) (1 / 2), |Q₂.1.eval ξ|)) :=
      mul_le_mul_of_nonneg_left (hC Q₁ Q₂) hh.le

/-- Existence of a uniform constant `C_{12}^p > 0` satisfying the scaled `L¹`/`L²` coercivity
estimate on every split cell `(x_i - h / 2, x_i) ∪ (x_i, x_i + h / 2)`. -/
theorem exists_l1_l2_splitPoly_coercivity_scaled (p : ℕ) :
    ∃ C₁₂ > 0, ∀ (x_i h : ℝ), 0 < h → ∀ P₁ P₂ : Polynomial.degreeLE ℝ p,
      C₁₂ * Real.sqrt h * Real.sqrt
          ((∫ x in Set.Ioo (x_i - h / 2) x_i, (P₁.1.eval x) ^ 2) +
            (∫ x in Set.Ioo x_i (x_i + h / 2), (P₂.1.eval x) ^ 2)) ≤
        (∫ x in Set.Ioo (x_i - h / 2) x_i, |P₁.1.eval x|) +
          (∫ x in Set.Ioo x_i (x_i + h / 2), |P₂.1.eval x|) := by
  obtain ⟨C₁₂, hC_pos, hC⟩ := exists_l1_l2_splitPoly_coercivity p
  exact ⟨C₁₂, hC_pos, fun x_i h hh P₁ P₂ ↦ mul_sqrt_h_le_l1_splitPoly hC x_i hh P₁ P₂⟩

end
end

end Papers.arxiv_2610_12888
