module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, Milan Korda,
   "Bounding extreme events in dynamical systems over an infinite time horizon",
   arXiv:2609.30821 (v1), https://arxiv.org/abs/2609.30821v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.FlatTruncation
public import Papers.arxiv_2609_30821.DiscountedLiouville
public import Papers.arxiv_2609_30821.Reparameterization

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Reachability Measure Linear Program and Moment–SOS SDP Hierarchy

This module formalizes the compactified reachability linear program over discounted clock
occupation measures and its finite-dimensional Lasserre moment–SOS semidefinite hierarchy from
Section 5.1 and Section 5.2 of Sehnalová and Korda, *Bounding extreme events in dynamical systems
over an infinite time horizon* (`arXiv:2609.30821v1`), under standard Lean axioms:

1. **Level sets and reachability measure linear program**: the sublevel ball `poincareSublevel`
   and closed complement `poincareSuperlevel` on the Poincaré hemisphere, their exact semialgebraic
   descriptions, feasibility `IsReachabilityLPFeasible` and optimal value `reachabilityLP`,
   feasibility and `[0, 1]` bounds via stopped global trajectories, first-hitting-time lower
   bounds, and upper-bound trajectory soundness (`norm_sq_poincareZ_le_of_reachabilityLP_eq_zero`).
2. **Moment–SOS semidefinite hierarchy**: joint clock-Poincaré polynomial evaluation
   `evalClockPoincare`, the algebraic discounted clock Liouville operator `polyClockLiouvilleOp`
   and its exact identity with `clockLiouvilleOp`, canonical defining polynomials, order-`k`
   moment–SOS feasibility `IsMomentSOSFeasible` and optimal value `momentSOSBound`, Riesz
   measure-to-moment relaxation soundness, truncated moment sequence invariance, uniform bounds
   `0 ≤ β(r) ≤ β_k(r) ≤ 1`, order monotonicity, exact zero-certificate soundness, and original
   state-space compact ball confinement.

## Main declarations

- `Papers.arxiv_2609_30821.poincareSublevel`, `Papers.arxiv_2609_30821.poincareSuperlevel`,
  `Papers.arxiv_2609_30821.poincareSuperlevel_subset_ge`,
  `Papers.arxiv_2609_30821.poincareSuperlevel_eq_ge_of_mem_Ioo`
- `Papers.arxiv_2609_30821.IsReachabilityLPFeasible`,
  `Papers.arxiv_2609_30821.reachabilityLP`,
  `Papers.arxiv_2609_30821.reachabilityLP_mem_Icc`,
  `Papers.arxiv_2609_30821.reachabilityLP_pos_of_hit`,
  `Papers.arxiv_2609_30821.reachabilityLP_eq_zero_of_one_le`,
  `Papers.arxiv_2609_30821.norm_sq_poincareZ_le_of_reachabilityLP_eq_zero`
- `Papers.arxiv_2609_30821.evalClockPoincare`,
  `Papers.arxiv_2609_30821.polyClockLiouvilleOp`,
  `Papers.arxiv_2609_30821.evalClockPoincare_polyClockLiouvilleOp`
- `Papers.arxiv_2609_30821.IsMomentSOSFeasible`,
  `Papers.arxiv_2609_30821.momentSOSBound`,
  `Papers.arxiv_2609_30821.measureRieszMap`,
  `Papers.arxiv_2609_30821.isMomentSOSFeasible_measureRieszMap`,
  `Papers.arxiv_2609_30821.reachabilityLP_le_momentSOSBound`,
  `Papers.arxiv_2609_30821.momentSOSBound_mem_Icc`,
  `Papers.arxiv_2609_30821.momentSOSBound_antitone`,
  `Papers.arxiv_2609_30821.reachabilityLP_eq_zero_of_momentSOSBound_eq_zero`,
  `Papers.arxiv_2609_30821.norm_sq_poincareZ_le_of_momentSOSBound_eq_zero`,
  `Papers.arxiv_2609_30821.boundedCostExtremeValue_le_of_momentSOSBound_eq_zero`,
  `Papers.arxiv_2609_30821.origExtremeValue_le_of_momentSOSBound_eq_zero`,
  `Papers.arxiv_2609_30821.norm_le_of_isFiniteTrajectory_of_momentSOSBound_eq_zero`

## Source correspondence

- `main_submitted.tex`, Section 5.1 (`\label{sec:bisection}`,
  lines 1269–1334 and 1381–1392): `\eqref{eq:peak_quantity_equivalence}`, level sets `ℬ_r` and
  `\overline{ℬ \setminus ℬ_r}` (lines 1280–1285), `\eqref{eq:support_compact_bisection}`,
  `\eqref{eq:feas_for_bisection_compact}` (lines 1301–1319), first-hitting-time measure
  construction (lines 1381–1385), and upper-bound trajectory soundness when `β(r) = 0`
  (lines 1321–1330, 1387–1392).
- `main_submitted.tex`, Section 5.2 (`\label{sec:numerics}`,
  lines 1424–1544): truncated moments `y^ν, y^{ν_T}, y^{μ_0}` (lines 1428–1431), polynomial clock
  Liouville tests of degree `≤ 2k` (lines 1433–1456, invoking Remark 3
  `\label{rem:polynomial_test_functions}` at lines 1242–1251), sphere and semialgebraic localizing
  matrices (lines 1457–1474), SDP optimal value `β_k(r)`, `0 ≤ β(r) ≤ β_k(r) ≤ 1`, and order
  monotonicity (lines 1475–1484), Remark 4 exact zero-certificate soundness (lines 1483–1484,
  1521–1534), and return to original coordinates via compact ball confinement `‖x‖² ≤ r / (1 - r)`
  for `r < 1` (lines 1540–1544).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory MvPolynomial Optimization.SumOfSquares Set Topology
open scoped ContDiff ENNReal Matrix NNReal

namespace Papers.arxiv_2609_30821

/-! ### Part 1: Poincaré Level Sets and Reachability Measure Linear Program -/

/-- Closed sublevel set `ℬ_r = {y ∈ ℬ | ‖z‖² ≤ r}` on the Poincaré hemisphere. -/
def poincareSublevel (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {y | ‖poincareZ y‖ ^ 2 ≤ r} ∩ poincareHemisphere n

theorem poincareSublevel_def (n : ℕ) (r : ℝ) :
    poincareSublevel n r = {y | ‖poincareZ y‖ ^ 2 ≤ r} ∩ poincareHemisphere n := by rfl

@[simp, grind =]
theorem mem_poincareSublevel_iff {n : ℕ} {r : ℝ} {y : EuclideanSpace ℝ (Fin (n + 1))} :
    y ∈ poincareSublevel n r ↔ ‖poincareZ y‖ ^ 2 ≤ r ∧ y ∈ poincareHemisphere n := by rfl

theorem poincareSublevel_subset_poincareHemisphere (n : ℕ) (r : ℝ) :
    poincareSublevel n r ⊆ poincareHemisphere n := Set.inter_subset_right

theorem isClosed_poincareSublevel (n : ℕ) (r : ℝ) : IsClosed (poincareSublevel n r) :=
  (isClosed_le (continuous_poincareZ.norm.pow 2) continuous_const).inter
    (isClosed_poincareHemisphere n)

theorem isCompact_poincareSublevel (n : ℕ) (r : ℝ) : IsCompact (poincareSublevel n r) :=
  (isCompact_poincareHemisphere n).of_isClosed_subset (isClosed_poincareSublevel n r)
    (poincareSublevel_subset_poincareHemisphere n r)

theorem poincareSublevel_mono {n : ℕ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    poincareSublevel n r₁ ⊆ poincareSublevel n r₂ := fun _ hy ↦ ⟨hy.1.trans hr, hy.2⟩

theorem norm_sq_poincareZ_le_one_of_mem_poincareHemisphere {n : ℕ}
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ poincareHemisphere n) :
    ‖poincareZ y‖ ^ 2 ≤ 1 := by
  have h := norm_sq_poincareZ_add_poincareW_sq y
  rw [(mem_poincareHemisphere_iff.mp hy).1] at h
  nlinarith [sq_nonneg (poincareW y)]

theorem poincareSublevel_of_neg (n : ℕ) {r : ℝ} (hr : r < 0) : poincareSublevel n r = ∅ := by
  ext y; simp only [mem_poincareSublevel_iff, mem_empty_iff_false, iff_false, not_and]
  intro hle _; linarith [sq_nonneg ‖poincareZ y‖]

theorem poincareSublevel_of_one_le (n : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    poincareSublevel n r = poincareHemisphere n := by
  ext y; simp only [mem_poincareSublevel_iff, and_iff_right_iff_imp]
  exact fun hy ↦ (norm_sq_poincareZ_le_one_of_mem_poincareHemisphere hy).trans hr

/-- Closed superlevel set `closure (ℬ \ ℬ_r)` inside the Poincaré hemisphere. -/
def poincareSuperlevel (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  closure (poincareHemisphere n \ poincareSublevel n r)

theorem poincareSuperlevel_def (n : ℕ) (r : ℝ) :
    poincareSuperlevel n r = closure (poincareHemisphere n \ poincareSublevel n r) := by rfl

theorem isClosed_poincareSuperlevel (n : ℕ) (r : ℝ) : IsClosed (poincareSuperlevel n r) :=
  isClosed_closure

theorem poincareSuperlevel_subset_poincareHemisphere (n : ℕ) (r : ℝ) :
    poincareSuperlevel n r ⊆ poincareHemisphere n :=
  closure_minimal Set.sdiff_subset (isClosed_poincareHemisphere n)

theorem isCompact_poincareSuperlevel (n : ℕ) (r : ℝ) : IsCompact (poincareSuperlevel n r) :=
  (isCompact_poincareHemisphere n).of_isClosed_subset (isClosed_poincareSuperlevel n r)
    (poincareSuperlevel_subset_poincareHemisphere n r)

theorem poincareHemisphere_diff_poincareSublevel_eq (n : ℕ) (r : ℝ) :
    poincareHemisphere n \ poincareSublevel n r =
      {y ∈ poincareHemisphere n | r < ‖poincareZ y‖ ^ 2} := by
  ext y; simp only [Set.mem_sdiff, mem_poincareSublevel_iff, mem_ofPred_eq, not_and]
  exact ⟨fun ⟨hy, h⟩ ↦ ⟨hy, lt_of_not_ge fun hle ↦ h hle hy⟩,
    fun ⟨hy, hr⟩ ↦ ⟨hy, fun hle _ ↦ not_lt_of_ge hle hr⟩⟩

theorem mem_poincareSuperlevel_of_gt {n : ℕ} {r : ℝ} {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ poincareHemisphere n) (hr : r < ‖poincareZ y‖ ^ 2) :
    y ∈ poincareSuperlevel n r := by
  apply subset_closure; rw [poincareHemisphere_diff_poincareSublevel_eq]; exact ⟨hy, hr⟩

/-- Every point in `poincareSuperlevel n r` lies on `poincareHemisphere n` and satisfies
`r ≤ ‖poincareZ y‖ ^ 2`. -/
theorem poincareSuperlevel_subset_ge (n : ℕ) (r : ℝ) :
    poincareSuperlevel n r ⊆ {y ∈ poincareHemisphere n | r ≤ ‖poincareZ y‖ ^ 2} := by
  have hcl : IsClosed {y ∈ poincareHemisphere n | r ≤ ‖poincareZ y‖ ^ 2} := by
    rw [show {y ∈ poincareHemisphere n | r ≤ ‖poincareZ y‖ ^ 2} =
      poincareHemisphere n ∩ {y | r ≤ ‖poincareZ y‖ ^ 2} by ext y; simp]
    exact (isClosed_poincareHemisphere n).inter
      (isClosed_le continuous_const (continuous_poincareZ.norm.pow 2))
  refine closure_minimal ?_ hcl
  rw [poincareHemisphere_diff_poincareSublevel_eq]; exact fun _ hy ↦ ⟨hy.1, hy.2.le⟩

theorem poincareSuperlevel_of_neg (n : ℕ) {r : ℝ} (hr : r < 0) :
    poincareSuperlevel n r = poincareHemisphere n := by
  rw [poincareSuperlevel_def, poincareSublevel_of_neg n hr, Set.sdiff_empty,
    (isClosed_poincareHemisphere n).closure_eq]

theorem poincareSuperlevel_of_one_le (n : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    poincareSuperlevel n r = ∅ := by
  rw [poincareSuperlevel_def, poincareSublevel_of_one_le n hr, Set.sdiff_self, closure_empty]

theorem poincareSuperlevel_zero_dim {r : ℝ} (hr : 0 ≤ r) : poincareSuperlevel 0 r = ∅ := by
  have hsub : poincareSublevel 0 r = poincareHemisphere 0 := by
    ext y; simp only [mem_poincareSublevel_iff, and_iff_right_iff_imp]
    intro _; rw [EuclideanSpace.real_norm_sq_eq]; simpa using hr
  rw [poincareSuperlevel_def, hsub, Set.sdiff_self, closure_empty]

/-- For `r ∈ (0, 1)`, the closed complement `poincareSuperlevel n r` coincides with the basic
semialgebraic superlevel set `{y ∈ poincareHemisphere n | r ≤ ‖poincareZ y‖ ^ 2}`. -/
theorem poincareSuperlevel_eq_ge_of_mem_Ioo (n : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    poincareSuperlevel n r = {y ∈ poincareHemisphere n | r ≤ ‖poincareZ y‖ ^ 2} := by
  apply Set.Subset.antisymm (poincareSuperlevel_subset_ge n r)
  rintro y ⟨hy, hry⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_eq_empty, Finset.sum_empty] at hry
    linarith [hr.1]
  · rcases lt_or_eq_of_le hry with hgt | heq
    · exact mem_poincareSuperlevel_of_gt hy hgt
    · obtain ⟨hy_norm, hy_w⟩ := mem_poincareHemisphere_iff.mp hy
      have hw_eq : poincareW y = Real.sqrt (1 - r) := by
        have hsum := norm_sq_poincareZ_add_poincareW_sq y
        rw [hy_norm, ← heq] at hsum
        rw [← show poincareW y ^ 2 = 1 - r by linarith, Real.sqrt_sq hy_w]
      let δ : ℕ → ℝ := fun k ↦ (1 - r) / ((k : ℝ) + 2)
      have hδ_pos : ∀ k, 0 < δ k := fun k ↦ div_pos (sub_pos.mpr hr.2) (by positivity)
      have hδ_le : ∀ k, 0 ≤ 1 - r - δ k := fun k ↦ by
        have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        linarith [div_le_self (sub_pos.mpr hr.2).le hk]
      have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      let u : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦
        poincarePair (Real.sqrt ((r + δ k) / r) • poincareZ y) (Real.sqrt (1 - r - δ k))
      have hu_mem : ∀ k, u k ∈ poincareHemisphere n \ poincareSublevel n r := fun k ↦ by
        have hr_pos : 0 < r := hr.1
        have hrad_nn : 0 ≤ (r + δ k) / r := div_nonneg (by linarith [hδ_pos k]) hr_pos.le
        have huz : ‖poincareZ (u k)‖ ^ 2 = r + δ k := by
          dsimp [u]
          rw [poincareZ_poincarePair, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            mul_pow, Real.sq_sqrt hrad_nn, ← heq, div_mul_cancel₀ _ hr_pos.ne']
        rw [poincareHemisphere_diff_poincareSublevel_eq]
        refine ⟨mem_poincareHemisphere_iff.mpr ⟨?_, by simp [u, Real.sqrt_nonneg]⟩,
          by linarith [hδ_pos k]⟩
        dsimp [u]
        rw [norm_sq_poincarePair, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt hrad_nn, ← heq, div_mul_cancel₀ _ hr_pos.ne', Real.sq_sqrt (hδ_le k)]
        ring
      have hu_tendsto : Tendsto u atTop (𝓝 y) := by
        have hdiv : Tendsto (fun k ↦ (r + δ k) / r) atTop (𝓝 1) := by
          have := ((tendsto_const_nhds (x := r)).add hδ_tendsto).div_const r
          simpa [div_self hr.1.ne'] using this
        have h1 : Tendsto (fun k ↦ Real.sqrt ((r + δ k) / r)) atTop (𝓝 1) := by
          have := (Real.continuous_sqrt.tendsto 1).comp hdiv
          simpa [Function.comp_def] using this
        have hsub : Tendsto (fun k ↦ 1 - r - δ k) atTop (𝓝 (1 - r)) := by
          simpa using (tendsto_const_nhds (x := 1 - r)).sub hδ_tendsto
        have h2 : Tendsto (fun k ↦ Real.sqrt (1 - r - δ k)) atTop (𝓝 (poincareW y)) := by
          rw [hw_eq]; exact (Real.continuous_sqrt.tendsto (1 - r)).comp hsub
        rw [← show poincarePair ((1 : ℝ) • poincareZ y) (poincareW y) = y by
          rw [one_smul, poincarePair_poincareZ_poincareW]]
        exact (continuous_poincarePair.tendsto ((1 : ℝ) • poincareZ y, poincareW y)).comp
          ((h1.smul (tendsto_const_nhds (x := poincareZ y))).prodMk_nhds h2)
      exact mem_closure_of_tendsto hu_tendsto (Eventually.of_forall hu_mem)

/-- When `1 ≤ n`, the closed complement `poincareSuperlevel n 0` equals the entire Poincaré
hemisphere `poincareHemisphere n`. -/
theorem poincareSuperlevel_zero_eq {n : ℕ} (hn : 1 ≤ n) :
    poincareSuperlevel n 0 = poincareHemisphere n := by
  apply Set.Subset.antisymm (poincareSuperlevel_subset_poincareHemisphere n 0)
  intro y hy
  rcases lt_or_ge 0 (‖poincareZ y‖ ^ 2) with hpos | hle
  · exact mem_poincareSuperlevel_of_gt hy hpos
  · obtain ⟨hy_norm, hy_w⟩ := mem_poincareHemisphere_iff.mp hy
    have hz0 : poincareZ y = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    have hw1 : poincareW y = 1 := by
      have hsum := norm_sq_poincareZ_add_poincareW_sq y
      rw [hz0, norm_zero, zero_pow two_ne_zero, zero_add, hy_norm] at hsum
      exact (sq_eq_sq₀ hy_w zero_le_one).mp (by simpa using hsum)
    have hy_eq : y = poincarePair 0 1 := by rw [← poincarePair_poincareZ_poincareW y, hz0, hw1]
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he₀ : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
    let θ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    have hθ_pos : ∀ k, 0 < θ k := fun k ↦ div_pos one_pos (by positivity)
    have hθ_sq_le : ∀ k, 0 ≤ 1 - θ k ^ 2 := fun k ↦ by
      have hle1 : θ k ≤ 1 := div_le_one_of_le₀
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      nlinarith [hθ_pos k]
    have hθ_tendsto : Tendsto θ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let u : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦
      poincarePair (θ k • e₀) (Real.sqrt (1 - θ k ^ 2))
    have hu_mem : ∀ k, u k ∈ poincareHemisphere n \ poincareSublevel n 0 := fun k ↦ by
      rw [poincareHemisphere_diff_poincareSublevel_eq]
      have hnorm : ‖θ k • e₀‖ ^ 2 = θ k ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (hθ_pos k).le, mul_pow, he₀, mul_one]
      refine ⟨mem_poincareHemisphere_iff.mpr ⟨?_, by simp [u, Real.sqrt_nonneg]⟩, ?_⟩
      · dsimp [u]; rw [norm_sq_poincarePair, hnorm, Real.sq_sqrt (hθ_sq_le k)]; ring
      · dsimp [u]; rw [poincareZ_poincarePair, hnorm]; exact sq_pos_of_pos (hθ_pos k)
    have hu_tendsto : Tendsto u atTop (𝓝 y) := by
      have hsub : Tendsto (fun k ↦ 1 - θ k ^ 2) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hθ_tendsto.pow 2)
      have hsqrt : Tendsto (fun k ↦ Real.sqrt (1 - θ k ^ 2)) atTop (𝓝 1) := by
        have := (Real.continuous_sqrt.tendsto 1).comp hsub
        simpa [Function.comp_def] using this
      rw [hy_eq, show (0 : EuclideanSpace ℝ (Fin n)) = (0 : ℝ) • e₀ by simp]
      exact (continuous_poincarePair.tendsto ((0 : ℝ) • e₀, (1 : ℝ))).comp
        ((hθ_tendsto.smul (tendsto_const_nhds (x := e₀))).prodMk_nhds hsqrt)
    exact mem_closure_of_tendsto hu_tendsto (Eventually.of_forall hu_mem)

/-- Feasibility of a measure triple `(μ₀, ν, νT)` for the compactified reachability linear program
at candidate level `r` and discount rate `α`. -/
def IsReachabilityLPFeasible {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) (α r : ℝ)
    (μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  IsClockLiouvilleSolution (poincareHemisphere n) Y₀ (evalPoincarePolyField f) α μ₀ ν νT ∧
    IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ poincareSublevel n r) ν ∧
    IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ poincareSuperlevel n r) νT ∧
    μ₀.real Set.univ = 1

theorem isReachabilityLPFeasible_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) (α r : ℝ)
    (μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin (n + 1)))) :
    IsReachabilityLPFeasible f Y₀ α r μ₀ ν νT =
      (IsClockLiouvilleSolution (poincareHemisphere n) Y₀ (evalPoincarePolyField f) α μ₀ ν νT ∧
        IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ poincareSublevel n r) ν ∧
        IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ poincareSuperlevel n r) νT ∧
        μ₀.real Set.univ = 1) := by rfl

@[simp, grind =]
theorem isReachabilityLPFeasible_iff {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))} {α r : ℝ}
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin (n + 1)))} :
    IsReachabilityLPFeasible f Y₀ α r μ₀ ν νT ↔
      IsClockLiouvilleSolution (poincareHemisphere n) Y₀ (evalPoincarePolyField f) α μ₀ ν νT ∧
        IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ poincareSublevel n r) ν ∧
        IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ poincareSuperlevel n r) νT ∧
        μ₀.real Set.univ = 1 := by rfl

/-- Every feasible triple `(μ₀, ν, νT)` satisfies the normalized mass balance
`α * ν.real Set.univ + νT.real Set.univ = 1`. -/
theorem IsReachabilityLPFeasible.mass_eq {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))} {α r : ℝ}
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin (n + 1)))}
    (h : IsReachabilityLPFeasible f Y₀ α r μ₀ ν νT) :
    α * ν.real Set.univ + νT.real Set.univ = 1 :=
  h.1.mass_eq.trans h.2.2.2

/-- For every feasible triple `(μ₀, ν, νT)`, the initial measure `μ₀` is a Borel probability
measure supported on `{1} × Y₀`. -/
theorem IsReachabilityLPFeasible.isProbSupported_init {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))} {α r : ℝ}
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin (n + 1)))}
    (h : IsReachabilityLPFeasible f Y₀ α r μ₀ ν νT) :
    IsProbSupported ({(1 : ℝ)} ×ˢ Y₀) μ₀ := by
  have hfin : IsFiniteMeasure μ₀ := h.1.isFiniteMeasure_init
  have huniv : μ₀ Set.univ = 1 :=
    (ENNReal.toReal_eq_one_iff (μ₀ Set.univ)).mp h.2.2.2
  exact isProbSupported_iff.mpr ⟨⟨huniv⟩, (isClockLiouvilleSolution_iff.mp h.1).1.compl_eq_zero⟩

theorem IsReachabilityLPFeasible.term_mass_le_one {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {α r : ℝ} (hα : 0 ≤ α) {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin (n + 1)))}
    (h : IsReachabilityLPFeasible f Y₀ α r μ₀ ν νT) :
    νT.real Set.univ ≤ 1 := by
  have hmass := h.mass_eq
  linarith [mul_nonneg hα (measureReal_nonneg (μ := ν) (s := Set.univ))]

/-- Optimal value `β(r)` of the compactified reachability measure linear program over feasible
discounted clock measures. -/
noncomputable def reachabilityLP {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) (α r : ℝ) : ℝ :=
  sSup {m : ℝ | ∃ μ₀ ν νT, IsReachabilityLPFeasible f Y₀ α r μ₀ ν νT ∧ m = νT.real Set.univ}

theorem reachabilityLP_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) (α r : ℝ) :
    reachabilityLP f Y₀ α r =
      sSup {m : ℝ | ∃ μ₀ ν νT,
        IsReachabilityLPFeasible f Y₀ α r μ₀ ν νT ∧ m = νT.real Set.univ} := by rfl

theorem bddAbove_reachabilityLP_set {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) {α : ℝ} (hα : 0 ≤ α) (r : ℝ) :
    BddAbove {m : ℝ | ∃ μ₀ ν νT,
      IsReachabilityLPFeasible f Y₀ α r μ₀ ν νT ∧ m = νT.real Set.univ} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨μ₀, ν, νT, hfeas, rfl⟩
  exact hfeas.term_mass_le_one hα

theorem le_reachabilityLP_of_feasible {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))} {α r : ℝ} (hα : 0 ≤ α)
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin (n + 1)))}
    (h : IsReachabilityLPFeasible f Y₀ α r μ₀ ν νT) :
    νT.real Set.univ ≤ reachabilityLP f Y₀ α r :=
  le_csSup (bddAbove_reachabilityLP_set f Y₀ hα r) ⟨μ₀, ν, νT, h, rfl⟩

/-- First-hitting-time stopped-trajectory construction: if an admissible trajectory `y` on
`poincareHemisphere n` attains `r ≤ ‖poincareZ (y t₁)‖ ^ 2` at some `t₁ ∈ timeInterval τ` with
`r < 1` and `0 < r ∨ 1 ≤ n`, then stopping `y` at its first hitting time `τ₀ ∈ [0, t₁]` produces a
feasible reachability LP triple with terminal mass `Real.exp (-α * τ₀)`. -/
theorem exists_feasible_stopped_at_first_hit {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {α r : ℝ} (hα : 0 < α) (hr1 : r < 1) (hrn : 0 < r ∨ 1 ≤ n)
    {τ : ℝ≥0∞} {y : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    (hy : IsAdmissibleTrajectory (poincareHemisphere n) Y₀ (evalPoincarePolyField f) τ y)
    {t₁ : ℝ} (ht₁ : t₁ ∈ timeInterval τ) (hhit : r ≤ ‖poincareZ (y t₁)‖ ^ 2) :
    ∃ τ₀ ∈ Set.Icc 0 t₁,
      IsReachabilityLPFeasible f Y₀ α r
        (trajClockInitialMeasure (y 0))
        (trajClockOccupationMeasure α (ENNReal.ofReal τ₀) y)
        (trajClockTerminalMeasure α (ENNReal.ofReal τ₀) y) ∧
      (trajClockTerminalMeasure α (ENNReal.ofReal τ₀) y).real Set.univ = Real.exp (-α * τ₀) := by
  have ht₁_nn : 0 ≤ t₁ := nonneg_of_mem_timeInterval ht₁
  have hIcc_sub : Set.Icc 0 t₁ ⊆ timeInterval τ := by
    by_cases htop : τ = ⊤
    · rw [htop, timeInterval_top]; exact Set.Icc_subset_Ici_self
    · rw [timeInterval_of_ne_top htop] at ht₁ ⊢; exact Set.Icc_subset_Icc_right ht₁.2
  have hofReal_le : ENNReal.ofReal t₁ ≤ τ := by
    by_cases htop : τ = ⊤
    · rw [htop]; exact le_top
    · rw [timeInterval_of_ne_top htop] at ht₁
      exact ENNReal.ofReal_le_of_le_toReal ht₁.2
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min t₁ s)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s, clamp s ∈ Set.Icc 0 t₁ := fun s ↦
    ⟨le_max_left 0 _, max_le ht₁_nn (min_le_left t₁ s)⟩
  have hclamp_id : ∀ s ∈ Set.Icc 0 t₁, clamp s = s := fun s hs ↦ by
    dsimp [clamp]; rw [min_eq_right hs.2, max_eq_right hs.1]
  let S : Set ℝ := {s ∈ Set.Icc 0 t₁ | r ≤ ‖poincareZ (y s)‖ ^ 2}
  have hS_eq : S = Set.Icc 0 t₁ ∩ {s | r ≤ ‖poincareZ (y (clamp s))‖ ^ 2} := by
    ext s; simp only [S, mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
    intro hs; rw [hclamp_id s hs]
  have hφ_cont : Continuous (fun s ↦ ‖poincareZ (y (clamp s))‖ ^ 2) :=
    ((continuous_poincareZ.norm.pow 2).comp_continuousOn
      (hy.continuousOn.mono hIcc_sub)).comp_continuous hclamp_cont hclamp_mem
  have hS_comp : IsCompact S := by
    rw [hS_eq]; exact isCompact_Icc.inter_right (isClosed_le continuous_const hφ_cont)
  have hS_ne : S.Nonempty := ⟨t₁, ⟨ht₁_nn, le_rfl⟩, hhit⟩
  let τ₀ : ℝ := sInf S
  have hτ₀_mem : τ₀ ∈ S := hS_comp.sInf_mem hS_ne
  obtain ⟨hτ₀_Icc, hτ₀_hit⟩ := hτ₀_mem
  have hτ₀_le_τ : ENNReal.ofReal τ₀ ≤ τ :=
    (ENNReal.ofReal_le_ofReal hτ₀_Icc.2).trans hofReal_le
  have hy_stop : IsAdmissibleTrajectory (poincareHemisphere n) Y₀ (evalPoincarePolyField f)
      (ENNReal.ofReal τ₀) y := hy.stopAt hτ₀_le_τ
  have hsol := isClockLiouvilleSolution_of_admissible hα hy_stop
  have hocc : IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ poincareSublevel n r)
      (trajClockOccupationMeasure α (ENNReal.ofReal τ₀) y) := by
    refine isRadonSupported_trajClockOccupationMeasure hα hy_stop.continuousOn fun t ht ↦ ?_
    rw [activeTimeSet_ofReal hτ₀_Icc.1] at ht
    have ht_Icc : t ∈ Set.Icc 0 t₁ := ⟨ht.1, ht.2.le.trans hτ₀_Icc.2⟩
    have ht_not_S : t ∉ S := fun hm ↦ not_le_of_gt ht.2 (csInf_le hS_comp.bddBelow hm)
    have hlt : ‖poincareZ (y t)‖ ^ 2 < r := by
      by_contra hge; exact ht_not_S ⟨ht_Icc, not_lt.mp hge⟩
    exact ⟨hlt.le, hy.mem_state (hIcc_sub ht_Icc)⟩
  have hy_τ₀_hem : y τ₀ ∈ poincareHemisphere n := hy.mem_state (hIcc_sub hτ₀_Icc)
  have hy_τ₀_sup : y τ₀ ∈ poincareSuperlevel n r := by
    rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
    · rw [poincareSuperlevel_of_neg n hr_neg]; exact hy_τ₀_hem
    · rw [poincareSuperlevel_zero_eq (hrn.resolve_left (lt_irrefl 0))]; exact hy_τ₀_hem
    · rw [poincareSuperlevel_eq_ge_of_mem_Ioo n ⟨hr_pos, hr1⟩]; exact ⟨hy_τ₀_hem, hτ₀_hit⟩
  have hterm : IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ poincareSuperlevel n r)
      (trajClockTerminalMeasure α (ENNReal.ofReal τ₀) y) := by
    refine isRadonSupported_trajClockTerminalMeasure hα.le fun _ ↦ ?_
    rwa [ENNReal.toReal_ofReal hτ₀_Icc.1]
  have hinit_mass : (trajClockInitialMeasure (y 0)).real Set.univ = 1 := by
    rw [trajClockInitialMeasure_def]; simp
  have hterm_mass : (trajClockTerminalMeasure α (ENNReal.ofReal τ₀) y).real Set.univ =
      Real.exp (-α * τ₀) := by
    rw [trajClockTerminalMeasure_real_univ_of_ne_top α ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hτ₀_Icc.1]
  exact ⟨τ₀, hτ₀_Icc, ⟨hsol, hocc, hterm, hinit_mass⟩, hterm_mass⟩

/-- Quantitative first-hitting-time lower bound: if an admissible trajectory attains
`r ≤ ‖poincareZ (y t₁)‖ ^ 2` at time `t₁ ∈ timeInterval τ` (with `r < 1` and `0 < r ∨ 1 ≤ n`),
then `Real.exp (-α * t₁) ≤ reachabilityLP f Y₀ α r`. -/
theorem exp_neg_mul_le_reachabilityLP_of_hit {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {α r : ℝ} (hα : 0 < α) (hr1 : r < 1) (hrn : 0 < r ∨ 1 ≤ n)
    {τ : ℝ≥0∞} {y : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    (hy : IsAdmissibleTrajectory (poincareHemisphere n) Y₀ (evalPoincarePolyField f) τ y)
    {t₁ : ℝ} (ht₁ : t₁ ∈ timeInterval τ) (hhit : r ≤ ‖poincareZ (y t₁)‖ ^ 2) :
    Real.exp (-α * t₁) ≤ reachabilityLP f Y₀ α r := by
  obtain ⟨τ₀, hτ₀_Icc, hfeas, hmass⟩ :=
    exists_feasible_stopped_at_first_hit hα hr1 hrn hy ht₁ hhit
  have hexp : Real.exp (-α * t₁) ≤ Real.exp (-α * τ₀) :=
    Real.exp_le_exp.mpr (by nlinarith [hτ₀_Icc.2])
  exact hexp.trans (hmass ▸ le_reachabilityLP_of_feasible hα.le hfeas)

/-- Strict positivity of `reachabilityLP f Y₀ α r` whenever an admissible trajectory attains
`r ≤ ‖poincareZ (y t₁)‖ ^ 2` at some `t₁ ∈ timeInterval τ` (`r < 1`, `0 < r ∨ 1 ≤ n`). -/
theorem reachabilityLP_pos_of_hit {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {α r : ℝ} (hα : 0 < α) (hr1 : r < 1) (hrn : 0 < r ∨ 1 ≤ n)
    {τ : ℝ≥0∞} {y : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    (hy : IsAdmissibleTrajectory (poincareHemisphere n) Y₀ (evalPoincarePolyField f) τ y)
    {t₁ : ℝ} (ht₁ : t₁ ∈ timeInterval τ) (hhit : r ≤ ‖poincareZ (y t₁)‖ ^ 2) :
    0 < reachabilityLP f Y₀ α r :=
  (Real.exp_pos (-α * t₁)).trans_le
    (exp_neg_mul_le_reachabilityLP_of_hit hα hr1 hrn hy ht₁ hhit)

/-- Feasibility of the reachability measure LP for every `r ≥ 0` when `Y₀ ⊆ poincareHemisphere n`
is nonempty and `0 < α`. -/
theorem nonempty_reachabilityLP_set {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hY₀_sub : Y₀ ⊆ poincareHemisphere n)
    (hY₀ : Y₀.Nonempty) {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 ≤ r) :
    {m : ℝ | ∃ μ₀ ν νT,
      IsReachabilityLPFeasible f Y₀ α r μ₀ ν νT ∧ m = νT.real Set.univ}.Nonempty := by
  obtain ⟨y₀, hy₀⟩ := hY₀
  obtain ⟨y, hy_c1, hy0, hy_sol, -⟩ :=
    existsUnique_globalTrajectory_poincarePolyField f (hY₀_sub hy₀)
  have hy_adm : IsAdmissibleTrajectory (poincareHemisphere n) Y₀ (evalPoincarePolyField f) ⊤ y := by
    rw [isAdmissibleTrajectory_iff, timeInterval_top]
    exact ⟨hy_c1, hy0 ▸ hy₀, fun t ht ↦ (hy_sol t ht).1, fun t ht ↦ (hy_sol t ht).2⟩
  by_cases hall : ∀ t ≥ 0, ‖poincareZ (y t)‖ ^ 2 ≤ r
  · have hsol := isClockLiouvilleSolution_of_admissible hα hy_adm
    have hocc : IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ poincareSublevel n r)
        (trajClockOccupationMeasure α ⊤ y) := by
      refine isRadonSupported_trajClockOccupationMeasure hα hy_adm.continuousOn fun t ht ↦ ?_
      rw [activeTimeSet_top] at ht
      exact ⟨hall t ht, (hy_sol t ht).1⟩
    have hterm : IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ poincareSuperlevel n r)
        (trajClockTerminalMeasure α ⊤ y) := by
      rw [trajClockTerminalMeasure_top]; exact isRadonSupported_zero _
    have hinit : (trajClockInitialMeasure (y 0)).real Set.univ = 1 := by
      rw [trajClockInitialMeasure_def]; simp
    exact ⟨(trajClockTerminalMeasure α ⊤ y).real Set.univ,
      trajClockInitialMeasure (y 0), trajClockOccupationMeasure α ⊤ y,
      trajClockTerminalMeasure α ⊤ y, ⟨hsol, hocc, hterm, hinit⟩, rfl⟩
  · push Not at hall
    obtain ⟨t₁, ht₁_nn, ht₁_gt⟩ := hall
    have hy_t₁ : y t₁ ∈ poincareHemisphere n := (hy_sol t₁ ht₁_nn).1
    have hr1 : r < 1 := ht₁_gt.trans_le (norm_sq_poincareZ_le_one_of_mem_poincareHemisphere hy_t₁)
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_eq_empty, Finset.sum_empty] at ht₁_gt
        linarith
      · exact hn
    obtain ⟨τ₀, -, hfeas, hmass⟩ := exists_feasible_stopped_at_first_hit hα hr1 (Or.inr hn1)
      hy_adm (by rw [timeInterval_top]; exact ht₁_nn) ht₁_gt.le
    exact ⟨Real.exp (-α * τ₀), _, _, _, hfeas, hmass.symm⟩

/-- For nonempty `Y₀ ⊆ poincareHemisphere n`, `0 < α`, and `0 ≤ r`, the reachability LP optimal
value `reachabilityLP f Y₀ α r` lies in `[0, 1]`. -/
theorem reachabilityLP_mem_Icc {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hY₀_sub : Y₀ ⊆ poincareHemisphere n)
    (hY₀ : Y₀.Nonempty) {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 ≤ r) :
    reachabilityLP f Y₀ α r ∈ Set.Icc (0 : ℝ) 1 := by
  have hne := nonempty_reachabilityLP_set f hY₀_sub hY₀ hα hr
  obtain ⟨m, ⟨μ₀, ν, νT, hfeas, rfl⟩⟩ := hne
  refine ⟨measureReal_nonneg.trans (le_reachabilityLP_of_feasible hα.le hfeas), ?_⟩
  rw [reachabilityLP_def]
  refine csSup_le ⟨νT.real Set.univ, μ₀, ν, νT, hfeas, rfl⟩ ?_
  rintro _ ⟨_, _, _, hf, rfl⟩
  exact hf.term_mass_le_one hα.le

theorem reachabilityLP_nonneg {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hY₀_sub : Y₀ ⊆ poincareHemisphere n)
    (hY₀ : Y₀.Nonempty) {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ reachabilityLP f Y₀ α r :=
  (reachabilityLP_mem_Icc f hY₀_sub hY₀ hα hr).1

theorem reachabilityLP_le_one {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hY₀_sub : Y₀ ⊆ poincareHemisphere n)
    (hY₀ : Y₀.Nonempty) {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 ≤ r) :
    reachabilityLP f Y₀ α r ≤ 1 :=
  (reachabilityLP_mem_Icc f hY₀_sub hY₀ hα hr).2

/-- At any level `r ≥ 1`, `poincareSuperlevel n r = ∅`, so every feasible terminal measure vanishes
and `reachabilityLP f Y₀ α r = 0`. -/
theorem reachabilityLP_eq_zero_of_one_le {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hY₀_sub : Y₀ ⊆ poincareHemisphere n)
    (hY₀ : Y₀.Nonempty) {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 1 ≤ r) :
    reachabilityLP f Y₀ α r = 0 := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  apply le_antisymm _ (reachabilityLP_nonneg f hY₀_sub hY₀ hα hr0)
  rw [reachabilityLP_def]
  refine csSup_le (nonempty_reachabilityLP_set f hY₀_sub hY₀ hα hr0) ?_
  rintro _ ⟨_, _, νT, hfeas, rfl⟩
  have hsupp := hfeas.2.2.1.compl_eq_zero
  rw [poincareSuperlevel_of_one_le n hr, Set.prod_empty, Set.compl_empty] at hsupp
  simp [measureReal_def, hsupp]

/-- Upper-bound trajectory soundness of the reachability measure LP: if `0 < α`, `0 ≤ r`, and
`reachabilityLP f Y₀ α r = 0`, then `‖poincareZ (y t)‖ ^ 2 ≤ r` along every admissible trajectory
`y` on `poincareHemisphere n` starting in `Y₀` and at every time `t ∈ timeInterval τ`. -/
theorem norm_sq_poincareZ_le_of_reachabilityLP_eq_zero {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) (hβ : reachabilityLP f Y₀ α r = 0)
    {τ : ℝ≥0∞} {y : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    (hy : IsAdmissibleTrajectory (poincareHemisphere n) Y₀ (evalPoincarePolyField f) τ y)
    {t : ℝ} (ht : t ∈ timeInterval τ) :
    ‖poincareZ (y t)‖ ^ 2 ≤ r := by
  rcases le_or_gt 1 r with hr1 | hr1
  · exact (norm_sq_poincareZ_le_one_of_mem_poincareHemisphere (hy.mem_state ht)).trans hr1
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [EuclideanSpace.real_norm_sq_eq]; simpa using hr
    · by_contra hgt
      push Not at hgt
      have hpos := reachabilityLP_pos_of_hit hα hr1 (Or.inr hn) hy ht hgt.le
      linarith

/-! ### Part 2: Moment–SOS Semidefinite Hierarchy and Return to Original Coordinates -/

/-- Evaluates a joint clock-state polynomial `P ∈ ℝ[s, y₁, …, y_{n+1}]` at `(s, y) ∈ ℝ × ℝⁿ⁺¹`,
where variable `0` evaluates to the artificial clock `s` and variable `Fin.succ j` evaluates to
`yⱼ`. -/
noncomputable def evalClockPoincare {n : ℕ} (P : MvPolynomial (Fin (n + 2)) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  MvPolynomial.eval (Fin.cons p.1 (fun j ↦ p.2.ofLp j)) P

theorem evalClockPoincare_def {n : ℕ} (P : MvPolynomial (Fin (n + 2)) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare P p = MvPolynomial.eval (Fin.cons p.1 (fun j ↦ p.2.ofLp j)) P := by rfl
@[simp] theorem evalClockPoincare_C {n : ℕ} (c : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare (MvPolynomial.C c) p = c := by simp [evalClockPoincare]
@[simp] theorem evalClockPoincare_X_zero {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare (MvPolynomial.X 0) p = p.1 := by simp [evalClockPoincare]
@[simp] theorem evalClockPoincare_X_succ {n : ℕ} (j : Fin (n + 1))
    (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare (MvPolynomial.X (Fin.succ j)) p = p.2.ofLp j := by simp [evalClockPoincare]
@[simp] theorem evalClockPoincare_zero {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare 0 p = 0 := by simp [evalClockPoincare]
@[simp] theorem evalClockPoincare_one {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare 1 p = 1 := by simp [evalClockPoincare]
@[simp] theorem evalClockPoincare_add {n : ℕ} (P Q : MvPolynomial (Fin (n + 2)) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare (P + Q) p = evalClockPoincare P p + evalClockPoincare Q p := by
  simp [evalClockPoincare]
@[simp] theorem evalClockPoincare_sub {n : ℕ} (P Q : MvPolynomial (Fin (n + 2)) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare (P - Q) p = evalClockPoincare P p - evalClockPoincare Q p := by
  simp [evalClockPoincare]
@[simp] theorem evalClockPoincare_mul {n : ℕ} (P Q : MvPolynomial (Fin (n + 2)) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare (P * Q) p = evalClockPoincare P p * evalClockPoincare Q p := by
  simp [evalClockPoincare]
@[simp] theorem evalClockPoincare_neg {n : ℕ} (P : MvPolynomial (Fin (n + 2)) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare (-P) p = -evalClockPoincare P p := by simp [evalClockPoincare]
@[simp] theorem evalClockPoincare_pow {n : ℕ} (P : MvPolynomial (Fin (n + 2)) ℝ) (m : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare (P ^ m) p = evalClockPoincare P p ^ m := by simp [evalClockPoincare]
@[simp] theorem evalClockPoincare_smul {n : ℕ} (c : ℝ) (P : MvPolynomial (Fin (n + 2)) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare (c • P) p = c * evalClockPoincare P p := by simp [evalClockPoincare]
@[simp] theorem evalClockPoincare_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → MvPolynomial (Fin (n + 2)) ℝ) (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare (∑ i ∈ s, F i) p = ∑ i ∈ s, evalClockPoincare (F i) p := by
  simp [evalClockPoincare]
@[simp] theorem evalClockPoincare_rename_succ {n : ℕ} (Q : MvPolynomial (Fin (n + 1)) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare (MvPolynomial.rename Fin.succ Q) p = evalEuclid Q p.2 := by
  rw [evalClockPoincare_def, evalEuclid_def, MvPolynomial.eval_rename]; rfl

/-- Evaluation of any joint clock-state polynomial `P` on `ℝ × ℝⁿ⁺¹` is smooth (`C^∞`). -/
@[fun_prop]
theorem contDiff_evalClockPoincare {n : ℕ} (P : MvPolynomial (Fin (n + 2)) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (evalClockPoincare P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [funext (evalClockPoincare_C a)]; exact contDiff_const
  | add P Q hP hQ => rw [funext (evalClockPoincare_add P Q)]; exact hP.add hQ
  | mul_X P k hP =>
    rw [funext (evalClockPoincare_mul P (MvPolynomial.X k))]
    refine hP.mul (Fin.cases ?_ (fun j ↦ ?_) k)
    · rw [funext evalClockPoincare_X_zero]; exact contDiff_fst
    · rw [funext (evalClockPoincare_X_succ j)]
      exact (contDiff_piLp_apply (p := 2) (i := j)).comp contDiff_snd

@[fun_prop]
theorem continuous_evalClockPoincare {n : ℕ} (P : MvPolynomial (Fin (n + 2)) ℝ) :
    Continuous (evalClockPoincare P) := (contDiff_evalClockPoincare P).continuous

/-- Because `poincareHemisphere n` is compact, every polynomial `evalClockPoincare P` belongs to
the discounted clock Liouville test space `IsClockTest`. -/
theorem isClockTest_evalClockPoincare {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (α : ℝ) (P : MvPolynomial (Fin (n + 2)) ℝ) :
    IsClockTest (poincareHemisphere n) (evalPoincarePolyField f) α (evalClockPoincare P) := by
  have hf_cont : ContinuousOn (evalPoincarePolyField f) (poincareHemisphere n) := by
    rw [funext (evalPoincarePolyField_def f)]
    exact (continuous_evalPolyField (poincarePolyField f)).continuousOn
  rw [isClockTest_iff_contDiffOn_of_isCompact (isCompact_poincareHemisphere n) hf_cont]
  exact (contDiff_evalClockPoincare P).contDiffOn.of_le (by simp)

/-- Algebraic discounted clock Liouville operator on `ℝ[s, y₁, …, y_{n+1}]`, sending `P` to
`-α s (∂P / ∂s) + ∑ j, (∂P / ∂yⱼ) (f_p)ⱼ(y) - α P`. -/
noncomputable def polyClockLiouvilleOp {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) (α : ℝ)
    (P : MvPolynomial (Fin (n + 2)) ℝ) : MvPolynomial (Fin (n + 2)) ℝ :=
  -MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.pderiv 0 P +
    (∑ j : Fin (n + 1),
      MvPolynomial.pderiv (Fin.succ j) P * MvPolynomial.rename Fin.succ (poincarePolyField f j)) -
    MvPolynomial.C α * P

theorem polyClockLiouvilleOp_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) (α : ℝ)
    (P : MvPolynomial (Fin (n + 2)) ℝ) :
    polyClockLiouvilleOp f α P =
      -MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.pderiv 0 P +
        (∑ j : Fin (n + 1), MvPolynomial.pderiv (Fin.succ j) P *
          MvPolynomial.rename Fin.succ (poincarePolyField f j)) -
        MvPolynomial.C α * P := by rfl
@[simp] theorem polyClockLiouvilleOp_zero {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) (α : ℝ) :
    polyClockLiouvilleOp f α 0 = 0 := by simp [polyClockLiouvilleOp_def]
@[simp] theorem polyClockLiouvilleOp_one {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) (α : ℝ) :
    polyClockLiouvilleOp f α 1 = -MvPolynomial.C α := by simp [polyClockLiouvilleOp_def]
@[simp] theorem polyClockLiouvilleOp_C {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) (α c : ℝ) :
    polyClockLiouvilleOp f α (MvPolynomial.C c) = -MvPolynomial.C (α * c) := by
  simp [polyClockLiouvilleOp_def, map_mul]

private noncomputable def clockPoincareCoordCLM {n : ℕ} (k : Fin (n + 2)) :
    (ℝ × EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ℝ :=
  Fin.cases (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (n + 1))))) k

private theorem evalClockPoincare_X_eq_coordCLM {n : ℕ} (k : Fin (n + 2)) :
    evalClockPoincare (MvPolynomial.X k) = ⇑(clockPoincareCoordCLM k) := by
  ext p; refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp [clockPoincareCoordCLM]

private theorem hasFDerivAt_evalClockPoincare_X {n : ℕ} (k : Fin (n + 2))
    (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt (evalClockPoincare (MvPolynomial.X k)) (clockPoincareCoordCLM k) p := by
  rw [evalClockPoincare_X_eq_coordCLM]; exact (clockPoincareCoordCLM k).hasFDerivAt

private theorem hasFDerivAt_evalClockPoincare {n : ℕ} (P : MvPolynomial (Fin (n + 2)) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt (evalClockPoincare P)
      (∑ k : Fin (n + 2), evalClockPoincare (MvPolynomial.pderiv k P) p •
        clockPoincareCoordCLM k) p := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h0 : (∑ k : Fin (n + 2),
        evalClockPoincare (MvPolynomial.pderiv k (MvPolynomial.C a)) p •
          clockPoincareCoordCLM k) = 0 := by simp
    rw [h0, funext (evalClockPoincare_C a)]; exact hasFDerivAt_const a p
  | add P Q hP hQ =>
    have hsum : (∑ k : Fin (n + 2),
          evalClockPoincare (MvPolynomial.pderiv k (P + Q)) p • clockPoincareCoordCLM k) =
        (∑ k : Fin (n + 2),
          evalClockPoincare (MvPolynomial.pderiv k P) p • clockPoincareCoordCLM k) +
        (∑ k : Fin (n + 2),
          evalClockPoincare (MvPolynomial.pderiv k Q) p • clockPoincareCoordCLM k) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by simp [add_smul]
    rw [hsum, funext (evalClockPoincare_add P Q)]; exact hP.add hQ
  | mul_X P m hP =>
    have hm := hP.mul (hasFDerivAt_evalClockPoincare_X m p)
    rw [funext (evalClockPoincare_mul P (MvPolynomial.X m))]
    convert hm using 1
    simp_rw [MvPolynomial.pderiv_mul, evalClockPoincare_add, evalClockPoincare_mul, add_smul,
      Finset.sum_add_distrib]
    have h1 : (∑ k : Fin (n + 2),
          (evalClockPoincare (MvPolynomial.pderiv k P) p *
            evalClockPoincare (MvPolynomial.X m) p) • clockPoincareCoordCLM k) =
        evalClockPoincare (MvPolynomial.X m) p •
          ∑ k : Fin (n + 2),
            evalClockPoincare (MvPolynomial.pderiv k P) p • clockPoincareCoordCLM k := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm]
    have h2 : (∑ k : Fin (n + 2),
          (evalClockPoincare P p *
            evalClockPoincare (MvPolynomial.pderiv k (MvPolynomial.X m)) p) •
            clockPoincareCoordCLM k) =
        evalClockPoincare P p • clockPoincareCoordCLM m := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm
        rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hkm), evalClockPoincare_zero, mul_zero, zero_smul]
      · intro hmem; exact absurd (Finset.mem_univ m) hmem
    rw [h1, h2]; exact add_comm _ _

/-- Exact algebraic-analytic bridge: on the compact-clock slab `[0, 1] × ℝⁿ⁺¹`, evaluating
`polyClockLiouvilleOp f α P` agrees pointwise with `clockLiouvilleOp` applied to
`evalClockPoincare P`. -/
theorem evalClockPoincare_polyClockLiouvilleOp {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (α : ℝ) (P : MvPolynomial (Fin (n + 2)) ℝ)
    {p : ℝ × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    evalClockPoincare (polyClockLiouvilleOp f α P) p =
      clockLiouvilleOp (evalPoincarePolyField f) α (evalClockPoincare P) p := by
  have hfderiv : fderivWithin ℝ (evalClockPoincare P) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) p =
      ∑ k : Fin (n + 2),
        evalClockPoincare (MvPolynomial.pderiv k P) p • clockPoincareCoordCLM k :=
    (hasFDerivAt_evalClockPoincare P p).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Icc_prod_univ (n + 1) p hp)
  rw [clockLiouvilleOp_def, hfderiv, sum_apply, Fin.sum_univ_succ, polyClockLiouvilleOp_def,
    evalClockPoincare_sub, evalClockPoincare_add, evalClockPoincare_sum]
  have h0 : (evalClockPoincare (MvPolynomial.pderiv 0 P) p • clockPoincareCoordCLM 0)
        (-α * p.1, evalPoincarePolyField f p.2) =
      evalClockPoincare (-MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.pderiv 0 P) p := by
    simp [clockPoincareCoordCLM]; ring
  have hsucc : ∑ j : Fin (n + 1),
        (evalClockPoincare (MvPolynomial.pderiv (Fin.succ j) P) p •
          clockPoincareCoordCLM (Fin.succ j)) (-α * p.1, evalPoincarePolyField f p.2) =
      ∑ j : Fin (n + 1), evalClockPoincare
        (MvPolynomial.pderiv (Fin.succ j) P *
          MvPolynomial.rename Fin.succ (poincarePolyField f j)) p := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [clockPoincareCoordCLM, evalPoincarePolyField_def, evalPolyField_ofLp]
  rw [h0, hsucc, evalClockPoincare_mul (MvPolynomial.C α) P, evalClockPoincare_C]

/-- Sphere defining polynomial `h_ℬ(y) = 1 - ∑_{j=1}^{n+1} yⱼ²` in `ℝ[s, y₁, …, y_{n+1}]`. -/
noncomputable def poincareSpherePoly (n : ℕ) : MvPolynomial (Fin (n + 2)) ℝ :=
  1 - ∑ j : Fin (n + 1), MvPolynomial.X (Fin.succ j) ^ 2
theorem poincareSpherePoly_def (n : ℕ) :
    poincareSpherePoly n = 1 - ∑ j : Fin (n + 1), MvPolynomial.X (Fin.succ j) ^ 2 := by rfl
@[simp] theorem evalClockPoincare_poincareSpherePoly {n : ℕ}
    (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare (poincareSpherePoly n) p = 1 - ‖p.2‖ ^ 2 := by
  rw [poincareSpherePoly_def, EuclideanSpace.real_norm_sq_eq]; simp

/-- Initial-clock equality polynomial `s - 1` in `ℝ[s, y₁, …, y_{n+1}]`. -/
noncomputable def clockOnePoly (n : ℕ) : MvPolynomial (Fin (n + 2)) ℝ := MvPolynomial.X 0 - 1
theorem clockOnePoly_def (n : ℕ) : clockOnePoly n = MvPolynomial.X 0 - 1 := by rfl
@[simp] theorem evalClockPoincare_clockOnePoly {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare (clockOnePoly n) p = p.1 - 1 := by simp [clockOnePoly_def]

/-- Lower clock inequality polynomial `s` in `ℝ[s, y₁, …, y_{n+1}]`. -/
noncomputable def clockLowerPoly (n : ℕ) : MvPolynomial (Fin (n + 2)) ℝ := MvPolynomial.X 0
theorem clockLowerPoly_def (n : ℕ) : clockLowerPoly n = MvPolynomial.X 0 := by rfl
@[simp] theorem evalClockPoincare_clockLowerPoly {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare (clockLowerPoly n) p = p.1 := by simp [clockLowerPoly_def]

/-- Upper clock inequality polynomial `1 - s` in `ℝ[s, y₁, …, y_{n+1}]`. -/
noncomputable def clockUpperPoly (n : ℕ) : MvPolynomial (Fin (n + 2)) ℝ := 1 - MvPolynomial.X 0
theorem clockUpperPoly_def (n : ℕ) : clockUpperPoly n = 1 - MvPolynomial.X 0 := by rfl
@[simp] theorem evalClockPoincare_clockUpperPoly {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare (clockUpperPoly n) p = 1 - p.1 := by simp [clockUpperPoly_def]

/-- Hemisphere coordinate inequality polynomial `w = y_{n+1}` in `ℝ[s, y₁, …, y_{n+1}]`. -/
noncomputable def poincareWPoly (n : ℕ) : MvPolynomial (Fin (n + 2)) ℝ :=
  MvPolynomial.X (Fin.succ (Fin.last n))
theorem poincareWPoly_def (n : ℕ) :
    poincareWPoly n = MvPolynomial.X (Fin.succ (Fin.last n)) := by rfl
@[simp] theorem evalClockPoincare_poincareWPoly {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare (poincareWPoly n) p = poincareW p.2 := by
  rw [poincareWPoly_def, evalClockPoincare_X_succ, poincareW_def]

/-- Sublevel inequality polynomial `r - ∑_{i=1}^n zᵢ²` in `ℝ[s, y₁, …, y_{n+1}]`. -/
noncomputable def poincareSublevelPoly (n : ℕ) (r : ℝ) : MvPolynomial (Fin (n + 2)) ℝ :=
  MvPolynomial.C r - ∑ i : Fin n, MvPolynomial.X (Fin.succ (Fin.castSucc i)) ^ 2
theorem poincareSublevelPoly_def (n : ℕ) (r : ℝ) :
    poincareSublevelPoly n r =
      MvPolynomial.C r - ∑ i : Fin n, MvPolynomial.X (Fin.succ (Fin.castSucc i)) ^ 2 := by rfl
@[simp] theorem evalClockPoincare_poincareSublevelPoly {n : ℕ} (r : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare (poincareSublevelPoly n r) p = r - ‖poincareZ p.2‖ ^ 2 := by
  rw [poincareSublevelPoly_def, EuclideanSpace.real_norm_sq_eq]; simp

/-- Superlevel inequality polynomial `(∑_{i=1}^n zᵢ²) - r` in `ℝ[s, y₁, …, y_{n+1}]`. -/
noncomputable def poincareSuperlevelPoly (n : ℕ) (r : ℝ) : MvPolynomial (Fin (n + 2)) ℝ :=
  (∑ i : Fin n, MvPolynomial.X (Fin.succ (Fin.castSucc i)) ^ 2) - MvPolynomial.C r
theorem poincareSuperlevelPoly_def (n : ℕ) (r : ℝ) :
    poincareSuperlevelPoly n r =
      (∑ i : Fin n, MvPolynomial.X (Fin.succ (Fin.castSucc i)) ^ 2) - MvPolynomial.C r := by rfl
@[simp] theorem evalClockPoincare_poincareSuperlevelPoly {n : ℕ} (r : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare (poincareSuperlevelPoly n r) p = ‖poincareZ p.2‖ ^ 2 - r := by
  rw [poincareSuperlevelPoly_def, EuclideanSpace.real_norm_sq_eq]; simp

/-- Lifts the homogenized initial-set inequality polynomial `homogenizePoly (g i)` to
`ℝ[s, y₁, …, y_{n+1}]`. -/
noncomputable def initHomogenizedPoly {n N : ℕ} (g : Fin N → MvPolynomial (Fin n) ℝ)
    (i : Fin N) : MvPolynomial (Fin (n + 2)) ℝ :=
  MvPolynomial.rename Fin.succ (homogenizePoly (g i))
theorem initHomogenizedPoly_def {n N : ℕ} (g : Fin N → MvPolynomial (Fin n) ℝ) (i : Fin N) :
    initHomogenizedPoly g i = MvPolynomial.rename Fin.succ (homogenizePoly (g i)) := by rfl
@[simp] theorem evalClockPoincare_initHomogenizedPoly {n N : ℕ}
    (g : Fin N → MvPolynomial (Fin n) ℝ) (i : Fin N)
    (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    evalClockPoincare (initHomogenizedPoly g i) p =
      evalEuclid (homogenizePoly (g i)) p.2 := by simp [initHomogenizedPoly_def]

private theorem totalDegree_neg_le {σ : Type*} (q : MvPolynomial σ ℝ) :
    (-q).totalDegree ≤ q.totalDegree := by
  rw [show -q = (-1 : ℝ) • q by simp]; exact MvPolynomial.totalDegree_smul_le (-1 : ℝ) q

private theorem totalDegree_sum_X_sq_le {σ ι : Type*} (s : Finset ι) (v : ι → σ) :
    (∑ i ∈ s, (MvPolynomial.X (v i) : MvPolynomial σ ℝ) ^ 2).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ _ ↦
    (MvPolynomial.totalDegree_pow _ 2).trans (by simp))

private theorem totalDegree_poincareSpherePoly_le (n : ℕ) :
    (poincareSpherePoly n).totalDegree ≤ 2 := by
  rw [poincareSpherePoly_def, sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (by simp) ((totalDegree_neg_le _).trans (totalDegree_sum_X_sq_le _ _)))

private theorem totalDegree_clockOnePoly_le (n : ℕ) : (clockOnePoly n).totalDegree ≤ 1 := by
  rw [clockOnePoly_def, sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (by simp) ((totalDegree_neg_le _).trans (by simp)))

private theorem polyHalfDegree_clockLowerPoly_le (n : ℕ) :
    polyHalfDegree (clockLowerPoly n) ≤ 1 := by
  rw [polyHalfDegree_le_iff, clockLowerPoly_def]; simp

private theorem polyHalfDegree_clockUpperPoly_le (n : ℕ) :
    polyHalfDegree (clockUpperPoly n) ≤ 1 := by
  rw [polyHalfDegree_le_iff, clockUpperPoly_def, sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (by simp) ((totalDegree_neg_le _).trans (by simp)))

private theorem polyHalfDegree_poincareWPoly_le (n : ℕ) :
    polyHalfDegree (poincareWPoly n) ≤ 1 := by
  rw [polyHalfDegree_le_iff, poincareWPoly_def]; simp

private theorem polyHalfDegree_poincareSublevelPoly_le (n : ℕ) (r : ℝ) :
    polyHalfDegree (poincareSublevelPoly n r) ≤ 1 := by
  rw [polyHalfDegree_le_iff, poincareSublevelPoly_def, sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (by simp) ((totalDegree_neg_le _).trans (totalDegree_sum_X_sq_le _ _)))

private theorem polyHalfDegree_poincareSuperlevelPoly_le (n : ℕ) (r : ℝ) :
    polyHalfDegree (poincareSuperlevelPoly n r) ≤ 1 := by
  rw [polyHalfDegree_le_iff, poincareSuperlevelPoly_def, sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (totalDegree_sum_X_sq_le _ _) ((totalDegree_neg_le _).trans (by simp)))

/-- Positive semidefiniteness of the order-`(k - polyHalfDegree q)` localizing matrix of `q`
with respect to a Riesz functional `L`. -/
def IsLocalizedPSD {n : ℕ} (k : ℕ) (q : MvPolynomial (Fin (n + 2)) ℝ)
    (L : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ) : Prop :=
  (localizingMatrix (k - polyHalfDegree q) q L).PosSemidef

theorem isLocalizedPSD_def {n : ℕ} (k : ℕ) (q : MvPolynomial (Fin (n + 2)) ℝ)
    (L : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ) :
    IsLocalizedPSD k q L = (localizingMatrix (k - polyHalfDegree q) q L).PosSemidef := by rfl

@[simp, grind =]
theorem isLocalizedPSD_iff {n : ℕ} {k : ℕ} {q : MvPolynomial (Fin (n + 2)) ℝ}
    {L : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ} :
    IsLocalizedPSD k q L ↔ (localizingMatrix (k - polyHalfDegree q) q L).PosSemidef := by rfl

/-- Order-`k` (`1 ≤ k`) moment–SOS semidefinite relaxation feasibility for the compactified
reachability problem with initial set `homogenizedInitialSet g`, vector field `f`, discount rate
`α`, and level `r`. -/
def IsMomentSOSFeasible {n N : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (g : Fin N → MvPolynomial (Fin n) ℝ) (α : ℝ) (k : ℕ) (r : ℝ)
    (L₀ Lν LνT : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ) : Prop :=
  1 ≤ k ∧ (momentMatrix k L₀).PosSemidef ∧
    (momentMatrix k Lν).PosSemidef ∧ (momentMatrix k LνT).PosSemidef ∧
    localizingMatrix (k - 1) (poincareSpherePoly n) L₀ = 0 ∧
    localizingMatrix (k - 1) (poincareSpherePoly n) Lν = 0 ∧
    localizingMatrix (k - 1) (poincareSpherePoly n) LνT = 0 ∧
    localizingMatrix (k - 1) (clockOnePoly n) L₀ = 0 ∧
    IsLocalizedPSD k (clockLowerPoly n) Lν ∧ IsLocalizedPSD k (clockUpperPoly n) Lν ∧
    IsLocalizedPSD k (poincareWPoly n) Lν ∧ IsLocalizedPSD k (poincareSublevelPoly n r) Lν ∧
    IsLocalizedPSD k (clockLowerPoly n) LνT ∧ IsLocalizedPSD k (clockUpperPoly n) LνT ∧
    IsLocalizedPSD k (poincareWPoly n) LνT ∧ IsLocalizedPSD k (poincareSuperlevelPoly n r) LνT ∧
    IsLocalizedPSD k (poincareWPoly n) L₀ ∧
    (∀ i : Fin N, polyHalfDegree (initHomogenizedPoly g i) ≤ k →
      IsLocalizedPSD k (initHomogenizedPoly g i) L₀) ∧
    L₀ 1 = 1 ∧ ∀ P : MvPolynomial (Fin (n + 2)) ℝ,
      P.totalDegree ≤ 2 * k → (polyClockLiouvilleOp f α P).totalDegree ≤ 2 * k →
      Lν (polyClockLiouvilleOp f α P) + L₀ P - LνT P = 0

theorem isMomentSOSFeasible_def {n N : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (g : Fin N → MvPolynomial (Fin n) ℝ) (α : ℝ) (k : ℕ) (r : ℝ)
    (L₀ Lν LνT : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ) :
    IsMomentSOSFeasible f g α k r L₀ Lν LνT =
      (1 ≤ k ∧ (momentMatrix k L₀).PosSemidef ∧
        (momentMatrix k Lν).PosSemidef ∧ (momentMatrix k LνT).PosSemidef ∧
        localizingMatrix (k - 1) (poincareSpherePoly n) L₀ = 0 ∧
        localizingMatrix (k - 1) (poincareSpherePoly n) Lν = 0 ∧
        localizingMatrix (k - 1) (poincareSpherePoly n) LνT = 0 ∧
        localizingMatrix (k - 1) (clockOnePoly n) L₀ = 0 ∧
        IsLocalizedPSD k (clockLowerPoly n) Lν ∧ IsLocalizedPSD k (clockUpperPoly n) Lν ∧
        IsLocalizedPSD k (poincareWPoly n) Lν ∧ IsLocalizedPSD k (poincareSublevelPoly n r) Lν ∧
        IsLocalizedPSD k (clockLowerPoly n) LνT ∧ IsLocalizedPSD k (clockUpperPoly n) LνT ∧
        IsLocalizedPSD k (poincareWPoly n) LνT ∧ IsLocalizedPSD k (poincareSuperlevelPoly n r) LνT ∧
        IsLocalizedPSD k (poincareWPoly n) L₀ ∧
        (∀ i : Fin N, polyHalfDegree (initHomogenizedPoly g i) ≤ k →
          IsLocalizedPSD k (initHomogenizedPoly g i) L₀) ∧
        L₀ 1 = 1 ∧ ∀ P : MvPolynomial (Fin (n + 2)) ℝ,
          P.totalDegree ≤ 2 * k → (polyClockLiouvilleOp f α P).totalDegree ≤ 2 * k →
          Lν (polyClockLiouvilleOp f α P) + L₀ P - LνT P = 0) := by rfl

@[simp, grind =]
theorem isMomentSOSFeasible_iff {n N : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {g : Fin N → MvPolynomial (Fin n) ℝ} {α : ℝ} {k : ℕ} {r : ℝ}
    {L₀ Lν LνT : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ} :
    IsMomentSOSFeasible f g α k r L₀ Lν LνT ↔
      1 ≤ k ∧ (momentMatrix k L₀).PosSemidef ∧
        (momentMatrix k Lν).PosSemidef ∧ (momentMatrix k LνT).PosSemidef ∧
        localizingMatrix (k - 1) (poincareSpherePoly n) L₀ = 0 ∧
        localizingMatrix (k - 1) (poincareSpherePoly n) Lν = 0 ∧
        localizingMatrix (k - 1) (poincareSpherePoly n) LνT = 0 ∧
        localizingMatrix (k - 1) (clockOnePoly n) L₀ = 0 ∧
        IsLocalizedPSD k (clockLowerPoly n) Lν ∧ IsLocalizedPSD k (clockUpperPoly n) Lν ∧
        IsLocalizedPSD k (poincareWPoly n) Lν ∧ IsLocalizedPSD k (poincareSublevelPoly n r) Lν ∧
        IsLocalizedPSD k (clockLowerPoly n) LνT ∧ IsLocalizedPSD k (clockUpperPoly n) LνT ∧
        IsLocalizedPSD k (poincareWPoly n) LνT ∧ IsLocalizedPSD k (poincareSuperlevelPoly n r) LνT ∧
        IsLocalizedPSD k (poincareWPoly n) L₀ ∧
        (∀ i : Fin N, polyHalfDegree (initHomogenizedPoly g i) ≤ k →
          IsLocalizedPSD k (initHomogenizedPoly g i) L₀) ∧
        L₀ 1 = 1 ∧ ∀ P : MvPolynomial (Fin (n + 2)) ℝ,
          P.totalDegree ≤ 2 * k → (polyClockLiouvilleOp f α P).totalDegree ≤ 2 * k →
          Lν (polyClockLiouvilleOp f α P) + L₀ P - LνT P = 0 := by rfl

/-- Optimal value `β_k(r)` of the order-`k` moment–SOS SDP relaxation. -/
noncomputable def momentSOSBound {n N : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (g : Fin N → MvPolynomial (Fin n) ℝ) (α : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  sSup {m : ℝ | ∃ L₀ Lν LνT, IsMomentSOSFeasible f g α k r L₀ Lν LνT ∧ m = LνT 1}
theorem momentSOSBound_def {n N : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (g : Fin N → MvPolynomial (Fin n) ℝ) (α : ℝ) (k : ℕ) (r : ℝ) :
    momentSOSBound f g α k r =
      sSup {m : ℝ | ∃ L₀ Lν LνT, IsMomentSOSFeasible f g α k r L₀ Lν LνT ∧ m = LνT 1} := by rfl

/-- Every feasible moment–SOS triple `(L₀, Lν, LνT)` has nonnegative zeroth moments `0 ≤ Lν 1`,
`0 ≤ LνT 1` and satisfies the exact mass balance `α * Lν 1 + LνT 1 = 1`. -/
theorem IsMomentSOSFeasible.mass_and_nonneg {n N : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {g : Fin N → MvPolynomial (Fin n) ℝ}
    {α : ℝ} {k : ℕ} {r : ℝ} {L₀ Lν LνT : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ}
    (h : IsMomentSOSFeasible f g α k r L₀ Lν LνT) :
    0 ≤ Lν 1 ∧ 0 ≤ LνT 1 ∧ α * Lν 1 + LνT 1 = 1 := by
  have hν_nn : 0 ≤ Lν 1 := (posSemidef_momentMatrix_iff.mp h.2.2.1) 1 (isBoundedDegreeSOS_one k)
  have hνT_nn : 0 ≤ LνT 1 := (posSemidef_momentMatrix_iff.mp h.2.2.2.1) 1 (isBoundedDegreeSOS_one k)
  have hL0 : L₀ 1 = 1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdeg_op : (polyClockLiouvilleOp f α 1).totalDegree ≤ 2 * k := by
    rw [polyClockLiouvilleOp_one]; exact (totalDegree_neg_le _).trans (by simp)
  have hliouv := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 1 (by simp) hdeg_op
  rw [polyClockLiouvilleOp_one,
    show (-MvPolynomial.C α : MvPolynomial (Fin (n + 2)) ℝ) = (-α) • 1 by
      rw [Algebra.smul_def, mul_one]; simp,
    map_smul, smul_eq_mul, hL0] at hliouv
  exact ⟨hν_nn, hνT_nn, by linarith⟩

theorem IsMomentSOSFeasible.term_le_one {n N : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {g : Fin N → MvPolynomial (Fin n) ℝ}
    {α : ℝ} (hα : 0 ≤ α) {k : ℕ} {r : ℝ} {L₀ Lν LνT : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ}
    (h : IsMomentSOSFeasible f g α k r L₀ Lν LνT) : LνT 1 ≤ 1 := by
  obtain ⟨hν_nn, -, hmass⟩ := h.mass_and_nonneg; linarith [mul_nonneg hα hν_nn]

theorem bddAbove_momentSOSBound_set {n N : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (g : Fin N → MvPolynomial (Fin n) ℝ) {α : ℝ} (hα : 0 ≤ α) (k : ℕ) (r : ℝ) :
    BddAbove {m : ℝ | ∃ L₀ Lν LνT, IsMomentSOSFeasible f g α k r L₀ Lν LνT ∧ m = LνT 1} := by
  refine ⟨1, ?_⟩; rintro _ ⟨_, _, _, hfeas, rfl⟩; exact hfeas.term_le_one hα

theorem le_momentSOSBound_of_feasible {n N : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {g : Fin N → MvPolynomial (Fin n) ℝ} {α : ℝ} (hα : 0 ≤ α) {k : ℕ} {r : ℝ}
    {L₀ Lν LνT : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ}
    (h : IsMomentSOSFeasible f g α k r L₀ Lν LνT) : LνT 1 ≤ momentSOSBound f g α k r :=
  le_csSup (bddAbove_momentSOSBound_set f g hα k r) ⟨L₀, Lν, LνT, h, rfl⟩

/-- Riesz linear functional on `MvPolynomial (Fin (n + 2)) ℝ` induced by integrating monomials
against a measure `σ` on `ℝ × ℝⁿ⁺¹`. On any compactly supported Radon measure `σ`, it coincides
with `P ↦ ∫ p, evalClockPoincare P p ∂σ` on all polynomials `P`. -/
noncomputable def measureRieszMap {n : ℕ}
    (σ : Measure (ℝ × EuclideanSpace ℝ (Fin (n + 1)))) :
    MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ where
  toFun P := ∑ m ∈ P.support, P.coeff m * ∫ p, evalClockPoincare (MvPolynomial.monomial m 1) p ∂σ
  map_add' P Q := by
    classical
    have hsum : ∀ (R : MvPolynomial (Fin (n + 2)) ℝ) {S : Finset (Fin (n + 2) →₀ ℕ)},
        R.support ⊆ S → ∑ m ∈ R.support,
          R.coeff m * ∫ p, evalClockPoincare (MvPolynomial.monomial m 1) p ∂σ =
        ∑ m ∈ S, R.coeff m * ∫ p, evalClockPoincare (MvPolynomial.monomial m 1) p ∂σ :=
      fun R _ hsub ↦ Finset.sum_subset hsub fun m _ hm ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
    rw [hsum (P + Q) MvPolynomial.support_add, hsum P Finset.subset_union_left,
      hsum Q Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [add_mul]
  map_smul' c P := by
    classical
    have h1 : ∑ m ∈ (c • P).support,
          (c • P).coeff m * ∫ p, evalClockPoincare (MvPolynomial.monomial m 1) p ∂σ =
        ∑ m ∈ P.support,
          (c • P).coeff m * ∫ p, evalClockPoincare (MvPolynomial.monomial m 1) p ∂σ :=
      Finset.sum_subset MvPolynomial.support_smul fun m _ hm ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
    rw [h1, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

theorem measureRieszMap_def {n : ℕ}
    (σ : Measure (ℝ × EuclideanSpace ℝ (Fin (n + 1)))) (P : MvPolynomial (Fin (n + 2)) ℝ) :
    measureRieszMap σ P =
      ∑ m ∈ P.support, P.coeff m * ∫ p, evalClockPoincare (MvPolynomial.monomial m 1) p ∂σ := by
  rfl
@[simp] theorem measureRieszMap_monomial {n : ℕ}
    (σ : Measure (ℝ × EuclideanSpace ℝ (Fin (n + 1)))) (m : Fin (n + 2) →₀ ℕ) :
    measureRieszMap σ (MvPolynomial.monomial m 1) =
      ∫ p, evalClockPoincare (MvPolynomial.monomial m 1) p ∂σ := by
  classical rw [measureRieszMap_def, MvPolynomial.support_monomial]; simp

theorem integrable_evalClockPoincare_of_isCompact {n : ℕ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsCompact Ω)
    {σ : Measure (ℝ × EuclideanSpace ℝ (Fin (n + 1)))} (hσ : IsRadonSupported Ω σ)
    (P : MvPolynomial (Fin (n + 2)) ℝ) : Integrable (evalClockPoincare P) σ := by
  have := hσ.isFiniteMeasure_of_isCompact hΩ
  obtain ⟨M, hM⟩ := hΩ.exists_bound_of_continuousOn (continuous_evalClockPoincare P).continuousOn
  exact Integrable.of_bound (continuous_evalClockPoincare P).aestronglyMeasurable M
    (by filter_upwards [hσ.ae_mem] with p hp using hM p hp)

/-- For any Radon measure `σ` supported on a compact set `Ω`, `measureRieszMap σ P` equals the
Bochner integral `∫ p, evalClockPoincare P p ∂σ` for every polynomial `P`. -/
theorem measureRieszMap_apply_of_isCompact {n : ℕ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsCompact Ω)
    {σ : Measure (ℝ × EuclideanSpace ℝ (Fin (n + 1)))} (hσ : IsRadonSupported Ω σ)
    (P : MvPolynomial (Fin (n + 2)) ℝ) :
    measureRieszMap σ P = ∫ p, evalClockPoincare P p ∂σ := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, hP, hQ, ← integral_add
      (integrable_evalClockPoincare_of_isCompact hΩ hσ P)
      (integrable_evalClockPoincare_of_isCompact hΩ hσ Q)]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ (evalClockPoincare_add P Q p).symm)
  | monomial m a =>
    have hm : MvPolynomial.monomial m a =
        (a • MvPolynomial.monomial m 1 : MvPolynomial (Fin (n + 2)) ℝ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, measureRieszMap_monomial, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p ↦
      (evalClockPoincare_smul a (MvPolynomial.monomial m 1) p).symm)

/-- Evaluating `measureRieszMap σ` at `1` recovers the total real mass `σ.real Set.univ` when `σ`
is Radon-supported on a compact set `Ω`. -/
theorem measureRieszMap_one_of_isCompact {n : ℕ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsCompact Ω)
    {σ : Measure (ℝ × EuclideanSpace ℝ (Fin (n + 1)))} (hσ : IsRadonSupported Ω σ) :
    measureRieszMap σ 1 = σ.real Set.univ := by
  rw [measureRieszMap_apply_of_isCompact hΩ hσ 1]; simp

private theorem posSemidef_momentMatrix_measureRieszMap {n : ℕ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsCompact Ω)
    {σ : Measure (ℝ × EuclideanSpace ℝ (Fin (n + 1)))} (hσ : IsRadonSupported Ω σ) (d : ℕ) :
    (momentMatrix d (measureRieszMap σ)).PosSemidef := by
  rw [posSemidef_momentMatrix_iff]; intro S hS; rw [measureRieszMap_apply_of_isCompact hΩ hσ S]
  exact integral_nonneg fun p ↦ hS.eval_nonneg (Fin.cons p.1 (fun j ↦ p.2.ofLp j))

private theorem posSemidef_localizingMatrix_measureRieszMap {n : ℕ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsCompact Ω)
    {σ : Measure (ℝ × EuclideanSpace ℝ (Fin (n + 1)))} (hσ : IsRadonSupported Ω σ)
    (d : ℕ) {q : MvPolynomial (Fin (n + 2)) ℝ} (hq : ∀ p ∈ Ω, 0 ≤ evalClockPoincare q p) :
    (localizingMatrix d q (measureRieszMap σ)).PosSemidef := by
  rw [posSemidef_localizingMatrix_iff]; intro S hS
  rw [measureRieszMap_apply_of_isCompact hΩ hσ (q * S)]; refine integral_nonneg_of_ae ?_
  filter_upwards [hσ.ae_mem] with p hp
  rw [evalClockPoincare_mul]
  exact mul_nonneg (hq p hp) (hS.eval_nonneg (Fin.cons p.1 (fun j ↦ p.2.ofLp j)))

private theorem localizingMatrix_eq_zero_measureRieszMap {n : ℕ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsCompact Ω)
    {σ : Measure (ℝ × EuclideanSpace ℝ (Fin (n + 1)))} (hσ : IsRadonSupported Ω σ)
    (d : ℕ) {h : MvPolynomial (Fin (n + 2)) ℝ} (hh : ∀ p ∈ Ω, evalClockPoincare h p = 0) :
    localizingMatrix d h (measureRieszMap σ) = 0 := by
  ext α β; rw [localizingMatrix_apply, Matrix.zero_apply,
    measureRieszMap_apply_of_isCompact hΩ hσ (h * MvPolynomial.monomial (α.1 + β.1) 1)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hσ.ae_mem] with p hp; simp [evalClockPoincare_mul, hh p hp]

/-- **Measure-to-Moment Relaxation Soundness**: every feasible reachability LP measure triple
`(μ₀, ν, νT)` induces a feasible order-`k` (`1 ≤ k`) moment–SOS triple
`(measureRieszMap μ₀, measureRieszMap ν, measureRieszMap νT)` with objective value
`measureRieszMap νT 1 = νT.real Set.univ`. -/
theorem isMomentSOSFeasible_measureRieszMap {n N : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {g : Fin N → MvPolynomial (Fin n) ℝ}
    {α r : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin (n + 1)))}
    (hfeas : IsReachabilityLPFeasible f (homogenizedInitialSet g) α r μ₀ ν νT) :
    IsMomentSOSFeasible f g α k r
      (measureRieszMap μ₀) (measureRieszMap ν) (measureRieszMap νT) ∧
      measureRieszMap νT 1 = νT.real Set.univ := by
  obtain ⟨hcl, hν_supp, hνT_supp, hμ₀_mass⟩ := isReachabilityLPFeasible_iff.mp hfeas
  obtain ⟨hμ₀_supp, -, -, hliouv⟩ := isClockLiouvilleSolution_iff.mp hcl
  have hK₀ : IsCompact ({(1 : ℝ)} ×ˢ homogenizedInitialSet g) :=
    isCompact_singleton.prod (isCompact_homogenizedInitialSet g)
  have hKν : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ poincareSublevel n r) :=
    isCompact_Icc.prod (isCompact_poincareSublevel n r)
  have hKνT : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ poincareSuperlevel n r) :=
    isCompact_Icc.prod (isCompact_poincareSuperlevel n r)
  refine ⟨⟨hk, posSemidef_momentMatrix_measureRieszMap hK₀ hμ₀_supp k,
    posSemidef_momentMatrix_measureRieszMap hKν hν_supp k,
    posSemidef_momentMatrix_measureRieszMap hKνT hνT_supp k,
    localizingMatrix_eq_zero_measureRieszMap hK₀ hμ₀_supp (k - 1) fun p hp ↦ ?_,
    localizingMatrix_eq_zero_measureRieszMap hKν hν_supp (k - 1) fun p hp ↦ ?_,
    localizingMatrix_eq_zero_measureRieszMap hKνT hνT_supp (k - 1) fun p hp ↦ ?_,
    localizingMatrix_eq_zero_measureRieszMap hK₀ hμ₀_supp (k - 1) fun p hp ↦ ?_,
    posSemidef_localizingMatrix_measureRieszMap hKν hν_supp _ fun p hp ↦ ?_,
    posSemidef_localizingMatrix_measureRieszMap hKν hν_supp _ fun p hp ↦ ?_,
    posSemidef_localizingMatrix_measureRieszMap hKν hν_supp _ fun p hp ↦ ?_,
    posSemidef_localizingMatrix_measureRieszMap hKν hν_supp _ fun p hp ↦ ?_,
    posSemidef_localizingMatrix_measureRieszMap hKνT hνT_supp _ fun p hp ↦ ?_,
    posSemidef_localizingMatrix_measureRieszMap hKνT hνT_supp _ fun p hp ↦ ?_,
    posSemidef_localizingMatrix_measureRieszMap hKνT hνT_supp _ fun p hp ↦ ?_,
    posSemidef_localizingMatrix_measureRieszMap hKνT hνT_supp _ fun p hp ↦ ?_,
    posSemidef_localizingMatrix_measureRieszMap hK₀ hμ₀_supp _ fun p hp ↦ ?_,
    fun i _ ↦ posSemidef_localizingMatrix_measureRieszMap hK₀ hμ₀_supp _ fun p hp ↦ ?_,
    ?_, fun P _ _ ↦ ?_⟩, measureRieszMap_one_of_isCompact hKνT hνT_supp⟩
  · simp [(mem_poincareHemisphere_iff.mp (mem_homogenizedInitialSet_iff.mp hp.2).1).1]
  · simp [(mem_poincareHemisphere_iff.mp (mem_poincareSublevel_iff.mp hp.2).2).1]
  · simp [(mem_poincareHemisphere_iff.mp
      (poincareSuperlevel_subset_poincareHemisphere n r hp.2)).1]
  · rw [evalClockPoincare_clockOnePoly, mem_singleton_iff.mp hp.1, sub_self]
  · simpa using hp.1.1
  · simp only [evalClockPoincare_clockUpperPoly]; linarith [hp.1.2]
  · simpa using (mem_poincareHemisphere_iff.mp (mem_poincareSublevel_iff.mp hp.2).2).2
  · simp only [evalClockPoincare_poincareSublevelPoly]
    linarith [(mem_poincareSublevel_iff.mp hp.2).1]
  · simpa using hp.1.1
  · simp only [evalClockPoincare_clockUpperPoly]; linarith [hp.1.2]
  · simpa using (mem_poincareHemisphere_iff.mp
      (poincareSuperlevel_subset_poincareHemisphere n r hp.2)).2
  · simp only [evalClockPoincare_poincareSuperlevelPoly]
    linarith [(poincareSuperlevel_subset_ge n r hp.2).2]
  · simpa using (mem_poincareHemisphere_iff.mp (mem_homogenizedInitialSet_iff.mp hp.2).1).2
  · simpa using (mem_homogenizedInitialSet_iff.mp hp.2).2 i
  · rw [measureRieszMap_one_of_isCompact hK₀ hμ₀_supp, hμ₀_mass]
  · rw [measureRieszMap_apply_of_isCompact hKν hν_supp,
      measureRieszMap_apply_of_isCompact hK₀ hμ₀_supp,
      measureRieszMap_apply_of_isCompact hKνT hνT_supp]
    have hae : evalClockPoincare (polyClockLiouvilleOp f α P) =ᵐ[ν]
        clockLiouvilleOp (evalPoincarePolyField f) α (evalClockPoincare P) := by
      filter_upwards [hν_supp.ae_mem] with p hp
      exact evalClockPoincare_polyClockLiouvilleOp f α P ⟨hp.1, trivial⟩
    rw [integral_congr_ae hae]
    exact (hliouv (evalClockPoincare P) (isClockTest_evalClockPoincare f α P)).2.2.2

/-- Truncated moment sequence invariance: `IsMomentSOSFeasible` at order `k` depends only on
moments of total degree at most `2 * k`, so replacing `(L₀, Lν, LνT)` by their degree-`2k`
truncations via `truncatedRieszMap k` preserves feasibility and objective value. -/
theorem isMomentSOSFeasible_congr_of_eq_on_boundedDegree {n N : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {g : Fin N → MvPolynomial (Fin n) ℝ}
    {α : ℝ} {k : ℕ} {r : ℝ}
    {L₀ Lν LνT L₀' Lν' LνT' : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ}
    (h₀ : ∀ P, P.totalDegree ≤ 2 * k → L₀ P = L₀' P)
    (hν : ∀ P, P.totalDegree ≤ 2 * k → Lν P = Lν' P)
    (hνT : ∀ P, P.totalDegree ≤ 2 * k → LνT P = LνT' P)
    (hfeas : IsMomentSOSFeasible f g α k r L₀ Lν LνT) :
    IsMomentSOSFeasible f g α k r L₀' Lν' LνT' := by
  have hk : 1 ≤ k := hfeas.1
  have hmom_eq : ∀ {L L' : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ},
      (∀ P, P.totalDegree ≤ 2 * k → L P = L' P) → momentMatrix k L = momentMatrix k L' := by
    intro L L' hLL'; ext αi βi; rw [momentMatrix_apply, momentMatrix_apply]
    have hdeg_ab : (αi.1 + βi.1).degree ≤ 2 * k := by
      rw [map_add]; have := αi.2; have := βi.2; omega
    exact hLL' _ ((MvPolynomial.totalDegree_monomial_le _ _).trans hdeg_ab)
  have hloc_eq : ∀ {d : ℕ} {q : MvPolynomial (Fin (n + 2)) ℝ}
      {L L' : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ},
      q.totalDegree + 2 * d ≤ 2 * k →
      (∀ P, P.totalDegree ≤ 2 * k → L P = L' P) →
      localizingMatrix d q L = localizingMatrix d q L' := by
    intro d q L L' hdeg hLL'; ext αi βi; rw [localizingMatrix_apply, localizingMatrix_apply]
    have hdeg_ab : (αi.1 + βi.1).degree ≤ 2 * d := by
      rw [map_add]; have := αi.2; have := βi.2; omega
    have hmon : (MvPolynomial.monomial (αi.1 + βi.1) (1 : ℝ)).totalDegree ≤ 2 * d :=
      (MvPolynomial.totalDegree_monomial_le _ _).trans hdeg_ab
    exact hLL' _ ((MvPolynomial.totalDegree_mul _ _).trans (by omega))
  have hpsd_eq : ∀ {q : MvPolynomial (Fin (n + 2)) ℝ}
      {L L' : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ},
      polyHalfDegree q ≤ k → (∀ P, P.totalDegree ≤ 2 * k → L P = L' P) →
      IsLocalizedPSD k q L → IsLocalizedPSD k q L' := fun {q L L'} hq hLL' hpsd ↦ by
    have hdeg : q.totalDegree + 2 * (k - polyHalfDegree q) ≤ 2 * k := by
      have := totalDegree_le_two_mul_polyHalfDegree q; omega
    rwa [isLocalizedPSD_iff, ← hloc_eq hdeg hLL']
  have hsph_deg : (poincareSpherePoly n).totalDegree + 2 * (k - 1) ≤ 2 * k := by
    have := totalDegree_poincareSpherePoly_le n; omega
  have hclk_deg : (clockOnePoly n).totalDegree + 2 * (k - 1) ≤ 2 * k := by
    have := totalDegree_clockOnePoly_le n; omega
  obtain ⟨_, hm0, hmν, hmνT, hs0, hsν, hsνT, hc0,
    hl1, hl2, hl3, hl4, ht1, ht2, ht3, ht4, hi0, hig, hL01, hliouv⟩ := hfeas
  refine ⟨hk,
    hmom_eq h₀ ▸ hm0, hmom_eq hν ▸ hmν, hmom_eq hνT ▸ hmνT,
    hloc_eq hsph_deg h₀ ▸ hs0, hloc_eq hsph_deg hν ▸ hsν, hloc_eq hsph_deg hνT ▸ hsνT,
    hloc_eq hclk_deg h₀ ▸ hc0,
    hpsd_eq ((polyHalfDegree_clockLowerPoly_le n).trans hk) hν hl1,
    hpsd_eq ((polyHalfDegree_clockUpperPoly_le n).trans hk) hν hl2,
    hpsd_eq ((polyHalfDegree_poincareWPoly_le n).trans hk) hν hl3,
    hpsd_eq ((polyHalfDegree_poincareSublevelPoly_le n r).trans hk) hν hl4,
    hpsd_eq ((polyHalfDegree_clockLowerPoly_le n).trans hk) hνT ht1,
    hpsd_eq ((polyHalfDegree_clockUpperPoly_le n).trans hk) hνT ht2,
    hpsd_eq ((polyHalfDegree_poincareWPoly_le n).trans hk) hνT ht3,
    hpsd_eq ((polyHalfDegree_poincareSuperlevelPoly_le n r).trans hk) hνT ht4,
    hpsd_eq ((polyHalfDegree_poincareWPoly_le n).trans hk) h₀ hi0,
    fun i hi ↦ hpsd_eq hi h₀ (hig i hi),
    (h₀ 1 (by simp)).symm.trans hL01,
    fun P hP hLP ↦ by rw [← hν _ hLP, ← h₀ _ hP, ← hνT _ hP]; exact hliouv P hP hLP⟩

/-- Feasibility of the order-`k` (`1 ≤ k`) moment–SOS SDP relaxation whenever `0 < α`, `0 ≤ r`,
and `homogenizedInitialSet g` is nonempty. -/
theorem nonempty_momentSOSBound_set {n N : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {g : Fin N → MvPolynomial (Fin n) ℝ} (hY₀ : (homogenizedInitialSet g).Nonempty)
    {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    {m : ℝ | ∃ L₀ Lν LνT, IsMomentSOSFeasible f g α k r L₀ Lν LνT ∧ m = LνT 1}.Nonempty := by
  obtain ⟨m, μ₀, ν, νT, hfeas, rfl⟩ :=
    nonempty_reachabilityLP_set f (homogenizedInitialSet_subset_poincareHemisphere g) hY₀ hα hr
  obtain ⟨hmom, hval⟩ := isMomentSOSFeasible_measureRieszMap hk hfeas
  exact ⟨νT.real Set.univ, _, _, _, hmom, hval.symm⟩

/-- **Relaxation Upper Bound (`β(r) ≤ β_k(r)`)**: for `0 < α`, `1 ≤ k`, `0 ≤ r`, and nonempty
`homogenizedInitialSet g`,
`reachabilityLP f (homogenizedInitialSet g) α r ≤ momentSOSBound f g α k r`. -/
theorem reachabilityLP_le_momentSOSBound {n N : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {g : Fin N → MvPolynomial (Fin n) ℝ} (hY₀ : (homogenizedInitialSet g).Nonempty)
    {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    reachabilityLP f (homogenizedInitialSet g) α r ≤ momentSOSBound f g α k r := by
  rw [reachabilityLP_def]
  refine csSup_le
    (nonempty_reachabilityLP_set f (homogenizedInitialSet_subset_poincareHemisphere g) hY₀ hα hr)
    ?_
  rintro _ ⟨μ₀, ν, νT, hfeas, rfl⟩
  obtain ⟨hmom, hval⟩ := isMomentSOSFeasible_measureRieszMap hk hfeas
  rw [← hval]; exact le_momentSOSBound_of_feasible hα.le hmom

/-- **Uniform `[0, 1]` Bounds (`0 ≤ β_k(r) ≤ 1`)**: for `0 < α`, `1 ≤ k`, `0 ≤ r`, and nonempty
`homogenizedInitialSet g`, `momentSOSBound f g α k r ∈ Set.Icc (0 : ℝ) 1`. -/
theorem momentSOSBound_mem_Icc {n N : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {g : Fin N → MvPolynomial (Fin n) ℝ} (hY₀ : (homogenizedInitialSet g).Nonempty)
    {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    momentSOSBound f g α k r ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(reachabilityLP_nonneg f (homogenizedInitialSet_subset_poincareHemisphere g)
      hY₀ hα hr).trans (reachabilityLP_le_momentSOSBound f hY₀ hα hk hr), ?_⟩
  rw [momentSOSBound_def]
  refine csSup_le (nonempty_momentSOSBound_set f hY₀ hα hk hr) ?_
  rintro _ ⟨_, _, _, hfeas, rfl⟩; exact hfeas.term_le_one hα.le

theorem momentSOSBound_nonneg {n N : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {g : Fin N → MvPolynomial (Fin n) ℝ} (hY₀ : (homogenizedInitialSet g).Nonempty)
    {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ momentSOSBound f g α k r := (momentSOSBound_mem_Icc f hY₀ hα hk hr).1

theorem momentSOSBound_le_one {n N : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {g : Fin N → MvPolynomial (Fin n) ℝ} (hY₀ : (homogenizedInitialSet g).Nonempty)
    {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    momentSOSBound f g α k r ≤ 1 := (momentSOSBound_mem_Icc f hY₀ hα hk hr).2

private theorem posSemidef_momentMatrix_mono {σ : Type*} [Finite σ] {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hM : (momentMatrix d₂ L).PosSemidef) :
    (momentMatrix d₁ L).PosSemidef := by
  rw [posSemidef_momentMatrix_iff] at hM ⊢; exact fun p hp ↦ hM p (hp.mono hd)

private theorem posSemidef_localizingMatrix_mono {σ : Type*} [Finite σ] {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {q : MvPolynomial σ ℝ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hM : (localizingMatrix d₂ q L).PosSemidef) :
    (localizingMatrix d₁ q L).PosSemidef := by
  rw [posSemidef_localizingMatrix_iff] at hM ⊢; exact fun p hp ↦ hM p (hp.mono hd)

private theorem localizingMatrix_eq_zero_mono {σ : Type*} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {q : MvPolynomial σ ℝ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (h0 : localizingMatrix d₂ q L = 0) :
    localizingMatrix d₁ q L = 0 := by
  ext α β; simpa using congrFun (congrFun h0 ⟨α.1, α.2.trans hd⟩) ⟨β.1, β.2.trans hd⟩

/-- Nesting of moment–SOS feasibility: any triple `(L₀, Lν, LνT)` feasible at order `k₂` is also
feasible at every lower order `k₁` with `1 ≤ k₁ ≤ k₂`. -/
theorem IsMomentSOSFeasible.mono {n N : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {g : Fin N → MvPolynomial (Fin n) ℝ}
    {α : ℝ} {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) {r : ℝ}
    {L₀ Lν LνT : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ}
    (h : IsMomentSOSFeasible f g α k₂ r L₀ Lν LνT) :
    IsMomentSOSFeasible f g α k₁ r L₀ Lν LνT := by
  obtain ⟨_, hm0, hmν, hmνT, hs0, hsν, hsνT, hc0,
    hl1, hl2, hl3, hl4, ht1, ht2, ht3, ht4, hi0, hig, hL01, hliouv⟩ := h
  have hk_sub : k₁ - 1 ≤ k₂ - 1 := Nat.sub_le_sub_right hk 1
  refine ⟨hk₁,
    posSemidef_momentMatrix_mono hk hm0, posSemidef_momentMatrix_mono hk hmν,
    posSemidef_momentMatrix_mono hk hmνT,
    localizingMatrix_eq_zero_mono hk_sub hs0, localizingMatrix_eq_zero_mono hk_sub hsν,
    localizingMatrix_eq_zero_mono hk_sub hsνT, localizingMatrix_eq_zero_mono hk_sub hc0,
    posSemidef_localizingMatrix_mono (Nat.sub_le_sub_right hk _) hl1,
    posSemidef_localizingMatrix_mono (Nat.sub_le_sub_right hk _) hl2,
    posSemidef_localizingMatrix_mono (Nat.sub_le_sub_right hk _) hl3,
    posSemidef_localizingMatrix_mono (Nat.sub_le_sub_right hk _) hl4,
    posSemidef_localizingMatrix_mono (Nat.sub_le_sub_right hk _) ht1,
    posSemidef_localizingMatrix_mono (Nat.sub_le_sub_right hk _) ht2,
    posSemidef_localizingMatrix_mono (Nat.sub_le_sub_right hk _) ht3,
    posSemidef_localizingMatrix_mono (Nat.sub_le_sub_right hk _) ht4,
    posSemidef_localizingMatrix_mono (Nat.sub_le_sub_right hk _) hi0,
    fun i hi ↦ posSemidef_localizingMatrix_mono (Nat.sub_le_sub_right hk _) (hig i (hi.trans hk)),
    hL01,
    fun P hP hLP ↦ hliouv P (hP.trans (Nat.mul_le_mul_left 2 hk))
      (hLP.trans (Nat.mul_le_mul_left 2 hk))⟩

/-- **Hierarchy Monotonicity (`β_{k₂}(r) ≤ β_{k₁}(r)`)**: for `0 < α`, `0 ≤ r`, nonempty
`homogenizedInitialSet g`, and `1 ≤ k₁ ≤ k₂`,
`momentSOSBound f g α k₂ r ≤ momentSOSBound f g α k₁ r`. -/
theorem momentSOSBound_antitone {n N : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {g : Fin N → MvPolynomial (Fin n) ℝ} (hY₀ : (homogenizedInitialSet g).Nonempty)
    {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 ≤ r) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    momentSOSBound f g α k₂ r ≤ momentSOSBound f g α k₁ r := by
  rw [momentSOSBound_def]
  refine csSup_le (nonempty_momentSOSBound_set f hY₀ hα (hk₁.trans hk) hr) ?_
  rintro _ ⟨_, _, _, hfeas, rfl⟩; exact le_momentSOSBound_of_feasible hα.le (hfeas.mono hk₁ hk)

/-- **Exact Zero-Certificate Soundness (`β_k(r) = 0 → β(r) = 0`)**: if `0 < α`, `1 ≤ k`, `0 ≤ r`,
`homogenizedInitialSet g` is nonempty, and the exact SDP value `momentSOSBound f g α k r` vanishes,
then `reachabilityLP f (homogenizedInitialSet g) α r = 0`. -/
theorem reachabilityLP_eq_zero_of_momentSOSBound_eq_zero {n N : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {g : Fin N → MvPolynomial (Fin n) ℝ}
    (hY₀ : (homogenizedInitialSet g).Nonempty) {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k)
    {r : ℝ} (hr : 0 ≤ r) (hβk : momentSOSBound f g α k r = 0) :
    reachabilityLP f (homogenizedInitialSet g) α r = 0 := by
  apply le_antisymm
  · exact (reachabilityLP_le_momentSOSBound f hY₀ hα hk hr).trans_eq hβk
  · exact reachabilityLP_nonneg f (homogenizedInitialSet_subset_poincareHemisphere g) hY₀ hα hr

/-- **Compactified Trajectory Soundness of `β_k(r) = 0`**: if `0 < α`, `1 ≤ k`, `0 ≤ r`,
`homogenizedInitialSet g` is nonempty, and `momentSOSBound f g α k r = 0`, then
`‖poincareZ (y t)‖ ^ 2 ≤ r` along every admissible trajectory `y` on `poincareHemisphere n`
starting in `homogenizedInitialSet g`. -/
theorem norm_sq_poincareZ_le_of_momentSOSBound_eq_zero {n N : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {g : Fin N → MvPolynomial (Fin n) ℝ}
    (hY₀ : (homogenizedInitialSet g).Nonempty) {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k)
    {r : ℝ} (hr : 0 ≤ r) (hβk : momentSOSBound f g α k r = 0)
    {τ : ℝ≥0∞} {y : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    (hy : IsAdmissibleTrajectory (poincareHemisphere n) (homogenizedInitialSet g)
      (evalPoincarePolyField f) τ y)
    {t : ℝ} (ht : t ∈ timeInterval τ) :
    ‖poincareZ (y t)‖ ^ 2 ≤ r :=
  norm_sq_poincareZ_le_of_reachabilityLP_eq_zero hα hr
    (reachabilityLP_eq_zero_of_momentSOSBound_eq_zero hY₀ hα hk hr hβk) hy ht

/-- **Bounded-Cost Extreme-Value Certification**: under `HasBallConstraint g K`, if
`semialgebraicSet g` is nonempty, `0 < α`, `1 ≤ k`, `0 ≤ r`, and `momentSOSBound f g α k r = 0`,
then `boundedCostExtremeValue f (semialgebraicSet g) ≤ r`. -/
theorem boundedCostExtremeValue_le_of_momentSOSBound_eq_zero {n N : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {g : Fin N → MvPolynomial (Fin n) ℝ}
    {K : ℝ} (hball : HasBallConstraint g K) (hX₀ : (semialgebraicSet g).Nonempty)
    {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r)
    (hβk : momentSOSBound f g α k r = 0) :
    boundedCostExtremeValue f (semialgebraicSet g) ≤ r := by
  have hY₀_eq : poincareInitialLift (semialgebraicSet g) = homogenizedInitialSet g :=
    poincareInitialLift_eq_homogenizedInitialSet hball
  obtain ⟨x₀, hx₀⟩ := hX₀
  have hy₀_mem : poincareLift x₀ ∈ homogenizedInitialSet g := by
    rw [← hY₀_eq, mem_poincareInitialLift_iff]; exact ⟨x₀, hx₀, rfl⟩
  have hY₀ : (homogenizedInitialSet g).Nonempty := ⟨poincareLift x₀, hy₀_mem⟩
  rw [← sSup_poincarePolyField_homogenizedInitialSet_eq_boundedCostExtremeValue f hball]
  have hne : {v : ℝ | ∃ τ y,
      IsFiniteTrajectory (poincarePolyField f) (homogenizedInitialSet g) τ y ∧
        v = ‖poincareZ (y τ)‖ ^ 2}.Nonempty :=
    ⟨‖poincareZ (poincareLift x₀)‖ ^ 2, 0, fun _ ↦ poincareLift x₀,
      isFiniteTrajectory_zero_of_mem (poincarePolyField f) hy₀_mem, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨τ, y, hy, rfl⟩
  obtain ⟨hτ, hy_c1, hy0, hy_deriv⟩ := isFiniteTrajectory_iff.mp hy
  have hy_deriv' : ∀ u ∈ Set.Icc 0 τ,
      HasDerivWithinAt y (evalPoincarePolyField f (y u)) (Set.Icc 0 τ) u := by
    intro u hu
    rw [evalPoincarePolyField_def]
    exact hy_deriv u hu
  have hy_adm : IsAdmissibleTrajectory (poincareHemisphere n) (homogenizedInitialSet g)
      (evalPoincarePolyField f) (ENNReal.ofReal τ) y := by
    rw [isAdmissibleTrajectory_iff, timeInterval_ofReal hτ]
    exact ⟨hy_c1, hy0, fun u hu ↦ mem_poincareHemisphere_of_poincarePolyField f hτ
      (homogenizedInitialSet_subset_poincareHemisphere g hy0) hy_c1.continuousOn hy_deriv' hu,
      hy_deriv'⟩
  exact norm_sq_poincareZ_le_of_momentSOSBound_eq_zero hY₀ hα hk hr hβk hy_adm
    (by rw [timeInterval_ofReal hτ]; exact ⟨hτ, le_rfl⟩)

/-- **Original Extreme-Value Certification (`r < 1`)**: under `HasBallConstraint g K`, if
`semialgebraicSet g` is nonempty, `0 < α`, `1 ≤ k`, `r ∈ [0, 1)`, and
`momentSOSBound f g α k r = 0`, then
`origExtremeValue f (semialgebraicSet g) ≤ ENNReal.ofReal (Real.sqrt (r / (1 - r)))`. -/
theorem origExtremeValue_le_of_momentSOSBound_eq_zero {n N : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {g : Fin N → MvPolynomial (Fin n) ℝ}
    {K : ℝ} (hball : HasBallConstraint g K) (hX₀ : (semialgebraicSet g).Nonempty)
    {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hβk : momentSOSBound f g α k r = 0) :
    origExtremeValue f (semialgebraicSet g) ≤ ENNReal.ofReal (Real.sqrt (r / (1 - r))) := by
  have hbc : boundedCostExtremeValue f (semialgebraicSet g) ≤ r :=
    boundedCostExtremeValue_le_of_momentSOSBound_eq_zero hball hX₀ hα hk hr0 hβk
  have hm_lt : boundedCostExtremeValue f (semialgebraicSet g) < 1 := hbc.trans_lt hr1
  rw [origExtremeValue_eq_ofReal_sqrt hX₀ hm_lt]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  rw [div_le_div_iff₀ (sub_pos.mpr hm_lt) (sub_pos.mpr hr1)]
  nlinarith

/-- **Return to Original Coordinates (Compact Ball Confinement)**: under `HasBallConstraint g K`,
if `0 < α`, `1 ≤ k`, `r ∈ [0, 1)`, and `momentSOSBound f g α k r = 0`, then every finite-horizon
trajectory `γ` of `x' = f(x)` starting in `semialgebraicSet g` satisfies
`‖γ t‖ ^ 2 ≤ r / (1 - r)` and `γ t ∈ Metric.closedBall 0 (Real.sqrt (r / (1 - r)))` for all
`t ∈ [0, τ]`. -/
theorem norm_le_of_isFiniteTrajectory_of_momentSOSBound_eq_zero {n N : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {g : Fin N → MvPolynomial (Fin n) ℝ}
    {K : ℝ} (hball : HasBallConstraint g K)
    {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hβk : momentSOSBound f g α k r = 0)
    {τ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsFiniteTrajectory f (semialgebraicSet g) τ γ) {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    ‖γ t‖ ^ 2 ≤ r / (1 - r) ∧ γ t ∈ Metric.closedBall 0 (Real.sqrt (r / (1 - r))) := by
  have hX₀ : (semialgebraicSet g).Nonempty := ⟨γ 0, (isFiniteTrajectory_iff.mp hγ).2.2.1⟩
  have hbc : boundedCostExtremeValue f (semialgebraicSet g) ≤ r :=
    boundedCostExtremeValue_le_of_momentSOSBound_eq_zero hball hX₀ hα hk hr0 hβk
  have hγ_t : IsFiniteTrajectory f (semialgebraicSet g) t γ := hγ.mono_time ht.1 ht.2
  have hcost : boundedNormCost (γ t) ≤ r :=
    (le_boundedCostExtremeValue_of_isFiniteTrajectory hγ_t).trans hbc
  have hsq : ‖γ t‖ ^ 2 ≤ r / (1 - r) := by
    rw [norm_sq_eq_of_boundedNormCost (γ t),
      div_le_div_iff₀ (sub_pos.mpr (boundedNormCost_lt_one (γ t))) (sub_pos.mpr hr1)]
    nlinarith
  refine ⟨hsq, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact Real.le_sqrt_of_sq_le hsq

end Papers.arxiv_2609_30821
