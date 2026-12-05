module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornel Pintea, "Convex and quasiconvex
   truncations of nonconvex functions", arXiv:2603.03516 (v1), https://arxiv.org/abs/2603.03516v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2603_03516.Truncations
import PaperLib.Analysis.CalculusOfVariations.MountainPass
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The Positive-Definite Hessian Region and Truncation Convexity

This module formalizes Section 3 (prior to the Cassini--Bernoulli quartic example) and the
associated overlevel inclusion remark from Section 4 of Cornel Pintea, "Convex and quasiconvex
truncations of nonconvex functions" (`arXiv:2603.03516v1`), under standard Lean axioms.

We relate the smallest quasiconvexity level `sql f` and smallest convexity level `scl f` of a
`C²` function `f` on a real Hilbert space to the supremum `hMax f` of `f` outside its
positive-definite Hessian region `hessPosSet f` and the supremum `nuMax f` of `f` on its critical
set `criticalSet f`:

* On a finite-dimensional real Hilbert space, every `C¹` norm-coercive function has a closed,
  nonempty critical set attaining `infVal f` (and attaining `nuMax f` when `criticalSet f` is
  bounded) and satisfies the global Palais--Smale condition. Around any critical point in
  `hessPosSet f`, `C²` regularity provides a strict quadratic lower barrier, and the
  Ambrosetti--Rabinowitz Mountain Pass theorem yields `nuMax f ≤ hMax f` whenever
  `Set.univ \ hessPosSet f` is nonempty (or `f` is not globally convex), together with the
  unconditional bound `nuMax f ≤ max (infVal f) (hMax f)`.
* On an arbitrary real Hilbert space, every `C²` function has convex sublevel sets above `hMax f`,
  giving `sql f ≤ max (infVal f) (hMax f)` unconditionally and `sql f ≤ hMax f` whenever
  `Set.univ \ hessPosSet f` is nonempty.
* On an arbitrary real Hilbert space, for every `C²` function `f` and every real threshold `q`
  with `max (sql f) (hMax f) < (q : EReal)`, the truncation `truncation q f` is globally convex,
  establishing `scl f ≤ max (sql f) (hMax f)` without finite-dimensionality, norm coercivity, or
  critical-set boundedness.
* Consequently, `hMax f ≤ sql f` implies `sql f = scl f` (and `sql f = scl f = hMax f` with
  `{x | scl f < f x} ⊆ hessPosSet f` when `Set.univ \ hessPosSet f` is nonempty), while on any
  finite-dimensional real Hilbert space boundedness of `Set.univ \ hessPosSet f` alone implies
  truncated quasiconvexity, truncated convexity, and `scl f ≤ max (infVal f) (hMax f)`.
* Finally, `normSqTwo` (`x ↦ ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`) provides a smooth,
  norm-coercive witness with `hessPosSet = Set.univ` demonstrating why the empty-complement case
  `hMax f = ⊥` requires either `(Set.univ \ hessPosSet f).Nonempty` (or `¬ ConvexOn ℝ Set.univ f`)
  or taking the maximum with `infVal f`.

## Main declarations

* `Papers.arxiv_2603_03516.isClosed_criticalSet`,
  `Papers.arxiv_2603_03516.convexOn_of_hessPosSet_eq_univ`,
  `Papers.arxiv_2603_03516.convexOn_of_compl_hessPosSet_eq_empty`,
  `Papers.arxiv_2603_03516.nuMax_le_infVal_of_convexOn`,
  `Papers.arxiv_2603_03516.exists_isMinOn_univ_mem_criticalSet`,
  `Papers.arxiv_2603_03516.criticalSet_nonempty`,
  `Papers.arxiv_2603_03516.exists_isMaxOn_criticalSet`,
  `Papers.arxiv_2603_03516.exists_quadratic_barrier_of_mem_hessPosSet_criticalSet`.
* `Papers.arxiv_2603_03516.nuMax_le_hMax`, `Papers.arxiv_2603_03516.nuMax_le_max_infVal_hMax`,
  `Papers.arxiv_2603_03516.nuMax_le_hMax_of_not_convexOn`,
  `Papers.arxiv_2603_03516.convex_sublevel_of_hMax_lt`,
  `Papers.arxiv_2603_03516.convex_sublevel_of_hMax_le`,
  `Papers.arxiv_2603_03516.quasiconvexOn_truncation_of_hMax_le`,
  `Papers.arxiv_2603_03516.sql_le_max_infVal_hMax`, `Papers.arxiv_2603_03516.sql_le_hMax`.
* `Papers.arxiv_2603_03516.convexOn_truncation_of_max_sql_hMax_lt`,
  `Papers.arxiv_2603_03516.scl_le_max_sql_hMax`,
  `Papers.arxiv_2603_03516.isTruncatedConvex_of_isTruncatedQuasiconvex_of_hMax_lt_top`,
  `Papers.arxiv_2603_03516.isTruncatedConvex_and_sql_le_scl_le_max`,
  `Papers.arxiv_2603_03516.sql_eq_scl_of_hMax_le_sql`,
  `Papers.arxiv_2603_03516.sql_eq_scl_eq_hMax_of_hMax_le_sql`,
  `Papers.arxiv_2603_03516.sql_eq_scl_eq_hMax_of_not_convexOn`.
* `Papers.arxiv_2603_03516.isTruncatedConvex_of_isBounded_compl_hessPosSet`,
  `Papers.arxiv_2603_03516.isTruncatedConvex_and_scl_le_hMax`,
  `Papers.arxiv_2603_03516.isTruncatedConvex_and_scl_le_hMax_euclidean`,
  `Papers.arxiv_2603_03516.normSqTwo`, `Papers.arxiv_2603_03516.normSqTwo_spec`.

## Source correspondence

* Section 3, Proposition 3.1 (`prop19.10.2025.1`, `eq09.10.2025.1`): `isClosed_criticalSet`,
  `exists_isMaxOn_criticalSet`, `exists_quadratic_barrier_of_mem_hessPosSet_criticalSet`,
  `nuMax_le_hMax`, `nuMax_le_max_infVal_hMax`, `nuMax_le_hMax_of_not_convexOn`.
* Section 3, sublevel convexity above `h_max(f)` and Theorem 3.1 (`th17.01.2026.1`):
  `convex_sublevel_of_hMax_lt`, `convex_sublevel_of_hMax_le`,
  `quasiconvexOn_truncation_of_hMax_le`, `sql_le_max_infVal_hMax`, `sql_le_hMax`,
  `convexOn_truncation_of_max_sql_hMax_lt`, `scl_le_max_sql_hMax`,
  `isTruncatedConvex_of_isTruncatedQuasiconvex_of_hMax_lt_top`,
  `isTruncatedConvex_and_sql_le_scl_le_max`.
* Section 3, Corollary 3.1 (`cor31.10.2025.1`) and Section 4, Remark 4.2 overlevel inclusion:
  `sql_eq_scl_of_hMax_le_sql`, `sql_eq_scl_eq_hMax_of_hMax_le_sql`,
  `sql_eq_scl_eq_hMax_of_not_convexOn`.
* Section 3, Corollary 3.2 (`cor31.10.2025.2`):
  `isTruncatedConvex_of_isBounded_compl_hessPosSet`, `isTruncatedConvex_and_scl_le_hMax`,
  `isTruncatedConvex_and_scl_le_hMax_of_not_convexOn`,
  `isTruncatedConvex_of_isBounded_compl_hessPosSet_euclidean`,
  `isTruncatedConvex_and_scl_le_hMax_euclidean`.

## Formalization Notes

* In `arXiv:2603.03516v1`, the notation `h_max(f) = max(f|_{ℝⁿ \ Hess⁺(f)})` in Proposition 3.1,
  Corollary 3.1, Corollary 3.2, and Remark 4.2 tacitly assumes `ℝⁿ \ Hess⁺(f)` is nonempty (as in
  the paper's nonconvex setting). When `ℝⁿ \ Hess⁺(f) = ∅`, `sSup ∅ = ⊥` in `EReal`: for
  `normSqTwo x = ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`, `normSqTwo` is `C²`, norm coercive, and
  truncated convex with `supVal = ⊤`, bounded empty `Set.univ \ hessPosSet`, and bounded
  `criticalSet = {0}`, yet `hMax = ⊥` while `nuMax = sql = scl = 0` (`normSqTwo_spec`). Adding
  `(Set.univ \ hessPosSet f).Nonempty` (or `¬ ConvexOn ℝ Set.univ f`) recovers the stated
  inequalities and equalities (`nuMax_le_hMax`, `sql_eq_scl_eq_hMax_of_hMax_le_sql`,
  `isTruncatedConvex_and_scl_le_hMax`), while `max (infVal f) (hMax f)` and `sql f = scl f` hold
  unconditionally (`nuMax_le_max_infVal_hMax`, `sql_eq_scl_of_hMax_le_sql`,
  `isTruncatedConvex_of_isBounded_compl_hessPosSet`).
-/

public section

namespace Papers.arxiv_2603_03516

open Filter InnerProductSpace Set Topology
open scoped Gradient

/-! ### Segment calculus, critical sets, and global convexity when `Hess⁺(f) = E` -/

section HilbertPreliminaries

/-- First derivative of `(1 - s) • x + s • y` with respect to `s : ℝ`. -/
private lemma hasDerivAt_seg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) • x + s • y) (y - x) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) (-x) t := by
    simpa using (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x)
  have h2 : HasDerivAt (fun s : ℝ ↦ s • y) y t := by
    simpa using (hasDerivAt_id t).smul_const y
  convert h1.add h2 using 1
  abel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First derivative of `s ↦ f ((1 - s) • x + s • y)` for a `C¹` function `f`. -/
private lemma hasDerivAt_comp_seg {f : E → ℝ} (hf : ContDiff ℝ 1 f) (x y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f ((1 - s) • x + s • y))
      ⟪∇ f ((1 - t) • x + t • y), y - x⟫_ℝ t := by
  have hgrad :=
    ((hf.contDiffAt (x := (1 - t) • x + t • y)).differentiableAt one_ne_zero).hasGradientAt
  simpa [Function.comp_def, toDual_apply_apply] using
    hgrad.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_seg x y t)

/-- Second derivative of `s ↦ f ((1 - s) • x + s • y)` for a `C²` function `f`. -/
private lemma hasDerivAt_deriv_comp_seg {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪∇ f ((1 - s) • x + s • y), y - x⟫_ℝ)
      ⟪TauCeti.hessianOperator f ((1 - t) • x + t • y) (y - x), y - x⟫_ℝ t := by
  have hgrad : HasDerivAt (fun s : ℝ ↦ ∇ f ((1 - s) • x + s • y))
      (TauCeti.hessianOperator f ((1 - t) • x + t • y) (y - x)) t :=
    (hf.contDiffAt (x := (1 - t) • x + t • y)).hasDerivAt_gradient_comp (hasDerivAt_seg x y t)
  simpa using hgrad.inner ℝ (hasDerivAt_const t (y - x))

/-- For a `C¹` function on a real Hilbert space, `criticalSet f` is closed. -/
theorem isClosed_criticalSet {f : E → ℝ} (hf : ContDiff ℝ 1 f) : IsClosed (criticalSet f) := by
  rw [criticalSet_def]
  exact isClosed_eq (hf.continuous_gradient one_ne_zero) continuous_const

/-- If `hessPosSet f = Set.univ` for a `C²` function `f`, then `f` is globally convex. -/
theorem convexOn_of_hessPosSet_eq_univ {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hhess : hessPosSet f = Set.univ) : ConvexOn ℝ Set.univ f := by
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
    (fun x _ ↦ (hf.contDiffAt (x := x)).differentiableAt (by norm_num))
    (fun x _ ↦ (hf.contDiffAt (x := x)).hasFDerivAt_gradient) fun x _ v ↦ ?_
  exact mem_hessNonnegSet_iff.1 (hessPosSet_subset_hessNonnegSet f (hhess ▸ mem_univ x)) v

/-- If `Set.univ \ hessPosSet f = ∅` for a `C²` function `f`, then `f` is globally convex. -/
theorem convexOn_of_compl_hessPosSet_eq_empty {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hemp : Set.univ \ hessPosSet f = ∅) : ConvexOn ℝ Set.univ f :=
  convexOn_of_hessPosSet_eq_univ hf (Subset.antisymm (subset_univ _) (Set.sdiff_eq_empty.1 hemp))

/-- Every critical point of a `C¹` globally convex function is a global minimizer. -/
theorem isMinOn_univ_of_convexOn_of_mem_criticalSet {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hconv : ConvexOn ℝ Set.univ f) {x : E} (hx : x ∈ criticalSet f) :
    IsMinOn f Set.univ x := by
  intro y _; change f x ≤ f y
  have hderiv : HasDerivAt (fun s : ℝ ↦ f ((1 - s) • x + s • y)) 0 0 := by
    have h := hasDerivAt_comp_seg hf x y 0
    rwa [sub_zero, one_smul, zero_smul, add_zero, mem_criticalSet_iff.1 hx, inner_zero_left] at h
  have hlim : Tendsto (fun s : ℝ ↦ s⁻¹ * (f ((1 - s) • x + s • y) - f x)) (𝓝[>] 0) (𝓝 0) := by
    simpa [smul_eq_mul] using hderiv.tendsto_slope_zero_right
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s⁻¹ * (f ((1 - s) • x + s • y) - f x) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s ⟨hs0, hs1⟩
    have hcomb := hconv.2 (mem_univ x) (mem_univ y) (sub_nonneg.2 hs1.le) hs0.le
      (sub_add_cancel 1 s)
    have hsub : f ((1 - s) • x + s • y) - f x ≤ s * (f y - f x) := by
      simp only [smul_eq_mul] at hcomb; linarith
    calc s⁻¹ * (f ((1 - s) • x + s • y) - f x)
      _ ≤ s⁻¹ * (s * (f y - f x)) := mul_le_mul_of_nonneg_left hsub (inv_nonneg.2 hs0.le)
      _ = f y - f x := inv_mul_cancel_left₀ hs0.ne' _
  linarith [le_of_tendsto hlim hev]

/-- For a `C¹` globally convex function, `nuMax f ≤ infVal f`. -/
theorem nuMax_le_infVal_of_convexOn {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hconv : ConvexOn ℝ Set.univ f) : nuMax f ≤ infVal f := by
  rw [nuMax_def]; refine sSup_le ?_; rintro _ ⟨x, hx, rfl⟩
  exact ((infVal_eq_coe_of_isMinOn
    (isMinOn_univ_of_convexOn_of_mem_criticalSet hf hconv hx)).2).symm.le

end HilbertPreliminaries

/-! ### Critical-set attainment, Palais--Smale compactness, and Mountain Pass inequality -/

section NormCoerciveShifts

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Norm coercivity is preserved under left translation `u ↦ f (p + u)`. -/
theorem IsNormCoercive.comp_add_left {f : E → ℝ} (hf : IsNormCoercive f) (p : E) :
    IsNormCoercive (fun u : E ↦ f (p + u)) := by
  rw [isNormCoercive_iff] at hf ⊢; intro M; obtain ⟨R, hR⟩ := hf M
  refine ⟨R + ‖p‖, fun u hu ↦ hR (p + u) ?_⟩
  have htri : ‖u‖ ≤ ‖p‖ + ‖p + u‖ := calc
    ‖u‖ = ‖-p + (p + u)‖ := by abel_nf
    _ ≤ ‖-p‖ + ‖p + u‖ := norm_add_le _ _
    _ = ‖p‖ + ‖p + u‖ := by rw [norm_neg]
  linarith

/-- Norm coercivity is preserved under subtracting a constant. -/
theorem IsNormCoercive.sub_const {f : E → ℝ} (hf : IsNormCoercive f) (a : ℝ) :
    IsNormCoercive (fun x : E ↦ f x - a) := by
  rw [isNormCoercive_iff] at hf ⊢; intro M; obtain ⟨R, hR⟩ := hf (M + a)
  exact ⟨R, fun x hx ↦ by linarith [hR x hx]⟩

end NormCoerciveShifts

section FiniteDimensionalCriticalSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real Hilbert space, every `C¹` norm-coercive function attains a global
minimum at a critical point realizing `infVal f`. -/
theorem exists_isMinOn_univ_mem_criticalSet {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hcoerc : IsNormCoercive f) :
    ∃ x₀ ∈ criticalSet f, IsMinOn f Set.univ x₀ ∧ infVal f = (f x₀ : EReal) := by
  obtain ⟨x₀, hmin⟩ := hcoerc.exists_isMinOn_univ hf.continuous.lowerSemicontinuous
  exact ⟨x₀, mem_criticalSet_iff_fderiv_eq_zero.2 (hmin.isLocalMin univ_mem).fderiv_eq_zero,
    hmin, (infVal_eq_coe_of_isMinOn hmin).2⟩

/-- On a finite-dimensional real Hilbert space, `criticalSet f` is nonempty for every `C¹`
norm-coercive function `f`. -/
theorem criticalSet_nonempty {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hcoerc : IsNormCoercive f) :
    (criticalSet f).Nonempty := by
  obtain ⟨x₀, hx₀, -, -⟩ := exists_isMinOn_univ_mem_criticalSet hf hcoerc; exact ⟨x₀, hx₀⟩

/-- On a finite-dimensional real Hilbert space, `criticalSet f` is compact whenever `f` is `C¹`
and `criticalSet f` is bounded. -/
theorem isCompact_criticalSet {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hbddC : Bornology.IsBounded (criticalSet f)) : IsCompact (criticalSet f) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_criticalSet hf) hbddC

/-- On a finite-dimensional real Hilbert space, if `f` is `C¹`, norm coercive, and `criticalSet f`
is bounded, `f` attains its maximum on `criticalSet f`, realizing `nuMax f`. -/
theorem exists_isMaxOn_criticalSet {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hcoerc : IsNormCoercive f)
    (hbddC : Bornology.IsBounded (criticalSet f)) :
    ∃ p ∈ criticalSet f, IsMaxOn f (criticalSet f) p ∧ nuMax f = (f p : EReal) := by
  obtain ⟨p, hp, hmax⟩ := (isCompact_criticalSet hf hbddC).exists_isMaxOn
    (criticalSet_nonempty hf hcoerc) hf.continuous.continuousOn
  refine ⟨p, hp, hmax, le_antisymm ?_ (coe_le_nuMax_of_mem_criticalSet hp)⟩
  rw [nuMax_def]; refine sSup_le ?_; rintro _ ⟨x, hx, rfl⟩
  exact EReal.coe_le_coe_iff.2 (hmax hx)

/-- On a finite-dimensional real Hilbert space, every norm-coercive function satisfies the global
Palais--Smale condition `TauCeti.IsPalaisSmale`. -/
private lemma isPalaisSmale_of_isNormCoercive {f : E → ℝ} (hcoerc : IsNormCoercive f) :
    TauCeti.IsPalaisSmale f := by
  rw [TauCeti.isPalaisSmale_iff]; intro c; rw [TauCeti.isPalaisSmaleAt_iff]; intro u hu
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hu.tendsto_apply.eventually (Iio_mem_nhds (by linarith : c < c + 1)))
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : E) |>.1
    (hcoerc.isBounded_sublevel (c + 1))
  let B : ℝ := max (max R 0) (∑ k ∈ Finset.range N, ‖u k‖)
  have hmem : ∀ n : ℕ, u n ∈ Metric.closedBall (0 : E) B := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hn : N ≤ n
    · have hsub : u n ∈ Metric.closedBall (0 : E) R := hR (hN n hn).le
      rw [Metric.mem_closedBall, dist_zero_right] at hsub
      exact hsub.trans ((le_max_left R 0).trans (le_max_left _ _))
    · exact (Finset.single_le_sum (fun k _ ↦ norm_nonneg (u k))
        (Finset.mem_range.2 (not_le.1 hn))).trans (le_max_right _ _)
  obtain ⟨x₀, -, σ, hσ, hlim⟩ := (isCompact_closedBall (0 : E) B).tendsto_subseq hmem
  exact ⟨x₀, σ, hσ, hlim⟩

/-- Around any critical point `p ∈ hessPosSet f ∩ criticalSet f` of a `C²` function on a
finite-dimensional real Hilbert space, `f` satisfies a strict local quadratic lower bound
`f (p + u) - f p ≥ (c / 4) * ‖u‖ ^ 2` for all `‖u‖ < δ`. -/
theorem exists_quadratic_barrier_of_mem_hessPosSet_criticalSet {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {p : E} (hp_hess : p ∈ hessPosSet f) (hp_crit : p ∈ criticalSet f) :
    ∃ c > 0, ∃ δ > 0, ∀ u : E, ‖u‖ < δ → (c / 4) * ‖u‖ ^ 2 ≤ f (p + u) - f p := by
  have hsymm : (TauCeti.hessianOperator f p : E →ₗ[ℝ] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (hf.contDiffAt (x := p)).isSelfAdjoint_hessianOperator
  have hpos : (TauCeti.hessianOperator f p : E →ₗ[ℝ] E).IsPositive :=
    (LinearMap.isPositive_iff _).2
      ⟨hsymm, mem_hessNonnegSet_iff.1 (hessPosSet_subset_hessNonnegSet f hp_hess)⟩
  have hker : LinearMap.ker (TauCeti.hessianOperator f p : E →ₗ[ℝ] E) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v (hv : TauCeti.hessianOperator f p v = 0); by_contra hv0
    have hgt := mem_hessPosSet_iff.1 hp_hess v hv0
    rw [hv, inner_zero_left] at hgt; exact lt_irrefl 0 hgt
  obtain ⟨c, hc_pos, hcoerc⟩ := hpos.exists_pos_mul_norm_sq_le_re_inner hker
  have hcontH := (hf.contDiff_hessianOperator (m := 0) (by norm_num)).continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hcontH.continuousAt (c / 2) (by linarith)
  have hball : ∀ y ∈ Metric.ball p δ, ∀ v : E,
      (c / 2) * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f y v, v⟫_ℝ := by
    intro y hy v
    have hnorm_lt : ‖TauCeti.hessianOperator f y - TauCeti.hessianOperator f p‖ < c / 2 := by
      simpa [dist_eq_norm] using hδ hy
    have hdiff_le : |⟪(TauCeti.hessianOperator f y - TauCeti.hessianOperator f p) v, v⟫_ℝ| ≤
        (c / 2) * ‖v‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)).trans
          (by linarith [mul_le_mul_of_nonneg_right hnorm_lt.le (mul_self_nonneg ‖v‖), sq ‖v‖])
    have hbase : c * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f p v, v⟫_ℝ := by simpa using hcoerc v
    have hexp : ⟪TauCeti.hessianOperator f y v, v⟫_ℝ = ⟪TauCeti.hessianOperator f p v, v⟫_ℝ +
        ⟪(TauCeti.hessianOperator f y - TauCeti.hessianOperator f p) v, v⟫_ℝ := by
      rw [sub_apply, inner_sub_left]; ring
    linarith [(abs_le.1 hdiff_le).1]
  refine ⟨c, hc_pos, δ, hδ_pos, fun u hu ↦ ?_⟩
  let h : ℝ → ℝ := fun t ↦ f (p + t • u) - f p - (c / 4) * ‖u‖ ^ 2 * t ^ 2
  let h' : ℝ → ℝ := fun t ↦ ⟪∇ f (p + t • u), u⟫_ℝ - (c / 2) * ‖u‖ ^ 2 * t
  let h'' : ℝ → ℝ := fun t ↦
    ⟪TauCeti.hessianOperator f (p + t • u) u, u⟫_ℝ - (c / 2) * ‖u‖ ^ 2
  have hcurve : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ p + s • u) u t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const u).const_add p
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
    have hg_at := (((hf.of_le (by norm_num)).contDiffAt
      (x := p + t • u)).differentiableAt one_ne_zero).hasGradientAt
    have h1 : HasDerivAt (fun s : ℝ ↦ f (p + s • u)) ⟪∇ f (p + t • u), u⟫_ℝ t := by
      simpa [Function.comp_def, toDual_apply_apply] using
        hg_at.hasFDerivAt.comp_hasDerivAt t (hcurve t)
    have h2 : HasDerivAt (fun s : ℝ ↦ (c / 4) * ‖u‖ ^ 2 * s ^ 2) ((c / 2) * ‖u‖ ^ 2 * t) t := by
      convert ((hasDerivAt_pow 2 t).const_mul ((c / 4) * ‖u‖ ^ 2)) using 1; ring
    exact (h1.sub_const (f p)).sub h2
  have hh'_deriv : ∀ t : ℝ, HasDerivAt h' (h'' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ ⟪∇ f (p + s • u), u⟫_ℝ)
        ⟪TauCeti.hessianOperator f (p + t • u) u, u⟫_ℝ t := by
      simpa using ((hf.contDiffAt (x := p + t • u)).hasDerivAt_gradient_comp
        (hcurve t)).inner ℝ (hasDerivAt_const t u)
    have h2 : HasDerivAt (fun s : ℝ ↦ (c / 2) * ‖u‖ ^ 2 * s) ((c / 2) * ‖u‖ ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul ((c / 2) * ‖u‖ ^ 2)
    exact h1.sub h2
  have hh'_diff : Differentiable ℝ h' := fun t ↦ (hh'_deriv t).differentiableAt
  have hh_diff : Differentiable ℝ h := fun t ↦ (hh_deriv t).differentiableAt
  have hh'_mono : MonotoneOn h' (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hh'_diff.continuous.continuousOn
      hh'_diff.differentiableOn fun t ht ↦ ?_
    rw [(hh'_deriv t).deriv]
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    have hdist : p + t • u ∈ Metric.ball p δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg ht_mem.1]
      exact (mul_le_of_le_one_left (norm_nonneg u) ht_mem.2).trans_lt hu
    dsimp only [h'']; linarith [hball (p + t • u) hdist u]
  have hh'0 : h' 0 = 0 := by
    dsimp only [h']
    rw [zero_smul, add_zero, mem_criticalSet_iff.1 hp_crit, inner_zero_left, mul_zero, sub_zero]
  have hh_mono : MonotoneOn h (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hh_diff.continuous.continuousOn
      hh_diff.differentiableOn fun t ht ↦ ?_
    rw [(hh_deriv t).deriv, ← hh'0]
    exact hh'_mono (left_mem_Icc.2 zero_le_one) (interior_subset ht) (interior_subset ht).1
  have h01 : h 0 ≤ h 1 :=
    hh_mono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  dsimp only [h] at h01
  simp only [zero_smul, add_zero, sub_self, one_smul, one_pow, mul_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h01
  linarith

/-- On a finite-dimensional real Hilbert space, if `f` is `C²`, norm coercive, both
`Set.univ \ hessPosSet f` and `criticalSet f` are bounded, and `Set.univ \ hessPosSet f` is
nonempty, then `nuMax f ≤ hMax f`. -/
theorem nuMax_le_hMax {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hcoerc : IsNormCoercive f)
    (hbddH : Bornology.IsBounded (Set.univ \ hessPosSet f))
    (hbddC : Bornology.IsBounded (criticalSet f)) (hne : (Set.univ \ hessPosSet f).Nonempty) :
    nuMax f ≤ hMax f := by
  by_contra! hlt
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  obtain ⟨p, hp_crit, hp_max, hp_nu⟩ := exists_isMaxOn_criticalSet hf1 hcoerc hbddC
  obtain ⟨x₀, -, -, hx₀_hMax⟩ := exists_isMaxOn_compl_hessPosSet hf hbddH hne
  have hp_gt : hMax f < (f p : EReal) := hp_nu ▸ hlt
  have hfx₀_lt : f x₀ < f p := EReal.coe_lt_coe_iff.1 (hx₀_hMax ▸ hp_gt)
  have hp_hess : p ∈ hessPosSet f := setOf_hMax_lt_subset_hessPosSet f hp_gt
  obtain ⟨c, hc_pos, δ, hδ_pos, hbar⟩ :=
    exists_quadratic_barrier_of_mem_hessPosSet_criticalSet hf hp_hess hp_crit
  let e : E := x₀ - p
  have he_pos : 0 < ‖e‖ := norm_pos_iff.2 (sub_ne_zero.2 fun hEq ↦ hfx₀_lt.ne (congrArg f hEq))
  let φ : E → ℝ := fun u ↦ f (p + u) - f p
  have hφ : ContDiff ℝ 1 φ := (hf1.comp (contDiff_const.add contDiff_id)).sub contDiff_const
  let ρ : ℝ := min (δ / 2) (‖e‖ / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hδ_pos) (half_pos he_pos)
  have hρ_lt_δ : ρ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hρ_lt_e : ρ < ‖e‖ := (min_le_right _ _).trans_lt (half_lt_self he_pos)
  let α : ℝ := (c / 4) * ρ ^ 2
  have hmp : TauCeti.HasMountainPassGeometry φ e ρ α := by
    refine ⟨hρ_pos, by positivity, hρ_lt_e, by simp [φ], ?_, fun u hu ↦ ?_⟩
    · dsimp only [φ, e]; rw [add_sub_cancel]; linarith
    · simpa [φ, α, hu] using hbar u (hu.trans_lt hρ_lt_δ)
  have hps : TauCeti.IsPalaisSmaleAt φ (TauCeti.originMountainPassLevel φ e) :=
    (isPalaisSmale_of_isNormCoercive ((hcoerc.comp_add_left p).sub_const (f p))).isPalaisSmaleAt _
  obtain ⟨u, -, -, hφu, hcrit_u⟩ := hmp.exists_critical_point hφ hps
  have hfderiv_eq : fderiv ℝ φ u = fderiv ℝ f (p + u) := by
    have hf_at : HasFDerivAt f (fderiv ℝ f (p + u)) (p + u) :=
      ((hf1.contDiffAt (x := p + u)).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp : HasFDerivAt φ ((fderiv ℝ f (p + u)).comp (ContinuousLinearMap.id ℝ E)) u :=
      (hf_at.comp u ((hasFDerivAt_id u).const_add p)).sub_const (f p)
    simpa using hcomp.fderiv
  have hpu_crit : p + u ∈ criticalSet f :=
    mem_criticalSet_iff_fderiv_eq_zero.2 (hfderiv_eq ▸ hcrit_u)
  have hpos_lvl : 0 < φ u := hφu.symm ▸ hmp.mountainPassLevel_pos hφ.continuous
  dsimp only [φ] at hpos_lvl; linarith [isMaxOn_iff.1 hp_max (p + u) hpu_crit]

/-- Unconditional form of the critical-value bound on a finite-dimensional real Hilbert space: if
`f` is `C²`, norm coercive, and both `Set.univ \ hessPosSet f` and `criticalSet f` are bounded,
then `nuMax f ≤ max (infVal f) (hMax f)`. -/
theorem nuMax_le_max_infVal_hMax {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hcoerc : IsNormCoercive f)
    (hbddH : Bornology.IsBounded (Set.univ \ hessPosSet f))
    (hbddC : Bornology.IsBounded (criticalSet f)) :
    nuMax f ≤ max (infVal f) (hMax f) := by
  rcases (Set.univ \ hessPosSet f).eq_empty_or_nonempty with hemp | hne
  · exact (nuMax_le_infVal_of_convexOn (hf.of_le (by norm_num))
      (convexOn_of_compl_hessPosSet_eq_empty hf hemp)).trans (le_max_left _ _)
  · exact (nuMax_le_hMax hf hcoerc hbddH hbddC hne).trans (le_max_right _ _)

/-- Nonconvex form of `nuMax_le_hMax`: if `f` is `C²`, norm coercive, not globally convex, and
both `Set.univ \ hessPosSet f` and `criticalSet f` are bounded, then `nuMax f ≤ hMax f`. -/
theorem nuMax_le_hMax_of_not_convexOn {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hcoerc : IsNormCoercive f) (hbddH : Bornology.IsBounded (Set.univ \ hessPosSet f))
    (hbddC : Bornology.IsBounded (criticalSet f)) (hnotc : ¬ ConvexOn ℝ Set.univ f) :
    nuMax f ≤ hMax f := by
  refine nuMax_le_hMax hf hcoerc hbddH hbddC ?_; by_contra hemp
  exact hnotc (convexOn_of_compl_hessPosSet_eq_empty hf (not_nonempty_iff_eq_empty.1 hemp))

end FiniteDimensionalCriticalSet

/-! ### Sublevel convexity above `hMax` and general Hilbert-space truncation convexity -/

section SublevelAndTruncationConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Second-derivative nonpositivity at a local maximum of a twice-differentiable real function. -/
private lemma second_deriv_nonpos_of_isLocalMax {g g' g'' : ℝ → ℝ}
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t) {t₀ : ℝ} (hg' : HasDerivAt g' (g'' t₀) t₀)
    (hloc : IsLocalMax g t₀) : g'' t₀ ≤ 0 := by
  have hg'0 : g' t₀ = 0 := hloc.hasDerivAt_eq_zero (hg t₀)
  by_contra! hpos
  have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (g' (t₀ + h) - g' t₀)) (𝓝[>] 0) (𝓝 (g'' t₀)) := by
    simpa [smul_eq_mul] using hg'.tendsto_slope_zero_right
  have hev1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h⁻¹ * (g' (t₀ + h) - g' t₀) :=
    hslope.eventually (Ioi_mem_nhds hpos)
  have htend_add : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝 0) (𝓝 t₀) := by
    have hc : Continuous (fun h : ℝ ↦ t₀ + h) := continuous_const.add continuous_id
    simpa using hc.tendsto 0
  have hev2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), g (t₀ + h) ≤ g t₀ :=
    (htend_add.eventually hloc).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hev1.and hev2))
  let h₁ : ℝ := δ / 2; have hh₁_pos : 0 < h₁ := half_pos hδ_pos
  have hh₁_lt : h₁ < δ := half_lt_self hδ_pos
  have hle_end : g (t₀ + h₁) ≤ g t₀ :=
    (hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hh₁_pos]; exact hh₁_lt) hh₁_pos).2
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : t₀ < t₀ + h₁)
    (fun s _ ↦ (hg s).continuousAt.continuousWithinAt) (fun s _ ↦ hg s)
  have hc_pos : 0 < c - t₀ := sub_pos.2 hc.1
  have hc_dist : dist (c - t₀) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_pos]; linarith [hc.2]
  have hprod := (hδ hc_dist hc_pos).1; rw [add_sub_cancel, hg'0, sub_zero] at hprod
  have hgc_pos : 0 < g' c := by
    have hm := mul_pos hc_pos hprod; rwa [mul_inv_cancel_left₀ hc_pos.ne'] at hm
  rw [hceq, add_sub_cancel_left, div_pos_iff_of_pos_right hh₁_pos] at hgc_pos; linarith

/-- On any real Hilbert space, if `f` is `C²` and `hMax f < (r : EReal)`, the sublevel set
`{x : E | f x ≤ r}` is convex. -/
theorem convex_sublevel_of_hMax_lt {f : E → ℝ} (hf : ContDiff ℝ 2 f) {r : ℝ}
    (hr : hMax f < (r : EReal)) : Convex ℝ {x : E | f x ≤ r} := by
  intro x (hx : f x ≤ r) y (hy : f y ≤ r) a b ha hb hab
  rw [show a = 1 - b by linarith]
  rcases eq_or_ne x y with rfl | hxy
  · have hsame : (1 - b) • x + b • x = x := by rw [sub_smul, one_smul, sub_add_cancel]
    change f ((1 - b) • x + b • x) ≤ r; rwa [hsame]
  · let g : ℝ → ℝ := fun t ↦ f ((1 - t) • x + t • y)
    let g' : ℝ → ℝ := fun t ↦ ⟪∇ f ((1 - t) • x + t • y), y - x⟫_ℝ
    let g'' : ℝ → ℝ := fun t ↦
      ⟪TauCeti.hessianOperator f ((1 - t) • x + t • y) (y - x), y - x⟫_ℝ
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t :=
      hasDerivAt_comp_seg (hf.of_le (by norm_num)) x y
    have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (g'' t) t := hasDerivAt_deriv_comp_seg hf x y
    have hg_cont : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (hg_deriv t).continuousAt
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, left_mem_Icc.2 zero_le_one⟩ hg_cont.continuousOn
    suffices hle : g t₀ ≤ r from (ht₀_max ⟨hb, by linarith⟩).trans hle
    by_contra! hgt
    have hg0 : g 0 = f x := by simp [g]
    have hg1 : g 1 = f y := by simp [g]
    have ht₀_ne0 : t₀ ≠ 0 := fun h0 ↦ by linarith [h0 ▸ hgt, hg0]
    have ht₀_ne1 : t₀ ≠ 1 := fun h1 ↦ by linarith [h1 ▸ hgt, hg1]
    have ht₀_Ioo : t₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht₀_mem.1 ht₀_ne0.symm, lt_of_le_of_ne ht₀_mem.2 ht₀_ne1⟩
    have hloc : IsLocalMax g t₀ := ht₀_max.isLocalMax (Icc_mem_nhds ht₀_Ioo.1 ht₀_Ioo.2)
    have hnonpos : g'' t₀ ≤ 0 := second_deriv_nonpos_of_isLocalMax hg_deriv (hg'_deriv t₀) hloc
    have hmem_hess : (1 - t₀) • x + t₀ • y ∈ hessPosSet f :=
      setOf_hMax_lt_subset_hessPosSet f (hr.trans (EReal.coe_lt_coe_iff.2 hgt))
    exact (mem_hessPosSet_iff.1 hmem_hess (y - x) (sub_ne_zero.2 hxy.symm)).not_ge hnonpos

/-- On any real Hilbert space, if `f` is `C²` and `hMax f ≤ (c : EReal)`, `{x | f x ≤ c}` is
convex. -/
theorem convex_sublevel_of_hMax_le {f : E → ℝ} (hf : ContDiff ℝ 2 f) {c : ℝ}
    (hc : hMax f ≤ (c : EReal)) : Convex ℝ {x : E | f x ≤ c} := by
  have hEq : {x : E | f x ≤ c} = ⋂ n : ℕ, {x : E | f x ≤ c + 1 / (n + 1 : ℝ)} := by
    ext x; simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun hx n ↦ by linarith [show 0 ≤ 1 / (n + 1 : ℝ) by positivity], fun hx ↦ ?_⟩
    by_contra! hlt; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt); linarith [hx n]
  rw [hEq]; exact convex_iInter fun n ↦ convex_sublevel_of_hMax_lt hf
    (hc.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith [show 0 < 1 / (n + 1 : ℝ) by positivity])))

/-- On any real Hilbert space, if `f` is `C²` and `hMax f ≤ (q : EReal)`, `truncation q f` is
quasiconvex on `Set.univ`. -/
theorem quasiconvexOn_truncation_of_hMax_le {f : E → ℝ} (hf : ContDiff ℝ 2 f) {q : ℝ}
    (hq : hMax f ≤ (q : EReal)) : QuasiconvexOn ℝ Set.univ (truncation q f) :=
  (quasiconvexOn_truncation_iff q f).2 fun _ hqr ↦
    convex_sublevel_of_hMax_le hf (hq.trans (EReal.coe_le_coe_iff.2 hqr))

/-- On any real Hilbert space, every `C²` function satisfies `sql f ≤ max (infVal f) (hMax f)`. -/
theorem sql_le_max_infVal_hMax {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    sql f ≤ max (infVal f) (hMax f) := by
  by_contra! hlt; obtain ⟨q, hq_gt, hq_lt⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  exact hq_lt.not_ge (sql_le_of_quasiconvexOn ((le_max_left _ _).trans_lt hq_gt).le fun r hqr ↦
    quasiconvexOn_truncation_of_hMax_le hf
      (((le_max_right _ _).trans_lt hq_gt).le.trans (EReal.coe_le_coe_iff.2 hqr)))

/-- On any real Hilbert space, if `f` is `C²` and `Set.univ \ hessPosSet f` is nonempty, then
`sql f ≤ hMax f`. -/
theorem sql_le_hMax {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hne : (Set.univ \ hessPosSet f).Nonempty) : sql f ≤ hMax f := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact (sql_le_max_infVal_hMax hf).trans
    (max_eq_right ((infVal_le_coe f x₀).trans (coe_le_hMax_of_notMem_hessPosSet hx₀.2))).le

/-- On any real Hilbert space, if `f` is `C²` and not globally convex, then `sql f ≤ hMax f`. -/
theorem sql_le_hMax_of_not_convexOn {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hnotc : ¬ ConvexOn ℝ Set.univ f) : sql f ≤ hMax f := by
  refine sql_le_hMax hf ?_; by_contra hemp
  exact hnotc (convexOn_of_compl_hessPosSet_eq_empty hf (not_nonempty_iff_eq_empty.1 hemp))

/-- Helper constructing the left convex minorant `K` on `Icc 0 1` when the sublevel trace
`S = {s ∈ Icc 0 1 | g s ≤ q}` is nonempty. -/
private lemma exists_left_convex_minorant {g g' g'' : ℝ → ℝ} {q : ℝ}
    (hg : ∀ s : ℝ, HasDerivAt g (g' s) s) (hg' : ∀ s : ℝ, HasDerivAt g' (g'' s) s)
    (hhess : ∀ s ∈ Icc (0 : ℝ) 1, q ≤ g s → 0 ≤ g'' s)
    (hne : {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ g s ≤ q}.Nonempty) :
    ∃ K : ℝ → ℝ, ConvexOn ℝ (Icc 0 1) K ∧
      (∀ s ∈ Icc (0 : ℝ) 1, K s ≤ max q (g s)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, s < sInf {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧ g u ≤ q} →
        K s = max q (g s)) := by
  let S : Set ℝ := {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ g s ≤ q}
  have hg_diff : Differentiable ℝ g := fun s ↦ (hg s).differentiableAt
  have hg'_diff : Differentiable ℝ g' := fun s ↦ (hg' s).differentiableAt
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le hg_diff.continuous continuous_const)
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed fun _ hs ↦ hs.1
  let ta : ℝ := sInf S
  have hta_mem : ta ∈ S := hS_compact.sInf_mem hne
  have hta_nonneg : 0 ≤ ta := hta_mem.1.1
  have hta_le_one : ta ≤ 1 := hta_mem.1.2
  have hgt_before : ∀ s : ℝ, 0 ≤ s → s < ta → q < g s := fun s hs0 hsta ↦ by
    by_contra! hle
    exact hsta.not_ge (csInf_le hS_compact.bddBelow ⟨⟨hs0, hsta.le.trans hta_le_one⟩, hle⟩)
  rcases hta_nonneg.eq_or_lt with hta0 | hta_pos
  · refine ⟨fun _ ↦ q, convexOn_const q (convex_Icc 0 1),
      fun _ _ ↦ le_max_left _ _, fun s hs hlt ↦ ?_⟩
    change s < ta at hlt; linarith [hs.1, hta0]
  · have hg_ta : g ta = q := by
      refine le_antisymm hta_mem.2 ?_
      have hc : Continuous (fun h : ℝ ↦ g (ta - h)) :=
        hg_diff.continuous.comp (continuous_const.sub continuous_id)
      have hlim : Tendsto (fun h : ℝ ↦ g (ta - h)) (𝓝[>] 0) (𝓝 (g ta)) := by
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hta_pos] with h ⟨hh0, hhta⟩
      exact (hgt_before (ta - h) (by linarith) (by linarith)).le
    have hg'_ta_nonpos : g' ta ≤ 0 := by
      have hd_sub : HasDerivAt (fun h : ℝ ↦ g (ta - h)) (-g' ta) 0 := by
        have hgt_at : HasDerivAt g (g' ta) (ta - 0) := by simpa using hg ta
        simpa [Function.comp_def] using
          hgt_at.scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_sub ta)
      have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (ta - h) - g ta)) (𝓝[>] 0) (𝓝 (-g' ta)) := by
        simpa [smul_eq_mul] using hd_sub.tendsto_slope_zero_right
      have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ h⁻¹ * (g (ta - h) - g ta) := by
        filter_upwards [Ioo_mem_nhdsGT hta_pos] with h ⟨hh0, hhta⟩
        exact mul_nonneg (inv_nonneg.2 hh0.le)
          (by linarith [hgt_before (ta - h) (by linarith) (by linarith), hg_ta])
      linarith [ge_of_tendsto hslope hev]
    have hg'_mono : MonotoneOn g' (Icc 0 ta) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ta) hg'_diff.continuous.continuousOn
        hg'_diff.differentiableOn fun s hs ↦ ?_
      rw [interior_Icc] at hs; rw [(hg' s).deriv]
      exact hhess s ⟨hs.1.le, hs.2.le.trans hta_le_one⟩ (hgt_before s hs.1.le hs.2).le
    let K : ℝ → ℝ := fun s ↦ if s ≤ ta then g s else q + g' ta * (s - ta)
    let K' : ℝ → ℝ := fun s ↦ if s ≤ ta then g' s else g' ta
    have hK_deriv : ∀ s : ℝ, HasDerivAt K (K' s) s := fun s ↦ by
      rcases lt_trichotomy s ta with hlt | heq_ta | hgt
      · have heq : K =ᶠ[𝓝 s] g := by
          filter_upwards [Iio_mem_nhds hlt] with u (hu : u < ta); simp [K, hu.le]
        simpa [K', hlt.le] using (hg s).congr_of_eventuallyEq heq
      · rw [heq_ta]
        have hleft : HasDerivWithinAt K (g' ta) (Iic ta) ta :=
          (hg ta).hasDerivWithinAt.congr (fun _ (hu : _ ≤ ta) ↦ ite_eq_left hu)
            (ite_eq_left le_rfl)
        have hlin : HasDerivAt (fun u : ℝ ↦ q + g' ta * (u - ta)) (g' ta) ta := by
          simpa using (((hasDerivAt_id ta).sub_const ta).const_mul (g' ta)).const_add q
        have hright : HasDerivWithinAt K (g' ta) (Ici ta) ta := by
          refine hlin.hasDerivWithinAt.congr (fun u (hu : ta ≤ u) ↦ ?_) ?_
          · rcases hu.eq_or_lt with hta_eq | hlt_u
            · rw [← hta_eq]; dsimp only [K]
              rw [ite_eq_left le_rfl, hg_ta, sub_self, mul_zero, add_zero]
            · exact ite_eq_right hlt_u.not_ge
          · dsimp only [K]; rw [ite_eq_left le_rfl, hg_ta, sub_self, mul_zero, add_zero]
        simpa [K'] using hasDerivWithinAt_univ.1 ((Iic_union_Ici (a := ta)) ▸ hleft.union hright)
      · have hlin : HasDerivAt (fun u : ℝ ↦ q + g' ta * (u - ta)) (g' ta) s := by
          simpa using (((hasDerivAt_id s).sub_const ta).const_mul (g' ta)).const_add q
        have heq : K =ᶠ[𝓝 s] fun u : ℝ ↦ q + g' ta * (u - ta) := by
          filter_upwards [Ioi_mem_nhds hgt] with u (hu : ta < u); simp [K, hu.not_ge]
        simpa [K', hgt.not_ge] using hlin.congr_of_eventuallyEq heq
    have hK_diff : Differentiable ℝ K := fun s ↦ (hK_deriv s).differentiableAt
    have hK'_mono : MonotoneOn (deriv K) (interior (Icc 0 1)) := by
      rw [show deriv K = K' from funext fun s ↦ (hK_deriv s).deriv, interior_Icc]
      intro s₁ hs₁ s₂ hs₂ hs₁₂; dsimp only [K']; split_ifs with h₁ h₂ h₂'
      · exact hg'_mono ⟨hs₁.1.le, h₁⟩ ⟨hs₂.1.le, h₂⟩ hs₁₂
      · exact hg'_mono ⟨hs₁.1.le, h₁⟩ ⟨hta_pos.le, le_rfl⟩ h₁
      · exact False.elim (h₁ (hs₁₂.trans h₂'))
      · exact le_rfl
    have hK_conv : ConvexOn ℝ (Icc 0 1) K :=
      hK'_mono.convexOn_of_deriv (convex_Icc 0 1) hK_diff.continuous.continuousOn
        hK_diff.differentiableOn
    refine ⟨K, hK_conv, fun s hs ↦ ?_, fun s hs hlt ↦ ?_⟩
    · dsimp only [K]; split_ifs with hsta
      · exact le_max_right q (g s)
      · have hnonpos : g' ta * (s - ta) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hg'_ta_nonpos (by linarith)
        exact (by linarith : q + g' ta * (s - ta) ≤ q).trans (le_max_left q (g s))
    · change s < ta at hlt
      have hgt : q < g s := hgt_before s hs.1 hlt
      dsimp only [K]; rw [ite_eq_left hlt.le, max_eq_right hgt.le]

/-- On any real Hilbert space, if `f` is `C²` and `max (sql f) (hMax f) < (q : EReal)`, then
`truncation q f` is convex on `Set.univ`. -/
theorem convexOn_truncation_of_max_sql_hMax_lt {f : E → ℝ} (hf : ContDiff ℝ 2 f) {q : ℝ}
    (hq : max (sql f) (hMax f) < (q : EReal)) : ConvexOn ℝ Set.univ (truncation q f) := by
  have hq_sql : sql f < (q : EReal) := (le_max_left _ _).trans_lt hq
  have hq_hMax : hMax f < (q : EReal) := (le_max_right _ _).trans_lt hq
  have hsub_conv : Convex ℝ {z : E | f z ≤ q} := convex_sublevel_of_sql_lt hq_sql
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ f ((1 - s) • x + s • y)
  let g' : ℝ → ℝ := fun s ↦ ⟪∇ f ((1 - s) • x + s • y), y - x⟫_ℝ
  let g'' : ℝ → ℝ := fun s ↦
    ⟪TauCeti.hessianOperator f ((1 - s) • x + s • y) (y - x), y - x⟫_ℝ
  have hg : ∀ s : ℝ, HasDerivAt g (g' s) s := hasDerivAt_comp_seg (hf.of_le (by norm_num)) x y
  have hg' : ∀ s : ℝ, HasDerivAt g' (g'' s) s := hasDerivAt_deriv_comp_seg hf x y
  have hhess : ∀ s ∈ Icc (0 : ℝ) 1, q ≤ g s → 0 ≤ g'' s := fun s _ hqs ↦ by
    have hmem : (1 - s) • x + s • y ∈ hessPosSet f :=
      setOf_hMax_lt_subset_hessPosSet f (hq_hMax.trans_le (EReal.coe_le_coe_iff.2 hqs))
    exact mem_hessNonnegSet_iff.1 (hessPosSet_subset_hessNonnegSet f hmem) (y - x)
  suffices h1d : ConvexOn ℝ (Icc 0 1) (fun s : ℝ ↦ max q (g s)) by
    have hcomb := h1d.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ha hb hab
    have hpt : a • (0 : ℝ) + b • 1 = b := by simp
    have hseg : (1 - b) • x + b • y = a • x + b • y := by rw [show 1 - b = a by linarith]
    simpa [g, truncation_apply, hpt, hseg, smul_eq_mul] using hcomb
  let S : Set ℝ := {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ g s ≤ q}
  rcases S.eq_empty_or_nonempty with hemp | hne
  · have hg_diff : Differentiable ℝ g := fun s ↦ (hg s).differentiableAt
    have hg'_diff : Differentiable ℝ g' := fun s ↦ (hg' s).differentiableAt
    have hall_gt : ∀ s ∈ Icc (0 : ℝ) 1, q < g s := fun s hs ↦ by
      by_contra! hle
      exact Set.eq_empty_iff_forall_notMem.1 hemp s ⟨hs, hle⟩
    have hg'_mono : MonotoneOn (deriv g) (interior (Icc 0 1)) := by
      rw [show deriv g = g' from funext fun s ↦ (hg s).deriv]
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1).interior
        hg'_diff.continuous.continuousOn hg'_diff.differentiableOn fun s hs ↦ ?_
      rw [interior_interior] at hs
      rw [(hg' s).deriv]
      exact hhess s (interior_subset hs) (hall_gt s (interior_subset hs)).le
    have hg_conv : ConvexOn ℝ (Icc 0 1) g :=
      hg'_mono.convexOn_of_deriv (convex_Icc 0 1) hg_diff.continuous.continuousOn
        hg_diff.differentiableOn
    exact hg_conv.congr fun s hs ↦ (max_eq_right (hall_gt s hs).le).symm
  · obtain ⟨K, hK_conv, hK_le, hK_eq⟩ := exists_left_convex_minorant hg hg' hhess hne
    let g_rev : ℝ → ℝ := fun u ↦ f ((1 - u) • y + u • x)
    let g'_rev : ℝ → ℝ := fun u ↦ ⟪∇ f ((1 - u) • y + u • x), x - y⟫_ℝ
    let g''_rev : ℝ → ℝ := fun u ↦
      ⟪TauCeti.hessianOperator f ((1 - u) • y + u • x) (x - y), x - y⟫_ℝ
    have hg_rev_eq : ∀ u : ℝ, g_rev u = g (1 - u) := fun u ↦ by
      dsimp only [g_rev, g]; congr 1; module
    have hg_rev : ∀ u : ℝ, HasDerivAt g_rev (g'_rev u) u :=
      hasDerivAt_comp_seg (hf.of_le (by norm_num)) y x
    have hg'_rev : ∀ u : ℝ, HasDerivAt g'_rev (g''_rev u) u := hasDerivAt_deriv_comp_seg hf y x
    have hhess_rev : ∀ u ∈ Icc (0 : ℝ) 1, q ≤ g_rev u → 0 ≤ g''_rev u := fun u _ hqu ↦ by
      have hmem : (1 - u) • y + u • x ∈ hessPosSet f :=
        setOf_hMax_lt_subset_hessPosSet f (hq_hMax.trans_le (EReal.coe_le_coe_iff.2 hqu))
      exact mem_hessNonnegSet_iff.1 (hessPosSet_subset_hessNonnegSet f hmem) (x - y)
    let S_rev : Set ℝ := {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧ g_rev u ≤ q}
    have hne_rev : S_rev.Nonempty := by
      obtain ⟨s₀, hs₀⟩ := hne
      exact ⟨1 - s₀, ⟨by linarith [hs₀.1.2], by linarith [hs₀.1.1]⟩,
        by rw [hg_rev_eq, sub_sub_cancel]; exact hs₀.2⟩
    obtain ⟨K_rev, hK_rev_conv, hK_rev_le, hK_rev_eq⟩ :=
      exists_left_convex_minorant hg_rev hg'_rev hhess_rev hne_rev
    let C : ℝ → ℝ := fun s ↦ K_rev (1 - s)
    have hC_conv : ConvexOn ℝ (Icc 0 1) C := by
      refine ⟨convex_Icc 0 1, fun s₁ hs₁ s₂ hs₂ u v hu hv huv ↦ ?_⟩
      have h1 : 1 - s₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩
      have h2 : 1 - s₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩
      have hid : 1 - (u • s₁ + v • s₂) = u • (1 - s₁) + v • (1 - s₂) := by
        simp only [smul_eq_mul]; nlinarith
      dsimp only [C]; rw [hid]
      exact hK_rev_conv.2 h1 h2 hu hv huv
    have hS_conv : Convex ℝ S := by
      intro s₁ hs₁ s₂ hs₂ u v hu hv huv
      refine ⟨(convex_Icc 0 1) hs₁.1 hs₂.1 hu hv huv, ?_⟩
      have hcoeff : 1 - (u * s₁ + v * s₂) = u * (1 - s₁) + v * (1 - s₂) := by nlinarith
      have hpt : (1 - (u • s₁ + v • s₂)) • x + (u • s₁ + v • s₂) • y =
          u • ((1 - s₁) • x + s₁ • y) + v • ((1 - s₂) • x + s₂ • y) := by
        dsimp only [smul_eq_mul]; rw [hcoeff]; module
      change f ((1 - (u • s₁ + v • s₂)) • x + (u • s₁ + v • s₂) • y) ≤ q
      rw [hpt]
      exact hsub_conv hs₁.2 hs₂.2 hu hv huv
    have hg_diff : Differentiable ℝ g := fun s ↦ (hg s).differentiableAt
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_le hg_diff.continuous continuous_const)
    have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed fun _ hs ↦ hs.1
    let ta : ℝ := sInf S
    let tb : ℝ := sSup S
    have hta_mem : ta ∈ S := hS_compact.sInf_mem hne
    have htb_mem : tb ∈ S := hS_compact.sSup_mem hne
    have htb_eq_rev : 1 - tb = sInf S_rev := by
      have hg_rev_cont : Continuous g_rev :=
        continuous_iff_continuousAt.2 fun u ↦ (hg_rev u).continuousAt
      have hS_rev_closed : IsClosed S_rev :=
        isClosed_Icc.inter (isClosed_le hg_rev_cont continuous_const)
      have hS_rev_bdd : BddBelow S_rev :=
        (isCompact_Icc.of_isClosed_subset hS_rev_closed fun _ hu ↦ hu.1).bddBelow
      refine le_antisymm ?_ ?_
      · refine le_csInf hne_rev fun u hu ↦ ?_
        have h1u : 1 - u ∈ S :=
          ⟨⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩, by simpa [hg_rev_eq] using hu.2⟩
        linarith [le_csSup hS_compact.bddAbove h1u]
      · have h1tb : 1 - tb ∈ S_rev := ⟨⟨by linarith [htb_mem.1.2], by linarith [htb_mem.1.1]⟩,
          by rw [hg_rev_eq, sub_sub_cancel]; exact htb_mem.2⟩
        exact csInf_le hS_rev_bdd h1tb
    have hcomb_conv : ConvexOn ℝ (Icc 0 1) (fun s : ℝ ↦ max (K s) (max q (C s))) :=
      hK_conv.sup ((convexOn_const q (convex_Icc 0 1)).sup hC_conv)
    refine hcomb_conv.congr fun s hs ↦ ?_
    have hC_s_le : C s ≤ max q (g s) := by
      have h1s : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simpa [C, hg_rev_eq, sub_sub_cancel] using hK_rev_le (1 - s) h1s
    refine le_antisymm (max_le (hK_le s hs) (max_le (le_max_left _ _) hC_s_le)) ?_
    by_cases hlt_ta : s < ta
    · exact (hK_eq s hs hlt_ta).symm.le.trans (le_max_left _ _)
    · by_cases hgt_tb : tb < s
      · have h1s : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hlt_rev : 1 - s < sInf S_rev := by rw [← htb_eq_rev]; linarith
        have heq_C : C s = max q (g s) := by
          simpa [C, hg_rev_eq, sub_sub_cancel] using hK_rev_eq (1 - s) h1s hlt_rev
        exact heq_C.symm.le.trans ((le_max_right q (C s)).trans (le_max_right _ _))
      · have hsS : s ∈ S :=
          hS_conv.ordConnected.out hta_mem htb_mem ⟨not_lt.1 hlt_ta, not_lt.1 hgt_tb⟩
        rw [max_eq_left hsS.2]
        exact (le_max_left q (C s)).trans (le_max_right _ _)

/-- On any real Hilbert space, every `C²` function satisfies `scl f ≤ max (sql f) (hMax f)`. -/
theorem scl_le_max_sql_hMax {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    scl f ≤ max (sql f) (hMax f) := by
  by_contra! hlt
  obtain ⟨q, hq_gt, hq_lt⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have hq_inf : infVal f ≤ (q : EReal) :=
    (infVal_le_sql f).trans ((le_max_left _ _).trans_lt hq_gt).le
  exact hq_lt.not_ge (scl_le_of_convexOn hq_inf fun r hqr ↦
    convexOn_truncation_of_max_sql_hMax_lt hf (hq_gt.trans_le (EReal.coe_le_coe_iff.2 hqr)))

/-- On any real Hilbert space, if `f` is `C²`, truncated quasiconvex, and `hMax f < ⊤`, then `f`
is truncated convex and satisfies `sql f ≤ scl f ≤ max (sql f) (hMax f)`. -/
theorem isTruncatedConvex_of_isTruncatedQuasiconvex_of_hMax_lt_top {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (htqc : IsTruncatedQuasiconvex f) (hh : hMax f < ⊤) :
    IsTruncatedConvex f ∧ sql f ≤ scl f ∧ scl f ≤ max (sql f) (hMax f) := by
  have hmax_lt : max (sql f) (hMax f) < ⊤ :=
    max_lt (isTruncatedQuasiconvex_iff_sql_lt_top.1 htqc) hh
  have hscl_le : scl f ≤ max (sql f) (hMax f) := scl_le_max_sql_hMax hf
  exact ⟨isTruncatedConvex_iff_scl_lt_top.2 (hscl_le.trans_lt hmax_lt), sql_le_scl f, hscl_le⟩

end SublevelAndTruncationConvexity

/-! ### Equalities when `hMax f ≤ sql f` and finite-dimensional corollaries -/

section EqualitiesaboveHMax

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On any real Hilbert space, if `f` is `C²` and `hMax f ≤ sql f`, then `sql f = scl f`. -/
theorem sql_eq_scl_of_hMax_le_sql {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hle : hMax f ≤ sql f) :
    sql f = scl f :=
  le_antisymm (sql_le_scl f) ((scl_le_max_sql_hMax hf).trans (max_eq_left hle).le)

/-- On any real Hilbert space, if `f` is `C²`, `Set.univ \ hessPosSet f` is nonempty, and
`hMax f ≤ sql f`, then `sql f = scl f = hMax f` and `{x | scl f < f x} ⊆ hessPosSet f`. -/
theorem sql_eq_scl_eq_hMax_of_hMax_le_sql {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hne : (Set.univ \ hessPosSet f).Nonempty) (hle : hMax f ≤ sql f) :
    sql f = scl f ∧ scl f = hMax f ∧ {x : E | scl f < (f x : EReal)} ⊆ hessPosSet f := by
  have hsql_eq : sql f = scl f := sql_eq_scl_of_hMax_le_sql hf hle
  have hscl_hMax : scl f = hMax f := hsql_eq.symm.trans (le_antisymm (sql_le_hMax hf hne) hle)
  exact ⟨hsql_eq, hscl_hMax, fun _ (hx : scl f < _) ↦
    setOf_hMax_lt_subset_hessPosSet f (hscl_hMax ▸ hx)⟩

/-- Nonconvex form of `sql_eq_scl_eq_hMax_of_hMax_le_sql`: if `f` is `C²`, not globally convex,
and `hMax f ≤ sql f`, then `sql f = scl f = hMax f` and `{x | scl f < f x} ⊆ hessPosSet f`. -/
theorem sql_eq_scl_eq_hMax_of_not_convexOn {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hnotc : ¬ ConvexOn ℝ Set.univ f) (hle : hMax f ≤ sql f) :
    sql f = scl f ∧ scl f = hMax f ∧ {x : E | scl f < (f x : EReal)} ⊆ hessPosSet f := by
  refine sql_eq_scl_eq_hMax_of_hMax_le_sql hf ?_ hle; by_contra hemp
  exact hnotc (convexOn_of_compl_hessPosSet_eq_empty hf (not_nonempty_iff_eq_empty.1 hemp))

end EqualitiesaboveHMax

section FiniteDimensionalTruncationCorollaries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real Hilbert space, if `f` is `C²` and `Set.univ \ hessPosSet f` is
bounded, then `hMax f < ⊤`. -/
theorem hMax_lt_top_of_isBounded_compl_hessPosSet {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hbddH : Bornology.IsBounded (Set.univ \ hessPosSet f)) : hMax f < ⊤ := by
  rcases (Set.univ \ hessPosSet f).eq_empty_or_nonempty with hemp | hne
  · simp [hMax_def, hemp]
  · obtain ⟨x₀, -, -, hx₀⟩ := exists_isMaxOn_compl_hessPosSet hf hbddH hne
    exact hx₀ ▸ EReal.coe_lt_top (f x₀)

/-- Finite-dimensional truncation convexity for `C²` truncated quasiconvex functions with bounded
`Set.univ \ hessPosSet f` (strengthening the corresponding source theorem by removing boundedness
of `criticalSet f`). -/
theorem isTruncatedConvex_and_sql_le_scl_le_max {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (htqc : IsTruncatedQuasiconvex f) (hbddH : Bornology.IsBounded (Set.univ \ hessPosSet f)) :
    IsTruncatedConvex f ∧ sql f ≤ scl f ∧ scl f ≤ max (sql f) (hMax f) :=
  isTruncatedConvex_of_isTruncatedQuasiconvex_of_hMax_lt_top hf htqc
    (hMax_lt_top_of_isBounded_compl_hessPosSet hf hbddH)

/-- On any finite-dimensional real Hilbert space, if `f` is `C²` and `Set.univ \ hessPosSet f` is
bounded, then `f` is both truncated quasiconvex and truncated convex, with
`scl f ≤ max (infVal f) (hMax f)` (requiring neither norm coercivity, boundedness of
`criticalSet f`, nor low-dimensional restrictions). -/
theorem isTruncatedConvex_of_isBounded_compl_hessPosSet {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hbddH : Bornology.IsBounded (Set.univ \ hessPosSet f)) :
    IsTruncatedQuasiconvex f ∧ IsTruncatedConvex f ∧ scl f ≤ max (infVal f) (hMax f) := by
  have hmax_lt : max (infVal f) (hMax f) < ⊤ :=
    max_lt (infVal_lt_top f) (hMax_lt_top_of_isBounded_compl_hessPosSet hf hbddH)
  have hsql_le : sql f ≤ max (infVal f) (hMax f) := sql_le_max_infVal_hMax hf
  have hscl_le : scl f ≤ max (infVal f) (hMax f) :=
    (scl_le_max_sql_hMax hf).trans (max_le hsql_le (le_max_right _ _))
  exact ⟨isTruncatedQuasiconvex_iff_sql_lt_top.2 (hsql_le.trans_lt hmax_lt),
    isTruncatedConvex_iff_scl_lt_top.2 (hscl_le.trans_lt hmax_lt), hscl_le⟩

/-- On any finite-dimensional real Hilbert space, if `f` is `C²` and `Set.univ \ hessPosSet f` is
bounded and nonempty, then `f` is truncated convex and satisfies `sql f ≤ scl f ≤ hMax f`. -/
theorem isTruncatedConvex_and_scl_le_hMax {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hbddH : Bornology.IsBounded (Set.univ \ hessPosSet f))
    (hne : (Set.univ \ hessPosSet f).Nonempty) :
    IsTruncatedConvex f ∧ sql f ≤ scl f ∧ scl f ≤ hMax f := by
  obtain ⟨_, htc, hscl_le⟩ := isTruncatedConvex_of_isBounded_compl_hessPosSet hf hbddH
  obtain ⟨x₀, hx₀⟩ := hne
  exact ⟨htc, sql_le_scl f, hscl_le.trans
    (max_eq_right ((infVal_le_coe f x₀).trans (coe_le_hMax_of_notMem_hessPosSet hx₀.2))).le⟩

/-- Nonconvex form of `isTruncatedConvex_and_scl_le_hMax`: if `f` is `C²`, not globally convex,
and `Set.univ \ hessPosSet f` is bounded, then `f` is truncated convex and satisfies
`sql f ≤ scl f ≤ hMax f`. -/
theorem isTruncatedConvex_and_scl_le_hMax_of_not_convexOn {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hbddH : Bornology.IsBounded (Set.univ \ hessPosSet f)) (hnotc : ¬ ConvexOn ℝ Set.univ f) :
    IsTruncatedConvex f ∧ sql f ≤ scl f ∧ scl f ≤ hMax f := by
  refine isTruncatedConvex_and_scl_le_hMax hf hbddH ?_; by_contra hemp
  exact hnotc (convexOn_of_compl_hessPosSet_eq_empty hf (not_nonempty_iff_eq_empty.1 hemp))

end FiniteDimensionalTruncationCorollaries

section EuclideanTruncationCorollaries

/-- Euclidean specialization of `isTruncatedConvex_of_isBounded_compl_hessPosSet`, valid for all
`n : ℕ` (including `n ∈ {2, 3}`). -/
theorem isTruncatedConvex_of_isBounded_compl_hessPosSet_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hbddH : Bornology.IsBounded (Set.univ \ hessPosSet f)) :
    IsTruncatedQuasiconvex f ∧ IsTruncatedConvex f ∧ scl f ≤ max (infVal f) (hMax f) :=
  isTruncatedConvex_of_isBounded_compl_hessPosSet hf hbddH

/-- Euclidean specialization of `isTruncatedConvex_and_scl_le_hMax`, valid for all `n : ℕ`
(including `n ∈ {2, 3}`). -/
theorem isTruncatedConvex_and_scl_le_hMax_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hbddH : Bornology.IsBounded (Set.univ \ hessPosSet f))
    (hne : (Set.univ \ hessPosSet f).Nonempty) :
    IsTruncatedConvex f ∧ sql f ≤ scl f ∧ scl f ≤ hMax f :=
  isTruncatedConvex_and_scl_le_hMax hf hbddH hne

/-- Euclidean specialization of `isTruncatedConvex_and_scl_le_hMax_of_not_convexOn`, valid for all
`n : ℕ` (including `n ∈ {2, 3}`). -/
theorem isTruncatedConvex_and_scl_le_hMax_of_not_convexOn_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hbddH : Bornology.IsBounded (Set.univ \ hessPosSet f)) (hnotc : ¬ ConvexOn ℝ Set.univ f) :
    IsTruncatedConvex f ∧ sql f ≤ scl f ∧ scl f ≤ hMax f :=
  isTruncatedConvex_and_scl_le_hMax_of_not_convexOn hf hbddH hnotc

end EuclideanTruncationCorollaries

/-! ### Smooth norm-coercive empty-complement witness `normSqTwo` -/

section NormSqTwoWitness

/-- Squared Euclidean norm `x ↦ ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def normSqTwo (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x‖ ^ 2

theorem normSqTwo_def : normSqTwo = fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 := (rfl)

@[simp, grind =]
theorem normSqTwo_apply (x : EuclideanSpace ℝ (Fin 2)) : normSqTwo x = ‖x‖ ^ 2 := (rfl)

/-- Explicit gradient formula `∇ normSqTwo x = (2 : ℝ) • x`. -/
theorem gradient_normSqTwo (x : EuclideanSpace ℝ (Fin 2)) : ∇ normSqTwo x = (2 : ℝ) • x := by
  have heq : normSqTwo = fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
    ext y; simp [normSqTwo_apply]
  rw [heq]; exact TauCeti.gradient_mul_norm_sq_add 2 0 x

/-- Explicit Hessian operator formula `hessianOperator normSqTwo x = 2 • id`. -/
theorem hessianOperator_normSqTwo (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.hessianOperator normSqTwo x =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [← TauCeti.fderiv_gradient, funext gradient_normSqTwo]
  exact ((hasFDerivAt_id x).const_smul (2 : ℝ)).fderiv

/-- The critical set of `normSqTwo` is `{0}`. -/
theorem criticalSet_normSqTwo : criticalSet normSqTwo = {0} := by
  ext x; simp [mem_criticalSet_iff, gradient_normSqTwo]

/-- Every point of `EuclideanSpace ℝ (Fin 2)` belongs to `hessPosSet normSqTwo`. -/
theorem hessPosSet_normSqTwo : hessPosSet normSqTwo = Set.univ := by
  ext x; simp only [mem_hessPosSet_iff, hessianOperator_normSqTwo, smul_apply,
    ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, mem_univ,
    iff_true]
  intro v hv; have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv; positivity

/-- Complete specification of the smooth norm-coercive empty-complement witness `normSqTwo` on
`EuclideanSpace ℝ (Fin 2)`, with `hessPosSet = Set.univ`, `hMax = ⊥`, and
`nuMax = sql = scl = 0`. -/
theorem normSqTwo_spec :
    ContDiff ℝ 2 normSqTwo ∧ IsNormCoercive normSqTwo ∧
      Bornology.IsBounded (Set.univ \ hessPosSet normSqTwo) ∧
      Bornology.IsBounded (criticalSet normSqTwo) ∧ IsTruncatedConvex normSqTwo ∧
      supVal normSqTwo = ⊤ ∧ hessPosSet normSqTwo = Set.univ ∧ hMax normSqTwo = ⊥ ∧
      nuMax normSqTwo = 0 ∧ sql normSqTwo = 0 ∧ scl normSqTwo = 0 ∧
      ¬ nuMax normSqTwo ≤ hMax normSqTwo ∧ ¬ scl normSqTwo ≤ hMax normSqTwo ∧
      (hMax normSqTwo ≤ sql normSqTwo ∧ sql normSqTwo ≠ hMax normSqTwo) := by
  have hsmooth : ContDiff ℝ 2 normSqTwo := contDiff_id.norm_sq ℝ
  have hcoerc : IsNormCoercive normSqTwo := by
    rw [isNormCoercive_iff]; intro M; refine ⟨max 1 M, fun x hx ↦ ?_⟩
    rw [normSqTwo_apply]; nlinarith [(le_max_left 1 M).trans hx, (le_max_right 1 M).trans hx]
  have hhess : hessPosSet normSqTwo = Set.univ := hessPosSet_normSqTwo
  have hcompl_bdd : Bornology.IsBounded (Set.univ \ hessPosSet normSqTwo) := by simp [hhess]
  have hcrit_bdd : Bornology.IsBounded (criticalSet normSqTwo) := by
    rw [criticalSet_normSqTwo]; exact Bornology.isBounded_singleton
  have hconv : ConvexOn ℝ Set.univ normSqTwo := convexOn_of_hessPosSet_eq_univ hsmooth hhess
  have htc : IsTruncatedConvex normSqTwo := isTruncatedConvex_of_convexOn hconv
  have hsup : supVal normSqTwo = ⊤ := by
    refine supVal_eq_top_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let x : EuclideanSpace ℝ (Fin 2) := (max M 0 + 1) • e₀
    have hx_norm : ‖x‖ = max M 0 + 1 := by rw [norm_smul_of_nonneg (by positivity), he₀, mul_one]
    have hle : normSqTwo x ≤ M := hM ⟨x, rfl⟩
    rw [normSqTwo_apply, hx_norm] at hle; nlinarith [le_max_left M 0, le_max_right M 0]
  have hhMax : hMax normSqTwo = ⊥ := by simp [hMax_def, hhess]
  have hnuMax : nuMax normSqTwo = 0 := by
    rw [nuMax_def, criticalSet_normSqTwo]; simp [normSqTwo_apply]
  have hmin : IsMinOn normSqTwo Set.univ 0 := fun x _ ↦ by simp [normSqTwo_apply]
  have hinf : infVal normSqTwo = 0 := by
    simpa [normSqTwo_apply] using (infVal_eq_coe_of_isMinOn hmin).2
  have hsql : sql normSqTwo = 0 := (sql_eq_infVal_of_convexOn hconv).trans hinf
  have hscl : scl normSqTwo = 0 := (scl_eq_infVal_of_convexOn hconv).trans hinf
  exact ⟨hsmooth, hcoerc, hcompl_bdd, hcrit_bdd, htc, hsup, hhess, hhMax, hnuMax, hsql, hscl,
    by simp [hnuMax, hhMax], by simp [hscl, hhMax], by simp [hhMax, hsql]⟩

end NormSqTwoWitness

end Papers.arxiv_2603_03516
