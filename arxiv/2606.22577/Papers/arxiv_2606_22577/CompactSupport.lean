module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi D'Onofrio, "A scalar
   $c_0$-approximation criterion and gap-coordinate preduals for Lipschitz-free spaces",
   arXiv:2606.22577, https://arxiv.org/abs/2606.22577. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzFree.Basic
public import PaperLib.Analysis.NormedSpace.MetricQuotient

import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Module.DoubleDual
import PaperLib.Analysis.LipschitzFree.Duality
import TauCeti.Analysis.Normed.Module.Dual.Adjoint

/-!
# Compact Support and Canonical Quotient for Lipschitz Spaces

This module formalizes Section 3 of Luigi D'Onofrio's paper on bounded-support and
compact-support weak-star density in pointed Lipschitz spaces $\mathrm{Lip}_0(M)$ and the
resulting canonical bidual quotient $G_0(M)^{**} \to \mathrm{Lip}_0(M)$ over proper metric spaces:

1. **Bounded-support and compact-support Lipschitz submodules (`lipZeroBoundedSupport`,
   `lipZeroCompactSupport`, `G0Submodule`)**: the submodules $\mathrm{Lip}_{0,bs}(M)$ and
   $\mathrm{Lip}_{0,c}(M)$ of functions in $\mathrm{Lip}_0(M)$ whose closed support is bounded
   or compact, together with the norm closure $G_0(M) = \overline{\mathrm{Lip}_{0,c}(M)}$.
2. **Weak-star density of bounded support (`tendsto_weakStar_lipZeroBoundedSupport`,
   `dense_weakStar_lipZeroBoundedSupport`)**: on every pointed metric space $(M, o)$, every
   $f \in \mathrm{Lip}_0(M)$ is the weak-star limit of a sequence in $\mathrm{Lip}_{0,bs}(M)$ of
   Lipschitz norm at most $3 \|f\|_{\mathrm{Lip}}$, constructed via radial bump cut-offs.
3. **Norm-preserving compactly supported cut-off and weak-star density
   (`exists_compactSupport_cutoff`, `tendsto_weakStar_lipZeroCompactSupport`,
   `dense_weakStar_lipZeroCompactSupport`)**: on a proper pointed metric space $(M, o)$, McShane
   extension from $B(o, R) \cup (M \setminus B(o, 2R))$ yields compactly supported cut-offs of
   norm at most $\|f\|_{\mathrm{Lip}}$ and norm-bounded weak-star approximation by
   $\mathrm{Lip}_{0,c}(M)$.
4. **Canonical quotient onto $\mathrm{Lip}_0(M)$ (`freeToG0Dual`, `G0BidualToLipZero`,
   `G0_restriction_isometry_and_quotient`)**: for proper $(M, o)$, restriction
   $R : \mathcal{F}(M) \to G_0(M)^*$ is an isometric embedding, and its adjoint
   $R^* : G_0(M)^{**} \to \mathrm{Lip}_0(M)$ is a contractive weak-star continuous metric quotient
   map extending the canonical inclusion $G_0(M) \hookrightarrow \mathrm{Lip}_0(M)$.

## Main declarations

- `Papers.arxiv_2606_22577.lipZeroBoundedSupport`,
  `Papers.arxiv_2606_22577.lipZeroCompactSupport`,
  `Papers.arxiv_2606_22577.G0Submodule`.
- `Papers.arxiv_2606_22577.tendsto_weakStar_lipZeroBoundedSupport`,
  `Papers.arxiv_2606_22577.dense_weakStar_lipZeroBoundedSupport`.
- `Papers.arxiv_2606_22577.exists_compactSupport_cutoff`,
  `Papers.arxiv_2606_22577.tendsto_weakStar_lipZeroCompactSupport`,
  `Papers.arxiv_2606_22577.dense_weakStar_lipZeroCompactSupport`,
  `Papers.arxiv_2606_22577.mem_weakStarClosure_lipZeroCompactSupport_closedBall`.
- `Papers.arxiv_2606_22577.freeToG0Dual`,
  `Papers.arxiv_2606_22577.G0BidualToLipZero`,
  `Papers.arxiv_2606_22577.G0BidualToLipZero_weakStar_continuous`,
  `Papers.arxiv_2606_22577.G0_restriction_isometry_and_quotient`.

## Source correspondence

- `c0_gap_coordinate_article.tex`:
  - `\label{thm:APPP}`: `tendsto_weakStar_lipZeroBoundedSupport`,
    `dense_weakStar_lipZeroBoundedSupport`.
  - `\label{lem:cutoff}`: `exists_compactSupport_cutoff`.
  - `\label{cor:compact-density}`: `tendsto_weakStar_lipZeroCompactSupport`,
    `dense_weakStar_lipZeroCompactSupport`,
    `mem_weakStarClosure_lipZeroCompactSupport_closedBall`.
  - `\label{prop:G0-quotient}`: `freeToG0Dual`, `G0BidualToLipZero`,
    `G0BidualToLipZero_weakStar_continuous`, `G0_restriction_isometry_and_quotient`.
- All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_22577

/-! ### 1. Bounded-support and compact-support Lipschitz submodules -/

section Submodules

/-- The submodule $\mathrm{Lip}_{0,bs}(M)$ of pointed Lipschitz functions `f : LipZeroMap M o ℝ`
whose topological support `tsupport (f : M → ℝ)` is bounded. -/
def lipZeroBoundedSupport (M : Type*) [MetricSpace M] (o : M) :
    Submodule ℝ (LipZeroMap M o ℝ) where
  carrier := {f : LipZeroMap M o ℝ | Bornology.IsBounded (tsupport (f : M → ℝ))}
  zero_mem' := by change Bornology.IsBounded (tsupport (0 : M → ℝ)); simp
  add_mem' {f g} hf hg := by
    change Bornology.IsBounded (tsupport ((f : M → ℝ) + (g : M → ℝ)))
    exact (hf.union hg).subset (tsupport_add _ _)
  smul_mem' c {f} hf := by
    change Bornology.IsBounded (tsupport (c • (f : M → ℝ)))
    exact hf.subset (closure_mono fun x hx hfx ↦ hx (by simp [hfx]))

/-- Definitional carrier of `lipZeroBoundedSupport M o`. -/
theorem lipZeroBoundedSupport_def (M : Type*) [MetricSpace M] (o : M) :
    (lipZeroBoundedSupport M o : Set (LipZeroMap M o ℝ)) =
      {f : LipZeroMap M o ℝ | Bornology.IsBounded (tsupport (f : M → ℝ))} := by
  rfl

/-- Membership characterization for `lipZeroBoundedSupport M o`. -/
@[simp]
theorem mem_lipZeroBoundedSupport_iff (M : Type*) [MetricSpace M] (o : M)
    (f : LipZeroMap M o ℝ) :
    f ∈ lipZeroBoundedSupport M o ↔ Bornology.IsBounded (tsupport (f : M → ℝ)) := by
  rfl

/-- The submodule $\mathrm{Lip}_{0,c}(M)$ of pointed Lipschitz functions `f : LipZeroMap M o ℝ`
whose topological support `tsupport (f : M → ℝ)` is compact. -/
def lipZeroCompactSupport (M : Type*) [MetricSpace M] (o : M) :
    Submodule ℝ (LipZeroMap M o ℝ) where
  carrier := {f : LipZeroMap M o ℝ | IsCompact (tsupport (f : M → ℝ))}
  zero_mem' := by change IsCompact (tsupport (0 : M → ℝ)); simp
  add_mem' {f g} hf hg := by
    change IsCompact (tsupport ((f : M → ℝ) + (g : M → ℝ)))
    exact (hf.union hg).of_isClosed_subset (isClosed_tsupport _) (tsupport_add _ _)
  smul_mem' c {f} hf := by
    change IsCompact (tsupport (c • (f : M → ℝ)))
    exact hf.of_isClosed_subset (isClosed_tsupport _)
      (closure_mono fun x hx hfx ↦ hx (by simp [hfx]))

/-- Definitional carrier of `lipZeroCompactSupport M o`. -/
theorem lipZeroCompactSupport_def (M : Type*) [MetricSpace M] (o : M) :
    (lipZeroCompactSupport M o : Set (LipZeroMap M o ℝ)) =
      {f : LipZeroMap M o ℝ | IsCompact (tsupport (f : M → ℝ))} := by
  rfl

/-- Membership characterization for `lipZeroCompactSupport M o`. -/
@[simp]
theorem mem_lipZeroCompactSupport_iff (M : Type*) [MetricSpace M] (o : M)
    (f : LipZeroMap M o ℝ) :
    f ∈ lipZeroCompactSupport M o ↔ IsCompact (tsupport (f : M → ℝ)) := by
  rfl

/-- Every compactly supported pointed Lipschitz function has bounded support. -/
theorem lipZeroCompactSupport_le_lipZeroBoundedSupport (M : Type*) [MetricSpace M] (o : M) :
    lipZeroCompactSupport M o ≤ lipZeroBoundedSupport M o := fun _ hf ↦ hf.isBounded

/-- The norm closure $G_0(M) = \overline{\mathrm{Lip}_{0,c}(M)}^{\|\cdot\|_{\mathrm{Lip}}}$ inside
`LipZeroMap M o ℝ`. -/
def G0Submodule (M : Type*) [MetricSpace M] (o : M) :
    Submodule ℝ (LipZeroMap M o ℝ) :=
  (lipZeroCompactSupport M o).topologicalClosure

/-- Definitional unfolding of `G0Submodule M o`. -/
theorem G0Submodule_def (M : Type*) [MetricSpace M] (o : M) :
    G0Submodule M o = (lipZeroCompactSupport M o).topologicalClosure := by
  rfl

/-- Membership characterization for `G0Submodule M o`. -/
@[simp]
theorem mem_G0Submodule_iff (M : Type*) [MetricSpace M] (o : M)
    (f : LipZeroMap M o ℝ) :
    f ∈ G0Submodule M o ↔ f ∈ (lipZeroCompactSupport M o).topologicalClosure := by
  rfl

/-- `G0Submodule M o` is norm-closed in `LipZeroMap M o ℝ`. -/
theorem isClosed_G0Submodule (M : Type*) [MetricSpace M] (o : M) :
    IsClosed (G0Submodule M o : Set (LipZeroMap M o ℝ)) :=
  Submodule.isClosed_topologicalClosure _

/-- `lipZeroCompactSupport M o` is contained in `G0Submodule M o`. -/
theorem lipZeroCompactSupport_le_G0Submodule (M : Type*) [MetricSpace M] (o : M) :
    lipZeroCompactSupport M o ≤ G0Submodule M o :=
  Submodule.le_topologicalClosure _

end Submodules

/-! ### 2. Weak-star density of bounded support (`thm:APPP`) -/

section BoundedSupportDensity

private def radialBump {M : Type*} [MetricSpace M] (o : M) (R : ℝ) (x : M) : ℝ :=
  max 0 (min 1 (2 - dist x o / R))

private theorem radialBump_nonneg {M : Type*} [MetricSpace M] (o : M) (R : ℝ) (x : M) :
    0 ≤ radialBump o R x := le_max_left 0 _

private theorem radialBump_le_one {M : Type*} [MetricSpace M] (o : M) (R : ℝ) (x : M) :
    radialBump o R x ≤ 1 := max_le zero_le_one (min_le_left 1 _)

private theorem radialBump_eq_one_of_dist_le {M : Type*} [MetricSpace M] {o : M} {R : ℝ}
    (hR : 0 < R) {x : M} (hx : dist x o ≤ R) : radialBump o R x = 1 := by
  have hdiv : dist x o / R ≤ 1 := (div_le_one hR).mpr hx
  simp [radialBump, min_eq_left (by linarith : 1 ≤ 2 - dist x o / R)]

private theorem radialBump_eq_zero_of_two_mul_le_dist {M : Type*} [MetricSpace M] {o : M} {R : ℝ}
    (hR : 0 < R) {x : M} (hx : 2 * R ≤ dist x o) : radialBump o R x = 0 := by
  have hdiv : 2 ≤ dist x o / R := (le_div_iff₀ hR).mpr hx
  exact max_eq_left ((min_le_right 1 _).trans (by linarith))

private theorem abs_radialBump_sub_le {M : Type*} [MetricSpace M] (o : M) {R : ℝ}
    (hR : 0 < R) (x y : M) :
    |radialBump o R x - radialBump o R y| ≤ (1 / R) * dist x y := by
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
    simpa [Real.dist_eq] using (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul a b
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
    simpa [Real.dist_eq] using (LipschitzWith.id.const_min (1 : ℝ)).dist_le_mul a b
  calc |radialBump o R x - radialBump o R y|
      ≤ |min 1 (2 - dist x o / R) - min 1 (2 - dist y o / R)| := hmax _ _
    _ ≤ |(2 - dist x o / R) - (2 - dist y o / R)| := hmin _ _
    _ = |dist y o - dist x o| / R := by
        rw [show (2 - dist x o / R) - (2 - dist y o / R) = (dist y o - dist x o) / R by ring,
          abs_div, abs_of_pos hR]
    _ ≤ dist y x / R := div_le_div_of_nonneg_right (abs_dist_sub_le y x o) hR.le
    _ = (1 / R) * dist x y := by rw [dist_comm y x, one_div, div_eq_inv_mul]

private theorem abs_radialCutoff_sub_le {M : Type*} [MetricSpace M] {o : M}
    (f : LipZeroMap M o ℝ) {R : ℝ} (hR : 0 < R) (x y : M) :
    |radialBump o R x * f x - radialBump o R y * f y| ≤ (3 * ‖f‖) * dist x y := by
  have hstep : ∀ a b : M, dist b o ≤ 2 * R →
      |radialBump o R a * f a - radialBump o R b * f b| ≤ (3 * ‖f‖) * dist a b := by
    intro a b hb
    have hsplit : radialBump o R a * f a - radialBump o R b * f b =
        radialBump o R a * (f a - f b) + (radialBump o R a - radialBump o R b) * f b := by ring
    have hterm1 : |radialBump o R a * (f a - f b)| ≤ ‖f‖ * dist a b := by
      rw [abs_mul, abs_of_nonneg (radialBump_nonneg o R a)]
      calc radialBump o R a * |f a - f b|
          ≤ 1 * (‖f‖ * dist a b) := mul_le_mul (radialBump_le_one o R a)
              (by simpa [Real.norm_eq_abs] using f.norm_sub_apply_le a b)
              (abs_nonneg _) zero_le_one
        _ = ‖f‖ * dist a b := one_mul _
    have hfb0 : |f b| ≤ ‖f‖ * dist b o := by
      simpa [Real.norm_eq_abs] using f.norm_apply_le b
    have hfb : |f b| ≤ ‖f‖ * (2 * R) :=
      hfb0.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg f))
    have hterm2 : |(radialBump o R a - radialBump o R b) * f b| ≤ 2 * ‖f‖ * dist a b := by
      rw [abs_mul]
      calc |radialBump o R a - radialBump o R b| * |f b|
          ≤ ((1 / R) * dist a b) * (‖f‖ * (2 * R)) :=
            mul_le_mul (abs_radialBump_sub_le o hR a b) hfb (abs_nonneg _) (by positivity)
        _ = 2 * ‖f‖ * dist a b := by have hR0 : R ≠ 0 := hR.ne'; field_simp [hR0]
    rw [hsplit]
    calc |radialBump o R a * (f a - f b) + (radialBump o R a - radialBump o R b) * f b|
        ≤ |radialBump o R a * (f a - f b)| +
            |(radialBump o R a - radialBump o R b) * f b| := abs_add_le _ _
      _ ≤ ‖f‖ * dist a b + 2 * ‖f‖ * dist a b := add_le_add hterm1 hterm2
      _ = (3 * ‖f‖) * dist a b := by ring
  by_cases hy : dist y o ≤ 2 * R
  · exact hstep x y hy
  · by_cases hx : dist x o ≤ 2 * R
    · rw [abs_sub_comm, dist_comm]; exact hstep y x hx
    · have hx0 := radialBump_eq_zero_of_two_mul_le_dist hR (le_of_not_ge hx)
      have hy0 := radialBump_eq_zero_of_two_mul_le_dist hR (le_of_not_ge hy)
      simp only [hx0, hy0, zero_mul, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg f)) dist_nonneg

private def radialCutoffFun {M : Type*} [MetricSpace M] {o : M}
    (f : LipZeroMap M o ℝ) {R : ℝ} (hR : 0 < R) :
    LipZeroMap M o ℝ :=
  LipZeroMap.mkOfLipschitzWith (fun x ↦ radialBump o R x * f x)
    (K := ⟨3 * ‖f‖, mul_nonneg (by norm_num) (norm_nonneg f)⟩)
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq]
      exact abs_radialCutoff_sub_le f hR x y)
    (by simp)

private theorem radialCutoffFun_mem_boundedSupport {M : Type*} [MetricSpace M] {o : M}
    (f : LipZeroMap M o ℝ) {R : ℝ} (hR : 0 < R) :
    radialCutoffFun f hR ∈ lipZeroBoundedSupport M o := by
  rw [mem_lipZeroBoundedSupport_iff]
  have hsupp : Function.support (radialCutoffFun f hR : M → ℝ) ⊆ Metric.closedBall o (2 * R) := by
    intro x hx; rw [Function.mem_support] at hx; rw [Metric.mem_closedBall]; by_contra hnot
    have h0 := radialBump_eq_zero_of_two_mul_le_dist hR (le_of_not_ge hnot)
    apply hx; change radialBump o R x * f x = 0; simp [h0]
  exact Metric.isBounded_closedBall.subset (Metric.isClosed_closedBall.closure_subset_iff.mpr hsupp)

private theorem norm_radialCutoffFun_le {M : Type*} [MetricSpace M] {o : M}
    (f : LipZeroMap M o ℝ) {R : ℝ} (hR : 0 < R) :
    ‖radialCutoffFun f hR‖ ≤ 3 * ‖f‖ := by
  rw [LipZeroMap.norm_le_iff (mul_nonneg (by norm_num) (norm_nonneg f))]
  intro x y
  rw [Real.norm_eq_abs]
  exact abs_radialCutoff_sub_le f hR x y

private theorem radialCutoffFun_eq_of_dist_le {M : Type*} [MetricSpace M] {o : M}
    (f : LipZeroMap M o ℝ) {R : ℝ} (hR : 0 < R) {x : M} (hx : dist x o ≤ R) :
    radialCutoffFun f hR x = f x := by
  change radialBump o R x * f x = f x
  rw [radialBump_eq_one_of_dist_le hR hx, one_mul]

private theorem tendsto_weakStar_of_norm_bdd_of_eventually_eq
    {M : Type*} [MetricSpace M] {o : M}
    (u : ℕ → LipZeroMap M o ℝ) (f : LipZeroMap M o ℝ)
    {B : ℝ} (hB : ∀ k : ℕ, ‖u k‖ ≤ B)
    (heq : ∀ x : M, ∀ᶠ k in Filter.atTop, u k x = f x)
    (μ : LipschitzFree M o) :
    Filter.Tendsto
      (fun k ↦ (μ : StrongDual ℝ (LipZeroMap M o ℝ)) (u k))
      Filter.atTop
      (nhds ((μ : StrongDual ℝ (LipZeroMap M o ℝ)) f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := max B 0 + ‖f‖ + 1
  have hC : 0 < C := by have : 0 ≤ max B 0 := le_max_right B 0; positivity
  have hmem : μ ∈ closure (Submodule.span ℝ (Set.range (LipschitzFree.dirac o)) :
      Set (LipschitzFree M o)) := by
    rw [(LipschitzFree.dense_span_range_dirac o).closure_eq]
    trivial
  obtain ⟨ν₀, hν₀_mem, hν₀_dist⟩ := Metric.mem_closure_iff.mp hmem (ε / C) (div_pos hε hC)
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hν₀_mem
  obtain ⟨c, rfl⟩ := hν₀_mem
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_all_finset c.support).mpr fun x _ ↦ heq x)
  refine ⟨N, fun k hk ↦ ?_⟩
  let ν : LipschitzFree M o := c.sum fun x a ↦ a • LipschitzFree.dirac o x
  have hspan_eq :
      (ν : StrongDual ℝ (LipZeroMap M o ℝ)) (u k) =
        (ν : StrongDual ℝ (LipZeroMap M o ℝ)) f := by
    rw [← LipschitzFree.dualEquiv_symm_eq_eval (u k) ν,
      ← LipschitzFree.dualEquiv_symm_eq_eval f ν]
    dsimp only [ν]
    rw [Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [map_smul, LipschitzFree.dualEquiv_symm_dirac, hN k hk x hx]
  have hdiff_norm : ‖u k - f‖ ≤ C := by
    calc ‖u k - f‖ ≤ ‖u k‖ + ‖f‖ := norm_sub_le (u k) f
      _ ≤ max B 0 + ‖f‖ := add_le_add_left ((hB k).trans (le_max_left B 0)) ‖f‖
      _ ≤ C := by dsimp only [C]; linarith
  have hrew : (μ : StrongDual ℝ (LipZeroMap M o ℝ)) (u k) -
      (μ : StrongDual ℝ (LipZeroMap M o ℝ)) f =
      ((μ - ν : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) (u k - f) := by
    rw [Submodule.coe_sub, sub_apply, map_sub, map_sub, hspan_eq]
    ring
  rw [Real.dist_eq, hrew]
  calc |((μ - ν : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) (u k - f)|
      ≤ ‖((μ - ν : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ))‖ * ‖u k - f‖ := by
        simpa [Real.norm_eq_abs] using
          ((μ - ν : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)).le_opNorm (u k - f)
    _ ≤ ‖μ - ν‖ * C := mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg _)
    _ < (ε / C) * C := mul_lt_mul_of_pos_right (by simpa [dist_eq_norm] using hν₀_dist) hC
    _ = ε := div_mul_cancel₀ ε hC.ne'

/-- **Aliaga--Pernecká--Petitjean--Procházka bounded-support weak-star approximation**: for every
pointed metric space `(M, o)` and every `f : LipZeroMap M o ℝ`, there is a sequence in
`lipZeroBoundedSupport M o` of Lipschitz norm at most `3 * ‖f‖` converging weak-star to `f`. -/
theorem tendsto_weakStar_lipZeroBoundedSupport (M : Type*) [MetricSpace M] (o : M)
    (f : LipZeroMap M o ℝ) :
    ∃ u : ℕ → lipZeroBoundedSupport M o,
      (∀ k : ℕ, ‖(u k : LipZeroMap M o ℝ)‖ ≤ 3 * ‖f‖) ∧
        ∀ μ : LipschitzFree M o,
          Filter.Tendsto
            (fun k ↦ (μ : StrongDual ℝ (LipZeroMap M o ℝ)) (u k))
            Filter.atTop
            (nhds ((μ : StrongDual ℝ (LipZeroMap M o ℝ)) f)) := by
  let u : ℕ → lipZeroBoundedSupport M o := fun k ↦
    ⟨radialCutoffFun f (R := (k : ℝ) + 1) (by positivity),
      radialCutoffFun_mem_boundedSupport f (by positivity)⟩
  refine ⟨u, fun k ↦ norm_radialCutoffFun_le f (by positivity), fun μ ↦ ?_⟩
  refine tendsto_weakStar_of_norm_bdd_of_eventually_eq
    (fun k ↦ (u k : LipZeroMap M o ℝ)) f
    (fun k ↦ norm_radialCutoffFun_le f (by positivity)) (fun x ↦ ?_) μ
  rw [Filter.eventually_atTop]
  refine ⟨⌈dist x o⌉₊, fun k hk ↦ radialCutoffFun_eq_of_dist_le f (by positivity) ?_⟩
  have h1 : dist x o ≤ (⌈dist x o⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈dist x o⌉₊ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  linarith

/-- The bounded-support Lipschitz submodule `lipZeroBoundedSupport M o` is weak-star dense in
`LipZeroMap M o ℝ` under the canonical duality with `LipschitzFree M o`. -/
theorem dense_weakStar_lipZeroBoundedSupport (M : Type*) [MetricSpace M] (o : M) :
    Dense ((StrongDual.toWeakDual ∘ (LipschitzFree.dualEquiv M o).symm) ''
      (lipZeroBoundedSupport M o : Set (LipZeroMap M o ℝ))) := by
  intro w
  let f : LipZeroMap M o ℝ := LipschitzFree.dualEquiv M o (WeakDual.toStrongDual w)
  obtain ⟨u, -, hu⟩ := tendsto_weakStar_lipZeroBoundedSupport M o f
  have hlim : Filter.Tendsto
      (fun k ↦ StrongDual.toWeakDual
        ((LipschitzFree.dualEquiv M o).symm (u k : LipZeroMap M o ℝ)))
      Filter.atTop (nhds w) := by
    refine (WeakBilin.tendsto_iff_forall_eval_tendsto
      (topDualPairing ℝ (LipschitzFree M o))
      fun _ _ h ↦ DFunLike.ext _ _ fun μ ↦ DFunLike.congr_fun h μ).mpr fun μ ↦ ?_
    have hw : (topDualPairing ℝ (LipschitzFree M o)) w μ =
        (μ : StrongDual ℝ (LipZeroMap M o ℝ)) f := by
      change WeakDual.toStrongDual w μ = (μ : StrongDual ℝ (LipZeroMap M o ℝ)) f
      have hf : WeakDual.toStrongDual w = (LipschitzFree.dualEquiv M o).symm f :=
        ((LipschitzFree.dualEquiv M o).symm_apply_apply _).symm
      rw [hf, LipschitzFree.dualEquiv_symm_eq_eval]
    rw [hw]
    change Filter.Tendsto (fun k ↦ (LipschitzFree.dualEquiv M o).symm (u k : LipZeroMap M o ℝ) μ)
      Filter.atTop (nhds ((μ : StrongDual ℝ (LipZeroMap M o ℝ)) f))
    simp only [LipschitzFree.dualEquiv_symm_eq_eval]
    exact hu μ
  exact mem_closure_of_tendsto hlim
    (Filter.Eventually.of_forall fun k ↦ ⟨(u k : LipZeroMap M o ℝ), (u k).2, rfl⟩)

end BoundedSupportDensity

/-! ### 3. Norm-preserving compactly supported cut-off and compact weak-star density -/

section CompactSupportDensity

/-- **Norm-preserving compactly supported cut-off**: on a proper pointed metric space `(M, o)`,
every `f : LipZeroMap M o ℝ` and radius `R > 0` admit a compactly supported
`fR : lipZeroCompactSupport M o` agreeing with `f` on `Metric.closedBall o R`, vanishing outside
`Metric.closedBall o (2 * R)`, and satisfying `‖(fR : LipZeroMap M o ℝ)‖ ≤ ‖f‖`. -/
theorem exists_compactSupport_cutoff (M : Type*) [MetricSpace M] [ProperSpace M] (o : M)
    (f : LipZeroMap M o ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ fR : lipZeroCompactSupport M o,
      (∀ x ∈ Metric.closedBall o R, (fR : LipZeroMap M o ℝ) x = f x) ∧
      (∀ x ∉ Metric.closedBall o (2 * R), (fR : LipZeroMap M o ℝ) x = 0) ∧
      ‖(fR : LipZeroMap M o ℝ)‖ ≤ ‖f‖ := by
  classical
  let A : Set M := Metric.closedBall o R ∪ (Metric.closedBall o (2 * R))ᶜ
  let g : M → ℝ := fun x ↦ if x ∈ Metric.closedBall o R then f x else 0
  let K : ℝ≥0 := ⟨‖f‖, norm_nonneg f⟩
  have hglip : LipschitzOnWith K g A := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hxA y hyA
    rw [Real.dist_eq]
    change |g x - g y| ≤ ‖f‖ * dist x y
    have hcross : ∀ a b : M, a ∈ Metric.closedBall o R → b ∈ A → b ∉ Metric.closedBall o R →
        |g a - g b| ≤ ‖f‖ * dist a b := by
      intro a b ha hbA hbnot
      have hb2 : 2 * R < dist b o := by
        rcases hbA with hb1 | hb2
        · exact False.elim (hbnot hb1)
        · rwa [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hb2
      have hga : g a = f a := ite_eq_left_iff.mpr fun h ↦ absurd ha h
      have hgb : g b = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hbnot
      rw [Metric.mem_closedBall] at ha
      have hdist_ge : R ≤ dist a b := by
        have htri : dist b o ≤ dist b a + dist a o := dist_triangle b a o
        rw [dist_comm b a] at htri; linarith
      rw [hga, hgb, sub_zero]
      calc |f a| ≤ ‖f‖ * dist a o := by simpa [Real.norm_eq_abs] using f.norm_apply_le a
        _ ≤ ‖f‖ * R := mul_le_mul_of_nonneg_left ha (norm_nonneg f)
        _ ≤ ‖f‖ * dist a b := mul_le_mul_of_nonneg_left hdist_ge (norm_nonneg f)
    by_cases hx : x ∈ Metric.closedBall o R
    · by_cases hy : y ∈ Metric.closedBall o R
      · simp only [g, hx, hy, ↓reduceIte]
        simpa [Real.norm_eq_abs] using f.norm_sub_apply_le x y
      · exact hcross x y hx hyA hy
    · by_cases hy : y ∈ Metric.closedBall o R
      · rw [abs_sub_comm, dist_comm]; exact hcross y x hy hxA hx
      · simp only [g, hx, hy, ↓reduceIte, sub_self, abs_zero]
        exact mul_nonneg (norm_nonneg f) dist_nonneg
  obtain ⟨fext, hfext_lip, hfext_eq⟩ := hglip.extend_real
  have ho_mem : o ∈ Metric.closedBall o R := Metric.mem_closedBall_self hR.le
  have hfext_o : fext o = 0 := by
    rw [← hfext_eq (Or.inl ho_mem)]
    dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ho_mem h]; exact f.map_basepoint
  let f₀ : LipZeroMap M o ℝ := LipZeroMap.mkOfLipschitzWith fext hfext_lip hfext_o
  have hf₀_in : ∀ x ∈ Metric.closedBall o R, f₀ x = f x := fun x hx ↦ by
    change fext x = f x; rw [← hfext_eq (Or.inl hx)]; dsimp only [g]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hf₀_out : ∀ x ∉ Metric.closedBall o (2 * R), f₀ x = 0 := fun x hx ↦ by
    change fext x = 0; rw [← hfext_eq (Or.inr hx)]
    have hxnotR : x ∉ Metric.closedBall o R := fun hxR ↦ by
      rw [Metric.mem_closedBall] at hxR; exact hx (Metric.mem_closedBall.mpr (by linarith))
    dsimp only [g]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hxnotR
  have hf₀_norm : ‖f₀‖ ≤ ‖f‖ := by
    rw [LipZeroMap.norm_le_iff (norm_nonneg f)]
    intro x y
    have h := hfext_lip.dist_le_mul x y
    rwa [Real.dist_eq, ← Real.norm_eq_abs] at h
  have hf₀_compact : f₀ ∈ lipZeroCompactSupport M o := by
    rw [mem_lipZeroCompactSupport_iff]
    have hsupp : Function.support (f₀ : M → ℝ) ⊆ Metric.closedBall o (2 * R) := fun x hx ↦ by
      rw [Function.mem_support] at hx; by_contra hnot; exact hx (hf₀_out x hnot)
    exact (isCompact_closedBall o (2 * R)).of_isClosed_subset (isClosed_tsupport _)
      (Metric.isClosed_closedBall.closure_subset_iff.mpr hsupp)
  exact ⟨⟨f₀, hf₀_compact⟩, hf₀_in, hf₀_out, hf₀_norm⟩

/-- **Weak-star density of compactly supported Lipschitz functions**: on a proper pointed metric
space `(M, o)`, every `f : LipZeroMap M o ℝ` is the weak-star limit of a sequence in
`lipZeroCompactSupport M o` of Lipschitz norm at most `‖f‖`. -/
theorem tendsto_weakStar_lipZeroCompactSupport (M : Type*) [MetricSpace M] [ProperSpace M] (o : M)
    (f : LipZeroMap M o ℝ) :
    ∃ u : ℕ → lipZeroCompactSupport M o,
      (∀ k : ℕ, ‖(u k : LipZeroMap M o ℝ)‖ ≤ ‖f‖) ∧
        ∀ μ : LipschitzFree M o,
          Filter.Tendsto
            (fun k ↦ (μ : StrongDual ℝ (LipZeroMap M o ℝ)) (u k))
            Filter.atTop
            (nhds ((μ : StrongDual ℝ (LipZeroMap M o ℝ)) f)) := by
  choose u hu_in _ hu_norm using fun k : ℕ ↦
    exists_compactSupport_cutoff M o f (R := (k : ℝ) + 1) (by positivity)
  refine ⟨u, hu_norm, fun μ ↦ ?_⟩
  refine tendsto_weakStar_of_norm_bdd_of_eventually_eq
    (fun k ↦ (u k : LipZeroMap M o ℝ)) f hu_norm (fun x ↦ ?_) μ
  rw [Filter.eventually_atTop]
  refine ⟨⌈dist x o⌉₊, fun k hk ↦ hu_in k x ?_⟩
  rw [Metric.mem_closedBall]
  have h1 : dist x o ≤ (⌈dist x o⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈dist x o⌉₊ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  linarith

/-- On a proper pointed metric space `(M, o)`, `lipZeroCompactSupport M o` is weak-star dense in
`LipZeroMap M o ℝ` under the canonical duality with `LipschitzFree M o`. -/
theorem dense_weakStar_lipZeroCompactSupport (M : Type*) [MetricSpace M] [ProperSpace M] (o : M) :
    Dense ((StrongDual.toWeakDual ∘ (LipschitzFree.dualEquiv M o).symm) ''
      (lipZeroCompactSupport M o : Set (LipZeroMap M o ℝ))) := by
  intro w
  let f : LipZeroMap M o ℝ := LipschitzFree.dualEquiv M o (WeakDual.toStrongDual w)
  obtain ⟨u, -, hu⟩ := tendsto_weakStar_lipZeroCompactSupport M o f
  have hlim : Filter.Tendsto
      (fun k ↦ StrongDual.toWeakDual
        ((LipschitzFree.dualEquiv M o).symm (u k : LipZeroMap M o ℝ)))
      Filter.atTop (nhds w) := by
    refine (WeakBilin.tendsto_iff_forall_eval_tendsto
      (topDualPairing ℝ (LipschitzFree M o))
      fun _ _ h ↦ DFunLike.ext _ _ fun μ ↦ DFunLike.congr_fun h μ).mpr fun μ ↦ ?_
    have hw : (topDualPairing ℝ (LipschitzFree M o)) w μ =
        (μ : StrongDual ℝ (LipZeroMap M o ℝ)) f := by
      change WeakDual.toStrongDual w μ = (μ : StrongDual ℝ (LipZeroMap M o ℝ)) f
      have hf : WeakDual.toStrongDual w = (LipschitzFree.dualEquiv M o).symm f :=
        ((LipschitzFree.dualEquiv M o).symm_apply_apply _).symm
      rw [hf, LipschitzFree.dualEquiv_symm_eq_eval]
    rw [hw]
    change Filter.Tendsto (fun k ↦ (LipschitzFree.dualEquiv M o).symm (u k : LipZeroMap M o ℝ) μ)
      Filter.atTop (nhds ((μ : StrongDual ℝ (LipZeroMap M o ℝ)) f))
    simp only [LipschitzFree.dualEquiv_symm_eq_eval]
    exact hu μ
  exact mem_closure_of_tendsto hlim
    (Filter.Eventually.of_forall fun k ↦ ⟨(u k : LipZeroMap M o ℝ), (u k).2, rfl⟩)

/-- On a proper pointed metric space `(M, o)`, every `f : LipZeroMap M o ℝ` lies in the weak-star
closure of `lipZeroCompactSupport M o ∩ Metric.closedBall 0 ‖f‖`. -/
theorem mem_weakStarClosure_lipZeroCompactSupport_closedBall (M : Type*) [MetricSpace M]
    [ProperSpace M] (o : M) (f : LipZeroMap M o ℝ) :
    StrongDual.toWeakDual ((LipschitzFree.dualEquiv M o).symm f) ∈
      closure ((StrongDual.toWeakDual ∘ (LipschitzFree.dualEquiv M o).symm) ''
        ((lipZeroCompactSupport M o : Set (LipZeroMap M o ℝ)) ∩ Metric.closedBall 0 ‖f‖)) := by
  obtain ⟨u, hu_norm, hu⟩ := tendsto_weakStar_lipZeroCompactSupport M o f
  have hlim : Filter.Tendsto
      (fun k ↦ StrongDual.toWeakDual
        ((LipschitzFree.dualEquiv M o).symm (u k : LipZeroMap M o ℝ)))
      Filter.atTop
      (nhds (StrongDual.toWeakDual ((LipschitzFree.dualEquiv M o).symm f))) := by
    refine (WeakBilin.tendsto_iff_forall_eval_tendsto
      (topDualPairing ℝ (LipschitzFree M o))
      fun _ _ h ↦ DFunLike.ext _ _ fun μ ↦ DFunLike.congr_fun h μ).mpr fun μ ↦ ?_
    change Filter.Tendsto (fun k ↦ (LipschitzFree.dualEquiv M o).symm (u k : LipZeroMap M o ℝ) μ)
      Filter.atTop (nhds ((LipschitzFree.dualEquiv M o).symm f μ))
    simp only [LipschitzFree.dualEquiv_symm_eq_eval]
    exact hu μ
  exact mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦
    ⟨(u k : LipZeroMap M o ℝ), ⟨(u k).2, mem_closedBall_zero_iff.mpr (hu_norm k)⟩, rfl⟩)

end CompactSupportDensity

/-! ### 4. Canonical quotient onto `LipZeroMap M o ℝ` (`prop:G0-quotient`) -/

section CanonicalQuotient

/-- The restriction operator $R : \mathcal{F}(M) \to_{\mathrm{L}}[\mathbb{R}] G_0(M)^*$ sending
$\mu \in \mathcal{F}(M)$ to its restriction $\mu|_{G_0(M)}$. -/
def freeToG0Dual (M : Type*) [MetricSpace M] (o : M) :
    LipschitzFree M o →L[ℝ] StrongDual ℝ (G0Submodule M o) :=
  (ContinuousLinearMap.precomp ℝ (G0Submodule M o).subtypeL).comp
    (LipschitzFree.diracSpan M o).topologicalClosure.subtypeL

/-- Definitional unfolding of `freeToG0Dual M o`. -/
theorem freeToG0Dual_def (M : Type*) [MetricSpace M] (o : M) :
    freeToG0Dual M o =
      (ContinuousLinearMap.precomp ℝ (G0Submodule M o).subtypeL).comp
        (LipschitzFree.diracSpan M o).topologicalClosure.subtypeL := by
  rfl

/-- Evaluation of `freeToG0Dual M o μ` on `g : G0Submodule M o`. -/
@[simp]
theorem freeToG0Dual_apply (M : Type*) [MetricSpace M] (o : M)
    (μ : LipschitzFree M o) (g : G0Submodule M o) :
    freeToG0Dual M o μ g =
      (μ : StrongDual ℝ (LipZeroMap M o ℝ)) (g : LipZeroMap M o ℝ) := by
  rfl

/-- The canonical adjoint operator
$R^* : G_0(M)^{**} \to_{\mathrm{L}}[\mathbb{R}] \mathrm{Lip}_0(M)$ obtained by composing
precomposition with `freeToG0Dual M o` and the canonical identification
$\mathcal{F}(M)^* \simeq_{\mathrm{li}} \mathrm{Lip}_0(M)$. -/
def G0BidualToLipZero (M : Type*) [MetricSpace M] (o : M) :
    StrongDual ℝ (StrongDual ℝ (G0Submodule M o)) →L[ℝ] LipZeroMap M o ℝ :=
  (LipschitzFree.dualEquiv M o).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.precomp ℝ (freeToG0Dual M o))

/-- Definitional unfolding of `G0BidualToLipZero M o`. -/
theorem G0BidualToLipZero_def (M : Type*) [MetricSpace M] (o : M) :
    G0BidualToLipZero M o =
      ContinuousLinearMap.comp
        (LipschitzFree.dualEquiv M o).toContinuousLinearEquiv.toContinuousLinearMap
        (ContinuousLinearMap.precomp ℝ (freeToG0Dual M o)) := by
  rfl

/-- Pointwise evaluation of `G0BidualToLipZero M o Φ` at `x : M`. -/
@[simp]
theorem G0BidualToLipZero_apply (M : Type*) [MetricSpace M] (o : M)
    (Φ : StrongDual ℝ (StrongDual ℝ (G0Submodule M o))) (x : M) :
    G0BidualToLipZero M o Φ x = Φ (freeToG0Dual M o (LipschitzFree.dirac o x)) := by
  change LipschitzFree.dualEquiv M o
    (ContinuousLinearMap.precomp ℝ (freeToG0Dual M o) Φ) x = _
  rw [LipschitzFree.dualEquiv_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply]

/-- Weak-star continuity of `G0BidualToLipZero M o` from $\sigma(G_0(M)^{**}, G_0(M)^*)$ to
$\sigma(\mathrm{Lip}_0(M), \mathcal{F}(M))$. -/
theorem G0BidualToLipZero_weakStar_continuous (M : Type*) [MetricSpace M] (o : M) :
    Continuous (fun Φ : WeakDual ℝ (StrongDual ℝ (G0Submodule M o)) ↦
      StrongDual.toWeakDual ((LipschitzFree.dualEquiv M o).symm
        (G0BidualToLipZero M o (WeakDual.toStrongDual Φ)))) := by
  refine WeakBilin.continuous_of_continuous_eval _ fun μ ↦ ?_
  have heval :
      (fun Φ : WeakDual ℝ (StrongDual ℝ (G0Submodule M o)) ↦
        (topDualPairing ℝ (LipschitzFree M o))
          (StrongDual.toWeakDual ((LipschitzFree.dualEquiv M o).symm
            (G0BidualToLipZero M o (WeakDual.toStrongDual Φ)))) μ) =
      fun Φ ↦ Φ (freeToG0Dual M o μ) := by
    ext Φ
    change (LipschitzFree.dualEquiv M o).symm
      (LipschitzFree.dualEquiv M o
        (ContinuousLinearMap.precomp ℝ (freeToG0Dual M o) (WeakDual.toStrongDual Φ))) μ =
      Φ (freeToG0Dual M o μ)
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [heval]
  exact WeakDual.eval_continuous (freeToG0Dual M o μ)

private theorem isMetricQuotient_precomp_of_isometry
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E →L[ℝ] F} (hT : Isometry T) :
    ContinuousLinearMap.IsMetricQuotient
      (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) := by
  have hT_norm : ∀ x : E, ‖T x‖ = ‖x‖ := hT.norm_map_of_map_zero (map_zero T)
  have hT_opNorm : ‖T‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound T zero_le_one fun x ↦ by rw [one_mul, hT_norm x]
  rw [ContinuousLinearMap.isMetricQuotient_iff]
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Φ ↦ ?_, fun φ {r} hr ↦ ?_⟩
  · rw [one_mul]
    exact (Φ.opNorm_comp_le T).trans (mul_le_of_le_one_right (norm_nonneg Φ) hT_opNorm)
  · let Tli : E →ₗᵢ[ℝ] F := ⟨T.toLinearMap, hT_norm⟩
    let W : Submodule ℝ F := LinearMap.range Tli.toLinearMap
    let e : E ≃ₗᵢ[ℝ] W := Tli.equivRange
    let φW : StrongDual ℝ W := φ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hφW_norm : ‖φW‖ ≤ ‖φ‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun w ↦ ?_
      change ‖φ (e.symm w)‖ ≤ ‖φ‖ * ‖w‖
      calc ‖φ (e.symm w)‖ ≤ ‖φ‖ * ‖e.symm w‖ := φ.le_opNorm _
        _ = ‖φ‖ * ‖w‖ := by rw [e.symm.norm_map]
    obtain ⟨Φ, hΦ_ext, hΦ_norm⟩ := exists_extension_norm_eq W φW
    refine ⟨Φ, ?_, by linarith⟩
    ext x
    change Φ (T x) = φ x
    calc Φ (T x) = Φ (e x : W) := rfl
      _ = φW (e x) := hΦ_ext (e x)
      _ = φ (e.symm (e x)) := rfl
      _ = φ x := by rw [e.symm_apply_apply]

private theorem isMetricQuotient_linearIsometryEquiv_comp
    {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ψ : G ≃ₗᵢ[ℝ] H) {S : E →L[ℝ] G} (hS : ContinuousLinearMap.IsMetricQuotient S) :
    ContinuousLinearMap.IsMetricQuotient
      (ψ.toContinuousLinearEquiv.toContinuousLinearMap.comp S) := by
  rw [ContinuousLinearMap.isMetricQuotient_iff] at hS ⊢
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_, fun y {r} hr ↦ ?_⟩
  · rw [one_mul]; change ‖ψ (S x)‖ ≤ ‖x‖; rw [ψ.norm_map]
    calc ‖S x‖ ≤ ‖S‖ * ‖x‖ := S.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hS.1 (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  · obtain ⟨x, hx_eq, hx_lt⟩ := hS.2 (ψ.symm y) hr
    refine ⟨x, ?_, by rwa [ψ.symm.norm_map] at hx_lt⟩
    change ψ (S x) = y; rw [hx_eq, ψ.apply_symm_apply]

/-- **Canonical quotient onto $\mathrm{Lip}_0(M)$** (`prop:G0-quotient`): for a proper pointed
metric space `(M, o)`,
1. `freeToG0Dual M o` is an isometric embedding of `LipschitzFree M o` into
   `StrongDual ℝ (G0Submodule M o)`;
2. `G0BidualToLipZero M o` is a contractive metric quotient map from the bidual of
   `G0Submodule M o` onto `LipZeroMap M o ℝ`;
3. `G0BidualToLipZero M o` extends the canonical inclusion `G0Submodule M o → LipZeroMap M o ℝ`. -/
theorem G0_restriction_isometry_and_quotient (M : Type*) [MetricSpace M] [ProperSpace M] (o : M) :
    Isometry (freeToG0Dual M o) ∧
      (G0BidualToLipZero M o).IsMetricQuotient ∧
      ∀ g : G0Submodule M o,
        G0BidualToLipZero M o (NormedSpace.inclusionInDoubleDual ℝ (G0Submodule M o) g) =
          (g : LipZeroMap M o ℝ) := by
  have hR_iso : Isometry (freeToG0Dual M o) := by
    refine AddMonoidHomClass.isometry_of_norm _ fun μ ↦ le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg μ) fun g ↦ ?_
      rw [freeToG0Dual_apply]
      calc ‖(μ : StrongDual ℝ (LipZeroMap M o ℝ))
              (g : LipZeroMap M o ℝ)‖
          ≤ ‖(μ : StrongDual ℝ (LipZeroMap M o ℝ))‖ *
              ‖(g : LipZeroMap M o ℝ)‖ :=
            (μ : StrongDual ℝ (LipZeroMap M o ℝ)).le_opNorm _
        _ = ‖μ‖ * ‖g‖ := rfl
    · change ‖(μ : StrongDual ℝ (LipZeroMap M o ℝ))‖ ≤ ‖freeToG0Dual M o μ‖
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
      obtain ⟨u, hu_norm, hu_lim⟩ := tendsto_weakStar_lipZeroCompactSupport M o f
      refine le_of_tendsto' ((hu_lim μ).norm) fun k ↦ ?_
      let gk : G0Submodule M o :=
        ⟨(u k : LipZeroMap M o ℝ), Submodule.le_topologicalClosure _ (u k).2⟩
      calc ‖(μ : StrongDual ℝ (LipZeroMap M o ℝ)) (u k)‖
          = ‖freeToG0Dual M o μ gk‖ := rfl
        _ ≤ ‖freeToG0Dual M o μ‖ * ‖gk‖ := (freeToG0Dual M o μ).le_opNorm gk
        _ ≤ ‖freeToG0Dual M o μ‖ * ‖f‖ :=
            mul_le_mul_of_nonneg_left (hu_norm k) (norm_nonneg _)
  refine ⟨hR_iso, ?_, fun g ↦ ?_⟩
  · exact isMetricQuotient_linearIsometryEquiv_comp
      (LipschitzFree.dualEquiv M o)
      (isMetricQuotient_precomp_of_isometry hR_iso)
  · ext x
    change G0BidualToLipZero M o
      (NormedSpace.inclusionInDoubleDual ℝ (G0Submodule M o) g) x =
      (g : LipZeroMap M o ℝ) x
    rw [G0BidualToLipZero_apply]
    change (freeToG0Dual M o (LipschitzFree.dirac o x)) g =
      (g : LipZeroMap M o ℝ) x
    simp

end CanonicalQuotient

end Papers.arxiv_2606_22577
