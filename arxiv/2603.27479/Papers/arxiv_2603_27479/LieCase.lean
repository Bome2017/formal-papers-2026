module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chuck Akemann,
"Thick Difference Sets of Haar Null Compact Sets in Locally Compact Groups",
arXiv:2603.27479 (v1), https://arxiv.org/abs/2603.27479.
Original paper copyright (c) 2026 Chuck Akemann, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.CantorSet
public import TauCeti.Geometry.Manifold.Algebra.TypeTags
public import TauCeti.MeasureTheory.Group.TypeTags

import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.CantorSet

/-!
# Positive-Dimensional Lie Group Case of Thick Difference Sets of Haar Null Compacts

This module formalizes Section 3 ("Lie case") of Chuck Akemann,
*Thick Difference Sets of Haar Null Compact Sets in Locally Compact Groups* (`arXiv:2603.27479v1`).

We first prove the classical Steinhaus–Cantor difference theorem on $\mathbb{R}$, showing that the
difference set of the ternary Cantor set `cantorSet` is the full interval $[-1, 1]$, and hence any
rescaled ternary Cantor set $C = \delta \cdot \mathrm{cantorSet}$ ($\delta > 0$) is a compact
Lebesgue-null subset of $[-\delta, \delta]$ satisfying $[-\delta, \delta] \subseteq C - C$.

We then formalize the positive-dimensional Lie group construction for arbitrary Hausdorff smooth
boundaryless finite-dimensional real Lie groups $H$ equipped with any Borel left Haar measure $m_H$
(requiring no second-countability or extra regularity hypotheses): splitting the Lie algebra
$\mathfrak{h} = V \oplus \mathbb{R} X_1$ and setting $\Theta(v, t) = \exp(v)\exp(t X_1)$, the image
$K_H = \Theta(\overline{B_V(0, \delta)} \times C)$ for small $\delta > 0$ is compact, lies inside
any prescribed identity neighborhood $W$, has $m_H(K_H) = 0$ by a coordinate Mean Value Theorem
covering and left-invariant grid packing estimate, and satisfies
$\Theta(\overline{B_V(0, \delta)} \times [-\delta, \delta]) \subseteq K_H K_H^{-1}$ with
$K_H K_H^{-1} \in \mathcal{N}(1)$ via $\Theta(v, t)\Theta(0, s)^{-1} = \Theta(v, t - s)$.

Finally, we specialize the theorem to `TopologicalGroup.HasSmoothRealLieStructure` and
`TopologicalGroup.IsFiniteDimRealLieGroup` (showing that non-discreteness forces positive dimension)
and provide concrete benchmark witnesses on `Multiplicative ℝ` and `Circle`.

## Main declarations

- `MeasureTheory.preCantorSet_sub_self`: for every $n \in \mathbb{N}$,
  `preCantorSet n - preCantorSet n = Set.Icc (-1) 1`.
- `MeasureTheory.cantorSet_sub_self`: the Steinhaus–Cantor difference identity
  `cantorSet - cantorSet = Set.Icc (-1) 1`.
- `MeasureTheory.exists_compact_volume_zero_subset_Icc_sub_self`: for every $\delta > 0$, existence
  of a compact Lebesgue-null subset $C \subseteq [-\delta, \delta]$ (with $C \subseteq [0, \delta]$
  and $0 \in C$) such that $[-\delta, \delta] \subseteq C - C$.
- `LieGroup.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one`: in any Hausdorff smooth
  boundaryless finite-dimensional real Lie group $H$ of positive dimension with Haar measure $m_H$,
  every identity neighborhood $W$ contains a compact $K_H \subseteq W$ with $m_H(K_H) = 0$ and
  $K_H K_H^{-1} \in \mathcal{N}(1)$.
- In namespace `TopologicalGroup`:
  `HasSmoothRealLieStructure.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one`,
  specializing to $d$-dimensional smooth real Lie group structures with $0 < d$; and
  `IsFiniteDimRealLieGroup.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one`,
  specializing to non-discrete Hausdorff finite-dimensional real Lie groups.
- `TopologicalGroup.isFiniteDimRealLieGroup_multiplicative_real`,
  `TopologicalGroup.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_multiplicative_real`,
  `TopologicalGroup.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_circle`:
  concrete positive benchmark witnesses on `Multiplicative ℝ` and `Circle`.

## Source correspondence

- `G_G_final.tex`, Section 3 ("Lie case"), Lemma (lines 73–116):
  - Lines 95–98 (scaled ternary Cantor set with $C - C \supseteq [-\delta, \delta]$):
    `MeasureTheory.preCantorSet_sub_self`, `MeasureTheory.cantorSet_sub_self`,
    `MeasureTheory.exists_compact_volume_zero_subset_Icc_sub_self`.
  - Lines 73–116 (positive-dimensional Lie group lemma and proof via
    $\Theta(v, t) = \exp(v)\exp(t X_1)$):
    `LieGroup.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one`, together with
    `HasSmoothRealLieStructure.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one` and
    `IsFiniteDimRealLieGroup.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one` in
    `TopologicalGroup`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Pointwise Topology

/-! ### Steinhaus–Cantor difference theorem on `ℝ` -/

namespace MeasureTheory

/-- Every stage `preCantorSet n` of the ternary Cantor construction has difference set equal to
`[-1, 1]`. -/
theorem preCantorSet_sub_self (n : ℕ) :
    preCantorSet n - preCantorSet n = Set.Icc (-1) 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    have hx' := preCantorSet_subset_unitInterval hx
    have hy' := preCantorSet_subset_unitInterval hy
    exact ⟨by linarith [hx'.1, hy'.2], by linarith [hx'.2, hy'.1]⟩
  · induction n with
    | zero =>
      intro d hd
      rw [preCantorSet_zero]
      by_cases h0 : 0 ≤ d
      · exact Set.mem_sub.mpr ⟨d, ⟨h0, hd.2⟩, 0, ⟨le_rfl, zero_le_one⟩, sub_zero d⟩
      · exact Set.mem_sub.mpr
          ⟨0, ⟨le_rfl, zero_le_one⟩, -d, ⟨by linarith, by linarith [hd.1]⟩, by ring⟩
    | succ n ih =>
      intro d hd
      rw [preCantorSet_succ]
      by_cases h1 : d < -1 / 3
      · have hd' : 3 * d + 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hd.1], by linarith⟩
        obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.mp (ih hd')
        exact Set.mem_sub.mpr
          ⟨a / 3, Or.inl ⟨a, ha, rfl⟩, (2 + b) / 3, Or.inr ⟨b, hb, rfl⟩, by linarith⟩
      · by_cases h2 : d ≤ 1 / 3
        · have hd' : 3 * d ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
          obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.mp (ih hd')
          exact Set.mem_sub.mpr
            ⟨a / 3, Or.inl ⟨a, ha, rfl⟩, b / 3, Or.inl ⟨b, hb, rfl⟩, by linarith⟩
        · have hd' : 3 * d - 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith [hd.2]⟩
          obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.mp (ih hd')
          exact Set.mem_sub.mpr
            ⟨(2 + a) / 3, Or.inr ⟨a, ha, rfl⟩, b / 3, Or.inl ⟨b, hb, rfl⟩, by linarith⟩

/-- The difference set `cantorSet - cantorSet` of the ternary Cantor set is the full interval
`[-1, 1]`. -/
theorem cantorSet_sub_self : cantorSet - cantorSet = Set.Icc (-1) 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    have hx' := cantorSet_subset_unitInterval hx
    have hy' := cantorSet_subset_unitInterval hy
    exact ⟨by linarith [hx'.1, hy'.2], by linarith [hx'.2, hy'.1]⟩
  · intro d hd
    let F : ℕ → Set (ℝ × ℝ) := fun n ↦
      (preCantorSet n ×ˢ preCantorSet n) ∩ {p : ℝ × ℝ | p.1 - p.2 = d}
    have hF_anti : ∀ n, F (n + 1) ⊆ F n := fun n _ hp ↦
      ⟨⟨preCantorSet_antitone (Nat.le_succ n) hp.1.1,
        preCantorSet_antitone (Nat.le_succ n) hp.1.2⟩, hp.2⟩
    have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ by
      have hd_mem : d ∈ preCantorSet n - preCantorSet n := (preCantorSet_sub_self n).symm ▸ hd
      obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_sub.mp hd_mem
      exact ⟨(x, y), ⟨hx, hy⟩, hxy⟩
    have hF_closed : ∀ n, IsClosed (F n) := fun n ↦
      ((isClosed_preCantorSet n).prod (isClosed_preCantorSet n)).inter
        (isClosed_eq (continuous_fst.sub continuous_snd) continuous_const)
    have hF0_comp : IsCompact (F 0) :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (hF_closed 0) fun _ hp ↦ hp.1
    obtain ⟨⟨x, y⟩, hxy⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        F hF_anti hF_ne hF0_comp hF_closed
    have hxC : x ∈ cantorSet := Set.mem_iInter.mpr fun n ↦ (Set.mem_iInter.mp hxy n).1.1
    have hyC : y ∈ cantorSet := Set.mem_iInter.mpr fun n ↦ (Set.mem_iInter.mp hxy n).1.2
    have hsub : x - y = d := (Set.mem_iInter.mp hxy 0).2
    exact Set.mem_sub.mpr ⟨x, hxC, y, hyC, hsub⟩

private lemma scaledCantorSet_properties {δ : ℝ} (hδ : 0 < δ) :
    let C : Set ℝ := (δ • ·) '' cantorSet
    C ⊆ Set.Icc (-δ) δ ∧ C ⊆ Set.Icc 0 δ ∧ (0 : ℝ) ∈ C ∧ IsCompact C ∧
      volume C = 0 ∧ Set.Icc (-δ) δ ⊆ C - C := by
  intro C
  have hsub0 : C ⊆ Set.Icc 0 δ := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := cantorSet_subset_unitInterval hx
    exact ⟨mul_nonneg hδ.le hx'.1, mul_le_of_le_one_right hδ.le hx'.2⟩
  have hsub : C ⊆ Set.Icc (-δ) δ :=
    hsub0.trans fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hzero : (0 : ℝ) ∈ C := ⟨0, zero_mem_cantorSet, smul_zero δ⟩
  have hcomp : IsCompact C := isCompact_cantorSet.image (continuous_const_smul δ)
  have hvol : volume C = 0 := by
    have hhom : C = AffineMap.homothety (0 : ℝ) δ '' cantorSet :=
      Set.image_congr fun x _ ↦ by simp [AffineMap.homothety_apply]
    rw [hhom, Measure.addHaar_image_homothety, TauCeti.volume_cantorSet, mul_zero]
  have hdiff : Set.Icc (-δ) δ ⊆ C - C := by
    intro z hz
    have hz' : z / δ ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, div_le_iff₀ hδ, le_div_iff₀ hδ]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rw [← cantorSet_sub_self] at hz'
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_sub.mp hz'
    refine Set.mem_sub.mpr ⟨δ • x, ⟨x, hx, rfl⟩, δ • y, ⟨y, hy, rfl⟩, ?_⟩
    calc
      δ • x - δ • y = δ * (x - y) := by simp [smul_eq_mul, mul_sub]
      _ = δ * (z / δ) := by rw [hxy]
      _ = z := mul_div_cancel₀ z hδ.ne'
  exact ⟨hsub, hsub0, hzero, hcomp, hvol, hdiff⟩

/-- For every $\delta > 0$, the scaled ternary Cantor set $C = \delta \cdot \mathrm{cantorSet}$ is a
compact Lebesgue-null subset of $[-\delta, \delta]$ (satisfying $C \subseteq [0, \delta]$ and
$0 \in C$) whose difference set $C - C$ contains $[-\delta, \delta]$. -/
theorem exists_compact_volume_zero_subset_Icc_sub_self {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ⊆ Set.Icc (-δ) δ, C ⊆ Set.Icc 0 δ ∧ (0 : ℝ) ∈ C ∧ IsCompact C ∧
      volume C = 0 ∧ Set.Icc (-δ) δ ⊆ C - C := by
  obtain ⟨hsub, hsub0, hzero, hcomp, hvol, hdiff⟩ := scaledCantorSet_properties hδ
  exact ⟨(δ • ·) '' cantorSet, hsub, hsub0, hzero, hcomp, hvol, hdiff⟩

end MeasureTheory

/-! ### Dyadic-ternary covering of `[-δ, δ]^m × (δ • preCantorSet n)` in sup-norm -/

section SupNormCovering

private lemma exists_finset_cover_Icc_neg_one_one (n : ℕ) :
    ∃ S : Finset ℝ, S.card ≤ 3 ^ n ∧ (∀ c ∈ S, c ∈ Set.Icc (-1 : ℝ) 1) ∧
      Set.Icc (-1 : ℝ) 1 ⊆ ⋃ c ∈ S, Metric.closedBall c ((3⁻¹ : ℝ) ^ n) := by
  classical
  induction n with
  | zero =>
    refine ⟨{0}, by simp, by simp, fun x hx ↦ ?_⟩
    simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, pow_zero, Metric.mem_closedBall,
      Real.dist_eq, sub_zero]
    exact abs_le.mpr hx
  | succ n ih =>
    obtain ⟨S, hcard, hmem, hcov⟩ := ih
    let f₁ : ℝ → ℝ := fun c ↦ (c - 2) / 3
    let f₂ : ℝ → ℝ := fun c ↦ c / 3
    let f₃ : ℝ → ℝ := fun c ↦ (c + 2) / 3
    let S' : Finset ℝ := S.image f₁ ∪ S.image f₂ ∪ S.image f₃
    have hcard' : S'.card ≤ 3 ^ (n + 1) := by
      calc
        S'.card ≤ (S.image f₁ ∪ S.image f₂).card + (S.image f₃).card := Finset.card_union_le _ _
        _ ≤ (S.image f₁).card + (S.image f₂).card + (S.image f₃).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ S.card + S.card + S.card :=
          Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
            Finset.card_image_le
        _ ≤ 3 ^ n + 3 ^ n + 3 ^ n :=
          Nat.add_le_add (Nat.add_le_add hcard hcard) hcard
        _ = 3 ^ (n + 1) := by ring
    have hmem' : ∀ c' ∈ S', c' ∈ Set.Icc (-1 : ℝ) 1 := by
      intro c' hc'
      simp only [S', Finset.mem_union, Finset.mem_image] at hc'
      rcases hc' with (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩ <;>
        have hcI := hmem c hc <;> constructor <;> dsimp [f₁, f₂, f₃] <;>
          linarith [hcI.1, hcI.2]
    refine ⟨S', hcard', hmem', fun x hx ↦ ?_⟩
    rw [Set.mem_iUnion₂]
    by_cases hx1 : x < -1 / 3
    · have hy : 3 * x + 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
      obtain ⟨c, hcS, hc_dist⟩ := Set.mem_iUnion₂.mp (hcov hy)
      rw [Metric.mem_closedBall, Real.dist_eq] at hc_dist
      refine ⟨f₁ c,
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hcS)), ?_⟩
      rw [Metric.mem_closedBall, Real.dist_eq, pow_succ]
      have heq : |x - f₁ c| = |3 * x + 2 - c| * 3⁻¹ := by
        dsimp [f₁]
        rw [show x - (c - 2) / 3 = (3 * x + 2 - c) * 3⁻¹ by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹)]
      rw [heq]
      exact mul_le_mul_of_nonneg_right hc_dist (by norm_num)
    · by_cases hx2 : x ≤ 1 / 3
      · have hy : 3 * x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
        obtain ⟨c, hcS, hc_dist⟩ := Set.mem_iUnion₂.mp (hcov hy)
        rw [Metric.mem_closedBall, Real.dist_eq] at hc_dist
        refine ⟨f₂ c,
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hcS)), ?_⟩
        rw [Metric.mem_closedBall, Real.dist_eq, pow_succ]
        have heq : |x - f₂ c| = |3 * x - c| * 3⁻¹ := by
          dsimp [f₂]
          rw [show x - c / 3 = (3 * x - c) * 3⁻¹ by ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹)]
        rw [heq]
        exact mul_le_mul_of_nonneg_right hc_dist (by norm_num)
      · have hy : 3 * x - 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
        obtain ⟨c, hcS, hc_dist⟩ := Set.mem_iUnion₂.mp (hcov hy)
        rw [Metric.mem_closedBall, Real.dist_eq] at hc_dist
        refine ⟨f₃ c, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hcS), ?_⟩
        rw [Metric.mem_closedBall, Real.dist_eq, pow_succ]
        have heq : |x - f₃ c| = |3 * x - 2 - c| * 3⁻¹ := by
          dsimp [f₃]
          rw [show x - (c + 2) / 3 = (3 * x - 2 - c) * 3⁻¹ by ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹)]
        rw [heq]
        exact mul_le_mul_of_nonneg_right hc_dist (by norm_num)

private lemma exists_finset_cover_preCantorSet (n : ℕ) :
    ∃ T : Finset ℝ, T.card ≤ 2 ^ n ∧ (∀ c ∈ T, c ∈ Set.Icc (0 : ℝ) 1) ∧
      preCantorSet n ⊆ ⋃ c ∈ T, Metric.closedBall c ((3⁻¹ : ℝ) ^ n) := by
  classical
  induction n with
  | zero =>
    refine ⟨{0}, by simp, by simp, fun x hx ↦ ?_⟩
    rw [preCantorSet_zero] at hx
    simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, pow_zero, Metric.mem_closedBall,
      Real.dist_eq, sub_zero]
    exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  | succ n ih =>
    obtain ⟨T, hcard, hmem, hcov⟩ := ih
    let g₁ : ℝ → ℝ := fun c ↦ c / 3
    let g₂ : ℝ → ℝ := fun c ↦ (2 + c) / 3
    let T' : Finset ℝ := T.image g₁ ∪ T.image g₂
    have hcard' : T'.card ≤ 2 ^ (n + 1) := by
      calc
        T'.card ≤ (T.image g₁).card + (T.image g₂).card := Finset.card_union_le _ _
        _ ≤ T.card + T.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add hcard hcard
        _ = 2 ^ (n + 1) := by ring
    have hmem' : ∀ c' ∈ T', c' ∈ Set.Icc (0 : ℝ) 1 := by
      intro c' hc'
      simp only [T', Finset.mem_union, Finset.mem_image] at hc'
      rcases hc' with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ <;>
        have hcI := hmem c hc <;> constructor <;> dsimp [g₁, g₂] <;>
          linarith [hcI.1, hcI.2]
    refine ⟨T', hcard', hmem', fun y hy ↦ ?_⟩
    rw [Set.mem_iUnion₂]
    rw [preCantorSet_succ] at hy
    rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · obtain ⟨c, hcT, hc_dist⟩ := Set.mem_iUnion₂.mp (hcov hx)
      rw [Metric.mem_closedBall, Real.dist_eq] at hc_dist
      refine ⟨g₁ c, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hcT), ?_⟩
      rw [Metric.mem_closedBall, Real.dist_eq, pow_succ]
      have heq : |x / 3 - g₁ c| = |x - c| * 3⁻¹ := by
        dsimp [g₁]
        rw [show x / 3 - c / 3 = (x - c) * 3⁻¹ by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹)]
      rw [heq]
      exact mul_le_mul_of_nonneg_right hc_dist (by norm_num)
    · obtain ⟨c, hcT, hc_dist⟩ := Set.mem_iUnion₂.mp (hcov hx)
      rw [Metric.mem_closedBall, Real.dist_eq] at hc_dist
      refine ⟨g₂ c, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hcT), ?_⟩
      rw [Metric.mem_closedBall, Real.dist_eq, pow_succ]
      have heq : |(2 + x) / 3 - g₂ c| = |x - c| * 3⁻¹ := by
        dsimp [g₂]
        rw [show (2 + x) / 3 - (2 + c) / 3 = (x - c) * 3⁻¹ by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹)]
      rw [heq]
      exact mul_le_mul_of_nonneg_right hc_dist (by norm_num)

private lemma exists_finset_cover_closedBall_prod_preCantorSet (m n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Finset ((Fin m → ℝ) × ℝ),
      P.card ≤ 2 ^ n * 3 ^ (n * m) ∧
      (∀ p ∈ P, p ∈ Metric.closedBall (0 : (Fin m → ℝ) × ℝ) δ) ∧
      Metric.closedBall (0 : Fin m → ℝ) δ ×ˢ ((δ • ·) '' preCantorSet n) ⊆
        ⋃ p ∈ P, Metric.closedBall p (δ * (3⁻¹ : ℝ) ^ n) := by
  classical
  obtain ⟨S, hScard, hSmem, hScov⟩ := exists_finset_cover_Icc_neg_one_one n
  obtain ⟨T, hTcard, hTmem, hTcov⟩ := exists_finset_cover_preCantorSet n
  let Sδ : Finset ℝ := S.image (δ * ·)
  let Tδ : Finset ℝ := T.image (δ * ·)
  let Sm : Finset (Fin m → ℝ) := Fintype.piFinset fun _ : Fin m ↦ Sδ
  let P : Finset ((Fin m → ℝ) × ℝ) := Sm ×ˢ Tδ
  have hSδ_card : Sδ.card ≤ 3 ^ n := Finset.card_image_le.trans hScard
  have hTδ_card : Tδ.card ≤ 2 ^ n := Finset.card_image_le.trans hTcard
  have hSm_card : Sm.card ≤ 3 ^ (n * m) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_left hSδ_card m
  have hP_card : P.card ≤ 2 ^ n * 3 ^ (n * m) := by
    rw [Finset.card_product, mul_comm]
    exact Nat.mul_le_mul hTδ_card hSm_card
  have hP_mem : ∀ p ∈ P, p ∈ Metric.closedBall (0 : (Fin m → ℝ) × ℝ) δ := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg hδ.le).mpr fun i ↦ ?_, ?_⟩
    · obtain ⟨c, hcS, hci⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hp1 i)
      rw [← hci, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le (abs_le.mpr (hSmem c hcS))
    · obtain ⟨c, hcT, hct⟩ := Finset.mem_image.mp hp2
      have hcI := hTmem c hcT
      rw [← hct, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le (abs_le.mpr ⟨by linarith [hcI.1], hcI.2⟩)
  refine ⟨P, hP_card, hP_mem, ?_⟩
  rintro ⟨v, t⟩ ⟨hv, ⟨x, hx, rfl⟩⟩
  rw [Set.mem_iUnion₂]
  have hr_nonneg : 0 ≤ δ * (3⁻¹ : ℝ) ^ n := by positivity
  have hv_coord : ∀ i : Fin m, ∃ c ∈ Sδ, |v i - c| ≤ δ * (3⁻¹ : ℝ) ^ n := by
    intro i
    have hvi_le : |v i| ≤ δ := by
      have h1 : ‖v i‖ ≤ ‖v‖ := norm_le_pi_norm v i
      have h2 : ‖v‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
      simpa [Real.norm_eq_abs] using h1.trans h2
    have hvi_div : v i / δ ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, div_le_iff₀ hδ, le_div_iff₀ hδ]
      have hbounds := abs_le.mp hvi_le
      exact ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩
    obtain ⟨c₀, hc₀S, hc₀_dist⟩ := Set.mem_iUnion₂.mp (hScov hvi_div)
    rw [Metric.mem_closedBall, Real.dist_eq] at hc₀_dist
    refine ⟨δ * c₀, Finset.mem_image_of_mem _ hc₀S, ?_⟩
    have heq : |v i - δ * c₀| = δ * |v i / δ - c₀| := by
      have hsub : v i - δ * c₀ = δ * (v i / δ - c₀) := by
        rw [mul_sub, mul_div_cancel₀ _ hδ.ne']
      rw [hsub, abs_mul, abs_of_pos hδ]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hc₀_dist hδ.le
  choose c hc_mem hc_dist using hv_coord
  obtain ⟨cₜ, hcₜT, hcₜ_dist⟩ := Set.mem_iUnion₂.mp (hTcov hx)
  rw [Metric.mem_closedBall, Real.dist_eq] at hcₜ_dist
  refine ⟨(c, δ * cₜ),
    Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr hc_mem, Finset.mem_image_of_mem _ hcₜT⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg hr_nonneg).mpr fun i ↦ ?_, ?_⟩
  · simpa [Real.norm_eq_abs] using hc_dist i
  · change ‖δ • x - δ * cₜ‖ ≤ δ * (3⁻¹ : ℝ) ^ n
    rw [smul_eq_mul, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left hcₜ_dist hδ.le

end SupNormCovering

/-! ### Positive-dimensional boundaryless Lie group construction -/

namespace LieGroup

section SplitExpChart

variable {E M H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  [Group H] [TopologicalSpace H] [T2Space H] [ChartedSpace M H] [LieGroup I ∞ H]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private noncomputable def expSplitMap {m : ℕ}
    (eP : ((Fin m → ℝ) × ℝ) ≃L[ℝ] LeftInvariantDerivation I H)
    (p : (Fin m → ℝ) × ℝ) : H :=
  lieExp (eP (p.1, 0)) * lieExp (p.2 • eP (0, 1))

private lemma expSplitMap_zero {m : ℕ}
    (eP : ((Fin m → ℝ) × ℝ) ≃L[ℝ] LeftInvariantDerivation I H) :
    expSplitMap eP 0 = 1 := by
  have h0 : eP (0, 0) = 0 := by rw [Prod.mk_zero_zero, map_zero]
  simp [expSplitMap, h0]

private lemma expSplitMap_mul_zero_inv {m : ℕ}
    (eP : ((Fin m → ℝ) × ℝ) ≃L[ℝ] LeftInvariantDerivation I H)
    (v : Fin m → ℝ) (t s : ℝ) :
    expSplitMap eP (v, t) * (expSplitMap eP (0, s))⁻¹ = expSplitMap eP (v, t - s) := by
  have h0 : eP (0, 0) = 0 := by rw [Prod.mk_zero_zero, map_zero]
  have h0s : expSplitMap eP (0, s) = lieExp (s • eP (0, 1)) := by
    simp [expSplitMap, h0]
  rw [h0s, ← lieExp_neg, ← neg_smul, expSplitMap, mul_assoc, ← lieExp_add_smul, ← sub_eq_add_neg,
    expSplitMap]

private lemma contMDiff_expSplitMap {m : ℕ}
    (eP : ((Fin m → ℝ) × ℝ) ≃L[ℝ] LeftInvariantDerivation I H) :
    ContMDiff 𝓘(ℝ, (Fin m → ℝ) × ℝ) I ∞ (expSplitMap eP) := by
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation I H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hexp := contMDiff_lieExp (I := I) (G := H)
  let L₁ : ((Fin m → ℝ) × ℝ) →L[ℝ] LeftInvariantDerivation I H :=
    eP.toContinuousLinearMap.comp
      ((ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ).comp
        (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ))
  have h1 : ContMDiff 𝓘(ℝ, (Fin m → ℝ) × ℝ) 𝓘(ℝ, LeftInvariantDerivation I H) ∞
      (fun p : (Fin m → ℝ) × ℝ ↦ eP (p.1, 0)) :=
    L₁.contDiff.contMDiff
  have h2 : ContMDiff 𝓘(ℝ, (Fin m → ℝ) × ℝ) 𝓘(ℝ, LeftInvariantDerivation I H) ∞
      (fun p : (Fin m → ℝ) × ℝ ↦ p.2 • eP (0, 1)) :=
    (contDiff_snd.smul contDiff_const).contMDiff
  exact (hexp.comp h1).mul (hexp.comp h2)

private lemma hasFDerivAt_extChartAt_expSplitMap_zero {m : ℕ}
    (eP : ((Fin m → ℝ) × ℝ) ≃L[ℝ] LeftInvariantDerivation I H) :
    HasFDerivAt
      (fun p : (Fin m → ℝ) × ℝ ↦ extChartAt I (1 : H) (expSplitMap eP p))
      (eP.trans
        (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
          (I := I) (G := H)).toContinuousLinearEquiv).toContinuousLinearMap 0 := by
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation I H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let F : (Fin m → ℝ) × ℝ → E := fun p ↦ extChartAt I (1 : H) (expSplitMap eP p)
  have hsrc : expSplitMap eP 0 ∈ (chartAt M (1 : H)).source := by
    rw [expSplitMap_zero]
    exact mem_chart_source M (1 : H)
  have hF_diff : DifferentiableAt ℝ F 0 := by
    have hcoord := (contMDiffAt_iff_target_of_mem_source
      (f := expSplitMap eP) (y := (1 : H)) hsrc).mp (contMDiff_expSplitMap eP).contMDiffAt
    rw [contMDiffAt_iff_contDiffAt] at hcoord
    exact hcoord.2.differentiableAt (by simp)
  refine hF_diff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  have hscale : HasDerivAt (fun s : ℝ ↦ s • p) p 0 := by
    simpa using (hasDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const p
  have hline : HasDerivAt (fun s : ℝ ↦ F (s • p)) (fderiv ℝ F 0 p) 0 :=
    hF_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hscale (by simp)
  let T := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := H)
    BoundarylessManifold.isInteriorPoint
  let Xv : GroupLieAlgebra I H := T (eP (p.1, 0))
  let Xt : GroupLieAlgebra I H := T (p.2 • eP (0, 1))
  have hcurve := hasFDerivAt_extChartAt_mulInvariantExp_smul_mul_mulInvariantExp_smul_zero
    (I := I) (G := H) Xv Xt
  have hfun : (fun s : ℝ ↦ extChartAt I (1 : H)
      (mulInvariantExp (I := I) (G := H) (s • Xv) *
        mulInvariantExp (I := I) (G := H) (s • Xt))) = fun s : ℝ ↦ F (s • p) := by
    ext s
    dsimp only [F, expSplitMap]
    have h1 : eP ((s • p).1, 0) = s • eP (p.1, 0) := by
      have hp1 : ((s • p).1, (0 : ℝ)) = s • (p.1, (0 : ℝ)) := by ext <;> simp
      rw [hp1, map_smul]
    have h2 : (s • p).2 • eP (0, 1) = s • (p.2 • eP (0, 1)) := by
      rw [Prod.smul_snd, smul_eq_mul, mul_smul]
    rw [h1, h2, lieExp_eq_mulInvariantExp, lieExp_eq_mulInvariantExp, map_smul, map_smul]
  have hcurve' : HasDerivAt (fun s : ℝ ↦ F (s • p)) ((show E from Xv) + (show E from Xt)) 0 := by
    have hd := hcurve.hasDerivAt
    rw [hfun, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] at hd
    exact hd
  have heq := hline.unique hcurve'
  have hp_decomp : eP (p.1, 0) + p.2 • eP (0, 1) = eP p := by
    rw [← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [heq]
  dsimp only [Xv, Xt, T]
  rw [← leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply,
    ← leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply, ← map_add, hp_decomp]
  rfl

private lemma exists_localSplitChart {m : ℕ}
    (eP : ((Fin m → ℝ) × ℝ) ≃L[ℝ] LeftInvariantDerivation I H) :
    ∃ (V_src : Set ((Fin m → ℝ) × ℝ)) (Θ_inv : H → (Fin m → ℝ) × ℝ),
      IsOpen V_src ∧
      (0 : (Fin m → ℝ) × ℝ) ∈ V_src ∧
      (∀ S ⊆ V_src, IsOpen S → IsOpen (expSplitMap eP '' S)) ∧
      (∀ p ∈ V_src, Θ_inv (expSplitMap eP p) = p) ∧
      (∀ y ∈ expSplitMap eP '' V_src, expSplitMap eP (Θ_inv y) = y) ∧
      ContMDiffOn I 𝓘(ℝ, (Fin m → ℝ) × ℝ) ∞ Θ_inv (expSplitMap eP '' V_src) := by
  let P := (Fin m → ℝ) × ℝ
  let ePE : P ≃L[ℝ] E :=
    eP.trans
      (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
        (I := I) (G := H)).toContinuousLinearEquiv
  let c1 : H → E := extChartAt I (1 : H)
  let Θ : P → H := expSplitMap eP
  let F₀ : P → P := fun p ↦ ePE.symm (c1 (Θ p))
  let U₀ : Set P := Θ ⁻¹' (chartAt M (1 : H)).source
  have hU₀_open : IsOpen U₀ :=
    (chartAt M (1 : H)).open_source.preimage (contMDiff_expSplitMap eP).continuous
  have h0_U₀ : (0 : P) ∈ U₀ := by
    change expSplitMap eP 0 ∈ (chartAt M (1 : H)).source
    rw [expSplitMap_zero]
    exact mem_chart_source M (1 : H)
  have hF₀_cd : ∀ p ∈ U₀, ContDiffAt ℝ ∞ F₀ p := fun p hp ↦ by
    have hcoord := (contMDiffAt_iff_target_of_mem_source (f := Θ) (y := (1 : H)) hp).mp
      (contMDiff_expSplitMap eP).contMDiffAt
    have hc1_cd : ContDiffAt ℝ ∞ (fun q ↦ c1 (Θ q)) p := contMDiffAt_iff_contDiffAt.mp hcoord.2
    exact ePE.symm.contDiff.contDiffAt.comp p hc1_cd
  have hF₀_deriv0 : HasFDerivAt F₀
      ((ContinuousLinearEquiv.refl ℝ P : P ≃L[ℝ] P) : P →L[ℝ] P) 0 := by
    have hcomp := ePE.symm.hasFDerivAt.comp (0 : P) (hasFDerivAt_extChartAt_expSplitMap_zero eP)
    exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun p ↦ by simp [ePE])
  let eF : OpenPartialHomeomorph P P :=
    (hF₀_cd 0 h0_U₀).toOpenPartialHomeomorph F₀ hF₀_deriv0 (by simp)
  have h0_eF : (0 : P) ∈ eF.source :=
    (hF₀_cd 0 h0_U₀).mem_toOpenPartialHomeomorph_source hF₀_deriv0 (by simp)
  have hF₀_cdOn : ContDiffOn ℝ ∞ F₀ U₀ := fun p hp ↦ (hF₀_cd p hp).contDiffWithinAt
  have hF₀_fderiv_cd : ContDiffOn ℝ ∞ (fderiv ℝ F₀) U₀ :=
    hF₀_cdOn.fderiv_of_isOpen hU₀_open (by simp)
  have hF₀_fderiv_cont : ContinuousOn (fderiv ℝ F₀) U₀ := hF₀_fderiv_cd.continuousOn
  have hinv_nhds : Set.range ((↑) : (P ≃L[ℝ] P) → P →L[ℝ] P) ∈
      𝓝 ((ContinuousLinearEquiv.refl ℝ P : P ≃L[ℝ] P) : P →L[ℝ] P) :=
    (ContinuousLinearEquiv.refl ℝ P).nhds
  have hpre_inv : fderiv ℝ F₀ ⁻¹' Set.range ((↑) : (P ≃L[ℝ] P) → P →L[ℝ] P) ∈ 𝓝 (0 : P) := by
    have hcat : ContinuousAt (fderiv ℝ F₀) 0 :=
      hF₀_fderiv_cont.continuousAt (hU₀_open.mem_nhds h0_U₀)
    rw [← hF₀_deriv0.fderiv] at hinv_nhds
    exact hcat.preimage_mem_nhds hinv_nhds
  obtain ⟨U_inv, hU_inv_sub, hU_inv_open, h0_U_inv⟩ := mem_nhds_iff.mp hpre_inv
  let V_src : Set P := U₀ ∩ eF.source ∩ U_inv
  have hV_open : IsOpen V_src := (hU₀_open.inter eF.open_source).inter hU_inv_open
  have h0_V : (0 : P) ∈ V_src := ⟨⟨h0_U₀, h0_eF⟩, h0_U_inv⟩
  let Θ_inv : H → P := fun y ↦ eF.symm (ePE.symm (c1 y))
  have himage_eq : ∀ S ⊆ V_src,
      Θ '' S = (extChartAt I (1 : H)).source ∩ (fun y ↦ ePE.symm (c1 y)) ⁻¹' (eF '' S) := by
    intro S hSV
    ext y
    constructor
    · rintro ⟨p, hpS, rfl⟩
      have hpV : p ∈ V_src := hSV hpS
      exact ⟨(extChartAt_source I (1 : H)).symm ▸ hpV.1.1, ⟨p, hpS, rfl⟩⟩
    · rintro ⟨hy_src, ⟨p, hpS, hpy⟩⟩
      have hpV : p ∈ V_src := hSV hpS
      refine ⟨p, hpS, ?_⟩
      have hp_ext : Θ p ∈ (extChartAt I (1 : H)).source :=
        (extChartAt_source I (1 : H)).symm ▸ hpV.1.1
      have hc1_eq : c1 (Θ p) = c1 y := ePE.symm.injective (by simpa [F₀, eF] using hpy)
      exact (extChartAt I (1 : H)).injOn hp_ext hy_src hc1_eq
  have hopen_img : ∀ S ⊆ V_src, IsOpen S → IsOpen (Θ '' S) := by
    intro S hSV hSo
    rw [himage_eq S hSV]
    have heF_img_open : IsOpen (eF '' S) := by
      have hsub_src : S ⊆ eF.source := fun p hp ↦ (hSV hp).1.2
      rw [eF.image_eq_target_inter_inv_preimage hsub_src]
      exact eF.isOpen_inter_preimage_symm hSo
    have hcontOn : ContinuousOn (fun y : H ↦ ePE.symm (c1 y)) (extChartAt I (1 : H)).source :=
      ePE.symm.continuous.comp_continuousOn (continuousOn_extChartAt (1 : H))
    exact hcontOn.isOpen_inter_preimage (isOpen_extChartAt_source (1 : H)) heF_img_open
  have hleft : ∀ p ∈ V_src, Θ_inv (Θ p) = p := fun p hp ↦ eF.left_inv hp.1.2
  have hright : ∀ y ∈ Θ '' V_src, Θ (Θ_inv y) = y := by
    rintro y ⟨p, hp, rfl⟩
    rw [hleft p hp]
  have hcontMDiff : ContMDiffOn I 𝓘(ℝ, P) ∞ Θ_inv (Θ '' V_src) := by
    rintro y ⟨p, hpV, rfl⟩
    have hpy_tgt : F₀ p ∈ eF.target := eF.map_source hpV.1.2
    have heF_symm_p : eF.symm (F₀ p) = p := eF.left_inv hpV.1.2
    obtain ⟨eL, heL⟩ := hU_inv_sub hpV.2
    have hF₀_deriv_p : HasFDerivAt F₀ (eL : P →L[ℝ] P) (eF.symm (F₀ p)) := by
      rw [heF_symm_p, heL]
      exact ((hF₀_cd p hpV.1.1).differentiableAt (by simp)).hasFDerivAt
    have hF₀_cd_p : ContDiffAt ℝ ∞ F₀ (eF.symm (F₀ p)) := by
      rw [heF_symm_p]
      exact hF₀_cd p hpV.1.1
    have hsymm_cd : ContDiffAt ℝ ∞ eF.symm (F₀ p) :=
      eF.contDiffAt_symm hpy_tgt hF₀_deriv_p hF₀_cd_p
    have hc1_md : ContMDiffAt I 𝓘(ℝ, P) ∞ (fun z ↦ ePE.symm (c1 z)) (Θ p) :=
      ePE.symm.contDiff.contMDiff.contMDiffAt.comp (Θ p) (contMDiffAt_extChartAt' hpV.1.1)
    exact (hsymm_cd.contMDiffAt.comp (Θ p) hc1_md).contMDiffWithinAt
  exact ⟨V_src, Θ_inv, hV_open, h0_V, hopen_img, hleft, hright, hcontMDiff⟩

private lemma exists_relCoord_mvt_bounds {m : ℕ}
    {eP : ((Fin m → ℝ) × ℝ) ≃L[ℝ] LeftInvariantDerivation I H}
    {V_src : Set ((Fin m → ℝ) × ℝ)} {Θ_inv : H → (Fin m → ℝ) × ℝ}
    (hV_open : IsOpen V_src) (h0_V : (0 : (Fin m → ℝ) × ℝ) ∈ V_src)
    (hopen_img : ∀ S ⊆ V_src, IsOpen S → IsOpen (expSplitMap eP '' S))
    (hleft : ∀ p ∈ V_src, Θ_inv (expSplitMap eP p) = p)
    (hcontMDiff : ContMDiffOn I 𝓘(ℝ, (Fin m → ℝ) × ℝ) ∞ Θ_inv (expSplitMap eP '' V_src)) :
    ∃ (η₀ η : ℝ), 0 < η₀ ∧ 0 < η ∧ η ≤ η₀ ∧
      Metric.closedBall (0 : (Fin m → ℝ) × ℝ) (2 * η₀) ⊆ V_src ∧
      (∀ a ∈ Metric.closedBall (0 : (Fin m → ℝ) × ℝ) (2 * η₀),
        ∀ b ∈ Metric.closedBall (0 : (Fin m → ℝ) × ℝ) (2 * η₀),
          (expSplitMap eP a)⁻¹ * expSplitMap eP b ∈ expSplitMap eP '' V_src ∧
          (1 / 2 : ℝ) * ‖b - a‖ ≤ ‖Θ_inv ((expSplitMap eP a)⁻¹ * expSplitMap eP b)‖ ∧
          ‖Θ_inv ((expSplitMap eP a)⁻¹ * expSplitMap eP b)‖ ≤ (3 / 2 : ℝ) * ‖b - a‖) ∧
      (∀ a ∈ Metric.closedBall (0 : (Fin m → ℝ) × ℝ) η,
        ∀ u ∈ Metric.closedBall (0 : (Fin m → ℝ) × ℝ) η,
          expSplitMap eP a * expSplitMap eP u ∈
            expSplitMap eP '' Metric.closedBall (0 : (Fin m → ℝ) × ℝ) (2 * η₀)) := by
  let P := (Fin m → ℝ) × ℝ
  let Θ : P → H := expSplitMap eP
  have hΘ_md : ContMDiff 𝓘(ℝ, P) I ∞ Θ := contMDiff_expSplitMap eP
  have hrel_md : ContMDiff 𝓘(ℝ, P × P) I ∞ (fun q : P × P ↦ (Θ q.1)⁻¹ * Θ q.2) :=
    ((hΘ_md.comp contDiff_fst.contMDiff).inv).mul (hΘ_md.comp contDiff_snd.contMDiff)
  have hV_img_open : IsOpen (Θ '' V_src) := hopen_img V_src Subset.rfl hV_open
  have h1_V_img : (1 : H) ∈ Θ '' V_src := ⟨0, h0_V, expSplitMap_zero eP⟩
  let Ω : Set (P × P) := (fun q : P × P ↦ (Θ q.1)⁻¹ * Θ q.2) ⁻¹' (Θ '' V_src)
  have hΩ_open : IsOpen Ω := hV_img_open.preimage hrel_md.continuous
  have h00_Ω : ((0 : P), (0 : P)) ∈ Ω := by
    change (Θ 0)⁻¹ * Θ 0 ∈ Θ '' V_src
    simpa [Θ, expSplitMap_zero] using h1_V_img
  let N : P × P → P := fun q ↦ Θ_inv ((Θ q.1)⁻¹ * Θ q.2)
  have hN_cdOn : ContDiffOn ℝ ∞ N Ω :=
    contMDiffOn_iff_contDiffOn.mp (hcontMDiff.comp hrel_md.contMDiffOn fun _ hq ↦ hq)
  let D₂N : P × P → P →L[ℝ] P := fun q ↦ (fderiv ℝ N q).comp (ContinuousLinearMap.inr ℝ P P)
  have hD₂N_cont : ContinuousOn D₂N Ω := by
    have hf : ContDiffOn ℝ ∞ (fderiv ℝ N) Ω := hN_cdOn.fderiv_of_isOpen hΩ_open (by simp)
    have hclm : Continuous (fun A : P × P →L[ℝ] P ↦ A.comp (ContinuousLinearMap.inr ℝ P P)) :=
      ((ContinuousLinearMap.compL ℝ P (P × P) P).flip (ContinuousLinearMap.inr ℝ P P)).continuous
    exact hclm.comp_continuousOn hf.continuousOn
  have hD₂N_zero : D₂N (0, 0) = ContinuousLinearMap.id ℝ P := by
    have hdiff00 : DifferentiableAt ℝ N (0, 0) :=
      (hN_cdOn.contDiffAt (hΩ_open.mem_nhds h00_Ω)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun b : P ↦ N (0, b)) (D₂N (0, 0)) 0 := by
      simpa [D₂N, ContinuousLinearMap.inr, Function.comp_def] using
        hdiff00.hasFDerivAt.comp (0 : P)
          ((hasFDerivAt_const (0 : P) (0 : P)).prodMk (hasFDerivAt_id (0 : P)))
    have hev : (fun b : P ↦ N (0, b)) =ᶠ[𝓝 (0 : P)] id := by
      filter_upwards [hV_open.mem_nhds h0_V] with b hb
      simp [N, Θ, expSplitMap_zero, hleft b hb]
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id (0 : P))
  have hnorm_nhds : {q : P × P | ‖D₂N q - ContinuousLinearMap.id ℝ P‖ ≤ 1 / 2} ∈
      𝓝 ((0 : P), (0 : P)) := by
    have hcat : ContinuousAt (fun q ↦ ‖D₂N q - ContinuousLinearMap.id ℝ P‖) (0, 0) :=
      ((hD₂N_cont.continuousAt (hΩ_open.mem_nhds h00_Ω)).sub continuousAt_const).norm
    exact hcat.preimage_mem_nhds (Iic_mem_nhds (by simp [hD₂N_zero]))
  have hcomb : ∀ᶠ q : P × P in 𝓝 ((0 : P), (0 : P)),
      q ∈ Ω ∧ q.1 ∈ V_src ∧ q.2 ∈ V_src ∧
        ‖D₂N q - ContinuousLinearMap.id ℝ P‖ ≤ 1 / 2 := by
    filter_upwards [hΩ_open.mem_nhds h00_Ω,
      prod_mem_nhds (hV_open.mem_nhds h0_V) (hV_open.mem_nhds h0_V),
      hnorm_nhds] with q hq1 hq2 hq3
    exact ⟨hq1, hq2.1, hq2.2, hq3⟩
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.eventually_nhds_iff_ball.mp hcomb
  let η₀ : ℝ := r₀ / 3
  have hη₀_pos : 0 < η₀ := by positivity
  have h2η₀_lt : 2 * η₀ < r₀ := by dsimp [η₀]; linarith
  have hball_sub : ∀ a ∈ Metric.closedBall (0 : P) (2 * η₀),
      ∀ b ∈ Metric.closedBall (0 : P) (2 * η₀), (a, b) ∈ Metric.ball ((0 : P), (0 : P)) r₀ := by
    intro a ha b hb
    rw [Metric.mem_closedBall, dist_zero_right] at ha hb
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [dist_zero_right] using lt_of_le_of_lt ha h2η₀_lt,
      by simpa [dist_zero_right] using lt_of_le_of_lt hb h2η₀_lt⟩
  have hV_sub : Metric.closedBall (0 : P) (2 * η₀) ⊆ V_src := fun a ha ↦
    (hr₀_ball (a, a) (hball_sub a ha a ha)).2.1
  have hmvt : ∀ a ∈ Metric.closedBall (0 : P) (2 * η₀),
      ∀ b ∈ Metric.closedBall (0 : P) (2 * η₀),
        (Θ a)⁻¹ * Θ b ∈ Θ '' V_src ∧
        (1 / 2 : ℝ) * ‖b - a‖ ≤ ‖N (a, b)‖ ∧ ‖N (a, b)‖ ≤ (3 / 2 : ℝ) * ‖b - a‖ := by
    intro a ha b hb
    have hab_Ω : (a, b) ∈ Ω := (hr₀_ball (a, b) (hball_sub a ha b hb)).1
    let g : P → P := fun x ↦ N (a, x) - (x - a)
    have hg_deriv : ∀ x ∈ Metric.closedBall (0 : P) (2 * η₀),
        HasFDerivAt g (D₂N (a, x) - ContinuousLinearMap.id ℝ P) x := by
      intro x hx
      have hax_Ω : (a, x) ∈ Ω := (hr₀_ball (a, x) (hball_sub a ha x hx)).1
      have hdiff_ax : DifferentiableAt ℝ N (a, x) :=
        (hN_cdOn.contDiffAt (hΩ_open.mem_nhds hax_Ω)).differentiableAt (by simp)
      have hN_part : HasFDerivAt (fun y : P ↦ N (a, y)) (D₂N (a, x)) x := by
        simpa [D₂N, ContinuousLinearMap.inr, Function.comp_def] using
          hdiff_ax.hasFDerivAt.comp x ((hasFDerivAt_const a x).prodMk (hasFDerivAt_id x))
      exact hN_part.sub ((hasFDerivAt_id x).sub_const a)
    have hg_diff : ∀ x ∈ Metric.closedBall (0 : P) (2 * η₀), DifferentiableAt ℝ g x :=
      fun x hx ↦ (hg_deriv x hx).differentiableAt
    have hg_bound : ∀ x ∈ Metric.closedBall (0 : P) (2 * η₀), ‖fderiv ℝ g x‖ ≤ 1 / 2 := by
      intro x hx
      rw [(hg_deriv x hx).fderiv]
      exact (hr₀_ball (a, x) (hball_sub a ha x hx)).2.2.2
    have hga : g a = 0 := by
      dsimp only [g, N, Θ]
      rw [inv_mul_cancel, ← expSplitMap_zero eP, hleft 0 h0_V, sub_self, sub_zero]
    have hg_est : ‖N (a, b) - (b - a)‖ ≤ (1 / 2 : ℝ) * ‖b - a‖ := by
      have hm := (convex_closedBall (0 : P) (2 * η₀)).norm_image_sub_le_of_norm_fderiv_le
        hg_diff hg_bound ha hb
      simpa [g, hga] using hm
    have hup : ‖N (a, b)‖ ≤ (3 / 2 : ℝ) * ‖b - a‖ := by
      calc
        ‖N (a, b)‖ = ‖(b - a) + (N (a, b) - (b - a))‖ := by abel_nf
        _ ≤ ‖b - a‖ + ‖N (a, b) - (b - a)‖ := norm_add_le _ _
        _ ≤ ‖b - a‖ + (1 / 2 : ℝ) * ‖b - a‖ := by gcongr
        _ = (3 / 2 : ℝ) * ‖b - a‖ := by ring
    have hlow : (1 / 2 : ℝ) * ‖b - a‖ ≤ ‖N (a, b)‖ := by
      have hrev : ‖b - a‖ - ‖N (a, b)‖ ≤ ‖N (a, b) - (b - a)‖ :=
        (norm_sub_norm_le (b - a) (N (a, b))).trans_eq (norm_sub_rev _ _)
      linarith
    exact ⟨hab_Ω, hlow, hup⟩
  have hB2_open : IsOpen (Θ '' Metric.ball (0 : P) (2 * η₀)) :=
    hopen_img _ (Metric.ball_subset_closedBall.trans hV_sub) Metric.isOpen_ball
  have h1_B2 : (1 : H) ∈ Θ '' Metric.ball (0 : P) (2 * η₀) :=
    ⟨0, Metric.mem_ball_self (by positivity), expSplitMap_zero eP⟩
  have hmul_cont : Continuous (fun q : P × P ↦ Θ q.1 * Θ q.2) :=
    ((hΘ_md.comp contDiff_fst.contMDiff).mul (hΘ_md.comp contDiff_snd.contMDiff)).continuous
  have hmul_nhds : (fun q : P × P ↦ Θ q.1 * Θ q.2) ⁻¹' (Θ '' Metric.ball (0 : P) (2 * η₀)) ∈
      𝓝 ((0 : P), (0 : P)) :=
    hmul_cont.continuousAt.preimage_mem_nhds
      (hB2_open.mem_nhds (by simpa [Θ, expSplitMap_zero] using h1_B2))
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.eventually_nhds_iff_ball.mp hmul_nhds
  let η : ℝ := min η₀ (r₁ / 2)
  have hη_pos : 0 < η := lt_min hη₀_pos (half_pos hr₁_pos)
  have hη_le : η ≤ η₀ := min_le_left _ _
  have hη_lt_r₁ : η < r₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁_pos)
  have hmul_sub : ∀ a ∈ Metric.closedBall (0 : P) η, ∀ u ∈ Metric.closedBall (0 : P) η,
      Θ a * Θ u ∈ Θ '' Metric.closedBall (0 : P) (2 * η₀) := by
    intro a ha u hu
    rw [Metric.mem_closedBall, dist_zero_right] at ha hu
    have hq_ball : (a, u) ∈ Metric.ball ((0 : P), (0 : P)) r₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [dist_zero_right] using lt_of_le_of_lt ha hη_lt_r₁,
        by simpa [dist_zero_right] using lt_of_le_of_lt hu hη_lt_r₁⟩
    exact Set.image_mono Metric.ball_subset_closedBall (hr₁_ball (a, u) hq_ball)
  exact ⟨η₀, η, hη₀_pos, hη_pos, hη_le, hV_sub, hmvt, hmul_sub⟩

omit [T2Space H] in
private lemma haar_image_mul_left_eq [ContinuousMul H] [MeasurableSpace H] [BorelSpace H]
    (mH : Measure H) [mH.IsMulLeftInvariant] (g : H) (S : Set H) :
    mH ((g * ·) '' S) = mH S := by
  have himg : (g * ·) '' S = (g⁻¹ * ·) ⁻¹' S := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨y, hy, hgy⟩ ↦ hgy ▸ by simp [hy],
      fun hx ↦ ⟨g⁻¹ * x, hx, mul_inv_cancel_left g x⟩⟩
  rw [himg, measure_preimage_mul]

private lemma haar_pack_expSplitBall_le [MeasurableSpace H] [BorelSpace H]
    (mH : Measure H) [mH.IsHaarMeasure] {m : ℕ}
    {eP : ((Fin m → ℝ) × ℝ) ≃L[ℝ] LeftInvariantDerivation I H}
    {V_src : Set ((Fin m → ℝ) × ℝ)} {Θ_inv : H → (Fin m → ℝ) × ℝ}
    (hleft : ∀ p ∈ V_src, Θ_inv (expSplitMap eP p) = p)
    {η₀ η δ : ℝ} (n : ℕ)
    (hη : 0 < η) (hη_le : η ≤ η₀) (hδ : 0 < δ) (hδ_le : 8 * δ ≤ η)
    (hV_sub : Metric.closedBall (0 : (Fin m → ℝ) × ℝ) (2 * η₀) ⊆ V_src)
    (hmvt : ∀ a ∈ Metric.closedBall (0 : (Fin m → ℝ) × ℝ) (2 * η₀),
      ∀ b ∈ Metric.closedBall (0 : (Fin m → ℝ) × ℝ) (2 * η₀),
        (expSplitMap eP a)⁻¹ * expSplitMap eP b ∈ expSplitMap eP '' V_src ∧
        (1 / 2 : ℝ) * ‖b - a‖ ≤ ‖Θ_inv ((expSplitMap eP a)⁻¹ * expSplitMap eP b)‖ ∧
        ‖Θ_inv ((expSplitMap eP a)⁻¹ * expSplitMap eP b)‖ ≤ (3 / 2 : ℝ) * ‖b - a‖)
    (hmul_sub : ∀ a ∈ Metric.closedBall (0 : (Fin m → ℝ) × ℝ) η,
      ∀ u ∈ Metric.closedBall (0 : (Fin m → ℝ) × ℝ) η,
        expSplitMap eP a * expSplitMap eP u ∈
          expSplitMap eP '' Metric.closedBall (0 : (Fin m → ℝ) × ℝ) (2 * η₀)) :
    let r_n : ℝ := (3 / 2 : ℝ) * (δ * (3⁻¹ : ℝ) ^ n)
    ((3 : ℝ≥0∞) ^ (n * m) * (3 : ℝ≥0∞) ^ n) *
        mH (expSplitMap eP '' Metric.closedBall (0 : (Fin m → ℝ) × ℝ) r_n) ≤
      mH (expSplitMap eP '' Metric.closedBall (0 : (Fin m → ℝ) × ℝ) (2 * η₀)) := by
  classical
  intro r_n
  have _ : ContinuousMul H := ⟨(contMDiff_mul I ∞).continuous⟩
  let Θ : (Fin m → ℝ) × ℝ → H := expSplitMap eP
  have hΘ_cont : Continuous Θ := (contMDiff_expSplitMap eP).continuous
  let B_H : ℝ → Set H := fun r ↦ Θ '' Metric.closedBall (0 : (Fin m → ℝ) × ℝ) r
  let K_big : Set H := B_H (2 * η₀)
  have hpow_le_one : (3⁻¹ : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr_le_η : r_n ≤ η := by
    have h1 : δ * (3⁻¹ : ℝ) ^ n ≤ δ := mul_le_of_le_one_right hδ.le hpow_le_one
    dsimp [r_n]
    linarith
  let step : ℝ := η * (3⁻¹ : ℝ) ^ n
  let g_coord : Fin (3 ^ n) → ℝ := fun k ↦ (k.val : ℝ) * step
  let Idx := (Fin m → Fin (3 ^ n)) × Fin (3 ^ n)
  let γ : Idx → (Fin m → ℝ) × ℝ := fun idx ↦ (fun i ↦ g_coord (idx.1 i), g_coord idx.2)
  have hg_mem : ∀ k : Fin (3 ^ n), |g_coord k| ≤ η := by
    intro k
    have hk_nonneg : 0 ≤ g_coord k := by dsimp [g_coord, step]; positivity
    have hk_le : (k.val : ℝ) ≤ (3 : ℝ) ^ n := by exact_mod_cast k.isLt.le
    have hk_up : g_coord k ≤ η := by
      calc
        g_coord k = η * ((k.val : ℝ) * (3⁻¹ : ℝ) ^ n) := by dsimp [g_coord, step]; ring
        _ ≤ η * ((3 : ℝ) ^ n * (3⁻¹ : ℝ) ^ n) := by gcongr
        _ = η := by rw [← mul_pow]; norm_num
    rw [abs_of_nonneg hk_nonneg]
    exact hk_up
  have hγ_mem : ∀ idx : Idx, γ idx ∈ Metric.closedBall (0 : (Fin m → ℝ) × ℝ) η := by
    intro idx
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨(pi_norm_le_iff_of_nonneg hη.le).mpr fun i ↦ by
      simpa [Real.norm_eq_abs] using hg_mem (idx.1 i),
      by simpa [Real.norm_eq_abs] using hg_mem idx.2⟩
  have hg_sep : ∀ {k₁ k₂ : Fin (3 ^ n)}, k₁ ≠ k₂ → step ≤ |g_coord k₁ - g_coord k₂| := by
    intro k₁ k₂ hne
    have hval_ne : k₁.val ≠ k₂.val := fun h ↦ hne (Fin.ext h)
    have hint : (1 : ℝ) ≤ |(k₁.val : ℝ) - (k₂.val : ℝ)| := by
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hcast : (k₁.val : ℝ) + 1 ≤ (k₂.val : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have hcast : (k₂.val : ℝ) + 1 ≤ (k₁.val : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]
        linarith
    have hstep_pos : 0 < step := by dsimp [step]; positivity
    calc
      step = 1 * step := (one_mul step).symm
      _ ≤ |(k₁.val : ℝ) - (k₂.val : ℝ)| * step := mul_le_mul_of_nonneg_right hint hstep_pos.le
      _ = |g_coord k₁ - g_coord k₂| := by
        dsimp [g_coord]
        rw [← sub_mul, abs_mul, abs_of_pos hstep_pos]
  have hγ_sep : ∀ {i₁ i₂ : Idx}, i₁ ≠ i₂ → 4 * r_n < ‖γ i₁ - γ i₂‖ := by
    intro i₁ i₂ hne
    have h4r_lt_step : 4 * r_n < step := by
      have hp : 0 < (3⁻¹ : ℝ) ^ n := by positivity
      have hlt8 : 6 * δ < η := by linarith
      calc
        4 * r_n = (6 * δ) * (3⁻¹ : ℝ) ^ n := by dsimp [r_n]; ring
        _ < η * (3⁻¹ : ℝ) ^ n := mul_lt_mul_of_pos_right hlt8 hp
        _ = step := rfl
    refine lt_of_lt_of_le h4r_lt_step ?_
    by_cases hfst : i₁.1 = i₂.1
    · have hsnd : i₁.2 ≠ i₂.2 := fun hs ↦ hne (Prod.ext hfst hs)
      calc
        step ≤ |g_coord i₁.2 - g_coord i₂.2| := hg_sep hsnd
        _ = ‖(γ i₁ - γ i₂).2‖ := by simp [γ, Real.norm_eq_abs]
        _ ≤ ‖γ i₁ - γ i₂‖ := le_max_right _ _
    · have hex : ∃ j : Fin m, i₁.1 j ≠ i₂.1 j := by
        by_contra! hall
        exact hfst (funext hall)
      obtain ⟨j, hj⟩ := hex
      calc
        step ≤ |g_coord (i₁.1 j) - g_coord (i₂.1 j)| := hg_sep hj
        _ = ‖(γ i₁ - γ i₂).1 j‖ := by simp [γ, Real.norm_eq_abs]
        _ ≤ ‖(γ i₁ - γ i₂).1‖ := norm_le_pi_norm (γ i₁ - γ i₂).1 j
        _ ≤ ‖γ i₁ - γ i₂‖ := le_max_left _ _
  let A : Idx → Set H := fun idx ↦ (Θ (γ idx) * ·) '' B_H r_n
  have hA_meas : ∀ idx : Idx, MeasurableSet (A idx) := fun idx ↦
    (((isCompact_closedBall (0 : (Fin m → ℝ) × ℝ) r_n).image hΘ_cont).image
      (continuous_const.mul continuous_id)).isClosed.measurableSet
  have hA_sub : (⋃ idx : Idx, A idx) ⊆ K_big := by
    rintro _ ⟨_, ⟨idx, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩
    exact hmul_sub (γ idx) (hγ_mem idx) u (Metric.closedBall_subset_closedBall hr_le_η hu)
  have hA_disj : Pairwise fun i₁ i₂ ↦ Disjoint (A i₁) (A i₂) := by
    intro i₁ i₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro y ⟨_, ⟨u₁, hu₁, rfl⟩, rfl⟩ ⟨_, ⟨u₂, hu₂, rfl⟩, hy₂⟩
    obtain ⟨b, hb_2η₀, hb_eq⟩ :=
      hmul_sub (γ i₁) (hγ_mem i₁) u₁ (Metric.closedBall_subset_closedBall hr_le_η hu₁)
    have h1_2η₀ : γ i₁ ∈ Metric.closedBall (0 : (Fin m → ℝ) × ℝ) (2 * η₀) :=
      Metric.closedBall_subset_closedBall (by linarith) (hγ_mem i₁)
    have h2_2η₀ : γ i₂ ∈ Metric.closedBall (0 : (Fin m → ℝ) × ℝ) (2 * η₀) :=
      Metric.closedBall_subset_closedBall (by linarith) (hγ_mem i₂)
    have hu₁_V : u₁ ∈ V_src :=
      hV_sub (Metric.closedBall_subset_closedBall (by linarith) hu₁)
    have hu₂_V : u₂ ∈ V_src :=
      hV_sub (Metric.closedBall_subset_closedBall (by linarith) hu₂)
    have hN1 : Θ_inv ((Θ (γ i₁))⁻¹ * Θ b) = u₁ := by
      dsimp only [Θ]
      rw [hb_eq, inv_mul_cancel_left, hleft u₁ hu₁_V]
    dsimp only [Θ] at hy₂
    have hN2 : Θ_inv ((Θ (γ i₂))⁻¹ * Θ b) = u₂ := by
      dsimp only [Θ]
      rw [hb_eq, ← hy₂, inv_mul_cancel_left, hleft u₂ hu₂_V]
    have hlow1 := (hmvt (γ i₁) h1_2η₀ b hb_2η₀).2.1
    have hlow2 := (hmvt (γ i₂) h2_2η₀ b hb_2η₀).2.1
    rw [hN1] at hlow1
    rw [hN2] at hlow2
    rw [Metric.mem_closedBall, dist_zero_right] at hu₁ hu₂
    have htri : ‖γ i₁ - γ i₂‖ ≤ ‖b - γ i₁‖ + ‖b - γ i₂‖ := by
      calc
        ‖γ i₁ - γ i₂‖ = ‖(γ i₁ - b) + (b - γ i₂)‖ := by abel_nf
        _ ≤ ‖γ i₁ - b‖ + ‖b - γ i₂‖ := norm_add_le _ _
        _ = ‖b - γ i₁‖ + ‖b - γ i₂‖ := by rw [norm_sub_rev (γ i₁) b]
    linarith [hγ_sep hne]
  have hcard_cast : (Fintype.card Idx : ℝ≥0∞) = (3 : ℝ≥0∞) ^ (n * m) * (3 : ℝ≥0∞) ^ n := by
    have hcard_Idx : Fintype.card Idx = 3 ^ (n * m) * 3 ^ n := by
      simp [Idx, Fintype.card_prod, Fintype.card_pi, pow_mul]
    rw [hcard_Idx]
    push_cast
    rfl
  calc
    ((3 : ℝ≥0∞) ^ (n * m) * (3 : ℝ≥0∞) ^ n) * mH (B_H r_n)
        = (Fintype.card Idx : ℝ≥0∞) * mH (B_H r_n) := by rw [hcard_cast]
    _ = ∑ idx : Idx, mH (A idx) := by
        simp_rw [A, haar_image_mul_left_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = mH (⋃ idx ∈ (Finset.univ : Finset Idx), A idx) :=
        (measure_biUnion_finset (fun i₁ _ i₂ _ hne ↦ hA_disj hne) fun idx _ ↦ hA_meas idx).symm
    _ ≤ mH K_big := measure_mono fun y hy ↦ by
        obtain ⟨idx, _, hyA⟩ := Set.mem_iUnion₂.mp hy
        exact hA_sub (Set.mem_iUnion.mpr ⟨idx, hyA⟩)

private lemma haar_image_cantorProd_eq_zero [MeasurableSpace H] [BorelSpace H]
    (mH : Measure H) [mH.IsHaarMeasure] {m : ℕ}
    {eP : ((Fin m → ℝ) × ℝ) ≃L[ℝ] LeftInvariantDerivation I H}
    {V_src : Set ((Fin m → ℝ) × ℝ)} {Θ_inv : H → (Fin m → ℝ) × ℝ}
    (hleft : ∀ p ∈ V_src, Θ_inv (expSplitMap eP p) = p)
    (hright : ∀ y ∈ expSplitMap eP '' V_src, expSplitMap eP (Θ_inv y) = y)
    {η₀ η δ : ℝ}
    (hη : 0 < η) (hη_le : η ≤ η₀) (hδ : 0 < δ) (hδ_le : 8 * δ ≤ η)
    (hV_sub : Metric.closedBall (0 : (Fin m → ℝ) × ℝ) (2 * η₀) ⊆ V_src)
    (hmvt : ∀ a ∈ Metric.closedBall (0 : (Fin m → ℝ) × ℝ) (2 * η₀),
      ∀ b ∈ Metric.closedBall (0 : (Fin m → ℝ) × ℝ) (2 * η₀),
        (expSplitMap eP a)⁻¹ * expSplitMap eP b ∈ expSplitMap eP '' V_src ∧
        (1 / 2 : ℝ) * ‖b - a‖ ≤ ‖Θ_inv ((expSplitMap eP a)⁻¹ * expSplitMap eP b)‖ ∧
        ‖Θ_inv ((expSplitMap eP a)⁻¹ * expSplitMap eP b)‖ ≤ (3 / 2 : ℝ) * ‖b - a‖)
    (hmul_sub : ∀ a ∈ Metric.closedBall (0 : (Fin m → ℝ) × ℝ) η,
      ∀ u ∈ Metric.closedBall (0 : (Fin m → ℝ) × ℝ) η,
        expSplitMap eP a * expSplitMap eP u ∈
          expSplitMap eP '' Metric.closedBall (0 : (Fin m → ℝ) × ℝ) (2 * η₀)) :
    mH (expSplitMap eP '' (Metric.closedBall (0 : Fin m → ℝ) δ ×ˢ ((δ • ·) '' cantorSet))) = 0 := by
  have _ : ContinuousMul H := ⟨(contMDiff_mul I ∞).continuous⟩
  let Θ : (Fin m → ℝ) × ℝ → H := expSplitMap eP
  have hΘ_cont : Continuous Θ := (contMDiff_expSplitMap eP).continuous
  let B_H : ℝ → Set H := fun r ↦ Θ '' Metric.closedBall (0 : (Fin m → ℝ) × ℝ) r
  let K_big : Set H := B_H (2 * η₀)
  have hK_big_comp : IsCompact K_big :=
    (isCompact_closedBall (0 : (Fin m → ℝ) × ℝ) (2 * η₀)).image hΘ_cont
  have hK_big_ne_top : mH K_big ≠ ⊤ := hK_big_comp.measure_lt_top.ne
  let KH : Set H := Θ '' (Metric.closedBall (0 : Fin m → ℝ) δ ×ˢ ((δ • ·) '' cantorSet))
  have hbound_n : ∀ n : ℕ, mH KH ≤ mH K_big * (2 / 3 : ℝ≥0∞) ^ n := by
    intro n
    let s_n : ℝ := δ * (3⁻¹ : ℝ) ^ n
    let r_n : ℝ := (3 / 2 : ℝ) * s_n
    obtain ⟨P_n, hP_card, hP_mem, hP_cov⟩ :=
      exists_finset_cover_closedBall_prod_preCantorSet m n hδ
    have hKH_cov : KH ⊆ ⋃ a ∈ P_n, (Θ a * ·) '' B_H r_n := by
      rintro _ ⟨⟨v, _⟩, ⟨hb1, ⟨x, hxC, rfl⟩⟩, rfl⟩
      let b : (Fin m → ℝ) × ℝ := (v, δ • x)
      have hx_pre : x ∈ preCantorSet n := Set.mem_iInter.mp hxC n
      obtain ⟨a, haP, hba_dist⟩ := Set.mem_iUnion₂.mp (hP_cov ⟨hb1, ⟨x, hx_pre, rfl⟩⟩)
      have ha_2η₀ : a ∈ Metric.closedBall (0 : (Fin m → ℝ) × ℝ) (2 * η₀) :=
        Metric.closedBall_subset_closedBall (by linarith) (hP_mem a haP)
      have hb_2η₀ : b ∈ Metric.closedBall (0 : (Fin m → ℝ) × ℝ) (2 * η₀) := by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
        have hxI := cantorSet_subset_unitInterval hxC
        have hxδ : |δ • x| ≤ δ := by
          rw [smul_eq_mul, abs_mul, abs_of_pos hδ]
          exact mul_le_of_le_one_right hδ.le (abs_le.mpr ⟨by linarith [hxI.1], hxI.2⟩)
        refine ⟨?_, ?_⟩
        · have hv : ‖v‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hb1
          linarith
        · change |δ • x| ≤ 2 * η₀
          linarith
      obtain ⟨hab_src, _, hN_up⟩ := hmvt a ha_2η₀ b hb_2η₀
      rw [Metric.mem_closedBall, dist_eq_norm] at hba_dist
      let u : (Fin m → ℝ) × ℝ := Θ_inv ((Θ a)⁻¹ * Θ b)
      have hu_norm : ‖u‖ ≤ r_n :=
        hN_up.trans (mul_le_mul_of_nonneg_left hba_dist (by norm_num))
      have hΘu : Θ u = (Θ a)⁻¹ * Θ b := hright _ hab_src
      refine Set.mem_iUnion₂.mpr ⟨a, haP, Θ u, ?_, by dsimp only; rw [hΘu, mul_inv_cancel_left]⟩
      exact ⟨u, by simpa [Metric.mem_closedBall, dist_zero_right] using hu_norm, rfl⟩
    have hKH_le_cov : mH KH ≤ (2 ^ n * 3 ^ (n * m) : ℝ≥0∞) * mH (B_H r_n) := by
      calc
        mH KH ≤ mH (⋃ a ∈ P_n, (Θ a * ·) '' B_H r_n) := measure_mono hKH_cov
        _ ≤ ∑ a ∈ P_n, mH ((Θ a * ·) '' B_H r_n) := measure_biUnion_finset_le P_n _
        _ = ∑ _a ∈ P_n, mH (B_H r_n) :=
          Finset.sum_congr rfl fun a _ ↦ haar_image_mul_left_eq mH (Θ a) (B_H r_n)
        _ = (P_n.card : ℝ≥0∞) * mH (B_H r_n) := by simp
        _ ≤ (2 ^ n * 3 ^ (n * m) : ℝ≥0∞) * mH (B_H r_n) := by
          gcongr
          exact_mod_cast hP_card
    have hpack : ((3 : ℝ≥0∞) ^ (n * m) * (3 : ℝ≥0∞) ^ n) * mH (B_H r_n) ≤ mH K_big :=
      haar_pack_expSplitBall_le mH hleft n hη hη_le hδ hδ_le hV_sub hmvt hmul_sub
    have hmul_3n : ((3 : ℝ≥0∞) ^ n) * mH KH ≤ ((2 : ℝ≥0∞) ^ n) * mH K_big := by
      calc
        ((3 : ℝ≥0∞) ^ n) * mH KH
            ≤ ((3 : ℝ≥0∞) ^ n) * ((2 ^ n * 3 ^ (n * m) : ℝ≥0∞) * mH (B_H r_n)) := by gcongr
        _ = ((2 : ℝ≥0∞) ^ n) * (((3 : ℝ≥0∞) ^ (n * m) * (3 : ℝ≥0∞) ^ n) * mH (B_H r_n)) := by
              ring
        _ ≤ ((2 : ℝ≥0∞) ^ n) * mH K_big := by gcongr
    have h3n_ne_zero : (3 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have h3n_ne_top : (3 : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    calc
      mH KH = (((3 : ℝ≥0∞) ^ n)⁻¹ * (3 : ℝ≥0∞) ^ n) * mH KH := by
        rw [ENNReal.inv_mul_cancel h3n_ne_zero h3n_ne_top, one_mul]
      _ = ((3 : ℝ≥0∞) ^ n)⁻¹ * (((3 : ℝ≥0∞) ^ n) * mH KH) := mul_assoc _ _ _
      _ ≤ ((3 : ℝ≥0∞) ^ n)⁻¹ * (((2 : ℝ≥0∞) ^ n) * mH K_big) := by gcongr
      _ = mH K_big * (2 / 3 : ℝ≥0∞) ^ n := by
        rw [ENNReal.div_eq_inv_mul, mul_pow, ENNReal.inv_pow]
        ring
  have htend : Tendsto (fun n : ℕ ↦ mH K_big * (2 / 3 : ℝ≥0∞) ^ n) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.div_lt_of_lt_mul' (by norm_num))
    simpa using ENNReal.Tendsto.const_mul hpow0 (Or.inr hK_big_ne_top)
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hbound_n)

end SplitExpChart

/-- In any Hausdorff smooth boundaryless finite-dimensional real Lie group $H$ of positive
dimension equipped with a Borel left Haar measure $m_H$, every identity neighborhood $W$ contains
a compact subset $K_H \subseteq W$ with $m_H(K_H) = 0$ such that $K_H K_H^{-1}$ is a neighborhood
of $1 \in H$. -/
theorem exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one
    {E M H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
    [Group H] [TopologicalSpace H] [T2Space H] [ChartedSpace M H] [LieGroup I ∞ H]
    [MeasurableSpace H] [BorelSpace H]
    (hdim : 0 < Module.finrank ℝ E) (mH : Measure H) [mH.IsHaarMeasure]
    {W : Set H} (hW : W ∈ 𝓝 (1 : H)) :
    ∃ KH ⊆ W, IsCompact KH ∧ mH KH = 0 ∧ KH * KH⁻¹ ∈ 𝓝 (1 : H) := by
  let m : ℕ := Module.finrank ℝ E - 1
  have hm_eq : Module.finrank ℝ ((Fin m → ℝ) × ℝ) = Module.finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self, Nat.sub_add_cancel hdim]
  let ePE : ((Fin m → ℝ) × ℝ) ≃L[ℝ] E :=
    (LinearEquiv.ofFinrankEq ((Fin m → ℝ) × ℝ) E hm_eq).toContinuousLinearEquiv
  let eP : ((Fin m → ℝ) × ℝ) ≃L[ℝ] LeftInvariantDerivation I H :=
    ePE.trans
      (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
        (I := I) (G := H)).symm.toContinuousLinearEquiv
  obtain ⟨V_src, Θ_inv, hV_open, h0_V, hopen_img, hleft, hright, hcontMDiff⟩ :=
    exists_localSplitChart eP
  obtain ⟨η₀, η, _, hη_pos, hη_le, hV_sub, hmvt, hmul_sub⟩ :=
    exists_relCoord_mvt_bounds hV_open h0_V hopen_img hleft hcontMDiff
  let P := (Fin m → ℝ) × ℝ
  let Θ : P → H := expSplitMap eP
  have hΘ_cont : Continuous Θ := (contMDiff_expSplitMap eP).continuous
  have hpre_W : Θ ⁻¹' W ∈ 𝓝 (0 : P) :=
    hΘ_cont.continuousAt.preimage_mem_nhds (by simpa [Θ, expSplitMap_zero] using hW)
  obtain ⟨rW, hrW_pos, hrW_sub⟩ :=
    Metric.eventually_nhds_iff_ball.mp (Filter.inter_mem hpre_W (hV_open.mem_nhds h0_V))
  let δ : ℝ := min (η / 8) (rW / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (half_pos hrW_pos)
  have hδ_le_η : 8 * δ ≤ η := by
    have h1 : δ ≤ η / 8 := min_le_left _ _
    linarith
  have hδ_lt_rW : δ < rW := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrW_pos)
  let C : Set ℝ := (δ • ·) '' cantorSet
  obtain ⟨hC_sub, _, _, hC_comp, _, hC_diff⟩ := MeasureTheory.scaledCantorSet_properties hδ_pos
  let E_δ : Set P := Metric.closedBall (0 : Fin m → ℝ) δ ×ˢ C
  let KH : Set H := Θ '' E_δ
  have hE_sub_ball : E_δ ⊆ Metric.ball (0 : P) rW := by
    rintro ⟨v, t⟩ ⟨hv, ht⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    have ht_abs : |t| ≤ δ := abs_le.mpr (hC_sub ht)
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨lt_of_le_of_lt hv hδ_lt_rW,
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using ht_abs) hδ_lt_rW⟩
  have hKH_sub_W : KH ⊆ W := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hrW_sub p (hE_sub_ball hp)).1
  have hKH_comp : IsCompact KH :=
    ((isCompact_closedBall (0 : Fin m → ℝ) δ).prod hC_comp).image hΘ_cont
  have hKH_null : mH KH = 0 :=
    haar_image_cantorProd_eq_zero mH hleft hright hη_pos hη_le hδ_pos hδ_le_η hV_sub hmvt hmul_sub
  have hball_sub_V : Metric.ball (0 : P) δ ⊆ V_src :=
    (Metric.ball_subset_ball hδ_lt_rW.le).trans fun p hp ↦ (hrW_sub p hp).2
  have hU_open : IsOpen (Θ '' Metric.ball (0 : P) δ) :=
    hopen_img (Metric.ball (0 : P) δ) hball_sub_V Metric.isOpen_ball
  have h1_U : (1 : H) ∈ Θ '' Metric.ball (0 : P) δ :=
    ⟨0, Metric.mem_ball_self hδ_pos, expSplitMap_zero eP⟩
  have hU_sub_diff : Θ '' Metric.ball (0 : P) δ ⊆ KH * KH⁻¹ := by
    rintro _ ⟨⟨v, u⟩, hvu, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hvu
    have hv_mem : v ∈ Metric.closedBall (0 : Fin m → ℝ) δ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hvu.1.le
    have hu_Icc : u ∈ Set.Icc (-δ) δ := abs_le.mp (by simpa [Real.norm_eq_abs] using hvu.2.le)
    obtain ⟨t, htC, s, hsC, hts⟩ := Set.mem_sub.mp (hC_diff hu_Icc)
    have hvt_KH : Θ (v, t) ∈ KH := ⟨(v, t), ⟨hv_mem, htC⟩, rfl⟩
    have h0_mem : (0 : Fin m → ℝ) ∈ Metric.closedBall (0 : Fin m → ℝ) δ :=
      Metric.mem_closedBall_self hδ_pos.le
    have h0s_KH : Θ (0, s) ∈ KH := ⟨(0, s), ⟨h0_mem, hsC⟩, rfl⟩
    have hprod : Θ (v, t) * (Θ (0, s))⁻¹ ∈ KH * KH⁻¹ :=
      Set.mul_mem_mul hvt_KH (Set.inv_mem_inv.mpr h0s_KH)
    rwa [expSplitMap_mul_zero_inv, hts] at hprod
  exact ⟨KH, hKH_sub_W, hKH_comp, hKH_null,
    Filter.mem_of_superset (hU_open.mem_nhds h1_U) hU_sub_diff⟩

end LieGroup

/-! ### Specializations for `PaperLib.Topology.LocallyCompactGroupLie` & concrete witnesses -/

namespace TopologicalGroup

private lemma discreteTopology_of_chartedSpace_zero {H : Type*} [TopologicalSpace H]
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin 0)) H) : DiscreteTopology H := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) H := cs
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hsrc_eq : (chartAt (EuclideanSpace ℝ (Fin 0)) x).source = {x} := by
    refine Subset.antisymm (fun y hy ↦ ?_)
      (singleton_subset_iff.mpr (mem_chart_source (EuclideanSpace ℝ (Fin 0)) x))
    exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hy
      (mem_chart_source (EuclideanSpace ℝ (Fin 0)) x) (Subsingleton.elim _ _)
  rw [← hsrc_eq]
  exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).open_source

/-- For any Hausdorff group $H$ carrying a $d$-dimensional smooth real Lie group structure of
positive dimension ($0 < d$) and any Borel left Haar measure $m_H$, every identity neighborhood $W$
contains a compact subset $K_H \subseteq W$ with $m_H(K_H) = 0$ and
$K_H K_H^{-1} \in \mathcal{N}(1)$. -/
theorem HasSmoothRealLieStructure.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one
    {d : ℕ} {H : Type*} [Group H] [TopologicalSpace H] [T2Space H]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) H}
    (hG : HasSmoothRealLieStructure d H cs) (hd : 0 < d)
    [MeasurableSpace H] [BorelSpace H] (mH : Measure H) [mH.IsHaarMeasure]
    {W : Set H} (hW : W ∈ 𝓝 (1 : H)) :
    ∃ KH ⊆ W, IsCompact KH ∧ mH KH = 0 ∧ KH * KH⁻¹ ∈ 𝓝 (1 : H) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) H := cs
  have _ : LieGroup (𝓡 d) ∞ H := (hasSmoothRealLieStructure_iff d H cs).mp hG
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  exact LieGroup.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one (I := 𝓡 d) hdim mH hW

/-- For any non-discrete Hausdorff finite-dimensional smooth real Lie group $H$ and any Borel left
Haar measure $m_H$, every identity neighborhood $W$ contains a compact subset $K_H \subseteq W$
with $m_H(K_H) = 0$ and $K_H K_H^{-1} \in \mathcal{N}(1)$. -/
theorem IsFiniteDimRealLieGroup.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one
    {H : Type*} [Group H] [TopologicalSpace H] (hG : IsFiniteDimRealLieGroup H)
    (hnd : ¬ DiscreteTopology H) [MeasurableSpace H] [BorelSpace H]
    (mH : Measure H) [mH.IsHaarMeasure] {W : Set H} (hW : W ∈ 𝓝 (1 : H)) :
    ∃ KH ⊆ W, IsCompact KH ∧ mH KH = 0 ∧ KH * KH⁻¹ ∈ 𝓝 (1 : H) := by
  obtain ⟨ht2, d, cs, hlie⟩ := (isFiniteDimRealLieGroup_iff H).mp hG
  have _ : T2Space H := ht2
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · exact False.elim (hnd (discreteTopology_of_chartedSpace_zero cs))
    · exact hpos
  exact hlie.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one hd mH hW

/-- Positive witness: `Multiplicative ℝ` is a Hausdorff $1$-dimensional smooth real Lie group. -/
theorem isFiniteDimRealLieGroup_multiplicative_real :
    IsFiniteDimRealLieGroup (Multiplicative ℝ) := by
  let L₁ : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 ↦ ℝ).symm
  let e : Multiplicative ℝ ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin 1)) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (L₁ (Multiplicative.toAdd x))
      invFun := fun y ↦ Multiplicative.ofAdd (L₁.symm (Multiplicative.toAdd y))
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_mul' := fun x y ↦ by simp [map_add]
      continuous_toFun := L₁.continuous
      continuous_invFun := L₁.symm.continuous }
  have hE1 : IsFiniteDimRealLieGroup (Multiplicative (EuclideanSpace ℝ (Fin 1))) :=
    (isFiniteDimRealLieGroup_iff _).mpr
      ⟨inferInstance, 1, inferInstance,
        (hasSmoothRealLieStructure_iff 1 (Multiplicative (EuclideanSpace ℝ (Fin 1)))
          inferInstance).mpr inferInstance⟩
  exact hE1.of_continuousMulEquiv e

/-- Concrete positive benchmark witness on `Multiplicative ℝ` with Lebesgue Haar measure: every
identity neighborhood $W$ contains a compact Haar-null set $K_H \subseteq W$ whose difference set
$K_H K_H^{-1}$ is a neighborhood of $1$. -/
theorem exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_multiplicative_real
    {W : Set (Multiplicative ℝ)} (hW : W ∈ 𝓝 (1 : Multiplicative ℝ)) :
    ∃ KH ⊆ W, IsCompact KH ∧ (volume : Measure ℝ) KH = 0 ∧
      KH * KH⁻¹ ∈ 𝓝 (1 : Multiplicative ℝ) := by
  have hnd : ¬ DiscreteTopology (Multiplicative ℝ) := by
    intro hd
    have hopen : IsOpen ({(1 : Multiplicative ℝ)} : Set (Multiplicative ℝ)) := isOpen_discrete _
    have hopenR : IsOpen ({(0 : ℝ)} : Set ℝ) := hopen
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopenR 0 rfl
    have hmem : r / 2 ∈ ({(0 : ℝ)} : Set ℝ) := hr_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]
      exact half_lt_self hr_pos)
    linarith [Set.mem_singleton_iff.mp hmem]
  exact isFiniteDimRealLieGroup_multiplicative_real
    |>.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one hnd
      (mH := (volume : Measure ℝ)) hW

/-- Concrete positive benchmark witness on `Circle` with canonical Haar measure `Measure.haar`:
every identity neighborhood $W$ contains a compact Haar-null set $K_H \subseteq W$ whose difference
set $K_H K_H^{-1}$ is a neighborhood of $1$. -/
theorem exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_circle
    {W : Set Circle} (hW : W ∈ 𝓝 (1 : Circle)) :
    ∃ KH ⊆ W, IsCompact KH ∧ (Measure.haar : Measure Circle) KH = 0 ∧
      KH * KH⁻¹ ∈ 𝓝 (1 : Circle) := by
  have hnd : ¬ DiscreteTopology Circle := fun hd ↦
    not_isLocallyProfinite_circle (by have _ := hd; exact isLocallyProfinite_of_discreteTopology _)
  exact isFiniteDimRealLieGroup_circle.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one
    hnd (Measure.haar : Measure Circle) hW

end TopologicalGroup
