module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Trí Minh Lê,
"Power-law asymptotics of fractional L^p polar projection bodies",
arXiv:2601.05153 (v1), https://arxiv.org/abs/2601.05153.
Original paper copyright (c) 2026 Trí Minh Lê, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2601_05153/README.md.
-/

public import Papers.arxiv_2601_05153.AsymmetricDefs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Fractional Asymmetric Polar Body Regularity, Containment, and Hölder Dilation

This module proves star-body regularity, uniform lower bounds, and uniform centered-ball
containment for the asymmetric $s$-fractional $L^\infty$ and $L^p$ polar projection bodies
$\Pi^{*,s}_{\infty,\pm} f$ and $\Pi^{*,s}_{p,\pm} f$, and identifies the star dilation
factors of $\Pi^{*,s}_{\infty,\pm} f$ and $\Pi^*_{\infty,\pm} u$ with one-sided anisotropic
Hölder seminorms and spherical directional gradient suprema under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_05153.isBoundedStarBody_fracLinftyPolarPosBody`,
  `Papers.arxiv_2601_05153.isBoundedStarBody_fracLinftyPolarNegBody`,
  `Papers.arxiv_2601_05153.exists_fracLinftyPolarPosNegBody_subset_closedBall`:
  star-body regularity and uniform ball containment for $\Pi^{*,s}_{\infty,\pm} f$.
* `Papers.arxiv_2601_05153.starDilationFactor_fracLinftyPolarPosBody_eq_anisoHolderPosSeminorm`,
  `Papers.arxiv_2601_05153.starDilationFactor_fracLinftyPolarNegBody_eq_anisoHolderNegSeminorm`,
  `Papers.arxiv_2601_05153.starDilation_linftyPolarPosBody_eq_sSup_sphere`,
  `Papers.arxiv_2601_05153.starDilation_linftyPolarNegBody_eq_sSup_sphere`:
  identifications of asymmetric star dilation factors with one-sided anisotropic Hölder seminorms
  and spherical directional gradient ratios.
* `Papers.arxiv_2601_05153.isBoundedStarBody_fracLpPolarPosBody`,
  `Papers.arxiv_2601_05153.isBoundedStarBody_fracLpPolarNegBody`,
  `Papers.arxiv_2601_05153.exists_fracLpPolarPosNegBody_subset_closedBall`:
  star-body regularity and uniform ball containment for $\Pi^{*,s}_{p,\pm} f$.

## Source correspondence

* `arXiv:2601.05153v1`, `\label{sec:asymmetric}`:
  * `\label{lem.exist.pm}` (parts (i)--(ii)): `exists_fracLpPolarPosBody_subset_closedBall`,
    `exists_fracLpPolarNegBody_subset_closedBall`,
    `exists_fracLpPolarPosNegBody_subset_closedBall`,
    `isBoundedStarBody_fracLinftyPolarPosBody`, `isBoundedStarBody_fracLinftyPolarNegBody`,
    `exists_fracLinftyPolarPosBody_subset_closedBall`,
    `exists_fracLinftyPolarNegBody_subset_closedBall`,
    `exists_fracLinftyPolarPosNegBody_subset_closedBall`.
  * `\label{prop.PS-sup}` (anisotropic Hölder--dilation identity):
    `starDilationFactor_fracLinftyPolarPosBody_eq_anisoHolderPosSeminorm`,
    `starDilationFactor_fracLinftyPolarNegBody_eq_anisoHolderNegSeminorm`,
    `starDilation_linftyPolarPosBody_eq_sSup_sphere`,
    `starDilation_linftyPolarNegBody_eq_sSup_sphere`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2601_05153

open AnisotropicSobolev
/-! ### 3. Fractional $L^\infty$ asymmetric regularity, ball containment, and Hölder dilation -/

section FracLinftyAsymRegularityAndDilation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem bddAbove_fracLinftyPosQuotient (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ξ : E) :
    BddAbove ((fun q : E × {t : ℝ // 0 < t} ↦
      max (continuousRep u (q.1 + q.2.1 • ξ) - continuousRep u q.1) 0 /
        q.2.1 ^ s) '' Set.univ) := by
  obtain ⟨B, hB⟩ := bddAbove_fracLinftyQuotient u hs ξ
  refine ⟨B, ?_⟩; rintro _ ⟨q, -, rfl⟩
  exact (div_le_div_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _))
    (Real.rpow_nonneg q.2.2.le s)).trans (hB ⟨q, mem_univ _, rfl⟩)

theorem bddAbove_fracLinftyNegQuotient (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ξ : E) :
    BddAbove ((fun q : E × {t : ℝ // 0 < t} ↦
      max (-(continuousRep u (q.1 + q.2.1 • ξ) -
        continuousRep u q.1)) 0 / q.2.1 ^ s) '' Set.univ) := by
  obtain ⟨B, hB⟩ := bddAbove_fracLinftyQuotient u hs ξ
  refine ⟨B, ?_⟩; rintro _ ⟨q, -, rfl⟩
  exact (div_le_div_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _))
    (Real.rpow_nonneg q.2.2.le s)).trans (hB ⟨q, mem_univ _, rfl⟩)

theorem div_rpow_le_fracLinftyPolarPosGauge_rpow (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (x ξ : E) {t : ℝ} (ht : 0 < t) :
    max (continuousRep u (x + t • ξ) - continuousRep u x) 0 / t ^ s ≤
      fracLinftyPolarPosGauge s (continuousRep u) ξ ^ s := by
  rw [fracLinftyPolarPosGauge_rpow hs.1.ne']
  exact le_csSup (bddAbove_fracLinftyPosQuotient u hs ξ) ⟨(x, ⟨t, ht⟩), mem_univ _, rfl⟩

theorem div_rpow_le_fracLinftyPolarNegGauge_rpow (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (x ξ : E) {t : ℝ} (ht : 0 < t) :
    max (-(continuousRep u (x + t • ξ) - continuousRep u x)) 0 / t ^ s ≤
      fracLinftyPolarNegGauge s (continuousRep u) ξ ^ s := by
  rw [fracLinftyPolarNegGauge_rpow hs.1.ne']
  exact le_csSup (bddAbove_fracLinftyNegQuotient u hs ξ) ⟨(x, ⟨t, ht⟩), mem_univ _, rfl⟩

theorem fracLinftyPolarPosGauge_le_fracLinftyPolarGauge
    (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ξ : E) :
    fracLinftyPolarPosGauge s (continuousRep u) ξ ≤
      fracLinftyPolarGauge s (continuousRep u) ξ := by
  set f := continuousRep u
  have hle : fracLinftyPolarPosGauge s f ξ ^ s ≤ fracLinftyPolarGauge s f ξ ^ s := by
    rw [fracLinftyPolarPosGauge_rpow hs.1.ne']
    refine csSup_le (Set.univ_nonempty.image _) ?_
    rintro _ ⟨⟨x, t⟩, -, rfl⟩
    exact (div_le_div_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _))
      (Real.rpow_nonneg t.2.le s)).trans (div_rpow_le_fracLinftyPolarGauge_rpow u hs x ξ t.2)
  have hroot := Real.rpow_le_rpow
    (Real.rpow_nonneg (fracLinftyPolarPosGauge_nonneg s f ξ) s) hle (one_div_nonneg.2 hs.1.le)
  rwa [← Real.rpow_mul (fracLinftyPolarPosGauge_nonneg s f ξ),
    ← Real.rpow_mul (fracLinftyPolarGauge_nonneg s f ξ), mul_one_div_cancel hs.1.ne',
    Real.rpow_one, Real.rpow_one] at hroot

theorem fracLinftyPolarNegGauge_le_fracLinftyPolarGauge
    (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ξ : E) :
    fracLinftyPolarNegGauge s (continuousRep u) ξ ≤
      fracLinftyPolarGauge s (continuousRep u) ξ := by
  rw [← fracLinftyPolarPosGauge_neg, ← fracLinftyPolarGauge_neg]
  exact fracLinftyPolarPosGauge_le_fracLinftyPolarGauge u hs (-ξ)

/-- Decomposition of the symmetric $s$-fractional $L^\infty$ gauge into the maximum of its
asymmetric gauges. -/
theorem fracLinftyPolarGauge_eq_max (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ξ : E) :
    fracLinftyPolarGauge s (continuousRep u) ξ =
      max (fracLinftyPolarPosGauge s (continuousRep u) ξ)
        (fracLinftyPolarNegGauge s (continuousRep u) ξ) := by
  set f := continuousRep u
  refine le_antisymm ?_
    (max_le (fracLinftyPolarPosGauge_le_fracLinftyPolarGauge u hs ξ)
      (fracLinftyPolarNegGauge_le_fracLinftyPolarGauge u hs ξ))
  have hle : fracLinftyPolarGauge s f ξ ^ s ≤
      (max (fracLinftyPolarPosGauge s f ξ) (fracLinftyPolarNegGauge s f ξ)) ^ s := by
    rw [fracLinftyPolarGauge_rpow hs.1.ne']
    refine csSup_le (Set.univ_nonempty.image _) ?_
    rintro _ ⟨⟨x, t⟩, -, rfl⟩
    dsimp only
    rcases le_total 0 (f (x + t.1 • ξ) - f x) with h | h
    · rw [abs_of_nonneg h, ← max_eq_left h]
      exact (div_rpow_le_fracLinftyPolarPosGauge_rpow u hs x ξ t.2).trans
        (Real.rpow_le_rpow (fracLinftyPolarPosGauge_nonneg s f ξ) (le_max_left _ _) hs.1.le)
    · rw [abs_of_nonpos h, ← max_eq_left (neg_nonneg.2 h)]
      exact (div_rpow_le_fracLinftyPolarNegGauge_rpow u hs x ξ t.2).trans
        (Real.rpow_le_rpow (fracLinftyPolarNegGauge_nonneg s f ξ) (le_max_right _ _) hs.1.le)
  have hm_nn : 0 ≤ max (fracLinftyPolarPosGauge s f ξ) (fracLinftyPolarNegGauge s f ξ) :=
    (fracLinftyPolarPosGauge_nonneg s f ξ).trans (le_max_left _ _)
  have hroot := Real.rpow_le_rpow
    (Real.rpow_nonneg (fracLinftyPolarGauge_nonneg s f ξ) s) hle (one_div_nonneg.2 hs.1.le)
  rwa [← Real.rpow_mul (fracLinftyPolarGauge_nonneg s f ξ), ← Real.rpow_mul hm_nn,
    mul_one_div_cancel hs.1.ne', Real.rpow_one, Real.rpow_one] at hroot

theorem fracLinftyPolarBody_subset_fracLinftyPolarPosBody
    (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    fracLinftyPolarBody s (continuousRep u) ⊆
      fracLinftyPolarPosBody s (continuousRep u) :=
  fun _ hξ ↦ (fracLinftyPolarPosGauge_le_fracLinftyPolarGauge u hs _).trans hξ

theorem fracLinftyPolarBody_subset_fracLinftyPolarNegBody
    (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    fracLinftyPolarBody s (continuousRep u) ⊆
      fracLinftyPolarNegBody s (continuousRep u) :=
  fun _ hξ ↦ (fracLinftyPolarNegGauge_le_fracLinftyPolarGauge u hs _).trans hξ

/-- Subadditivity of `ξ ↦ fracLinftyPolarPosGauge s (continuousRep u) ξ ^ s` for $s \in (0, 1)$. -/
theorem fracLinftyPolarPosGauge_rpow_add_le (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ξ η : E) :
    fracLinftyPolarPosGauge s (continuousRep u) (ξ + η) ^ s ≤
      fracLinftyPolarPosGauge s (continuousRep u) ξ ^ s +
        fracLinftyPolarPosGauge s (continuousRep u) η ^ s := by
  rw [fracLinftyPolarPosGauge_rpow hs.1.ne']
  refine csSup_le (Set.univ_nonempty.image _) ?_
  rintro _ ⟨⟨x, t⟩, -, rfl⟩
  set f := continuousRep u
  have hsplit : f (x + t.1 • (ξ + η)) - f x =
      (f ((x + t.1 • η) + t.1 • ξ) - f (x + t.1 • η)) + (f (x + t.1 • η) - f x) := by
    rw [smul_add, ← add_assoc, add_right_comm]; ring
  have htri : max (f (x + t.1 • (ξ + η)) - f x) 0 ≤
      max (f ((x + t.1 • η) + t.1 • ξ) - f (x + t.1 • η)) 0 + max (f (x + t.1 • η) - f x) 0 := by
    rw [hsplit]
    exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  calc max (f (x + t.1 • (ξ + η)) - f x) 0 / t.1 ^ s
      ≤ max (f ((x + t.1 • η) + t.1 • ξ) - f (x + t.1 • η)) 0 / t.1 ^ s +
          max (f (x + t.1 • η) - f x) 0 / t.1 ^ s := by
        rw [← add_div]; exact div_le_div_of_nonneg_right htri (Real.rpow_nonneg t.2.le s)
    _ ≤ fracLinftyPolarPosGauge s f ξ ^ s + fracLinftyPolarPosGauge s f η ^ s :=
        add_le_add (div_rpow_le_fracLinftyPolarPosGauge_rpow u hs (x + t.1 • η) ξ t.2)
          (div_rpow_le_fracLinftyPolarPosGauge_rpow u hs x η t.2)

theorem fracLinftyPolarNegGauge_rpow_add_le (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ξ η : E) :
    fracLinftyPolarNegGauge s (continuousRep u) (ξ + η) ^ s ≤
      fracLinftyPolarNegGauge s (continuousRep u) ξ ^ s +
        fracLinftyPolarNegGauge s (continuousRep u) η ^ s := by
  rw [← fracLinftyPolarPosGauge_neg, neg_add, ← fracLinftyPolarPosGauge_neg s _ ξ,
    ← fracLinftyPolarPosGauge_neg s _ η]
  exact fracLinftyPolarPosGauge_rpow_add_le u hs (-ξ) (-η)

/-- Continuity of `fracLinftyPolarPosGauge s (continuousRep u)` on $E$ for $s \in (0, 1)$. -/
theorem continuous_fracLinftyPolarPosGauge (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (fracLinftyPolarPosGauge s (continuousRep u)) := by
  set f := continuousRep u
  obtain ⟨M, hM1, hM⟩ := exists_holder_bound_continuousRep u
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hub : ∀ δ : E, fracLinftyPolarPosGauge s f δ ^ s ≤ M * ‖δ‖ ^ s := fun δ ↦ by
    refine (Real.rpow_le_rpow (fracLinftyPolarPosGauge_nonneg s f δ)
      (fracLinftyPolarPosGauge_le_fracLinftyPolarGauge u hs δ) hs.1.le).trans ?_
    rw [fracLinftyPolarGauge_rpow hs.1.ne']
    refine csSup_le (Set.univ_nonempty.image _) ?_
    rintro _ ⟨⟨x, t⟩, -, rfl⟩
    have h1 := hM (x + t.1 • δ) x s hs
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.le,
      Real.mul_rpow t.2.le (norm_nonneg δ)] at h1
    rw [div_le_iff₀ (Real.rpow_pos_of_pos t.2 s)]; linarith
  have hcont_rpow : Continuous (fun ξ : E ↦ fracLinftyPolarPosGauge s f ξ ^ s) := by
    rw [Metric.continuous_iff]
    intro ξ ε hε
    refine ⟨(ε / M) ^ (1 / s), Real.rpow_pos_of_pos (div_pos hε hM_pos) _, fun η hη ↦ ?_⟩
    rw [dist_eq_norm] at hη
    rw [Real.dist_eq, abs_lt]
    have h1 : fracLinftyPolarPosGauge s f η ^ s ≤
        fracLinftyPolarPosGauge s f (η - ξ) ^ s + fracLinftyPolarPosGauge s f ξ ^ s := by
      simpa only [sub_add_cancel] using fracLinftyPolarPosGauge_rpow_add_le u hs (η - ξ) ξ
    have h2 : fracLinftyPolarPosGauge s f ξ ^ s ≤
        fracLinftyPolarPosGauge s f (ξ - η) ^ s + fracLinftyPolarPosGauge s f η ^ s := by
      simpa only [sub_add_cancel] using fracLinftyPolarPosGauge_rpow_add_le u hs (ξ - η) η
    have hub2 := hub (ξ - η); rw [norm_sub_rev] at hub2
    have hpow : ‖η - ξ‖ ^ s < ((ε / M) ^ (1 / s)) ^ s :=
      Real.rpow_lt_rpow (norm_nonneg _) hη hs.1
    rw [← Real.rpow_mul (div_nonneg hε.le hM_pos.le), one_div_mul_cancel hs.1.ne',
      Real.rpow_one] at hpow
    have hlt : M * ‖η - ξ‖ ^ s < ε :=
      (mul_lt_mul_of_pos_left hpow hM_pos).trans_eq (mul_div_cancel₀ ε hM_pos.ne')
    exact ⟨by linarith [hub2], by linarith [hub (η - ξ)]⟩
  have heq : fracLinftyPolarPosGauge s f =
      fun ξ : E ↦ (fracLinftyPolarPosGauge s f ξ ^ s) ^ (1 / s) := by
    ext ξ
    rw [← Real.rpow_mul (fracLinftyPolarPosGauge_nonneg s f ξ), mul_one_div_cancel hs.1.ne',
      Real.rpow_one]
  rw [heq]; exact hcont_rpow.rpow_const fun _ ↦ Or.inr (one_div_nonneg.2 hs.1.le)

theorem continuous_fracLinftyPolarNegGauge (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (fracLinftyPolarNegGauge s (continuousRep u)) := by
  have heq : fracLinftyPolarNegGauge s (continuousRep u) =
      fun ξ ↦ fracLinftyPolarPosGauge s (continuousRep u) (-ξ) :=
    funext fun ξ ↦ (fracLinftyPolarPosGauge_neg s _ ξ).symm
  rw [heq]; exact (continuous_fracLinftyPolarPosGauge u hs).comp continuous_neg

theorem isStarSetBody_fracLinftyPolarPosBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Convex.IsStarSetBody (fracLinftyPolarPosBody s (continuousRep u)) :=
  Convex.IsStarSetBody.of_gauge (continuous_fracLinftyPolarPosGauge u hs)
    (fracLinftyPolarPosGauge_nonneg s _)
    (fun _ hc y ↦ fracLinftyPolarPosGauge_smul_pos hs.1 _ hc y)

theorem isStarSetBody_fracLinftyPolarNegBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Convex.IsStarSetBody (fracLinftyPolarNegBody s (continuousRep u)) := by
  rw [← neg_fracLinftyPolarPosBody]; exact (isStarSetBody_fracLinftyPolarPosBody u hs).neg

theorem zero_mem_interior_fracLinftyPolarPosBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (0 : E) ∈ interior (fracLinftyPolarPosBody s (continuousRep u)) :=
  (isStarSetBody_fracLinftyPolarPosBody u hs).zero_mem_interior

theorem zero_mem_interior_fracLinftyPolarNegBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (0 : E) ∈ interior (fracLinftyPolarNegBody s (continuousRep u)) :=
  (isStarSetBody_fracLinftyPolarNegBody u hs).zero_mem_interior

private theorem exists_closedBall_setIntegral_ge_two_thirds {g₁ g₂ : E → ℝ}
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume)
    (hg₁_nn : ∀ x, 0 ≤ g₁ x) (hg₂_nn : ∀ x, 0 ≤ g₂ x) :
    ∃ r > (1 : ℝ),
      (2 / 3 : ℝ) * (∫ x : E, g₁ x ∂volume) ≤
        (∫ x in Metric.closedBall (0 : E) r, g₁ x ∂volume) ∧
      (2 / 3 : ℝ) * (∫ x : E, g₂ x ∂volume) ≤
        (∫ x in Metric.closedBall (0 : E) r, g₂ x ∂volume) := by
  have hex : ∀ g : E → ℝ, Integrable g volume → (∀ x, 0 ≤ g x) →
      ∀ᶠ k : ℕ in atTop, (2 / 3 : ℝ) * (∫ x : E, g x ∂volume) ≤
        ∫ x in Metric.closedBall (0 : E) (k : ℝ), g x ∂volume := fun g hg hnn ↦ by
    rcases le_or_gt (∫ x : E, g x ∂volume) 0 with hle | hpos
    · refine Eventually.of_forall fun k ↦ ?_
      have h1 : (2 / 3 : ℝ) * ∫ x : E, g x ∂volume ≤ 0 := by linarith
      exact h1.trans (setIntegral_nonneg measurableSet_closedBall fun x _ ↦ hnn x)
    · set s : ℕ → Set E := fun k ↦ (Metric.closedBall (0 : E) (k : ℝ))ᶜ
      have hs_meas : ∀ k : ℕ, MeasurableSet (s k) := fun _ ↦ measurableSet_closedBall.compl
      have hs_anti : Antitone s := fun _ _ hij ↦
        compl_subset_compl.2 (closedBall_subset_closedBall (Nat.cast_le.2 hij))
      have hs_inter : (⋂ k : ℕ, s k) = ∅ := by
        ext x; simp only [s, mem_iInter, mem_compl_iff, mem_closedBall_zero_iff, not_le,
          mem_empty_iff_false, iff_false, not_forall]
        obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
        exact ⟨k, not_lt.2 hk⟩
      have htend0 : Tendsto (fun k : ℕ ↦ ∫ x in s k, g x ∂volume) atTop (𝓝 0) := by
        simpa [hs_inter] using Antitone.tendsto_setIntegral hs_meas hs_anti hg.integrableOn
      have htend_ball : Tendsto (fun k : ℕ ↦ ∫ x in Metric.closedBall (0 : E) (k : ℝ), g x ∂volume)
          atTop (𝓝 (∫ x : E, g x ∂volume)) := by
        have hsub := tendsto_const_nhds (x := ∫ x : E, g x ∂volume).sub htend0
        rw [sub_zero] at hsub
        refine hsub.congr fun k ↦ ?_
        linarith [integral_add_compl (s := Metric.closedBall (0 : E) (k : ℝ))
          measurableSet_closedBall hg]
      have hlt : (2 / 3 : ℝ) * (∫ x : E, g x ∂volume) < ∫ x : E, g x ∂volume := by linarith
      exact (htend_ball.eventually (Ioi_mem_nhds hlt)).mono fun _ hk ↦ hk.le
  obtain ⟨k, hk_ge2, hk₁, hk₂⟩ := ((eventually_ge_atTop 2).and
    ((hex g₁ hg₁ hg₁_nn).and (hex g₂ hg₂ hg₂_nn))).exists
  exact ⟨(k : ℝ), by exact_mod_cast (lt_of_lt_of_le one_lt_two hk_ge2), hk₁, hk₂⟩

private theorem add_setIntegral_shift_le_integral {g : E → ℝ} (hg : Integrable g volume)
    (hnn : ∀ x, 0 ≤ g x) {r₁ : ℝ} {w : E} (hw : 2 * r₁ < ‖w‖) :
    (∫ x in Metric.closedBall (0 : E) r₁, g x ∂volume) +
        (∫ x in Metric.closedBall (0 : E) r₁, g (x + w) ∂volume) ≤
      ∫ x : E, g x ∂volume := by
  set C : Set E := {z : E | z - w ∈ Metric.closedBall (0 : E) r₁}
  have hC_meas : MeasurableSet C :=
    measurableSet_closedBall.preimage (continuous_sub_right w).measurable
  have hdisj : Disjoint (Metric.closedBall (0 : E) r₁) C :=
    Set.disjoint_left.2 fun z hzA hzC ↦ by
      rw [mem_closedBall_zero_iff] at hzA
      have hzCw : ‖z - w‖ ≤ r₁ := mem_closedBall_zero_iff.1 hzC
      have htri : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by simpa only [sub_sub_cancel] using norm_sub_le z (z - w)
      linarith
  have hshift : ∫ z : E, C.indicator g z ∂volume =
      ∫ x in Metric.closedBall (0 : E) r₁, g (x + w) ∂volume := by
    rw [← integral_add_right_eq_self (C.indicator g) w,
      ← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ Metric.closedBall (0 : E) r₁
    · have hxw : x + w ∈ C := by simpa [C] using hx
      rw [indicator_of_mem hxw, indicator_of_mem hx]
    · have hxw : x + w ∉ C := by simpa [C] using hx
      rw [indicator_of_notMem hxw, indicator_of_notMem hx]
  rw [← integral_indicator measurableSet_closedBall, ← hshift,
    ← integral_add (hg.indicator measurableSet_closedBall) (hg.indicator hC_meas)]
  refine integral_mono ((hg.indicator measurableSet_closedBall).add (hg.indicator hC_meas)) hg
    fun z ↦ ?_
  by_cases hzA : z ∈ Metric.closedBall (0 : E) r₁
  · rw [indicator_of_mem hzA, indicator_of_notMem (hdisj.notMem_of_mem_left hzA), add_zero]
  · rw [indicator_of_notMem hzA, zero_add]
    exact Set.indicator_le_self' (fun _ _ ↦ hnn _) z

/-- Explicit $L^1$ directional lower bound on `fracLinftyPolarPosGauge s (continuousRep u)` on the
unit sphere for nonzero $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$ and $s \in (0, 1)$. -/
theorem exists_lower_bound_fracLinftyPolarPosGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    ∃ r₀ > 0, ∃ v > 0, ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ ξ : sphere (0 : E) 1,
      v ^ (1 / s) / r₀ ≤ fracLinftyPolarPosGauge s (continuousRep u) ξ.1 := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ ξ ↦ ?_⟩
    exfalso
    have h0 : ξ.1 = 0 := Subsingleton.elim _ _
    have h1 := mem_sphere_zero_iff_norm.1 ξ.2
    rw [h0, norm_zero] at h1; norm_num at h1
  · set f := continuousRep u
    set fpos : E → ℝ := fun x ↦ max (f x) 0
    set fneg : E → ℝ := fun x ↦ max (-f x) 0
    have hf1 : Integrable f volume :=
      memLp_one_iff_integrable.1 (memLp_one_continuousRep u hv1)
    have hfpos : Integrable fpos volume := hf1.pos_part
    have hfneg : Integrable fneg volume := hf1.neg.pos_part
    have habs_eq : (∫ x : E, |f x| ∂volume) =
        (∫ x : E, fpos x ∂volume) + ∫ x : E, fneg x ∂volume := by
      rw [← integral_add hfpos hfneg]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simpa only [Real.rpow_one] using abs_rpow_eq_posPart_add_negPart (f x) zero_lt_one
    have habs_pos : 0 < ∫ x : E, |f x| ∂volume := by
      set M := (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal
      have hM : 0 < M := toReal_eLpNorm_value_pos_of_ne_zero hu
      set S := superlevelAbsSet (1 / 2) u
      have hS_pos : 0 < (volume : Measure E).real S :=
        ENNReal.toReal_pos (volume_superlevelAbsSet_pos hu (by norm_num)).ne'
          (volume_superlevelAbsSet_lt_top hv1 hu (by norm_num)).ne
      have hlow : ((1 / 2 : ℝ) * M) * (volume : Measure E).real S ≤ ∫ x in S, |f x| ∂volume := by
        have hc : ∫ _ in S, (1 / 2 : ℝ) * M ∂(volume : Measure E) =
            ((1 / 2 : ℝ) * M) * (volume : Measure E).real S := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [← hc]
        exact setIntegral_mono_on
          (integrableOn_const (volume_superlevelAbsSet_lt_top hv1 hu (by norm_num)).ne)
          hf1.abs.integrableOn (measurableSet_superlevelAbsSet (1 / 2) u) fun x hx ↦ hx
      exact (mul_pos (by positivity) hS_pos).trans_le
        (hlow.trans (setIntegral_le_integral hf1.abs (.of_forall fun _ ↦ abs_nonneg _)))
    obtain ⟨r₁, hr₁_gt1, hpos_23, hneg_23⟩ :=
      exists_closedBall_setIntegral_ge_two_thirds hfpos hfneg
        (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
    set r : ℝ := r₁ + 1
    have hr_pos : 0 < r := by linarith
    set B₁ : Set E := Metric.closedBall (0 : E) r₁
    set B : Set E := Metric.closedBall (0 : E) r
    have hB_lt_top : (volume : Measure E) B < ⊤ := isCompact_closedBall (0 : E) r |>.measure_lt_top
    have hB_pos : 0 < (volume : Measure E).real B := by
      have hb : 0 < (volume : Measure E) (Metric.ball (0 : E) r) :=
        Metric.isOpen_ball.measure_pos (volume : Measure E) (Metric.nonempty_ball.2 hr_pos)
      exact ENNReal.toReal_pos (hb.trans_le (measure_mono Metric.ball_subset_closedBall)).ne'
        hB_lt_top.ne
    have hB₁_lt_top : (volume : Measure E) B₁ < ⊤ :=
      (measure_mono (closedBall_subset_closedBall (by dsimp [r]; linarith))).trans_lt hB_lt_top
    have hB₁_le_B : (volume : Measure E).real B₁ ≤ (volume : Measure E).real B :=
      ENNReal.toReal_mono hB_lt_top.ne
        (measure_mono (closedBall_subset_closedBall (by dsimp [r]; linarith)))
    set v : ℝ := (∫ x : E, |f x| ∂volume) / (6 * (volume : Measure E).real B)
    have hv_pos : 0 < v := div_pos habs_pos (mul_pos (by norm_num) hB_pos)
    set t₀ : ℝ := 2 * r
    have ht₀_pos : 0 < t₀ := mul_pos two_pos hr_pos
    refine ⟨t₀, ht₀_pos, v, hv_pos, fun s hs ξ ↦ ?_⟩
    set Q : ℝ := t₀ ^ s * fracLinftyPolarPosGauge s f ξ.1 ^ s
    have hQ_nn : 0 ≤ Q :=
      mul_nonneg (Real.rpow_nonneg ht₀_pos.le s)
        (Real.rpow_nonneg (fracLinftyPolarPosGauge_nonneg s f ξ.1) s)
    have ht₀_gt : 2 * r₁ < t₀ := by dsimp [t₀, r]; linarith
    have hw_pos : 2 * r₁ < ‖t₀ • ξ.1‖ := by
      rwa [norm_smul, mem_sphere_zero_iff_norm.1 ξ.2, mul_one, Real.norm_of_nonneg ht₀_pos.le]
    have hw_neg : 2 * r₁ < ‖-(t₀ • ξ.1)‖ := by rwa [norm_neg]
    have hmax_sub : ∀ a b : ℝ, max a 0 - max b 0 ≤ max (a - b) 0 := fun a b ↦
      sub_le_iff_le_add.2 (max_le (by linarith [le_max_left b 0, le_max_left (a - b) 0])
        (add_nonneg (le_max_right _ _) (le_max_right _ _)))
    have h_est_pos : (1 / 3 : ℝ) * (∫ x : E, fpos x ∂volume) ≤ (volume : Measure E).real B * Q := by
      have htail := add_setIntegral_shift_le_integral hfpos (fun _ ↦ le_max_right _ _) hw_neg
      have hdiff_low : (1 / 3 : ℝ) * (∫ x : E, fpos x ∂volume) ≤
          ∫ x in B₁, (fpos x - fpos (x + -(t₀ • ξ.1))) ∂volume := by
        rw [integral_sub hfpos.integrableOn
          ((hfpos.comp_add_right (-(t₀ • ξ.1))).integrableOn)]
        linarith
      have hpt : ∀ x ∈ B₁, fpos x - fpos (x + -(t₀ • ξ.1)) ≤ Q := fun x _ ↦ by
        have h1 : fpos x - fpos (x + -(t₀ • ξ.1)) ≤
            max (f ((x - t₀ • ξ.1) + t₀ • ξ.1) - f (x - t₀ • ξ.1)) 0 := by
          dsimp only [fpos]; rw [← sub_eq_add_neg]
          exact (hmax_sub (f x) (f (x - t₀ • ξ.1))).trans_eq (by rw [sub_add_cancel])
        have h2 := (div_le_iff₀ (Real.rpow_pos_of_pos ht₀_pos s)).1
          (div_rpow_le_fracLinftyPolarPosGauge_rpow u hs (x - t₀ • ξ.1) ξ.1 ht₀_pos)
        exact h1.trans (h2.trans_eq (mul_comm _ _))
      have hint_le : ∫ x in B₁, (fpos x - fpos (x + -(t₀ • ξ.1))) ∂volume ≤
          (volume : Measure E).real B₁ * Q := by
        have hc : ∫ _ in B₁, Q ∂(volume : Measure E) = (volume : Measure E).real B₁ * Q := by
          rw [setIntegral_const, smul_eq_mul]
        rw [← hc]
        exact setIntegral_mono_on
          (hfpos.integrableOn.sub (hfpos.comp_add_right (-(t₀ • ξ.1))).integrableOn)
          (integrableOn_const hB₁_lt_top.ne) measurableSet_closedBall hpt
      exact hdiff_low.trans (hint_le.trans (mul_le_mul_of_nonneg_right hB₁_le_B hQ_nn))
    have h_est_neg : (1 / 3 : ℝ) * (∫ x : E, fneg x ∂volume) ≤ (volume : Measure E).real B * Q := by
      have htail := add_setIntegral_shift_le_integral hfneg (fun _ ↦ le_max_right _ _) hw_pos
      have hdiff_low : (1 / 3 : ℝ) * (∫ x : E, fneg x ∂volume) ≤
          ∫ x in B₁, (fneg x - fneg (x + t₀ • ξ.1)) ∂volume := by
        rw [integral_sub hfneg.integrableOn ((hfneg.comp_add_right (t₀ • ξ.1)).integrableOn)]
        linarith
      have hpt : ∀ x ∈ B₁, fneg x - fneg (x + t₀ • ξ.1) ≤ Q := fun x _ ↦ by
        have h1 : fneg x - fneg (x + t₀ • ξ.1) ≤ max (f (x + t₀ • ξ.1) - f x) 0 := by
          simpa only [fneg, neg_sub_neg] using hmax_sub (-f x) (-f (x + t₀ • ξ.1))
        have h2 := (div_le_iff₀ (Real.rpow_pos_of_pos ht₀_pos s)).1
          (div_rpow_le_fracLinftyPolarPosGauge_rpow u hs x ξ.1 ht₀_pos)
        exact h1.trans (h2.trans_eq (mul_comm _ _))
      have hint_le : ∫ x in B₁, (fneg x - fneg (x + t₀ • ξ.1)) ∂volume ≤
          (volume : Measure E).real B₁ * Q := by
        have hc : ∫ _ in B₁, Q ∂(volume : Measure E) = (volume : Measure E).real B₁ * Q := by
          rw [setIntegral_const, smul_eq_mul]
        rw [← hc]
        exact setIntegral_mono_on
          (hfneg.integrableOn.sub (hfneg.comp_add_right (t₀ • ξ.1)).integrableOn)
          (integrableOn_const hB₁_lt_top.ne) measurableSet_closedBall hpt
      exact hdiff_low.trans (hint_le.trans (mul_le_mul_of_nonneg_right hB₁_le_B hQ_nn))
    have hv_le_Q : v ≤ Q := by
      dsimp [v]
      have hsum : (1 / 3 : ℝ) * (∫ x : E, |f x| ∂volume) ≤ 2 * (volume : Measure E).real B * Q := by
        rw [habs_eq]; linarith
      have hdiv : (∫ x : E, |f x| ∂volume) ≤ 6 * (volume : Measure E).real B * Q := by linarith
      exact (div_le_iff₀ (mul_pos (by norm_num) hB_pos)).2
        (by simpa only [mul_comm Q, mul_assoc] using hdiv)
    have hquot : v / t₀ ^ s ≤ fracLinftyPolarPosGauge s f ξ.1 ^ s :=
      (div_le_iff₀ (Real.rpow_pos_of_pos ht₀_pos s)).2 (by simpa only [Q, mul_comm] using hv_le_Q)
    have hrpow := Real.rpow_le_rpow (div_nonneg hv_pos.le (Real.rpow_nonneg ht₀_pos.le s))
      hquot (one_div_nonneg.2 hs.1.le)
    rwa [Real.div_rpow hv_pos.le (Real.rpow_nonneg ht₀_pos.le s),
      ← Real.rpow_mul ht₀_pos.le, ← Real.rpow_mul (fracLinftyPolarPosGauge_nonneg s f ξ.1),
      mul_one_div_cancel hs.1.ne', Real.rpow_one, Real.rpow_one] at hrpow

theorem exists_lower_bound_fracLinftyPolarNegGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    ∃ r₀ > 0, ∃ v > 0, ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ ξ : sphere (0 : E) 1,
      v ^ (1 / s) / r₀ ≤ fracLinftyPolarNegGauge s (continuousRep u) ξ.1 := by
  obtain ⟨r₀, hr₀, v, hv, hlow⟩ := exists_lower_bound_fracLinftyPolarPosGauge hv1 hu
  exact ⟨r₀, hr₀, v, hv, fun s hs ξ ↦ by
    rw [← fracLinftyPolarPosGauge_neg]
    exact hlow s hs ⟨-ξ.1, by simp⟩⟩

theorem fracLinftyPolarPosGauge_pos_of_mem_sphere {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ξ : sphere (0 : E) 1) :
    0 < fracLinftyPolarPosGauge s (continuousRep u) ξ.1 := by
  obtain ⟨r₀, hr₀, v, hv, hlow⟩ := exists_lower_bound_fracLinftyPolarPosGauge hv1 hu
  exact (div_pos (Real.rpow_pos_of_pos hv (1 / s)) hr₀).trans_le (hlow s hs ξ)

theorem fracLinftyPolarNegGauge_pos_of_mem_sphere {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ξ : sphere (0 : E) 1) :
    0 < fracLinftyPolarNegGauge s (continuousRep u) ξ.1 := by
  rw [← fracLinftyPolarPosGauge_neg]
  exact fracLinftyPolarPosGauge_pos_of_mem_sphere hv1 hu hs ⟨-ξ.1, by simp⟩

/-- For any nonzero $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$ and $s \in (0, 1)$,
`fracLinftyPolarPosBody s (continuousRep u)` is a bounded star body. -/
theorem isBoundedStarBody_fracLinftyPolarPosBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Convex.IsBoundedStarBody (fracLinftyPolarPosBody s (continuousRep u)) :=
  Convex.IsBoundedStarBody.of_gauge_pos (continuous_fracLinftyPolarPosGauge u hs)
    (fracLinftyPolarPosGauge_nonneg s _)
    (fun _ hc y ↦ fracLinftyPolarPosGauge_smul_pos hs.1 _ hc y)
    (fracLinftyPolarPosGauge_pos_of_mem_sphere hv1 hu hs)

/-- For any nonzero $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$ and $s \in (0, 1)$,
`fracLinftyPolarNegBody s (continuousRep u)` is a bounded star body. -/
theorem isBoundedStarBody_fracLinftyPolarNegBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Convex.IsBoundedStarBody (fracLinftyPolarNegBody s (continuousRep u)) := by
  rw [← neg_fracLinftyPolarPosBody]; exact (isBoundedStarBody_fracLinftyPolarPosBody hv1 hu hs).neg

/-- Uniform lower bound on `fracLinftyPolarPosGauge s (continuousRep u)` on $\mathbb{S}_E$ as
$s \to 1^-$. -/
theorem exists_uniform_lower_bound_fracLinftyPolarPosGauge
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    ∃ c₀ > 0, ∃ s₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Set.Ioo s₀ 1, ∀ ξ : sphere (0 : E) 1,
      c₀ ≤ fracLinftyPolarPosGauge s (continuousRep u) ξ.1 := by
  obtain ⟨r₀, hr₀, v, hv, hlow⟩ := exists_lower_bound_fracLinftyPolarPosGauge hv1 hu
  have htend : Tendsto (fun s : ℝ ↦ v ^ (1 / s) / r₀) (𝓝 1) (𝓝 (v / r₀)) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ v ^ (1 / s) / r₀) 1 :=
      (continuousAt_const.rpow (continuousAt_const.div continuousAt_id one_ne_zero)
        (Or.inl hv.ne')).div_const r₀
    simpa only [div_one, Real.rpow_one] using hcont.tendsto
  have hpos : 0 < v / (2 * r₀) := div_pos hv (mul_pos two_pos hr₀)
  have hlt : v / (2 * r₀) < v / r₀ := by
    rw [show v / (2 * r₀) = (v / r₀) / 2 by ring]; exact half_lt_self (div_pos hv hr₀)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhds_nhds.1 htend ((v / r₀) - v / (2 * r₀)) (sub_pos.2 hlt)
  set s₀ : ℝ := max (1 / 2) (1 - δ / 2)
  have hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  refine ⟨v / (2 * r₀), hpos, s₀, hs₀, fun s hs ξ ↦ ?_⟩
  have hs_dist : dist s 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.2 hs.2)]
    linarith [(le_max_right (1 / 2) (1 - δ / 2)).trans_lt hs.1]
  have hclose := hδ hs_dist
  rw [Real.dist_eq, abs_lt] at hclose
  exact (by linarith : v / (2 * r₀) ≤ v ^ (1 / s) / r₀).trans
    (hlow s ⟨hs₀.1.trans hs.1, hs.2⟩ ξ)

theorem exists_uniform_lower_bound_fracLinftyPolarNegGauge
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    ∃ c₀ > 0, ∃ s₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Set.Ioo s₀ 1, ∀ ξ : sphere (0 : E) 1,
      c₀ ≤ fracLinftyPolarNegGauge s (continuousRep u) ξ.1 := by
  obtain ⟨c₀, hc₀, s₀, hs₀, hlow⟩ := exists_uniform_lower_bound_fracLinftyPolarPosGauge hv1 hu
  exact ⟨c₀, hc₀, s₀, hs₀, fun s hs ξ ↦ by
    rw [← fracLinftyPolarPosGauge_neg]
    exact hlow s hs ⟨-ξ.1, by simp⟩⟩

/-- Uniform centered-ball containment of `fracLinftyPolarPosBody s (continuousRep u)` for all
$s \in (s_0, 1)$. -/
theorem exists_fracLinftyPolarPosBody_subset_closedBall
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    ∃ c > 0, ∃ s₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Set.Ioo s₀ 1,
      fracLinftyPolarPosBody s (continuousRep u) ⊆ Metric.closedBall (0 : E) c := by
  obtain ⟨c₀, hc₀, s₀, hs₀, hlow⟩ := exists_uniform_lower_bound_fracLinftyPolarPosGauge hv1 hu
  refine ⟨c₀⁻¹, inv_pos.2 hc₀, s₀, hs₀, fun s hs x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  by_cases hx0 : x = 0
  · subst hx0; simpa using inv_nonneg.2 hc₀.le
  · have hnorm : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hu_sph : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm.ne']
    have hhom := fracLinftyPolarPosGauge_smul_pos (hs₀.1.trans hs.1)
      (continuousRep u) hnorm (‖x‖⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul] at hhom
    have hle : ‖x‖ * c₀ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hlow s hs ⟨‖x‖⁻¹ • x, hu_sph⟩) hnorm.le).trans
        (hhom.symm.trans_le hx)
    exact (le_div_iff₀ hc₀).2 hle |>.trans_eq (one_div c₀)

theorem exists_fracLinftyPolarNegBody_subset_closedBall
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    ∃ c > 0, ∃ s₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Set.Ioo s₀ 1,
      fracLinftyPolarNegBody s (continuousRep u) ⊆ Metric.closedBall (0 : E) c := by
  obtain ⟨c, hc, s₀, hs₀, hsub⟩ := exists_fracLinftyPolarPosBody_subset_closedBall hv1 hu
  refine ⟨c, hc, s₀, hs₀, fun s hs x hx ↦ ?_⟩
  rw [← neg_fracLinftyPolarPosBody, Set.mem_neg] at hx
  simpa [mem_closedBall_zero_iff] using hsub s hs hx

/-- Joint uniform centered-ball containment of both asymmetric $s$-fractional $L^\infty$ polar
projection bodies $\Pi^{*,s}_{\infty,\pm} u$ for $s \in (s_0, 1)$. -/
theorem exists_fracLinftyPolarPosNegBody_subset_closedBall
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    ∃ c > 0, ∃ s₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Set.Ioo s₀ 1,
      fracLinftyPolarPosBody s (continuousRep u) ⊆ Metric.closedBall (0 : E) c ∧
        fracLinftyPolarNegBody s (continuousRep u) ⊆ Metric.closedBall (0 : E) c := by
  obtain ⟨c, hc, s₀, hs₀, hsub⟩ := exists_fracLinftyPolarPosBody_subset_closedBall hv1 hu
  refine ⟨c, hc, s₀, hs₀, fun s hs ↦ ⟨hsub s hs, fun x hx ↦ ?_⟩⟩
  rw [← neg_fracLinftyPolarPosBody, Set.mem_neg] at hx
  simpa [mem_closedBall_zero_iff] using hsub s hs hx

/-- Identification of the $s$-star dilation factor of `fracLinftyPolarPosBody` with the positive
one-sided anisotropic $s$-Hölder seminorm. -/
theorem starDilationFactor_fracLinftyPolarPosBody_eq_anisoHolderPosSeminorm
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {K : Set E} (hK : Convex.IsBoundedStarBody K)
    (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    Convex.starDilationFactor s K
        (fracLinftyPolarPosBody s (continuousRep u)) =
      Convex.anisoHolderPosSeminorm s K (continuousRep u) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hemp1 : IsEmpty (sphere (0 : E) 1) := ⟨fun ξ ↦ by
      have h0 : ξ.1 = 0 := Subsingleton.elim _ _
      have h1 := mem_sphere_zero_iff_norm.1 ξ.2
      rw [h0, norm_zero] at h1; norm_num at h1⟩
    have hemp2 : IsEmpty {p : E × E // p.1 ≠ p.2} := ⟨fun p ↦ p.2 (Subsingleton.elim _ _)⟩
    rw [Convex.starDilationFactor_def, Convex.anisoHolderPosSeminorm_def]
    simp [Set.range_eq_empty]
  · set f := continuousRep u
    set L := fracLinftyPolarPosBody s f
    have hL_star : Convex.IsStarSetBody L := isStarSetBody_fracLinftyPolarPosBody u hs
    refine le_antisymm ?_ ?_
    · rw [Convex.starDilationFactor_def]
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      have hne : (Set.univ : Set (sphere (0 : E) 1)).Nonempty :=
        ⟨⟨‖v‖⁻¹ • v, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩, mem_univ _⟩
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨ξ, -, rfl⟩
      have hξ0 : ξ.1 ≠ 0 := by
        intro h0; have h1 := mem_sphere_zero_iff_norm.1 ξ.2
        rw [h0, norm_zero] at h1; norm_num at h1
      have hgK_pos : 0 < (Convex.erayGauge K ξ.1).toReal := hK.toReal_erayGauge_pos hξ0
      dsimp only [L]
      rw [toReal_erayGauge_fracLinftyPolarPosBody hs.1 f ξ.1,
        Real.rpow_neg hgK_pos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hgK_pos s),
        mul_comm, fracLinftyPolarPosGauge_rpow hs.1.ne']
      refine csSup_le (Set.univ_nonempty.image _) ?_
      rintro _ ⟨⟨x, t⟩, -, rfl⟩
      dsimp only
      rw [div_le_iff₀ (Real.rpow_pos_of_pos t.2 s), mul_assoc,
        ← Real.mul_rpow hgK_pos.le t.2.le, mul_comm (Convex.erayGauge K ξ.1).toReal t.1]
      have hhomK : (Convex.erayGauge K ((x + t.1 • ξ.1) - x)).toReal =
          t.1 * (Convex.erayGauge K ξ.1).toReal := by
        rw [add_sub_cancel_left]
        have h1 := Convex.erayGauge_smul_pos K (Real.toNNReal_pos.2 t.2) ξ.1
        rw [Real.coe_toNNReal t.1 t.2.le] at h1
        rw [h1, ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal t.1 t.2.le]
      rw [← hhomK]
      exact max_continuousRep_sub_le_anisoHolderPosSeminorm u hs hK (x + t.1 • ξ.1) x
    · rw [anisoHolderPosSeminorm_le_iff u hs hK
        (Convex.starDilationFactor_nonneg s K L)]
      intro x y
      by_cases hxy : x = y
      · subst hxy
        simp [Convex.erayGauge_zero_of_zero_mem hK.zero_mem, Real.zero_rpow hs.1.ne']
      · set t : ℝ := ‖x - y‖
        have ht : 0 < t := norm_pos_iff.2 (sub_ne_zero.2 hxy)
        set ξ : sphere (0 : E) 1 := ⟨t⁻¹ • (x - y), by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg ht.le,
            inv_mul_cancel₀ ht.ne']⟩
        have hxy_eq : x - y = t • ξ.1 := by
          dsimp [ξ]; rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
        have hx_eq : x = y + t • ξ.1 := by rw [← hxy_eq]; abel
        have hξ0 : ξ.1 ≠ 0 := fun h0 ↦ by
          have h1 := mem_sphere_zero_iff_norm.1 ξ.2
          rw [h0, norm_zero] at h1; norm_num at h1
        have hgK_pos : 0 < (Convex.erayGauge K ξ.1).toReal := hK.toReal_erayGauge_pos hξ0
        have hhomK : (Convex.erayGauge K (x - y)).toReal = t * (Convex.erayGauge K ξ.1).toReal := by
          rw [hxy_eq]
          have h1 := Convex.erayGauge_smul_pos K (Real.toNNReal_pos.2 ht) ξ.1
          rw [Real.coe_toNNReal t ht.le] at h1
          rw [h1, ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal t ht.le]
        have h1 : max (f x - f y) 0 ≤ t ^ s * (Convex.erayGauge L ξ.1).toReal ^ s := by
          dsimp only [L]
          rw [hx_eq, toReal_erayGauge_fracLinftyPolarPosBody hs.1 f ξ.1]
          exact ((div_le_iff₀ (Real.rpow_pos_of_pos ht s)).1
            (div_rpow_le_fracLinftyPolarPosGauge_rpow u hs y ξ.1 ht)).trans_eq (mul_comm _ _)
        have h2 := Convex.le_starDilationFactor hs.1.le hK hL_star ξ
        rw [Real.rpow_neg hgK_pos.le,
          inv_mul_le_iff₀ (Real.rpow_pos_of_pos hgK_pos s)] at h2
        calc max (f x - f y) 0
            ≤ t ^ s * (Convex.erayGauge L ξ.1).toReal ^ s := h1
          _ ≤ t ^ s * ((Convex.erayGauge K ξ.1).toReal ^ s * Convex.starDilationFactor s K L) :=
              mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht.le s)
          _ = Convex.starDilationFactor s K L * (Convex.erayGauge K (x - y)).toReal ^ s := by
              rw [hhomK, Real.mul_rpow ht.le hgK_pos.le]; ring

/-- Identification of the $s$-star dilation factor of `fracLinftyPolarNegBody` with the negative
one-sided anisotropic $s$-Hölder seminorm. -/
theorem starDilationFactor_fracLinftyPolarNegBody_eq_anisoHolderNegSeminorm
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {K : Set E} (hK : Convex.IsBoundedStarBody K)
    (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    Convex.starDilationFactor s K
        (fracLinftyPolarNegBody s (continuousRep u)) =
      Convex.anisoHolderNegSeminorm s K (continuousRep u) := by
  rw [← Convex.starDilationFactor_neg_neg, neg_fracLinftyPolarNegBody,
    starDilationFactor_fracLinftyPolarPosBody_eq_anisoHolderPosSeminorm hs hK.neg u,
    ← Convex.anisoHolderNegSeminorm_eq_pos_neg_set]

/-- Spherical ratio representation of `starDilation K (linftyPolarPosBody u)`. -/
theorem starDilation_linftyPolarPosBody_eq_sSup_sphere (K : Set E)
    (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    Convex.starDilation K (linftyPolarPosBody u) =
      sSup ((fun ξ : sphere (0 : E) 1 ↦
        linftyPolarPosGauge u ξ.1 / (Convex.erayGauge K ξ.1).toReal) '' Set.univ) := by
  rw [Convex.starDilation_def, Convex.starDilationFactor_def]
  congr 1; ext y
  simp [toReal_erayGauge_linftyPolarPosBody, Real.rpow_neg_one, div_eq_inv_mul]

/-- Spherical ratio representation of `starDilation K (linftyPolarNegBody u)`. -/
theorem starDilation_linftyPolarNegBody_eq_sSup_sphere (K : Set E)
    (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    Convex.starDilation K (linftyPolarNegBody u) =
      sSup ((fun ξ : sphere (0 : E) 1 ↦
        linftyPolarNegGauge u ξ.1 / (Convex.erayGauge K ξ.1).toReal) '' Set.univ) := by
  rw [Convex.starDilation_def, Convex.starDilationFactor_def]
  congr 1; ext y
  simp [toReal_erayGauge_linftyPolarNegBody, Real.rpow_neg_one, div_eq_inv_mul]

end FracLinftyAsymRegularityAndDilation

/-! ### 4. Fractional $L^p$ asymmetric regularity and uniform centered-ball containment -/

section FracLpAsymRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Decomposition
`fracLpPolarGauge s p f ξ ^ (p * s) = fracLpPolarPosGauge ^ (p * s) + fracLpPolarNegGauge ^ (p * s)`
for $s \in (0, 1)$ and $1 \le p$. -/
theorem fracLpPolarGauge_rpow_eq_add {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p) (ξ : E) :
    fracLpPolarGauge s p (continuousRep u) ξ ^ (p * s) =
      fracLpPolarPosGauge s p (continuousRep u) ξ ^ (p * s) +
        fracLpPolarNegGauge s p (continuousRep u) ξ ^ (p * s) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set f := continuousRep u
  have hf_p : MemLp f (ENNReal.ofReal p) volume :=
    memLp_continuousRep_of_one u hv1
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
  have hint_pos := integrableOn_Ioi_rpow_mul_integral_posPart_sub_rpow u hv1 hg1 ξ hp hs
  have hint_neg : IntegrableOn (fun t : ℝ ↦ t ^ (-(p * s) - 1) *
      ∫ x : E, max (-(f (x + t • ξ) - f x)) 0 ^ p ∂(volume : Measure E)) (Set.Ioi 0) := by
    refine (integrableOn_Ioi_rpow_mul_integral_posPart_sub_rpow u hv1 hg1 (-ξ) hp
      hs).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only; congr 1
    rw [← integral_add_right_eq_self (fun x : E ↦ max (f (x + t • (-ξ)) - f x) 0 ^ p) (t • ξ)]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; simp [smul_neg, neg_sub])
  rw [fracLpPolarGauge_rpow hs hp0, fracLpPolarPosGauge_rpow hs hp0,
    fracLpPolarNegGauge_rpow hs hp0, ← mul_add, ← integral_add hint_pos hint_neg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [← mul_add]; congr 1
  have hdiff_p : MemLp (fun x : E ↦ f (x + t • ξ) - f x) (ENNReal.ofReal p) volume :=
    (hf_p.comp_measurePreserving (measurePreserving_add_right volume (t • ξ))).sub hf_p
  have hx_pos : Integrable (fun x : E ↦ max (f (x + t • ξ) - f x) 0 ^ p) volume := by
    have h := hdiff_p.pos_part.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
    simp only [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (le_max_right _ _)] at h
    exact h.congr (.of_forall fun _ ↦ rfl)
  have hx_neg : Integrable (fun x : E ↦ max (-(f (x + t • ξ) - f x)) 0 ^ p) volume := by
    have h := hdiff_p.neg.pos_part.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
    simp only [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (le_max_right _ _)] at h
    exact h.congr (.of_forall fun _ ↦ rfl)
  rw [← integral_add hx_pos hx_neg]
  exact integral_congr_ae (.of_forall fun x ↦ abs_rpow_eq_posPart_add_negPart _ hp0)

theorem fracLpPolarPosGauge_le_fracLpPolarGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p) (ξ : E) :
    fracLpPolarPosGauge s p (continuousRep u) ξ ≤
      fracLpPolarGauge s p (continuousRep u) ξ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hps : 0 < p * s := mul_pos hp0 hs.1
  set f := continuousRep u
  have hle : fracLpPolarPosGauge s p f ξ ^ (p * s) ≤ fracLpPolarGauge s p f ξ ^ (p * s) := by
    rw [fracLpPolarGauge_rpow_eq_add hv1 hg1 hs hp ξ]
    exact le_add_of_nonneg_right
      (Real.rpow_nonneg (fracLpPolarNegGauge_nonneg hs.2.le hp0.le f ξ) _)
  have hroot := Real.rpow_le_rpow
    (Real.rpow_nonneg (fracLpPolarPosGauge_nonneg hs.2.le hp0.le f ξ) _) hle
    (one_div_nonneg.2 hps.le)
  rwa [← Real.rpow_mul (fracLpPolarPosGauge_nonneg hs.2.le hp0.le f ξ),
    ← Real.rpow_mul (fracLpPolarGauge_nonneg hs.2.le hp0.le f ξ),
    mul_one_div_cancel hps.ne', Real.rpow_one, Real.rpow_one] at hroot

theorem fracLpPolarNegGauge_le_fracLpPolarGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p) (ξ : E) :
    fracLpPolarNegGauge s p (continuousRep u) ξ ≤
      fracLpPolarGauge s p (continuousRep u) ξ := by
  rw [← fracLpPolarPosGauge_neg, ← fracLpPolarGauge_neg]
  exact fracLpPolarPosGauge_le_fracLpPolarGauge hv1 hg1 hs hp (-ξ)

theorem fracLpPolarBody_subset_fracLpPolarPosBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p) :
    fracLpPolarBody s p (continuousRep u) ⊆
      fracLpPolarPosBody s p (continuousRep u) :=
  fun _ hξ ↦ (fracLpPolarPosGauge_le_fracLpPolarGauge hv1 hg1 hs hp _).trans hξ

theorem fracLpPolarBody_subset_fracLpPolarNegBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p) :
    fracLpPolarBody s p (continuousRep u) ⊆
      fracLpPolarNegBody s p (continuousRep u) :=
  fun _ hξ ↦ (fracLpPolarNegGauge_le_fracLpPolarGauge hv1 hg1 hs hp _).trans hξ

/-- Continuity of `fracLpPolarPosGauge s p (continuousRep u)` on $E$ for $s \in (0, 1)$ and
$1 \le p$. -/
theorem continuous_fracLpPolarPosGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p) :
    Continuous (fracLpPolarPosGauge s p (continuousRep u)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := by simpa only [q, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have : Fact (1 ≤ q) := ⟨hq1⟩
  set f := continuousRep u
  have hf_p : MemLp f q volume := memLp_continuousRep_of_one u hv1 hq1
  set F_lp : Lp ℝ q volume := hf_p.toLp f
  have hI_abs : ∀ (ξ : E) (t : ℝ),
      ∫ x : E, |f (x + t • ξ) - f x| ^ p ∂(volume : Measure E) =
        ‖(volume : Measure E).translateLp q (t • ξ) F_lp - F_lp‖ ^ p := by
    intro ξ t
    set D := (volume : Measure E).translateLp q (t • ξ) F_lp - F_lp
    have hnorm := Lp.integral_norm_rpow_eq_norm_rpow
      (by simpa [q] using hp0) ENNReal.ofReal_ne_top D
    rw [ENNReal.toReal_ofReal hp0.le] at hnorm; rw [← hnorm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((volume : Measure E).translateLp q (t • ξ) F_lp) F_lp,
      Measure.coeFn_translateLp (mu := (volume : Measure E)) (p := q) (t • ξ) F_lp,
      (measurePreserving_add_right volume (t • ξ)).quasiMeasurePreserving.ae_eq_comp
        hf_p.coeFn_toLp, hf_p.coeFn_toLp] with x hsub htr htrf hfx
    dsimp only [Function.comp_apply] at htr htrf
    simp only [D, hsub, Pi.sub_apply, htr, F_lp, htrf, hfx, Real.norm_eq_abs]
  have hF_norm : ‖F_lp‖ ^ p = ∫ x : E, |f x| ^ p ∂(volume : Measure E) := by
    have h := Lp.integral_norm_rpow_eq_norm_rpow (by simpa [q] using hp0) ENNReal.ofReal_ne_top F_lp
    rw [ENNReal.toReal_ofReal hp0.le] at h; rw [← h]
    exact integral_congr_ae (hf_p.coeFn_toLp.mono fun _ hx ↦ by simp [F_lp, hx, Real.norm_eq_abs])
  have hg_p : MemLp (TauCeti.W1p.gradient u : E → E) q volume :=
    hg1.of_one_top ((Lp.memLp (TauCeti.W1p.gradient u)).mono_measure (by simp)) hq1
  have hint_g : Integrable (fun x : E ↦ ‖TauCeti.W1p.gradient u x‖ ^ p) volume := by
    simpa only [q, ENNReal.toReal_ofReal hp0.le] using
      hg_p.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  set G_norm : ℝ := ∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ p ∂(volume : Measure E)
  set F_norm : ℝ := 2 ^ p * ∫ x : E, |f x| ^ p ∂(volume : Measure E)
  set H : E → ℝ → ℝ := fun ξ t ↦
    t ^ (-(p * s) - 1) * ∫ x : E, max (f (x + t • ξ) - f x) 0 ^ p ∂(volume : Measure E)
  have hcont_int : Continuous (fun ξ : E ↦ ∫ t in Set.Ioi (0 : ℝ), H ξ t) := by
    refine continuous_iff_continuousAt.2 fun ξ₀ ↦ ?_
    set R : ℝ := ‖ξ₀‖ + 1
    have hR : 0 ≤ R := by positivity
    set bound : ℝ → ℝ := fun t ↦
      (Set.Ioc (0 : ℝ) 1).indicator (fun t ↦ R ^ p * G_norm * t ^ (p * (1 - s) - 1)) t +
        (Set.Ioi (1 : ℝ)).indicator (fun t ↦ F_norm * t ^ (-(p * s) - 1)) t
    have hmeas : ∀ᶠ ξ in 𝓝 ξ₀,
        AEStronglyMeasurable (H ξ) ((volume : Measure ℝ).restrict (Set.Ioi 0)) :=
      .of_forall fun ξ ↦
        (integrableOn_Ioi_rpow_mul_integral_posPart_sub_rpow u hv1 hg1 ξ hp
          hs).aestronglyMeasurable
    have hdom_int : Integrable bound ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
      have hexp1 : -1 < p * (1 - s) - 1 := by linarith [mul_pos hp0 (sub_pos.2 hs.2)]
      have hrpow1 : IntegrableOn (fun t : ℝ ↦ (R ^ p * G_norm) * t ^ (p * (1 - s) - 1))
          (Set.Ioc 0 1) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
          (intervalIntegral.intervalIntegrable_rpow' hexp1)).const_mul _
      have hexp2 : -(p * s) - 1 < -1 := by linarith [mul_pos hp0 hs.1]
      have hrpow2 : IntegrableOn (fun t : ℝ ↦ F_norm * t ^ (-(p * s) - 1)) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt hexp2 zero_lt_one).const_mul _
      exact (((integrable_indicator_iff measurableSet_Ioc).2 hrpow1).mono_measure
        Measure.restrict_le_self).add
        (((integrable_indicator_iff measurableSet_Ioi).2 hrpow2).mono_measure
          Measure.restrict_le_self)
    have hbound : ∀ᶠ ξ in 𝓝 ξ₀, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Ioi 0),
        ‖H ξ t‖ ≤ bound t := by
      filter_upwards [Metric.ball_mem_nhds ξ₀ zero_lt_one] with ξ hξ
      have hξR : ‖ξ‖ ≤ R := by
        rw [mem_ball, dist_eq_norm] at hξ
        linarith [norm_sub_norm_le ξ ξ₀]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p))]
      have hpos_le_abs : ∫ x : E, max (f (x + t • ξ) - f x) 0 ^ p ∂(volume : Measure E) ≤
          ∫ x : E, |f (x + t • ξ) - f x| ^ p ∂(volume : Measure E) := by
        have hd := (hf_p.comp_measurePreserving (measurePreserving_add_right volume (t • ξ))).sub
          hf_p
        have hint_p : Integrable (fun x : E ↦ max (f (x + t • ξ) - f x) 0 ^ p) volume := by
          have h := hd.pos_part.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
          simp only [q, ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (le_max_right _ _)] at h
          exact h.congr (.of_forall fun _ ↦ rfl)
        have hint_a : Integrable (fun x : E ↦ |f (x + t • ξ) - f x| ^ p) volume := by
          have h := hd.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
          simp only [q, ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] at h
          exact h.congr (.of_forall fun _ ↦ rfl)
        exact integral_mono hint_p hint_a fun _ ↦
          Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) hp0.le
      rcases le_or_gt t 1 with ht1 | ht1
      · dsimp [bound]
        have hmem1 : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht_pos, ht1⟩
        have hnot2 : t ∉ Set.Ioi (1 : ℝ) := not_lt.2 ht1
        rw [indicator_of_mem hmem1, indicator_of_notMem hnot2, add_zero]
        have hinner_int :
            Integrable (fun x : E ↦ |⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ| ^ p) volume := by
          have h1 : MemLp (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) q volume := by
            simpa only [real_inner_comm] using hg_p.const_inner ξ
          simpa only [q, ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
            h1.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
        have hgrad_le : ∫ x : E, |⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ| ^ p ∂(volume : Measure E) ≤
            R ^ p * G_norm := by
          rw [← integral_const_mul]
          refine integral_mono hinner_int (hint_g.const_mul _) fun x ↦ ?_
          rw [← Real.mul_rpow hR (norm_nonneg _), mul_comm R]
          exact Real.rpow_le_rpow (abs_nonneg _)
            ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hξR (norm_nonneg _))) hp0.le
        calc H ξ t
            ≤ t ^ (-(p * s) - 1) * (t ^ p * (R ^ p * G_norm)) :=
              mul_le_mul_of_nonneg_left
                (hpos_le_abs.trans ((integral_abs_sub_rpow_le u hg1 ξ hp
                  ht_pos.le).trans (mul_le_mul_of_nonneg_left hgrad_le (by positivity))))
                (by positivity)
          _ = R ^ p * G_norm * t ^ (p * (1 - s) - 1) := by
              rw [show t ^ (-(p * s) - 1) * (t ^ p * (R ^ p * G_norm)) =
                R ^ p * G_norm * (t ^ (-(p * s) - 1) * t ^ p) by ring, ← Real.rpow_add ht_pos]
              congr 2; ring
      · dsimp [bound]
        have hnot1 : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ ht1.not_ge h.2
        have hmem2 : t ∈ Set.Ioi (1 : ℝ) := ht1
        rw [indicator_of_notMem hnot1, indicator_of_mem hmem2, zero_add]
        have hbdd_t : ∫ x : E, |f (x + t • ξ) - f x| ^ p ∂(volume : Measure E) ≤ F_norm := by
          rw [hI_abs ξ t]
          have hD : ‖(volume : Measure E).translateLp q (t • ξ) F_lp - F_lp‖ ≤ 2 * ‖F_lp‖ :=
            (norm_sub_le _ _).trans_eq (by
              rw [((volume : Measure E).translateLp q (t • ξ)).norm_map]; ring)
          exact (Real.rpow_le_rpow (norm_nonneg _) hD hp0.le).trans_eq
            (by rw [Real.mul_rpow zero_le_two (norm_nonneg _), hF_norm])
        exact (mul_le_mul_of_nonneg_left (hpos_le_abs.trans hbdd_t)
          (Real.rpow_nonneg ht_pos.le _)).trans_eq (mul_comm _ _)
    have hcont_t : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Ioi 0),
        ContinuousAt (fun ξ : E ↦ H ξ t) ξ₀ := .of_forall fun t ↦ by
      set g : E → E → ℝ := fun ξ x ↦ max (f (x + t • ξ) - f x) 0
      have hg_mem : ∀ ξ : E, MemLp (g ξ) q volume := fun ξ ↦
        (((hf_p.comp_measurePreserving (measurePreserving_add_right volume (t • ξ))).sub
          hf_p).pos_part)
      have hg_eq : ∀ ξ : E, ∫ x : E, g ξ x ^ p ∂(volume : Measure E) =
          (eLpNorm (g ξ) q volume).toReal ^ p := fun ξ ↦ by
        have h := lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hp0).ne'
          ENNReal.ofReal_ne_top (hg_mem ξ).aestronglyMeasurable
        rw [← toReal_eLpNorm, ENNReal.toReal_ofReal hp0.le] at h
        rw [h, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
          inv_mul_cancel₀ hp0.ne', Real.rpow_one]
        exact integral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [Real.norm_of_nonneg (le_max_right _ _)])
      have hdiff_le : ∀ η₁ η₂ : E,
          (eLpNorm (g η₁) q volume).toReal - (eLpNorm (g η₂) q volume).toReal ≤
            ‖(volume : Measure E).translateLp q (t • η₁) F_lp -
              (volume : Measure E).translateLp q (t • η₂) F_lp‖ := fun η₁ η₂ ↦ by
        set Δ : E → ℝ := fun x ↦ f (x + t • η₁) - f (x + t • η₂)
        have hΔ_mem : MemLp Δ q volume :=
          (hf_p.comp_measurePreserving (measurePreserving_add_right volume (t • η₁))).sub
            (hf_p.comp_measurePreserving (measurePreserving_add_right volume (t • η₂)))
        have hmax_le : ∀ a b : ℝ, max a 0 - max b 0 ≤ |a - b| := fun a b ↦
          (sub_le_iff_le_add.2 (max_le (by linarith [le_max_left b 0, le_max_left (a - b) 0])
            (add_nonneg (le_max_right _ _) (le_max_right _ _)))).trans
            (max_le (le_abs_self _) (abs_nonneg _))
        have hlip : ∀ x : E, ‖g η₁ x - g η₂ x‖ ≤ ‖Δ x‖ := fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_le_iff]; dsimp [g, Δ]
          have h1 := hmax_le (f (x + t • η₁) - f x) (f (x + t • η₂) - f x)
          have h2 := hmax_le (f (x + t • η₂) - f x) (f (x + t • η₁) - f x)
          rw [sub_sub_sub_cancel_right] at h1 h2
          rw [abs_sub_comm] at h2
          exact ⟨h1, h2⟩
        have hsub_le : eLpNorm (g η₁ - g η₂) q volume ≤ eLpNorm Δ q volume :=
          eLpNorm_mono ((hg_mem η₁).sub (hg_mem η₂)).aestronglyMeasurable hlip
        have htri : eLpNorm (g η₁) q volume ≤
            eLpNorm Δ q volume + eLpNorm (g η₂) q volume := by
          have hadd : g η₁ = (g η₁ - g η₂) + g η₂ :=
            funext fun x ↦ (sub_add_cancel (g η₁ x) (g η₂ x)).symm
          calc eLpNorm (g η₁) q volume
              = eLpNorm ((g η₁ - g η₂) + g η₂) q volume := by rw [← hadd]
            _ ≤ eLpNorm (g η₁ - g η₂) q volume + eLpNorm (g η₂) q volume := eLpNorm_add_le hq1
            _ ≤ eLpNorm Δ q volume + eLpNorm (g η₂) q volume := by gcongr
        have hreal := (ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨hΔ_mem.eLpNorm_ne_top, (hg_mem η₂).eLpNorm_ne_top⟩) htri).trans_eq
          (ENNReal.toReal_add hΔ_mem.eLpNorm_ne_top (hg_mem η₂).eLpNorm_ne_top)
        have hΔ_eq : (eLpNorm Δ q volume).toReal =
            ‖(volume : Measure E).translateLp q (t • η₁) F_lp -
              (volume : Measure E).translateLp q (t • η₂) F_lp‖ := by
          rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_sub ((volume : Measure E).translateLp q (t • η₁) F_lp)
              ((volume : Measure E).translateLp q (t • η₂) F_lp),
            Measure.coeFn_translateLp (mu := (volume : Measure E)) (p := q) (t • η₁) F_lp,
            Measure.coeFn_translateLp (mu := (volume : Measure E)) (p := q) (t • η₂) F_lp,
            (measurePreserving_add_right volume (t • η₁)).quasiMeasurePreserving.ae_eq_comp
              hf_p.coeFn_toLp,
            (measurePreserving_add_right volume (t • η₂)).quasiMeasurePreserving.ae_eq_comp
              hf_p.coeFn_toLp] with x hsub htr₁ htr₂ hf₁ hf₂
          dsimp only [Function.comp_apply] at htr₁ htr₂ hf₁ hf₂
          simp only [Δ, hsub, Pi.sub_apply, htr₁, htr₂, F_lp, hf₁, hf₂]
        linarith
      have hnorm_cont : ContinuousAt (fun ξ : E ↦ (eLpNorm (g ξ) q volume).toReal) ξ₀ := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        have htr_cont : ContinuousAt
            (fun ξ : E ↦ (volume : Measure E).translateLp q (t • ξ) F_lp) ξ₀ :=
          ((Measure.continuous_translateLp (mu := (volume : Measure E)) ENNReal.ofReal_ne_top
            F_lp).comp (continuous_const.smul continuous_id)).continuousAt
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 htr_cont ε hε
        refine ⟨δ, hδ_pos, fun ξ hξ ↦ ?_⟩
        have hd := hδ hξ; rw [dist_eq_norm] at hd
        rw [Real.dist_eq, abs_lt]
        have h1 := hdiff_le ξ ξ₀
        have h2 := hdiff_le ξ₀ ξ; rw [norm_sub_rev] at h2
        exact ⟨by linarith, by linarith⟩
      have hfun : (fun ξ : E ↦ H ξ t) =
          fun ξ : E ↦ t ^ (-(p * s) - 1) * (eLpNorm (g ξ) q volume).toReal ^ p :=
        funext fun ξ ↦ by dsimp [H]; rw [hg_eq ξ]
      rw [hfun]
      exact continuousAt_const.mul (hnorm_cont.rpow_const (Or.inr hp0.le))
    exact MeasureTheory.continuousAt_of_dominated hmeas hbound hdom_int hcont_t
  exact (continuous_const.mul hcont_int).rpow_const
    fun _ ↦ Or.inr (one_div_nonneg.2 (mul_nonneg hp0.le hs.1.le))

theorem continuous_fracLpPolarNegGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p) :
    Continuous (fracLpPolarNegGauge s p (continuousRep u)) := by
  have heq : fracLpPolarNegGauge s p (continuousRep u) =
      fun ξ ↦ fracLpPolarPosGauge s p (continuousRep u) (-ξ) :=
    funext fun ξ ↦ (fracLpPolarPosGauge_neg s p _ ξ).symm
  rw [heq]; exact (continuous_fracLpPolarPosGauge hv1 hg1 hs hp).comp continuous_neg

theorem isStarSetBody_fracLpPolarPosBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p) :
    Convex.IsStarSetBody (fracLpPolarPosBody s p (continuousRep u)) :=
  Convex.IsStarSetBody.of_gauge (continuous_fracLpPolarPosGauge hv1 hg1 hs hp)
    (fracLpPolarPosGauge_nonneg hs.2.le (zero_le_one.trans hp) _)
    (fun _ hc y ↦ fracLpPolarPosGauge_smul_pos hs (zero_lt_one.trans_le hp) _ hc y)

theorem isStarSetBody_fracLpPolarNegBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p) :
    Convex.IsStarSetBody (fracLpPolarNegBody s p (continuousRep u)) := by
  rw [← neg_fracLpPolarPosBody]; exact (isStarSetBody_fracLpPolarPosBody hv1 hg1 hs hp).neg

theorem zero_mem_interior_fracLpPolarPosBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p) :
    (0 : E) ∈ interior (fracLpPolarPosBody s p (continuousRep u)) :=
  (isStarSetBody_fracLpPolarPosBody hv1 hg1 hs hp).zero_mem_interior

theorem zero_mem_interior_fracLpPolarNegBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p) :
    (0 : E) ∈ interior (fracLpPolarNegBody s p (continuousRep u)) :=
  (isStarSetBody_fracLpPolarNegBody hv1 hg1 hs hp).zero_mem_interior

/-- Explicit superlevel directional lower bound on `fracLpPolarPosGauge s p (continuousRep u)` for
$1 \le p$, $s \in (0, 1)$, and $\xi \in \mathbb{S}_E$. -/
theorem exists_lower_bound_fracLpPolarPosGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    ∃ r₀ > 0, ∃ A > 0, ∃ V > 0, ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ p : ℝ, 1 ≤ p →
      ∀ ξ : sphere (0 : E) 1,
        ((A / (2 * r₀) ^ s) * V ^ (1 / p) * ((1 - s) / s) ^ (1 / p)) ^ (1 / s) ≤
          fracLpPolarPosGauge s p (continuousRep u) ξ.1 := by
  set M := (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal
  have hM : 0 < M := toReal_eLpNorm_value_pos_of_ne_zero hu
  obtain ⟨r, hr_pos, hr⟩ :=
    (isBounded_superlevelAbsSet (α := 1 / 4) hv1 hu ⟨by norm_num, by norm_num⟩).exists_pos_norm_le
  set r₀ : ℝ := r + 1
  have hr₀ : 0 < r₀ := by positivity
  set S3 := superlevelAbsSet (3 / 4) u
  set S3_pos := superlevelPosSet (3 / 4) u
  set S3_neg := superlevelNegSet (3 / 4) u
  have hS3_pos_meas : MeasurableSet S3_pos :=
    (isClosed_le continuous_const ((continuous_continuousRep u).max
      continuous_const)).measurableSet
  have hS3_neg_meas : MeasurableSet S3_neg :=
    (isClosed_le continuous_const ((continuous_continuousRep u).neg.max
      continuous_const)).measurableSet
  have hS3_lt : (volume : Measure E) S3 < ⊤ := volume_superlevelAbsSet_lt_top hv1 hu (by norm_num)
  have hS3_eq : S3_pos ∪ S3_neg = S3 := superlevelPosSet_union_superlevelNegSet (3 / 4) u
  have hS3_pos_lt : (volume : Measure E) S3_pos < ⊤ :=
    (measure_mono (hS3_eq ▸ subset_union_left)).trans_lt hS3_lt
  have hS3_neg_lt : (volume : Measure E) S3_neg < ⊤ :=
    (measure_mono (hS3_eq ▸ subset_union_right)).trans_lt hS3_lt
  set V : ℝ := (volume : Measure E).real S3
  have hV : 0 < V :=
    ENNReal.toReal_pos (volume_superlevelAbsSet_pos hu (by norm_num)).ne' hS3_lt.ne
  have hV_le : V ≤ (volume : Measure E).real S3_pos + (volume : Measure E).real S3_neg := by
    have hunion : (volume : Measure E) S3 ≤
        (volume : Measure E) S3_pos + (volume : Measure E) S3_neg := by
      rw [← hS3_eq]; exact measure_union_le S3_pos S3_neg
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hS3_pos_lt.ne, hS3_neg_lt.ne⟩)
      hunion).trans_eq (ENNReal.toReal_add hS3_pos_lt.ne hS3_neg_lt.ne)
  refine ⟨r₀, hr₀, M / 4, by positivity, V, hV, fun s hs p hp ξ ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set f := continuousRep u
  have hf_p : MemLp f (ENNReal.ofReal p) volume :=
    memLp_continuousRep_of_one u hv1
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
  have hpt : ∀ t > 2 * r₀,
      (M / 4) ^ p * V ≤ ∫ x : E, max (f (x + t • ξ.1) - f x) 0 ^ p ∂(volume : Measure E) := by
    intro t ht
    have ht_pos : 0 < t := (mul_pos two_pos hr₀).trans ht
    have hdiff_p : MemLp (fun x : E ↦ f (x + t • ξ.1) - f x) (ENNReal.ofReal p) volume :=
      (hf_p.comp_measurePreserving (measurePreserving_add_right volume (t • ξ.1))).sub hf_p
    have hint_pos : Integrable (fun x : E ↦ max (f (x + t • ξ.1) - f x) 0 ^ p) volume := by
      have h := hdiff_p.pos_part.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
      simp only [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (le_max_right _ _)] at h
      exact h.congr (.of_forall fun _ ↦ rfl)
    have hlow_neg : (M / 2) ^ p * (volume : Measure E).real S3_neg ≤
        ∫ x : E, max (f (x + t • ξ.1) - f x) 0 ^ p ∂(volume : Measure E) := by
      refine le_trans ?_ (setIntegral_le_integral (s := S3_neg) hint_pos
        (.of_forall fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p))
      have hc : ∫ _ in S3_neg, (M / 2) ^ p ∂(volume : Measure E) =
          (M / 2) ^ p * (volume : Measure E).real S3_neg := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hc]
      refine setIntegral_mono_on (integrableOn_const hS3_neg_lt.ne) hint_pos.integrableOn
        hS3_neg_meas fun x hx ↦ ?_
      have hx_mem : (3 / 4 : ℝ) * M ≤ max (-f x) 0 := hx
      have hfx : f x ≤ -((3 / 4 : ℝ) * M) := by
        have hpos_rhs : 0 < (3 / 4 : ℝ) * M := by positivity
        rcases le_total 0 (-f x) with h | h
        · rw [max_eq_left h] at hx_mem; linarith
        · rw [max_eq_right h] at hx_mem; linarith
      have hx_norm : ‖x‖ ≤ r := hr x (by
        rw [mem_superlevelAbsSet_iff]
        exact (by linarith : (1 / 4 : ℝ) * M ≤ -f x).trans (neg_le_abs _))
      have hshift_not : x + t • ξ.1 ∉ superlevelAbsSet (1 / 4) u := fun hmem ↦ by
        have hnorm := hr _ hmem
        have htri : ‖t • ξ.1‖ ≤ ‖x + t • ξ.1‖ + ‖x‖ := by
          simpa only [add_sub_cancel_left] using norm_sub_le (x + t • ξ.1) x
        rw [norm_smul, mem_sphere_zero_iff_norm.1 ξ.2, mul_one, Real.norm_of_nonneg ht_pos.le]
          at htri
        dsimp [r₀] at ht; linarith
      rw [mem_superlevelAbsSet_iff, not_le] at hshift_not
      have hfx_shift : -((1 / 4 : ℝ) * M) < f (x + t • ξ.1) := by
        linarith [neg_abs_le (f (x + t • ξ.1)), hshift_not]
      exact Real.rpow_le_rpow (by positivity)
        ((by linarith : M / 2 ≤ f (x + t • ξ.1) - f x).trans (le_max_left _ _)) hp0.le
    have hlow_pos : (M / 2) ^ p * (volume : Measure E).real S3_pos ≤
        ∫ x : E, max (f (x + t • ξ.1) - f x) 0 ^ p ∂(volume : Measure E) := by
      rw [← integral_add_right_eq_self (fun x : E ↦ max (f (x + t • ξ.1) - f x) 0 ^ p) (-t • ξ.1)]
      refine le_trans ?_ (setIntegral_le_integral (s := S3_pos)
        (hint_pos.comp_add_right (-t • ξ.1))
        (.of_forall fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p))
      have hc : ∫ _ in S3_pos, (M / 2) ^ p ∂(volume : Measure E) =
          (M / 2) ^ p * (volume : Measure E).real S3_pos := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hc]
      refine setIntegral_mono_on (integrableOn_const hS3_pos_lt.ne)
        ((hint_pos.comp_add_right (-t • ξ.1)).integrableOn) hS3_pos_meas fun y hy ↦ ?_
      have hy_mem : (3 / 4 : ℝ) * M ≤ max (f y) 0 := hy
      have hfy : (3 / 4 : ℝ) * M ≤ f y := by
        rcases le_total 0 (f y) with h | h
        · rwa [max_eq_left h] at hy_mem
        · rw [max_eq_right h] at hy_mem; linarith
      have hy_norm : ‖y‖ ≤ r := hr y (by
        rw [mem_superlevelAbsSet_iff]
        exact (by linarith : (1 / 4 : ℝ) * M ≤ f y).trans (le_abs_self _))
      have hshift_not : y + -t • ξ.1 ∉ superlevelAbsSet (1 / 4) u := fun hmem ↦ by
        have hnorm := hr _ hmem
        have htri : ‖t • ξ.1‖ ≤ ‖y‖ + ‖y + -t • ξ.1‖ := by
          have h : t • ξ.1 = y - (y + -t • ξ.1) := by simp [neg_smul]
          rw [h]; exact norm_sub_le _ _
        rw [norm_smul, mem_sphere_zero_iff_norm.1 ξ.2, mul_one, Real.norm_of_nonneg ht_pos.le]
          at htri
        dsimp [r₀] at ht; linarith
      rw [mem_superlevelAbsSet_iff, not_le] at hshift_not
      have hfy_shift : f (y + -t • ξ.1) < (1 / 4 : ℝ) * M := (le_abs_self _).trans_lt hshift_not
      rw [show (y + -t • ξ.1) + t • ξ.1 = y by simp [neg_smul]]
      exact Real.rpow_le_rpow (by positivity)
        ((by linarith : M / 2 ≤ f y - f (y + -t • ξ.1)).trans (le_max_left _ _)) hp0.le
    have half_pow : (1 / 2 : ℝ) ^ p ≤ 1 / 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) hp
    have hm4 : (M / 4) ^ p ≤ (1 / 2 : ℝ) * (M / 2) ^ p := by
      rw [show M / 4 = (1 / 2 : ℝ) * (M / 2) by ring,
        Real.mul_rpow (by norm_num) (half_pos hM).le]
      exact mul_le_mul_of_nonneg_right half_pow (Real.rpow_nonneg (half_pos hM).le p)
    calc (M / 4) ^ p * V
        ≤ ((1 / 2 : ℝ) * (M / 2) ^ p) *
            ((volume : Measure E).real S3_pos + (volume : Measure E).real S3_neg) :=
          mul_le_mul hm4 hV_le hV.le (by positivity)
      _ = (1 / 2 : ℝ) * ((M / 2) ^ p * (volume : Measure E).real S3_pos +
            (M / 2) ^ p * (volume : Measure E).real S3_neg) := by ring
      _ ≤ ∫ x : E, max (f (x + t • ξ.1) - f x) 0 ^ p ∂(volume : Measure E) := by linarith
  have hint_full :=
    integrableOn_Ioi_rpow_mul_integral_posPart_sub_rpow u hv1 hg1 ξ.1 hp hs
  have hsub : Set.Ioi (2 * r₀) ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ (mul_pos two_pos hr₀).trans ht
  have hexp : -(p * s) - 1 < -1 := by linarith [mul_pos hp0 hs.1]
  have hint_low :
      ((M / 4) ^ p * V) * ∫ t in Set.Ioi (2 * r₀), t ^ (-(p * s) - 1) ≤
        ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
          ∫ x : E, max (f (x + t • ξ.1) - f x) 0 ^ p ∂(volume : Measure E) := by
    rw [← integral_const_mul]
    refine le_trans ?_ (setIntegral_mono_set hint_full
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
        mul_nonneg (Real.rpow_nonneg ht.out.le _)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p)) hsub.eventuallySubset)
    refine setIntegral_mono_ae_restrict
      ((integrableOn_Ioi_rpow_of_lt hexp (mul_pos two_pos hr₀)).const_mul _)
      (hint_full.mono_set hsub) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mul_comm ((M / 4) ^ p * V)]
    exact mul_le_mul_of_nonneg_left (hpt t ht)
      (Real.rpow_nonneg ((mul_pos two_pos hr₀).trans ht).le _)
  have htail_eval : ∫ t in Set.Ioi (2 * r₀), t ^ (-(p * s) - 1) =
      (2 * r₀) ^ (-(p * s)) / (p * s) := by
    rw [integral_Ioi_rpow_of_lt hexp (mul_pos two_pos hr₀),
      show -(p * s) - 1 + 1 = -(p * s) by ring, neg_div_neg_eq]
  have hps_pos : 0 < p * s := mul_pos hp0 hs.1
  have hp1s_pos : 0 < p * (1 - s) := mul_pos hp0 (sub_pos.2 hs.2)
  have henergy_low :
      ((1 - s) / s) * (2 * r₀) ^ (-(p * s)) * ((M / 4) ^ p * V) ≤
        fracLpPolarPosGauge s p f ξ.1 ^ (p * s) := by
    rw [fracLpPolarPosGauge_rpow hs hp0]
    have hmul := mul_le_mul_of_nonneg_left hint_low hp1s_pos.le
    rw [htail_eval] at hmul
    refine le_trans (le_of_eq ?_) hmul
    have hp_ne : p ≠ 0 := hp0.ne'; have hs_ne : s ≠ 0 := hs.1.ne'
    field_simp [hp_ne, hs_ne]
  have h1s_nn : 0 ≤ (1 - s) / s := div_nonneg (sub_nonneg.2 hs.2.le) hs.1.le
  have hr2_pos : 0 < 2 * r₀ := mul_pos two_pos hr₀
  have hM4_pos : 0 < M / 4 := by positivity
  have hroot := Real.rpow_le_rpow
    (mul_nonneg (mul_nonneg h1s_nn (Real.rpow_nonneg hr2_pos.le _)) (by positivity))
    henergy_low (one_div_nonneg.2 hps_pos.le)
  rw [← Real.rpow_mul (fracLpPolarPosGauge_nonneg hs.2.le hp0.le f ξ.1),
    mul_one_div_cancel hps_pos.ne', Real.rpow_one] at hroot
  refine le_trans (le_of_eq ?_) hroot
  rw [show (1 : ℝ) / (p * s) = (1 / p) * (1 / s) by ring,
    Real.rpow_mul (mul_nonneg (mul_nonneg h1s_nn (Real.rpow_nonneg hr2_pos.le _)) (by positivity))]
  congr 1
  rw [Real.mul_rpow (mul_nonneg h1s_nn (Real.rpow_nonneg hr2_pos.le _)) (by positivity),
    Real.mul_rpow h1s_nn (Real.rpow_nonneg hr2_pos.le _),
    Real.mul_rpow (Real.rpow_nonneg hM4_pos.le p) hV.le,
    ← Real.rpow_mul hM4_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one,
    ← Real.rpow_mul hr2_pos.le, show -(p * s) * (1 / p) = -s by field_simp [hp0.ne'],
    Real.rpow_neg hr2_pos.le, div_eq_mul_inv]
  ring

theorem exists_lower_bound_fracLpPolarNegGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    ∃ r₀ > 0, ∃ A > 0, ∃ V > 0, ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ p : ℝ, 1 ≤ p →
      ∀ ξ : sphere (0 : E) 1,
        ((A / (2 * r₀) ^ s) * V ^ (1 / p) * ((1 - s) / s) ^ (1 / p)) ^ (1 / s) ≤
          fracLpPolarNegGauge s p (continuousRep u) ξ.1 := by
  obtain ⟨r₀, hr₀, A, hA, V, hV, hlow⟩ := exists_lower_bound_fracLpPolarPosGauge hv1 hg1 hu
  exact ⟨r₀, hr₀, A, hA, V, hV, fun s hs p hp ξ ↦ by
    rw [← fracLpPolarPosGauge_neg]
    exact hlow s hs p hp ⟨-ξ.1, by simp⟩⟩

theorem fracLpPolarPosGauge_pos_of_mem_sphere {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p) (ξ : sphere (0 : E) 1) :
    0 < fracLpPolarPosGauge s p (continuousRep u) ξ.1 := by
  obtain ⟨r₀, hr₀, A, hA, V, hV, hlow⟩ := exists_lower_bound_fracLpPolarPosGauge hv1 hg1 hu
  have h1s : 0 < (1 - s) / s := div_pos (sub_pos.2 hs.2) hs.1
  have hbase : 0 < (A / (2 * r₀) ^ s) * V ^ (1 / p) * ((1 - s) / s) ^ (1 / p) := by positivity
  exact (Real.rpow_pos_of_pos hbase (1 / s)).trans_le (hlow s hs p hp ξ)

theorem fracLpPolarNegGauge_pos_of_mem_sphere {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p) (ξ : sphere (0 : E) 1) :
    0 < fracLpPolarNegGauge s p (continuousRep u) ξ.1 := by
  rw [← fracLpPolarPosGauge_neg]
  exact fracLpPolarPosGauge_pos_of_mem_sphere hv1 hg1 hu hs hp ⟨-ξ.1, by simp⟩

/-- For any nonzero $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$, $s \in (0, 1)$, and $1 \le p$,
`fracLpPolarPosBody s p (continuousRep u)` is a bounded star body. -/
theorem isBoundedStarBody_fracLpPolarPosBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p) :
    Convex.IsBoundedStarBody (fracLpPolarPosBody s p (continuousRep u)) :=
  Convex.IsBoundedStarBody.of_gauge_pos (continuous_fracLpPolarPosGauge hv1 hg1 hs hp)
    (fracLpPolarPosGauge_nonneg hs.2.le (zero_le_one.trans hp) _)
    (fun _ hc y ↦ fracLpPolarPosGauge_smul_pos hs (zero_lt_one.trans_le hp) _ hc y)
    (fracLpPolarPosGauge_pos_of_mem_sphere hv1 hg1 hu hs hp)

/-- For any nonzero $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$, $s \in (0, 1)$, and $1 \le p$,
`fracLpPolarNegBody s p (continuousRep u)` is a bounded star body. -/
theorem isBoundedStarBody_fracLpPolarNegBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p) :
    Convex.IsBoundedStarBody (fracLpPolarNegBody s p (continuousRep u)) := by
  rw [← neg_fracLpPolarPosBody]; exact (isBoundedStarBody_fracLpPolarPosBody hv1 hg1 hu hs hp).neg

/-- Uniform spherical lower bound on `fracLpPolarPosGauge s p (continuousRep u)` for large $p$. -/
theorem exists_uniform_lower_bound_fracLpPolarPosGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c₀ > 0, ∃ p₀ > 1, ∀ p ≥ p₀, ∀ ξ : sphere (0 : E) 1,
      c₀ ≤ fracLpPolarPosGauge s p (continuousRep u) ξ.1 := by
  obtain ⟨r₀, hr₀, A, hA, V, hV, hlow⟩ := exists_lower_bound_fracLpPolarPosGauge hv1 hg1 hu
  have h1s : 0 < (1 - s) / s := div_pos (sub_pos.2 hs.2) hs.1
  set B : ℝ := A / (2 * r₀) ^ s
  have hB : 0 < B := div_pos hA (Real.rpow_pos_of_pos (mul_pos two_pos hr₀) s)
  have hexp0 : Tendsto (fun p : ℝ ↦ 1 / p) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hV_lim : Tendsto (fun p : ℝ ↦ V ^ (1 / p)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using (tendsto_const_nhds (x := V)).rpow hexp0 (Or.inl hV.ne')
  have hS_lim : Tendsto (fun p : ℝ ↦ ((1 - s) / s) ^ (1 / p)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x := (1 - s) / s)).rpow hexp0 (Or.inl h1s.ne')
  have htend : Tendsto (fun p : ℝ ↦ (B * V ^ (1 / p) * ((1 - s) / s) ^ (1 / p)) ^ (1 / s))
      atTop (𝓝 (B ^ (1 / s))) := by
    have hprod : Tendsto (fun p : ℝ ↦ B * V ^ (1 / p) * ((1 - s) / s) ^ (1 / p)) atTop (𝓝 B) := by
      simpa only [mul_one] using (tendsto_const_nhds.mul hV_lim).mul hS_lim
    exact hprod.rpow tendsto_const_nhds (Or.inl hB.ne')
  have hlt : (B / 2) ^ (1 / s) < B ^ (1 / s) :=
    Real.rpow_lt_rpow (half_pos hB).le (half_lt_self hB) (one_div_pos.2 hs.1)
  obtain ⟨P, hP⟩ := ((tendsto_order.1 htend).1 _ hlt).exists_forall_of_atTop
  refine ⟨(B / 2) ^ (1 / s), Real.rpow_pos_of_pos (half_pos hB) _, max P 2,
    lt_of_lt_of_le one_lt_two (le_max_right _ _), fun p hp ξ ↦
      (hP p ((le_max_left _ _).trans hp)).le.trans
        (hlow s hs p (one_le_two.trans ((le_max_right _ _).trans hp)) ξ)⟩

theorem exists_uniform_lower_bound_fracLpPolarNegGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c₀ > 0, ∃ p₀ > 1, ∀ p ≥ p₀, ∀ ξ : sphere (0 : E) 1,
      c₀ ≤ fracLpPolarNegGauge s p (continuousRep u) ξ.1 := by
  obtain ⟨c₀, hc₀, p₀, hp₀, hlow⟩ := exists_uniform_lower_bound_fracLpPolarPosGauge hv1 hg1 hu hs
  exact ⟨c₀, hc₀, p₀, hp₀, fun p hp ξ ↦ by
    rw [← fracLpPolarPosGauge_neg]
    exact hlow p hp ⟨-ξ.1, by simp⟩⟩

/-- Uniform centered-ball containment of `fracLpPolarPosBody s p (continuousRep u)` for all
$p \ge p_0$. -/
theorem exists_fracLpPolarPosBody_subset_closedBall {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∃ p₀ > 1, ∀ p ≥ p₀,
      fracLpPolarPosBody s p (continuousRep u) ⊆ Metric.closedBall (0 : E) c := by
  obtain ⟨c₀, hc₀, p₀, hp₀, hlow⟩ :=
    exists_uniform_lower_bound_fracLpPolarPosGauge hv1 hg1 hu hs
  refine ⟨c₀⁻¹, inv_pos.2 hc₀, p₀, hp₀, fun p hp x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  by_cases hx0 : x = 0
  · subst hx0; simpa using inv_nonneg.2 hc₀.le
  · have hnorm : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hp_pos : 0 < p := zero_lt_one.trans (hp₀.trans_le hp)
    have hu_sph : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm.ne']
    have hhom := fracLpPolarPosGauge_smul_pos hs hp_pos (continuousRep u) hnorm
      (‖x‖⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul] at hhom
    have hle : ‖x‖ * c₀ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hlow p hp ⟨‖x‖⁻¹ • x, hu_sph⟩) hnorm.le).trans
        (hhom.symm.trans_le hx)
    exact (le_div_iff₀ hc₀).2 hle |>.trans_eq (one_div c₀)

theorem exists_fracLpPolarNegBody_subset_closedBall {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∃ p₀ > 1, ∀ p ≥ p₀,
      fracLpPolarNegBody s p (continuousRep u) ⊆ Metric.closedBall (0 : E) c := by
  obtain ⟨c, hc, p₀, hp₀, hsub⟩ := exists_fracLpPolarPosBody_subset_closedBall hv1 hg1 hu hs
  refine ⟨c, hc, p₀, hp₀, fun p hp x hx ↦ ?_⟩
  rw [← neg_fracLpPolarPosBody, Set.mem_neg] at hx
  simpa [mem_closedBall_zero_iff] using hsub p hp hx

/-- Joint uniform centered-ball containment of both asymmetric $s$-fractional $L^p$ polar
projection bodies $\Pi^{*,s}_{p,\pm} u$ for $p \ge p_0$. -/
theorem exists_fracLpPolarPosNegBody_subset_closedBall {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∃ p₀ > 1, ∀ p ≥ p₀,
      fracLpPolarPosBody s p (continuousRep u) ⊆ Metric.closedBall (0 : E) c ∧
        fracLpPolarNegBody s p (continuousRep u) ⊆ Metric.closedBall (0 : E) c := by
  obtain ⟨c, hc, p₀, hp₀, hsub⟩ := exists_fracLpPolarPosBody_subset_closedBall hv1 hg1 hu hs
  refine ⟨c, hc, p₀, hp₀, fun p hp ↦ ⟨hsub p hp, fun x hx ↦ ?_⟩⟩
  rw [← neg_fracLpPolarPosBody, Set.mem_neg] at hx
  simpa [mem_closedBall_zero_iff] using hsub p hp hx

end FracLpAsymRegularity

end Papers.arxiv_2601_05153
