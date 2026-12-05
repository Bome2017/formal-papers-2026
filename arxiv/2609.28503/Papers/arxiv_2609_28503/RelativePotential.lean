module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2609_28503.KernelEstimates

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Relative Interaction Differences, Rectangle Norm, and Far-Field Bounds

This module formalizes the centered label block $I_N$, the periodic and full-line relative
difference kernels $\delta_N, \delta$, the displacement corrections $D_{N,\ell,q}, D_{\ell,q}$,
the rectangle supremum norm $\|\cdot\|_R$ with its measurability via rational dense evaluation,
and the global Hölder and far-field second-derivative bounds needed for Section 4.2 of Yan Ru
Pei, "Uniform displacement bounds and Gibbs limits for periodic
one-dimensional Riesz gases" (`arXiv:2609.28503v1`), under standard Lean axioms.

## Main declarations

- `centeredBlock`, `card_centeredBlock`, `mem_centeredBlock_abs_le`: centered block $I_N$ of $N$
  consecutive integer labels with $|j| \le N / 2$.
- `deltaPeriodic`, `deltaLine`, `corrPeriodic`, `corrLine`: relative interaction differences
  $\delta_N, \delta$ and displacement corrections $D_{N,\ell,q}, D_{\ell,q}$.
- `rectSupNorm`, `rectSupNorm_eq_iSup_rat`, `measurable_rectSupNorm_of_continuous`,
  `aestronglyMeasurable_rectSupNorm_of_ae_continuous`: uniform norm $\|\cdot\|_R$ on
  $[-R, R]^2$ and its measurability.
- `hasDerivAt_lineKernel`, `deriv2_lineKernel_eq`, `contDiffOn_lineKernel_Ioi`,
  `contDiffOn_lineKernel_Iio`, `contDiffOn_periodicKernel_Ioo_shift`,
  `double_mvt_diff_kernel_le`: kernel regularity and double mean-value curvature bound.
- `rectSupNorm_deltaPeriodic_le`, `rectSupNorm_deltaLine_le`, `rectSupNorm_corrPeriodic_le`,
  `rectSupNorm_corrLine_le`, `rectSupNorm_corrLine_le_of_far`,
  `rectSupNorm_corrPeriodic_le_of_far`: global Hölder and far-field second-derivative bounds.
-/

public section

namespace Papers.arxiv_2609_28503

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### 1. Centered label block and difference kernels -/

/-- Centered block $I_N = [-\lfloor N / 2 \rfloor, -\lfloor N / 2 \rfloor + N) \cap \mathbb{Z}$
of $N$ consecutive integer labels. -/
def centeredBlock (N : ℕ) : Finset ℤ :=
  Finset.Ico (-((N : ℤ) / 2)) (-((N : ℤ) / 2) + (N : ℤ))

theorem centeredBlock_def (N : ℕ) :
    centeredBlock N = Finset.Ico (-((N : ℤ) / 2)) (-((N : ℤ) / 2) + (N : ℤ)) := by
  rfl

@[simp]
theorem mem_centeredBlock {N : ℕ} {j : ℤ} :
    j ∈ centeredBlock N ↔ -((N : ℤ) / 2) ≤ j ∧ j < -((N : ℤ) / 2) + (N : ℤ) :=
  Finset.mem_Ico

theorem card_centeredBlock (N : ℕ) : (centeredBlock N).card = N := by
  rw [centeredBlock_def, Int.card_Ico]; omega

theorem mem_centeredBlock_abs_le {N : ℕ} {j : ℤ} (hj : j ∈ centeredBlock N) :
    |j| ≤ (N : ℤ) / 2 := by
  rw [mem_centeredBlock] at hj
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem mem_centeredBlock_two_mul_abs_le {N : ℕ} {j : ℤ} (hj : j ∈ centeredBlock N) :
    2 * |j| ≤ (N : ℤ) + 1 := by
  have h := mem_centeredBlock_abs_le hj; omega

theorem Icc_subset_centeredBlock {M N : ℕ} (hMN : 2 * M + 2 ≤ N) :
    Finset.Icc (-(M : ℤ)) (M : ℤ) ⊆ centeredBlock N := by
  intro j hj; rw [Finset.mem_Icc] at hj; rw [mem_centeredBlock]; omega

/-- Periodic relative difference kernel $\delta_N(x, x'; y) = g_N(x - y) - g_N(x' - y)$. -/
noncomputable def deltaPeriodic (a : ℝ) (N : ℕ) (x x' y : ℝ) : ℝ :=
  periodicKernel a N (x - y) - periodicKernel a N (x' - y)

theorem deltaPeriodic_def (a : ℝ) (N : ℕ) (x x' y : ℝ) :
    deltaPeriodic a N x x' y = periodicKernel a N (x - y) - periodicKernel a N (x' - y) := by
  rfl

@[simp]
theorem deltaPeriodic_self (a : ℝ) (N : ℕ) (x y : ℝ) : deltaPeriodic a N x x y = 0 :=
  sub_self _

theorem deltaPeriodic_swap (a : ℝ) (N : ℕ) (x x' y : ℝ) :
    deltaPeriodic a N x' x y = -deltaPeriodic a N x x' y := by
  rw [deltaPeriodic_def, deltaPeriodic_def, neg_sub]

/-- Full-line relative difference kernel $\delta(x, x'; y) = g(x - y) - g(x' - y)$. -/
noncomputable def deltaLine (a x x' y : ℝ) : ℝ :=
  lineKernel a (x - y) - lineKernel a (x' - y)

theorem deltaLine_def (a x x' y : ℝ) :
    deltaLine a x x' y = lineKernel a (x - y) - lineKernel a (x' - y) := by
  rfl

@[simp]
theorem deltaLine_self (a x y : ℝ) : deltaLine a x x y = 0 :=
  sub_self _

theorem deltaLine_swap (a x x' y : ℝ) : deltaLine a x' x y = -deltaLine a x x' y := by
  rw [deltaLine_def, deltaLine_def, neg_sub]

/-- Periodic displacement correction
$D_{N,\ell,q}(x, x') = \delta_N(x, x'; \ell + q) - \delta_N(x, x'; \ell)$. -/
noncomputable def corrPeriodic (a : ℝ) (N : ℕ) (ℓ q x x' : ℝ) : ℝ :=
  deltaPeriodic a N x x' (ℓ + q) - deltaPeriodic a N x x' ℓ

theorem corrPeriodic_def (a : ℝ) (N : ℕ) (ℓ q x x' : ℝ) :
    corrPeriodic a N ℓ q x x' = deltaPeriodic a N x x' (ℓ + q) - deltaPeriodic a N x x' ℓ := by
  rfl

@[simp]
theorem corrPeriodic_zero (a : ℝ) (N : ℕ) (ℓ x x' : ℝ) :
    corrPeriodic a N ℓ 0 x x' = 0 := by
  rw [corrPeriodic_def, add_zero, sub_self]

/-- Full-line displacement correction
$D_{\ell,q}(x, x') = \delta(x, x'; \ell + q) - \delta(x, x'; \ell)$. -/
noncomputable def corrLine (a ℓ q x x' : ℝ) : ℝ :=
  deltaLine a x x' (ℓ + q) - deltaLine a x x' ℓ

theorem corrLine_def (a ℓ q x x' : ℝ) :
    corrLine a ℓ q x x' = deltaLine a x x' (ℓ + q) - deltaLine a x x' ℓ := by
  rfl

@[simp]
theorem corrLine_zero (a ℓ x x' : ℝ) : corrLine a ℓ 0 x x' = 0 := by
  rw [corrLine_def, add_zero, sub_self]

theorem continuous_deltaPeriodic {a : ℝ} (ha0 : 0 < a) (N : ℕ) (y : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ deltaPeriodic a N p.1 p.2 y := by
  simp_rw [deltaPeriodic_def]
  exact ((continuous_periodicKernel ha0 N).comp (continuous_fst.sub continuous_const)).sub
    ((continuous_periodicKernel ha0 N).comp (continuous_snd.sub continuous_const))

theorem continuous_deltaLine {a : ℝ} (ha0 : 0 < a) (y : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ deltaLine a p.1 p.2 y := by
  simp_rw [deltaLine_def, lineKernel_def]
  exact (((continuous_abs.comp (continuous_fst.sub continuous_const)).rpow_const
    (fun _ ↦ Or.inr ha0.le)).neg).sub
    (((continuous_abs.comp (continuous_snd.sub continuous_const)).rpow_const
    (fun _ ↦ Or.inr ha0.le)).neg)

theorem continuous_corrPeriodic {a : ℝ} (ha0 : 0 < a) (N : ℕ) (ℓ q : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ corrPeriodic a N ℓ q p.1 p.2 := by
  simp_rw [corrPeriodic_def]
  exact (continuous_deltaPeriodic ha0 N (ℓ + q)).sub (continuous_deltaPeriodic ha0 N ℓ)

theorem continuous_corrLine {a : ℝ} (ha0 : 0 < a) (ℓ q : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ corrLine a ℓ q p.1 p.2 := by
  simp_rw [corrLine_def]
  exact (continuous_deltaLine ha0 (ℓ + q)).sub (continuous_deltaLine ha0 ℓ)

/-! ### 2. Rectangle supremum norm and measurability -/

/-- Uniform norm $\|f\|_R = \sup_{x, x' \in [-R, R]} |f(x, x')|$ on $[-R, R]^2$. -/
noncomputable def rectSupNorm (R : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' (Icc (-R) R ×ˢ Icc (-R) R))

theorem rectSupNorm_def (R : ℝ) (f : ℝ → ℝ → ℝ) :
    rectSupNorm R f = sSup ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' (Icc (-R) R ×ˢ Icc (-R) R)) := by
  rfl

theorem rectSupNorm_nonneg (R : ℝ) (f : ℝ → ℝ → ℝ) : 0 ≤ rectSupNorm R f := by
  rw [rectSupNorm_def]
  exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)

@[simp]
theorem rectSupNorm_zero (R : ℝ) : rectSupNorm R (fun _ _ ↦ 0) = 0 := by
  refine le_antisymm ?_ (rectSupNorm_nonneg R _)
  rw [rectSupNorm_def]
  exact Real.sSup_le (by rintro _ ⟨_, _, rfl⟩; simp) le_rfl

theorem rectSupNorm_neg (R : ℝ) (f : ℝ → ℝ → ℝ) :
    rectSupNorm R (fun x x' ↦ -f x x') = rectSupNorm R f := by
  simp only [rectSupNorm_def, abs_neg]

theorem rectSupNorm_le {R : ℝ} {f : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x ∈ Icc (-R) R, ∀ x' ∈ Icc (-R) R, |f x x'| ≤ C) :
    rectSupNorm R f ≤ C := by
  rw [rectSupNorm_def]
  exact Real.sSup_le (by rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩; exact hf p.1 hp1 p.2 hp2) hC

theorem bddAbove_rectSupNorm_of_continuousOn {R : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc (-R) R ×ˢ Icc (-R) R)) :
    BddAbove ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' (Icc (-R) R ×ˢ Icc (-R) R)) :=
  (isCompact_Icc.prod isCompact_Icc).bddAbove_image hf.abs

theorem abs_le_rectSupNorm_of_bddAbove {R : ℝ} {f : ℝ → ℝ → ℝ}
    (hbdd : BddAbove ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' (Icc (-R) R ×ˢ Icc (-R) R)))
    {x x' : ℝ} (hx : x ∈ Icc (-R) R) (hx' : x' ∈ Icc (-R) R) :
    |f x x'| ≤ rectSupNorm R f := by
  rw [rectSupNorm_def]; exact le_csSup hbdd ⟨(x, x'), ⟨hx, hx'⟩, rfl⟩

theorem abs_le_rectSupNorm {R : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc (-R) R ×ˢ Icc (-R) R))
    {x x' : ℝ} (hx : x ∈ Icc (-R) R) (hx' : x' ∈ Icc (-R) R) :
    |f x x'| ≤ rectSupNorm R f :=
  abs_le_rectSupNorm_of_bddAbove (bddAbove_rectSupNorm_of_continuousOn hf) hx hx'

theorem rectSupNorm_add_le_of_bddAbove {R : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : BddAbove ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' (Icc (-R) R ×ˢ Icc (-R) R)))
    (hg : BddAbove ((fun p : ℝ × ℝ ↦ |g p.1 p.2|) '' (Icc (-R) R ×ˢ Icc (-R) R))) :
    rectSupNorm R (fun x x' ↦ f x x' + g x x') ≤ rectSupNorm R f + rectSupNorm R g :=
  rectSupNorm_le (add_nonneg (rectSupNorm_nonneg R f) (rectSupNorm_nonneg R g)) fun _ hx _ hx' ↦
    (abs_add_le _ _).trans (add_le_add (abs_le_rectSupNorm_of_bddAbove hf hx hx')
      (abs_le_rectSupNorm_of_bddAbove hg hx hx'))

theorem rectSupNorm_add_le {R : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc (-R) R ×ˢ Icc (-R) R))
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc (-R) R ×ˢ Icc (-R) R)) :
    rectSupNorm R (fun x x' ↦ f x x' + g x x') ≤ rectSupNorm R f + rectSupNorm R g :=
  rectSupNorm_add_le_of_bddAbove (bddAbove_rectSupNorm_of_continuousOn hf)
    (bddAbove_rectSupNorm_of_continuousOn hg)

theorem rectSupNorm_sub_le_of_bddAbove {R : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : BddAbove ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' (Icc (-R) R ×ˢ Icc (-R) R)))
    (hg : BddAbove ((fun p : ℝ × ℝ ↦ |g p.1 p.2|) '' (Icc (-R) R ×ˢ Icc (-R) R))) :
    rectSupNorm R (fun x x' ↦ f x x' - g x x') ≤ rectSupNorm R f + rectSupNorm R g :=
  rectSupNorm_le (add_nonneg (rectSupNorm_nonneg R f) (rectSupNorm_nonneg R g)) fun _ hx _ hx' ↦
    (abs_sub _ _).trans (add_le_add (abs_le_rectSupNorm_of_bddAbove hf hx hx')
      (abs_le_rectSupNorm_of_bddAbove hg hx hx'))

theorem rectSupNorm_sub_le {R : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc (-R) R ×ˢ Icc (-R) R))
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc (-R) R ×ˢ Icc (-R) R)) :
    rectSupNorm R (fun x x' ↦ f x x' - g x x') ≤ rectSupNorm R f + rectSupNorm R g :=
  rectSupNorm_sub_le_of_bddAbove (bddAbove_rectSupNorm_of_continuousOn hf)
    (bddAbove_rectSupNorm_of_continuousOn hg)

theorem rectSupNorm_mono_radius {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc (-R₂) R₂ ×ˢ Icc (-R₂) R₂)) :
    rectSupNorm R₁ f ≤ rectSupNorm R₂ f :=
  rectSupNorm_le (rectSupNorm_nonneg R₂ f) fun _ hx _ hx' ↦
    abs_le_rectSupNorm hf ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hx'.1], by linarith [hx'.2]⟩

theorem rectSupNorm_sum_le {ι : Type*} (s : Finset ι) (R : ℝ) (f : ι → ℝ → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (fun p : ℝ × ℝ ↦ f i p.1 p.2) (Icc (-R) R ×ˢ Icc (-R) R)) :
    rectSupNorm R (fun x x' ↦ ∑ i ∈ s, f i x x') ≤ ∑ i ∈ s, rectSupNorm R (f i) :=
  rectSupNorm_le (Finset.sum_nonneg fun i _ ↦ rectSupNorm_nonneg R (f i)) fun _ hx _ hx' ↦
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i hi ↦ abs_le_rectSupNorm (hf i hi) hx hx')

private abbrev RatRect (R : ℝ) : Type :=
  {q : ℚ × ℚ // (q.1 : ℝ) ∈ Icc (-R) R ∧ (q.2 : ℝ) ∈ Icc (-R) R}

private lemma exists_rat_mem_Icc_near {R x δ : ℝ} (hR : 0 ≤ R) (hx : x ∈ Icc (-R) R)
    (hδ : 0 < δ) : ∃ q : ℚ, (q : ℝ) ∈ Icc (-R) R ∧ |(q : ℝ) - x| < δ := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · have hx0 : x = 0 := by linarith [hx.1, hx.2]
    subst hx0; exact ⟨0, ⟨by norm_num, by norm_num⟩, by simpa using hδ⟩
  · have hlt : max (-R) (x - δ) < min R (x + δ) := by
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨by linarith, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    simp only [max_lt_iff, lt_min_iff] at hq1 hq2
    exact ⟨q, ⟨hq1.1.le, hq2.1.le⟩, abs_lt.mpr ⟨by linarith [hq1.2], by linarith [hq2.2]⟩⟩

theorem rectSupNorm_eq_iSup_rat {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc (-R) R ×ˢ Icc (-R) R)) :
    rectSupNorm R f =
      ⨆ q : {q : ℚ × ℚ // (q.1 : ℝ) ∈ Icc (-R) R ∧ (q.2 : ℝ) ∈ Icc (-R) R},
        |f (q.1.1 : ℝ) (q.1.2 : ℝ)| := by
  let q₀ : RatRect R :=
    ⟨(0, 0), ⟨by simp; linarith, by simp [hR]⟩, ⟨by simp; linarith, by simp [hR]⟩⟩
  have : Nonempty (RatRect R) := ⟨q₀⟩
  have hbdd_q : BddAbove (Set.range fun q : RatRect R ↦ |f q.1.1 q.1.2|) :=
    ⟨rectSupNorm R f, by rintro _ ⟨q, rfl⟩; exact abs_le_rectSupNorm hf q.2.1 q.2.2⟩
  refine le_antisymm ?_ (ciSup_le fun q ↦ abs_le_rectSupNorm hf q.2.1 q.2.2)
  refine rectSupNorm_le (le_ciSup_of_le hbdd_q q₀ (abs_nonneg _))
    fun x hx x' hx' ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hf.abs (x, x') ⟨hx, hx'⟩) ε hε
  obtain ⟨q₁, hq₁_mem, hq₁_dist⟩ := exists_rat_mem_Icc_near hR hx hδ
  obtain ⟨q₂, hq₂_mem, hq₂_dist⟩ := exists_rat_mem_Icc_near hR hx' hδ
  have hdist : dist ((q₁ : ℝ), (q₂ : ℝ)) (x, x') < δ := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    dsimp only
    exact ⟨hq₁_dist, hq₂_dist⟩
  have hdiff := hball ⟨hq₁_mem, hq₂_mem⟩ hdist
  rw [Real.dist_eq, abs_lt] at hdiff
  linarith [le_ciSup hbdd_q ⟨(q₁, q₂), hq₁_mem, hq₂_mem⟩]

theorem measurable_rectSupNorm_of_continuous {Ω : Type*} [MeasurableSpace Ω] {R : ℝ}
    {f : Ω → ℝ → ℝ → ℝ}
    (hcont : ∀ ω, ContinuousOn (fun p : ℝ × ℝ ↦ f ω p.1 p.2) (Icc (-R) R ×ˢ Icc (-R) R))
    (hmeas : ∀ x x' : ℝ, Measurable fun ω ↦ f ω x x') :
    Measurable fun ω ↦ rectSupNorm R (f ω) := by
  by_cases hR : 0 ≤ R
  · rw [show (fun ω ↦ rectSupNorm R (f ω)) =
        fun ω ↦ ⨆ q : RatRect R, |f ω (q.1.1 : ℝ) (q.1.2 : ℝ)| from
      funext fun ω ↦ rectSupNorm_eq_iSup_rat hR (hcont ω)]
    exact Measurable.iSup fun q ↦ continuous_abs.measurable.comp (hmeas q.1.1 q.1.2)
  · push Not at hR
    have hempty : Icc (-R) R = ∅ := Icc_eq_empty (by linarith)
    have hzero : (fun ω ↦ rectSupNorm R (f ω)) = fun _ ↦ 0 := funext fun _ ↦ by
      simp [rectSupNorm_def, hempty]
    rw [hzero]
    exact measurable_const

theorem aestronglyMeasurable_rectSupNorm_of_ae_continuous {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {R : ℝ} {f : Ω → ℝ → ℝ → ℝ}
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun p : ℝ × ℝ ↦ f ω p.1 p.2) (Icc (-R) R ×ˢ Icc (-R) R))
    (hmeas : ∀ x x' : ℝ, AEMeasurable (fun ω ↦ f ω x x') μ) :
    AEStronglyMeasurable (fun ω ↦ rectSupNorm R (f ω)) μ := by
  by_cases hR : 0 ≤ R
  · let g : RatRect R → Ω → ℝ := fun q ↦ (hmeas q.1.1 q.1.2).mk (fun ω ↦ f ω q.1.1 q.1.2)
    have hg_meas : Measurable fun ω ↦ ⨆ q : RatRect R, |g q ω| :=
      Measurable.iSup fun q ↦ continuous_abs.measurable.comp (hmeas q.1.1 q.1.2).measurable_mk
    have hae_q : ∀ᵐ ω ∂μ, ∀ q : RatRect R, f ω q.1.1 q.1.2 = g q ω :=
      ae_all_iff.mpr fun q ↦ (hmeas q.1.1 q.1.2).ae_eq_mk
    refine hg_meas.aestronglyMeasurable.congr ?_
    filter_upwards [hcont, hae_q] with ω hω hωq
    rw [rectSupNorm_eq_iSup_rat hR hω]
    congr 1; ext q; rw [hωq q]
  · push Not at hR
    have hempty : Icc (-R) R = ∅ := Icc_eq_empty (by linarith)
    have hzero : (fun ω ↦ rectSupNorm R (f ω)) = fun _ ↦ 0 := funext fun _ ↦ by
      simp [rectSupNorm_def, hempty]
    rw [hzero]
    exact aestronglyMeasurable_const

/-! ### 3. Kernel derivatives and uniform difference/correction bounds -/

theorem hasDerivAt_lineKernel {a r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (lineKernel a) (if 0 < r then -a * r ^ (a - 1) else a * (-r) ^ (a - 1)) r := by
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hr_neg.le)]
    have hd : HasDerivAt (fun t : ℝ ↦ -((-t) ^ a)) (a * (-r) ^ (a - 1)) r := by
      convert ((Real.hasDerivAt_rpow_const (p := a) (Or.inl (neg_pos.mpr hr_neg).ne')).comp
        r (hasDerivAt_neg r)).neg using 1
      · ext t; simp
      · ring
    exact hd.congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hr_neg] with t ht; rw [lineKernel_def, abs_of_neg ht])
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr_pos h]
    have hd : HasDerivAt (fun t : ℝ ↦ -(t ^ a)) (-a * r ^ (a - 1)) r := by
      convert (Real.hasDerivAt_rpow_const (p := a) (Or.inl hr_pos.ne')).neg using 1; ring
    exact hd.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hr_pos] with t ht; rw [lineKernel_def, abs_of_pos ht])

theorem deriv2_lineKernel_eq {a r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (lineKernel a)) (a * (1 - a) * |r| ^ (a - 2)) r := by
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · have hd : HasDerivAt (fun t : ℝ ↦ a * (-t) ^ (a - 1)) (a * (1 - a) * |r| ^ (a - 2)) r := by
      convert ((Real.hasDerivAt_rpow_const (p := a - 1)
        (Or.inl (neg_pos.mpr hr_neg).ne')).comp r (hasDerivAt_neg r)).const_mul a using 1
      · ext t; simp
      · rw [abs_of_neg hr_neg, show a - 1 - 1 = a - 2 by ring]; ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr_neg] with t ht
    have htn : t < 0 := mem_Iio.mp ht
    have hdt := (hasDerivAt_lineKernel (a := a) htn.ne).deriv
    rwa [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr htn.le)] at hdt
  · have hd : HasDerivAt (fun t : ℝ ↦ -a * t ^ (a - 1)) (a * (1 - a) * |r| ^ (a - 2)) r := by
      convert (Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hr_pos.ne')).const_mul (-a) using 1
      rw [abs_of_pos hr_pos, show a - 1 - 1 = a - 2 by ring]; ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr_pos] with t ht
    have htp : 0 < t := mem_Ioi.mp ht
    have hdt := (hasDerivAt_lineKernel (a := a) htp.ne').deriv
    rwa [ite_eq_left_iff.mpr fun h ↦ absurd htp h] at hdt

theorem contDiffOn_lineKernel_Ioi (a : ℝ) : ContDiffOn ℝ 2 (lineKernel a) (Ioi 0) :=
  (contDiffOn_id.rpow (contDiffOn_const (c := a))
    (fun _ ht ↦ (mem_Ioi.mp ht).ne')).neg.congr
    fun t ht ↦ by simp [lineKernel_def, abs_of_pos ht]

theorem contDiffOn_lineKernel_Iio (a : ℝ) : ContDiffOn ℝ 2 (lineKernel a) (Iio 0) :=
  (contDiffOn_id.neg.rpow (contDiffOn_const (c := a))
    (fun _ ht ↦ (neg_pos.mpr (mem_Iio.mp ht)).ne')).neg.congr
    fun t ht ↦ by simp [lineKernel_def, abs_of_neg ht]

theorem contDiffAt_lineKernel_of_ne_zero (a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ 2 (lineKernel a) r := by
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · exact (contDiffOn_lineKernel_Iio a).contDiffAt (isOpen_Iio.mem_nhds hr_neg)
  · exact (contDiffOn_lineKernel_Ioi a).contDiffAt (isOpen_Ioi.mem_nhds hr_pos)

theorem contDiffOn_periodicKernel_Ioo_shift {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) (m : ℤ) :
    ContDiffOn ℝ 2 (periodicKernel a N)
      (Ioo ((m : ℝ) * (N : ℝ)) (((m + 1 : ℤ) : ℝ) * (N : ℝ))) := by
  have hcomp : ContDiffOn ℝ 2 (fun r : ℝ ↦ periodicKernel a N (r - (m : ℝ) * (N : ℝ)))
      (Ioo ((m : ℝ) * (N : ℝ)) (((m + 1 : ℤ) : ℝ) * (N : ℝ))) := by
    refine (contDiffOn_periodicKernel ha0 ha1 hN).comp (contDiffOn_id.sub contDiffOn_const)
      fun r hr ↦ ?_
    simp only [Int.cast_add, Int.cast_one, add_mul, one_mul, mem_Ioo] at hr ⊢
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  refine hcomp.congr fun r _ ↦ ?_
  simpa [sub_add_cancel] using periodicKernel_add_intCast a N (r - (m : ℝ) * (N : ℝ)) m

theorem double_mvt_diff_kernel_le {K : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hK : ContDiffOn ℝ 2 K I) {x x' y₁ y₂ M_curv : ℝ}
    (hr : ∀ v ∈ uIcc x x', ∀ z ∈ uIcc y₁ y₂, v - z ∈ I ∧ |deriv (deriv K) (v - z)| ≤ M_curv) :
    |(K (x - y₂) - K (x' - y₂)) - (K (x - y₁) - K (x' - y₁))| ≤
      M_curv * |x - x'| * |y₂ - y₁| := by
  have hK_diff : ∀ r ∈ I, HasDerivAt K (deriv K r) r := fun r hrI ↦
    ((hK.contDiffAt (hI.mem_nhds hrI)).differentiableAt (by simp)).hasDerivAt
  have hK'_diff : ∀ r ∈ I, HasDerivAt (deriv K) (deriv (deriv K) r) r := fun r hrI ↦ by
    have hsp := (contDiffOn_succ_iff_deriv_of_isOpen hI).mp
      (by simpa [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl] using hK)
    exact ((hsp.2.2.contDiffAt (hI.mem_nhds hrI)).differentiableAt (by simp)).hasDerivAt
  let F : ℝ → ℝ := fun z ↦ K (x - z) - K (x' - z)
  have hF_deriv : ∀ z ∈ uIcc y₁ y₂,
      HasDerivAt F (-(deriv K (x - z)) + deriv K (x' - z)) z := fun z hz ↦ by
    have h1 := (hK_diff (x - z) (hr x left_mem_uIcc z hz).1).comp z
      ((hasDerivAt_id z).const_sub x)
    have h2 := (hK_diff (x' - z) (hr x' right_mem_uIcc z hz).1).comp z
      ((hasDerivAt_id z).const_sub x')
    convert h1.sub h2 using 1
    · ext w; simp [F]
    · ring
  have hF'_bound : ∀ z ∈ uIcc y₁ y₂,
      ‖-(deriv K (x - z)) + deriv K (x' - z)‖ ≤ M_curv * |x - x'| := fun z hz ↦ by
    let φ : ℝ → ℝ := fun v ↦ -(deriv K (v - z))
    have hφ_deriv : ∀ v ∈ uIcc x x', HasDerivAt φ (-(deriv (deriv K) (v - z))) v := fun v hv ↦ by
      convert ((hK'_diff (v - z) (hr v hv z hz).1).comp v
        ((hasDerivAt_id v).sub_const z)).neg using 1
      · ext w; simp [φ]
      · ring
    have hmvt := (convex_uIcc x x').norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv ↦ (hφ_deriv v hv).hasDerivWithinAt)
      (fun v hv ↦ by rw [Real.norm_eq_abs, abs_neg]; exact (hr v hv z hz).2)
      left_mem_uIcc right_mem_uIcc
    calc ‖-(deriv K (x - z)) + deriv K (x' - z)‖
        = ‖-(φ x' - φ x)‖ := by congr 1; dsimp [φ]; ring
      _ = ‖φ x' - φ x‖ := norm_neg _
      _ ≤ M_curv * ‖x' - x‖ := hmvt
      _ = M_curv * |x - x'| := by rw [Real.norm_eq_abs, abs_sub_comm]
  have hmvt_F := (convex_uIcc y₁ y₂).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz ↦ (hF_deriv z hz).hasDerivWithinAt) hF'_bound left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt_F
  exact hmvt_F.trans_eq (by ring)

theorem rectSupNorm_deltaPeriodic_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N)
    {R : ℝ} (hR : 0 ≤ R) (y : ℝ) :
    rectSupNorm R (fun x x' ↦ deltaPeriodic a N x x' y) ≤ kernelBoundConst a * (2 * R) ^ a := by
  refine rectSupNorm_le (mul_nonneg kernelBoundConst_pos.le (Real.rpow_nonneg (by linarith) a))
    fun x hx x' hx' ↦ ?_
  rw [deltaPeriodic_def]
  refine (periodicKernel_sub_le_abs_rpow ha0 ha1 hN (x - y) (x' - y)).trans ?_
  rw [show (x - y) - (x' - y) = x - x' by ring]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
    (abs_le.mpr ⟨by linarith [hx.1, hx'.2], by linarith [hx.2, hx'.1]⟩) ha0.le)
    kernelBoundConst_pos.le

theorem rectSupNorm_deltaLine_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {R : ℝ} (hR : 0 ≤ R)
    (y : ℝ) :
    rectSupNorm R (fun x x' ↦ deltaLine a x x' y) ≤ (2 * R) ^ a := by
  refine rectSupNorm_le (Real.rpow_nonneg (by linarith) a) fun x hx x' hx' ↦ ?_
  rw [deltaLine_def]
  refine (lineKernel_sub_le_abs_rpow ha0 ha1 (x - y) (x' - y)).trans ?_
  rw [show (x - y) - (x' - y) = x - x' by ring]
  exact Real.rpow_le_rpow (abs_nonneg _)
    (abs_le.mpr ⟨by linarith [hx.1, hx'.2], by linarith [hx.2, hx'.1]⟩) ha0.le

theorem rectSupNorm_corrPeriodic_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N)
    {R : ℝ} (hR : 0 ≤ R) (ℓ q : ℝ) :
    rectSupNorm R (corrPeriodic a N ℓ q) ≤ 2 * kernelBoundConst a * (2 * R) ^ a := by
  have h1 := rectSupNorm_deltaPeriodic_le ha0 ha1 hN hR (ℓ + q)
  have h2 := rectSupNorm_deltaPeriodic_le ha0 ha1 hN hR ℓ
  refine (rectSupNorm_sub_le (continuous_deltaPeriodic ha0 N (ℓ + q)).continuousOn
    (continuous_deltaPeriodic ha0 N ℓ).continuousOn).trans ?_; linarith

theorem rectSupNorm_corrLine_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {R : ℝ} (hR : 0 ≤ R)
    (ℓ q : ℝ) :
    rectSupNorm R (corrLine a ℓ q) ≤ 2 * (2 * R) ^ a := by
  have h1 := rectSupNorm_deltaLine_le ha0 ha1 hR (ℓ + q)
  have h2 := rectSupNorm_deltaLine_le ha0 ha1 hR ℓ
  refine (rectSupNorm_sub_le (continuous_deltaLine ha0 (ℓ + q)).continuousOn
    (continuous_deltaLine ha0 ℓ).continuousOn).trans ?_; linarith

theorem far_displacement_bounds {R : ℝ} (hR : 0 ≤ R) {j : ℤ}
    (hj_far : 16 * (R + 2) ≤ |(j : ℝ)|) {U q : ℝ} (hU : U ∈ Icc 0 1)
    (hq : |q| ≤ |(j : ℝ)| / 4) {v z : ℝ} (hv : v ∈ Icc (-R) R)
    (hz : z ∈ uIcc ((j : ℝ) + U) ((j : ℝ) + U + q)) :
    (11 / 16 : ℝ) * |(j : ℝ)| ≤ |v - z| ∧ |v - z| ≤ (21 / 16 : ℝ) * |(j : ℝ)| ∧
      ((0 < j → v - z < 0) ∧ (j < 0 → 0 < v - z)) := by
  have hv_abs : |v| ≤ R := abs_le.mpr hv
  have hq_abs := abs_le.mp hq
  have hz_abs : |z - ((j : ℝ) + U)| ≤ |q| := by
    rw [abs_le]
    rcases mem_uIcc.mp hz with h | h <;> constructor <;>
      linarith [h.1, h.2, neg_abs_le q, le_abs_self q, abs_nonneg q]
  have h_err : |v - U - (z - ((j : ℝ) + U))| ≤ |(j : ℝ)| * (5 / 16) := by
    have hU_abs : |U| ≤ 1 := abs_le.mpr ⟨by linarith [hU.1], hU.2⟩
    calc |v - U - (z - ((j : ℝ) + U))|
        ≤ |v - U| + |z - ((j : ℝ) + U)| := abs_sub _ _
      _ ≤ (|v| + |U|) + |z - ((j : ℝ) + U)| := by gcongr; exact abs_sub _ _
      _ ≤ R + 1 + |(j : ℝ)| / 4 := by linarith
      _ ≤ |(j : ℝ)| / 16 + |(j : ℝ)| / 4 := by linarith
      _ = |(j : ℝ)| * (5 / 16) := by ring
  have h_diff_eq : v - z = -((j : ℝ)) + (v - U - (z - ((j : ℝ) + U))) := by ring
  have hlow : (11 / 16 : ℝ) * |(j : ℝ)| ≤ |v - z| := by
    have h := abs_sub_abs_le_abs_sub (-(j : ℝ)) (-(v - U - (z - ((j : ℝ) + U))))
    rw [abs_neg, abs_neg, show -(j : ℝ) - -(v - U - (z - ((j : ℝ) + U))) = v - z by ring] at h
    linarith
  have hhi : |v - z| ≤ (21 / 16 : ℝ) * |(j : ℝ)| := by
    have h := abs_add_le (-(j : ℝ)) (v - U - (z - ((j : ℝ) + U)))
    rw [← h_diff_eq, abs_neg] at h; linarith
  have herr_b := abs_le.mp h_err
  refine ⟨hlow, hhi, fun hj_pos ↦ ?_, fun hj_neg ↦ ?_⟩
  · have hj_abs : |(j : ℝ)| = (j : ℝ) := abs_of_pos (Int.cast_pos.mpr hj_pos)
    linarith [herr_b.2, h_diff_eq]
  · have hj_abs : |(j : ℝ)| = -(j : ℝ) := abs_of_neg (Int.cast_lt_zero.mpr hj_neg)
    linarith [herr_b.1, h_diff_eq]

theorem rectSupNorm_corrLine_le_of_far {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {R : ℝ}
    (hR : 0 ≤ R) {j : ℤ} (hj_far : 16 * (R + 2) ≤ |(j : ℝ)|) {U q : ℝ}
    (hU : U ∈ Icc 0 1) (hq : |q| ≤ |(j : ℝ)| / 4) :
    rectSupNorm R (corrLine a ((j : ℝ) + U) q) ≤
      2 * R * a * (1 - a) * |q| * (|(j : ℝ)| / 2) ^ (a - 2) := by
  have hj_ne : j ≠ 0 := by intro h0; subst h0; simp at hj_far; linarith
  have h1a : 0 ≤ 1 - a := by linarith
  set M_curv := a * (1 - a) * (|(j : ℝ)| / 2) ^ (a - 2)
  have hM_nn : 0 ≤ M_curv := by positivity
  refine rectSupNorm_le (by positivity) fun x hx x' hx' ↦ ?_
  have hbounds : ∀ v ∈ uIcc x x', ∀ z ∈ uIcc ((j : ℝ) + U) ((j : ℝ) + U + q),
      (11 / 16 : ℝ) * |(j : ℝ)| ≤ |v - z| ∧ ((0 < j → v - z < 0) ∧ (j < 0 → 0 < v - z)) :=
    fun v hv z hz ↦
      let hb := far_displacement_bounds hR hj_far hU hq
        (uIcc_subset_Icc (Icc_subset_Icc_left le_rfl hx) hx' hv) hz
      ⟨hb.1, hb.2.2⟩
  have hmvt_apply : ∀ {I : Set ℝ}, IsOpen I → ContDiffOn ℝ 2 (lineKernel a) I →
      (∀ v ∈ uIcc x x', ∀ z ∈ uIcc ((j : ℝ) + U) ((j : ℝ) + U + q), v - z ∈ I) →
      |corrLine a ((j : ℝ) + U) q x x'| ≤
        2 * R * a * (1 - a) * |q| * (|(j : ℝ)| / 2) ^ (a - 2) := by
    intro I hI hK hmem
    have hm := double_mvt_diff_kernel_le hI hK fun v hv z hz ↦ by
      have hlow := (hbounds v hv z hz).1
      have hr0 : v - z ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hlow; linarith
      refine ⟨hmem v hv z hz, ?_⟩
      rw [(deriv2_lineKernel_eq (a := a) hr0).deriv, abs_of_nonneg (by positivity)]
      have hpow : |v - z| ^ (a - 2) ≤ (|(j : ℝ)| / 2) ^ (a - 2) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith : a - 2 ≤ 0)
      exact mul_le_mul_of_nonneg_left hpow (by nlinarith)
    have hxx' : |x - x'| ≤ 2 * R := abs_le.mpr ⟨by linarith [hx.1, hx'.2],
      by linarith [hx.2, hx'.1]⟩
    rw [show |((j : ℝ) + U + q) - ((j : ℝ) + U)| = |q| by ring_nf] at hm
    rw [corrLine_def, deltaLine_def, deltaLine_def]
    calc |(lineKernel a (x - ((j : ℝ) + U + q)) - lineKernel a (x' - ((j : ℝ) + U + q))) -
            (lineKernel a (x - ((j : ℝ) + U)) - lineKernel a (x' - ((j : ℝ) + U)))|
        ≤ M_curv * |x - x'| * |q| := hm
      _ ≤ M_curv * (2 * R) * |q| := by gcongr
      _ = 2 * R * a * (1 - a) * |q| * (|(j : ℝ)| / 2) ^ (a - 2) := by dsimp [M_curv]; ring
  rcases lt_or_gt_of_ne hj_ne with hj_neg | hj_pos
  · exact hmvt_apply isOpen_Ioi (contDiffOn_lineKernel_Ioi a)
      fun v hv z hz ↦ (hbounds v hv z hz).2.2 hj_neg
  · exact hmvt_apply isOpen_Iio (contDiffOn_lineKernel_Iio a)
      fun v hv z hz ↦ (hbounds v hv z hz).2.1 hj_pos

private lemma circleDist_zero_ge_of_abs_lt {N : ℕ} {r d : ℝ}
    (hr_lo : d ≤ |r|) (hr_hi : |r| ≤ (N : ℝ) - d) (hd : 0 ≤ d) :
    d ≤ circleDist N r 0 := by
  rcases le_total 0 r with hr0 | hr0
  · rw [abs_of_nonneg hr0] at hr_lo hr_hi
    rw [circleDist_zero_eq hr0 (by linarith)]
    exact le_min hr_lo (by linarith)
  · rw [abs_of_nonpos hr0] at hr_lo hr_hi
    have hshift := circleDist_add_intCast N r 0 1
    simp only [Int.cast_one, one_mul] at hshift
    rw [← hshift, circleDist_zero_eq (by linarith) (by linarith)]
    exact le_min (by linarith) (by linarith)

theorem rectSupNorm_corrPeriodic_le_of_far {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 ≤ R) {j : ℤ} (hj : j ∈ centeredBlock N)
    (hj_far : 16 * (R + 2) ≤ |(j : ℝ)|) {U q : ℝ} (hU : U ∈ Icc 0 1)
    (hq : |q| ≤ |(j : ℝ)| / 4) :
    rectSupNorm R (corrPeriodic a N ((j : ℝ) + U) q) ≤
      2 * R * kernelBoundConst a * |q| * ((3 / 8 : ℝ) * |(j : ℝ)|) ^ (a - 2) := by
  have hj_ne : j ≠ 0 := by intro h0; subst h0; simp at hj_far; linarith
  have hjN : 2 * |(j : ℝ)| ≤ (N : ℝ) := by
    have h1 := mem_centeredBlock_abs_le hj
    exact_mod_cast (by omega : 2 * |j| ≤ (N : ℤ))
  have hk := kernelBoundConst_pos (a := a)
  set M_curv := kernelBoundConst a * ((3 / 8 : ℝ) * |(j : ℝ)|) ^ (a - 2)
  have hM_nn : 0 ≤ M_curv := by positivity
  refine rectSupNorm_le (by positivity) fun x hx x' hx' ↦ ?_
  have hbounds : ∀ v ∈ uIcc x x', ∀ z ∈ uIcc ((j : ℝ) + U) ((j : ℝ) + U + q),
      (3 / 8 : ℝ) * |(j : ℝ)| ≤ circleDist N (v - z) 0 ∧
        (∀ m : ℤ, v - z ≠ (m : ℝ) * (N : ℝ)) ∧
        ((0 < j → v - z ∈ Ioo (-(N : ℝ)) 0) ∧ (j < 0 → v - z ∈ Ioo 0 (N : ℝ))) := by
    intro v hv z hz
    obtain ⟨hlow, hhi, hpos_j, hneg_j⟩ := far_displacement_bounds hR hj_far hU hq
      (uIcc_subset_Icc (Icc_subset_Icc_left le_rfl hx) hx' hv) hz
    have hlt_N : |v - z| < (N : ℝ) := by linarith
    have hcd := circleDist_zero_ge_of_abs_lt (N := N) (r := v - z)
      (d := (3 / 8 : ℝ) * |(j : ℝ)|) (by linarith) (by linarith) (by positivity)
    have hne_mul : ∀ m : ℤ, v - z ≠ (m : ℝ) * (N : ℝ) := fun m hm ↦ by
      have hm_abs : |v - z| = |(m : ℝ)| * (N : ℝ) := by
        rw [hm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ))]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [Int.cast_zero, abs_zero, zero_mul, abs_eq_zero] at hm_abs
        rw [hm_abs, abs_zero] at hlow; linarith
      · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
        nlinarith
    refine ⟨hcd, hne_mul, fun hj_pos ↦ ?_, fun hj_neg ↦ ?_⟩
    · have hvn := hpos_j hj_pos; rw [abs_of_neg hvn] at hlt_N; exact ⟨by linarith, hvn⟩
    · have hvp := hneg_j hj_neg; rw [abs_of_pos hvp] at hlt_N; exact ⟨hvp, hlt_N⟩
  have hmvt_apply : ∀ m : ℤ,
      (∀ v ∈ uIcc x x', ∀ z ∈ uIcc ((j : ℝ) + U) ((j : ℝ) + U + q),
        v - z ∈ Ioo ((m : ℝ) * (N : ℝ)) (((m + 1 : ℤ) : ℝ) * (N : ℝ))) →
      |corrPeriodic a N ((j : ℝ) + U) q x x'| ≤
        2 * R * kernelBoundConst a * |q| * ((3 / 8 : ℝ) * |(j : ℝ)|) ^ (a - 2) := by
    intro m hmem
    have hm := double_mvt_diff_kernel_le isOpen_Ioo
      (contDiffOn_periodicKernel_Ioo_shift ha0 ha1 hN m) fun v hv z hz ↦ by
        obtain ⟨hcd, hne_mul, _⟩ := hbounds v hv z hz
        refine ⟨hmem v hv z hz, ?_⟩
        rw [abs_of_pos (deriv2_periodicKernel_pos_of_not_int_mul ha0 ha1 hN hne_mul)]
        have hpow : (circleDist N (v - z) 0) ^ (a - 2) ≤ ((3 / 8 : ℝ) * |(j : ℝ)|) ^ (a - 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hcd (by linarith : a - 2 ≤ 0)
        exact (deriv2_periodicKernel_le_circleDist ha0 ha1 hN hne_mul).trans
          (mul_le_mul_of_nonneg_left hpow kernelBoundConst_pos.le)
    have hxx' : |x - x'| ≤ 2 * R := abs_le.mpr ⟨by linarith [hx.1, hx'.2],
      by linarith [hx.2, hx'.1]⟩
    rw [show |((j : ℝ) + U + q) - ((j : ℝ) + U)| = |q| by ring_nf] at hm
    rw [corrPeriodic_def, deltaPeriodic_def, deltaPeriodic_def]
    calc |(periodicKernel a N (x - ((j : ℝ) + U + q)) -
            periodicKernel a N (x' - ((j : ℝ) + U + q))) -
            (periodicKernel a N (x - ((j : ℝ) + U)) - periodicKernel a N (x' - ((j : ℝ) + U)))|
        ≤ M_curv * |x - x'| * |q| := hm
      _ ≤ M_curv * (2 * R) * |q| := by gcongr
      _ = 2 * R * kernelBoundConst a * |q| * ((3 / 8 : ℝ) * |(j : ℝ)|) ^ (a - 2) := by
          dsimp [M_curv]; ring
  rcases lt_or_gt_of_ne hj_ne with hj_neg | hj_pos
  · exact hmvt_apply 0 fun v hv z hz ↦ by simpa using (hbounds v hv z hz).2.2.2 hj_neg
  · exact hmvt_apply (-1) fun v hv z hz ↦ by simpa using (hbounds v hv z hz).2.2.1 hj_pos

end Papers.arxiv_2609_28503
