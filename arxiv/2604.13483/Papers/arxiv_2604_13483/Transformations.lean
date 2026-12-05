/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Hanmin Li, Xun Qian,
   Peter Richtárik, "Broximal Alignment for Global Non-Convex Optimization", arXiv:2604.13483,
   https://arxiv.org/abs/2604.13483. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_13483/README.md.
-/

public import Papers.arxiv_2604_13483.Basic
public import Papers.arxiv_2604_13483.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Invariance Transformations for Broximal Alignment

Formalizes the preserving operations on $\mathcal{F}_{\mathbf{X}}^{\mathrm{BA}}(t)$ from
Section 3.4 and Appendix B.2 (`arXiv:2604.13483`): strictly increasing post-composition
(`compStrictMono`), $\mathbf{X}$-orthogonal affine coordinate changes (`xOrthogonalAffine_*`),
and positive affine output rescaling (`affineOutput_*`).

## Source correspondence

Read against `example_paper.tex` (`arXiv:2604.13483`):
- Section 3.4 & Appendix B.2 (`\label{lemma:transformation-11}` / `MONOTRANS`): `compStrictMono`,
  `compStrictMono_{apply,of_eq_top,of_ne_top,effDom,le_iff,preserves_as1_as2}`,
  `lowerSemicontinuous_compStrictMono*`, `compStrictMono_inBroximalAligned*`,
  `compStrictMono_not_lowerSemicontinuous_counterexample`,
  `compStrictMono_bounded_not_lsc_counterexample`.
- Section 3.4 & Appendix B.2 (`EUCISO`):
  `xOrthogonalAffine_{globalMinimizers,globalMinimizers_nonempty,inBroximalAligned}`.
- Section 3.4 & Appendix B.2 (`AFFFUNC`):
  `affineOutput_{eq_compStrictMono,globalMinimizers,globalMinimizers_nonempty,inBroximalAligned}`.

## Formalization Notes

For `lemma:transformation-11` (`MONOTRANS`), strictly increasing post-composition need not
preserve lower semicontinuity without outer lower semicontinuity
(`compStrictMono_not_lowerSemicontinuous_counterexample`), nor without divergence to $+\infty$
or closed effective domain (`compStrictMono_bounded_not_lsc_counterexample`).
-/

public section

open Filter Set Topology
open scoped Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2604_13483

private lemma norm_fin1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma xInner_one_fin1 (u v : EuclideanSpace ℝ (Fin 1)) :
    xInner (1 : Matrix (Fin 1) (Fin 1) ℝ) u v = u 0 * v 0 := by
  rw [xInner_one, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
  simp [mul_comm]

private lemma xNorm_one_fin1 (v : EuclideanSpace ℝ (Fin 1)) :
    xNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) v = |v 0| := by rw [xNorm_one, norm_fin1]

/-! ### Strictly increasing post-composition -/

section MonotoneTransform

variable {d : ℕ}

/-- Post-composition of an extended-real function `h` by a real function `g`, fixing
$+\infty$. -/
noncomputable def compStrictMono (g : ℝ → ℝ) (h : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin d)) : EReal := by
  classical exact if h x = ⊤ then ⊤ else (g (h x).toReal : EReal)

/-- Definitional evaluation of `compStrictMono`. -/
theorem compStrictMono_apply (g : ℝ → ℝ) (h : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin d)) :
    compStrictMono g h x = by
      classical exact if h x = ⊤ then ⊤ else (g (h x).toReal : EReal) := by rfl

/-- `compStrictMono g h` maps $+\infty$ to $+\infty$. -/
theorem compStrictMono_of_eq_top (g : ℝ → ℝ) {h : EuclideanSpace ℝ (Fin d) → EReal}
    {x : EuclideanSpace ℝ (Fin d)} (hx : h x = ⊤) :
    compStrictMono g h x = ⊤ := by classical simp [compStrictMono_apply, hx]

/-- Away from $+\infty$, `compStrictMono g h` evaluates `g` on `(h x).toReal`. -/
theorem compStrictMono_of_ne_top (g : ℝ → ℝ) {h : EuclideanSpace ℝ (Fin d) → EReal}
    {x : EuclideanSpace ℝ (Fin d)} (hx : h x ≠ ⊤) :
    compStrictMono g h x = (g (h x).toReal : EReal) := by
  classical simp [compStrictMono_apply, hx]

/-- `compStrictMono g h` has the same effective domain as `h`. -/
theorem compStrictMono_effDom (g : ℝ → ℝ) (h : EuclideanSpace ℝ (Fin d) → EReal) :
    effDom (compStrictMono g h) = effDom h := by
  ext x; rw [mem_effDom_iff, mem_effDom_iff]
  by_cases hx : h x = ⊤
  · simp [compStrictMono_of_eq_top g hx, hx]
  · simp [compStrictMono_of_ne_top g hx, hx]

/-- For a proper function `h` and strictly increasing `g`, `compStrictMono g h` is
order-equivalent to `h`. -/
theorem compStrictMono_le_iff {g : ℝ → ℝ} {h : EuclideanSpace ℝ (Fin d) → EReal}
    (hprop : VariationalAnalysis.IsProperPotential h) (hg : StrictMono g)
    (x y : EuclideanSpace ℝ (Fin d)) :
    compStrictMono g h x ≤ compStrictMono g h y ↔ h x ≤ h y := by
  by_cases hy : h y = ⊤
  · simp [compStrictMono_of_eq_top g hy, hy]
  · by_cases hx : h x = ⊤
    · simp [compStrictMono_of_eq_top g hx, compStrictMono_of_ne_top g hy, hx, hy]
    · rw [compStrictMono_of_ne_top g hx, compStrictMono_of_ne_top g hy,
        EReal.coe_le_coe_iff, hg.le_iff_le]
      conv_rhs =>
        rw [← EReal.coe_toReal hx (hprop.ne_bot x), ← EReal.coe_toReal hy (hprop.ne_bot y)]
      exact EReal.coe_le_coe_iff.symm

/-- Strictly increasing post-composition of a proper function preserves properness, global
minimizers, and both alignment assumptions. -/
theorem compStrictMono_preserves_as1_as2 {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {g : ℝ → ℝ} {h : EuclideanSpace ℝ (Fin d) → EReal}
    (hprop : VariationalAnalysis.IsProperPotential h) (hg : StrictMono g)
    (has1 : SatisfiesAs1 X t h) (has2 : SatisfiesAs2 X t h) :
    VariationalAnalysis.IsProperPotential (compStrictMono g h) ∧
      globalMinimizers (compStrictMono g h) = globalMinimizers h ∧
      SatisfiesAs1 X t (compStrictMono g h) ∧
      SatisfiesAs2 X t (compStrictMono g h) := by
  have hf_prop : VariationalAnalysis.IsProperPotential (compStrictMono g h) := by
    rw [VariationalAnalysis.isProperPotential_iff]
    refine ⟨fun z ↦ ?_, let ⟨z0, hz0⟩ := hprop.exists_ne_top;
      ⟨z0, by rw [compStrictMono_of_ne_top g hz0]; exact EReal.coe_ne_top _⟩⟩
    by_cases hz : h z = ⊤
    · simp [compStrictMono_of_eq_top g hz]
    · rw [compStrictMono_of_ne_top g hz]; exact EReal.coe_ne_bot _
  have hf_min : globalMinimizers (compStrictMono g h) = globalMinimizers h := by
    ext x; rw [mem_globalMinimizers_iff, mem_globalMinimizers_iff]
    have hdom_iff : compStrictMono g h x ≠ ⊤ ↔ h x ≠ ⊤ := by
      rw [← mem_effDom_iff, compStrictMono_effDom, mem_effDom_iff]
    simp only [hdom_iff, compStrictMono_le_iff hprop hg]
  have hf_brox : ∀ x, brox X t (compStrictMono g h) x = brox X t h x := fun x ↦ by
    ext z; simp only [mem_brox_iff, compStrictMono_le_iff hprop hg]
  refine ⟨hf_prop, hf_min, ?_, ?_⟩
  · rw [satisfiesAs1_iff] at has1 ⊢; obtain ⟨xStar, hxStar⟩ := has1
    rw [satisfiesAs1At_iff] at hxStar; refine ⟨xStar, satisfiesAs1At_iff.mpr ?_⟩
    rw [hf_min, compStrictMono_effDom]
    exact ⟨hxStar.1, fun x hx u hu ↦ hxStar.2 x hx u (by rwa [← hf_brox x])⟩
  · rw [satisfiesAs2_iff] at has2 ⊢; intro x hx hbrox
    rw [hf_min]; rw [compStrictMono_effDom] at hx; rw [hf_brox] at hbrox; exact has2 x hx hbrox

private lemma lowerSemicontinuousAt_compStrictMono_of_ne_top {g : ℝ → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EReal}
    (hprop : VariationalAnalysis.IsProperPotential h) (hlsc_h : LowerSemicontinuous h)
    (hg : StrictMono g) (hlsc_g : LowerSemicontinuous g)
    {x : EuclideanSpace ℝ (Fin d)} (hx : h x ≠ ⊤) {r : ℝ}
    (hy : (r : EReal) < compStrictMono g h x) :
    ∀ᶠ z in 𝓝 x, (r : EReal) < compStrictMono g h z := by
  rw [compStrictMono_of_ne_top g hx, EReal.coe_lt_coe_iff] at hy
  obtain ⟨ε, hε, hball_g⟩ := Metric.eventually_nhds_iff.mp (hlsc_g (h x).toReal r hy)
  let s0 : ℝ := (h x).toReal - ε / 2
  have hrs0 : r < g s0 := hball_g (by
    rw [Real.dist_eq, show s0 - (h x).toReal = -(ε / 2) by ring, abs_neg,
      abs_of_pos (by linarith)]; linarith)
  have hs0_lt : (s0 : EReal) < h x := by
    rw [← EReal.coe_toReal hx (hprop.ne_bot x), EReal.coe_lt_coe_iff]; dsimp [s0]; linarith
  filter_upwards [hlsc_h x (s0 : EReal) hs0_lt] with z hz
  by_cases hz_top : h z = ⊤
  · rw [compStrictMono_of_eq_top g hz_top]; exact EReal.coe_lt_top r
  · rw [compStrictMono_of_ne_top g hz_top, EReal.coe_lt_coe_iff]
    have hlt : (s0 : EReal) < h z := hz
    rw [← EReal.coe_toReal hz_top (hprop.ne_bot z), EReal.coe_lt_coe_iff] at hlt
    exact lt_trans hrs0 (hg hlt)

private lemma lowerSemicontinuous_compStrictMono_of_top {g : ℝ → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EReal}
    (hprop : VariationalAnalysis.IsProperPotential h) (hlsc_h : LowerSemicontinuous h)
    (hg : StrictMono g) (hlsc_g : LowerSemicontinuous g)
    (htop : ∀ x (r : ℝ), h x = ⊤ → ∀ᶠ z in 𝓝 x, (r : EReal) < compStrictMono g h z) :
    LowerSemicontinuous (compStrictMono g h) := by
  intro x y hy; induction y using EReal.rec with
  | bot => exact Filter.Eventually.of_forall fun z ↦ bot_lt_iff_ne_bot.mpr (by
      by_cases hz : h z = ⊤ <;> simp [compStrictMono_of_eq_top, compStrictMono_of_ne_top, hz])
  | top => exact absurd hy not_top_lt
  | coe r =>
    by_cases hx : h x = ⊤
    · exact htop x r hx
    · exact lowerSemicontinuousAt_compStrictMono_of_ne_top hprop hlsc_h hg hlsc_g hx hy

/-- Post-composition by a lower semicontinuous strictly increasing function diverging to
$+\infty$ preserves lower semicontinuity of proper functions. -/
theorem lowerSemicontinuous_compStrictMono {g : ℝ → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EReal}
    (hprop : VariationalAnalysis.IsProperPotential h) (hlsc_h : LowerSemicontinuous h)
    (hg : StrictMono g) (hlsc_g : LowerSemicontinuous g) (hg_top : Tendsto g atTop atTop) :
    LowerSemicontinuous (compStrictMono g h) := by
  refine lowerSemicontinuous_compStrictMono_of_top hprop hlsc_h hg hlsc_g fun x r hx ↦ ?_
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hg_top (r + 1))
  have hrM : r < g M := by linarith [hM M le_rfl]
  have hM_lt : (M : EReal) < h x := by rw [hx]; exact EReal.coe_lt_top M
  filter_upwards [hlsc_h x (M : EReal) hM_lt] with z hz
  by_cases hz_top : h z = ⊤
  · rw [compStrictMono_of_eq_top g hz_top]; exact EReal.coe_lt_top r
  · rw [compStrictMono_of_ne_top g hz_top, EReal.coe_lt_coe_iff]
    have hlt : (M : EReal) < h z := hz
    rw [← EReal.coe_toReal hz_top (hprop.ne_bot z), EReal.coe_lt_coe_iff] at hlt
    exact lt_trans hrM (hg hlt)

/-- Post-composition by a lower semicontinuous strictly increasing function preserves lower
semicontinuity of proper functions whose effective domain is closed. -/
theorem lowerSemicontinuous_compStrictMono_of_isClosed_effDom {g : ℝ → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EReal}
    (hprop : VariationalAnalysis.IsProperPotential h) (hlsc_h : LowerSemicontinuous h)
    (hg : StrictMono g) (hlsc_g : LowerSemicontinuous g) (hdom : IsClosed (effDom h)) :
    LowerSemicontinuous (compStrictMono g h) := by
  refine lowerSemicontinuous_compStrictMono_of_top hprop hlsc_h hg hlsc_g fun x r hx ↦ ?_
  have hmem : x ∈ (effDom h)ᶜ := by rw [mem_compl_iff, mem_effDom_iff, not_not]; exact hx
  filter_upwards [hdom.isOpen_compl.mem_nhds hmem] with z hz
  rw [mem_compl_iff, mem_effDom_iff, not_not] at hz
  rw [compStrictMono_of_eq_top g hz]; exact EReal.coe_lt_top r

/-- Post-composition by a lower semicontinuous strictly increasing function diverging to
$+\infty$ preserves membership in $\mathcal{F}_{\mathbf{X}}^{\mathrm{BA}}(t)$. -/
theorem compStrictMono_inBroximalAligned {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {g : ℝ → ℝ} {h : EuclideanSpace ℝ (Fin d) → EReal}
    (hBA : InBroximalAligned X t h) (hg : StrictMono g)
    (hlsc_g : LowerSemicontinuous g) (hg_top : Tendsto g atTop atTop) :
    InBroximalAligned X t (compStrictMono g h) := by
  obtain ⟨hprop, hlsc_h, has1, has2⟩ := inBroximalAligned_iff.mp hBA
  obtain ⟨hf_prop, -, hf_as1, hf_as2⟩ := compStrictMono_preserves_as1_as2 hprop hg has1 has2
  exact inBroximalAligned_iff.mpr
    ⟨hf_prop, lowerSemicontinuous_compStrictMono hprop hlsc_h hg hlsc_g hg_top, hf_as1, hf_as2⟩

/-- Post-composition by a lower semicontinuous strictly increasing function preserves membership
in $\mathcal{F}_{\mathbf{X}}^{\mathrm{BA}}(t)$ whenever `effDom h` is closed. -/
theorem compStrictMono_inBroximalAligned_of_isClosed_effDom {X : Matrix (Fin d) (Fin d) ℝ}
    {t : ℝ} {g : ℝ → ℝ} {h : EuclideanSpace ℝ (Fin d) → EReal}
    (hBA : InBroximalAligned X t h) (hg : StrictMono g)
    (hlsc_g : LowerSemicontinuous g) (hdom : IsClosed (effDom h)) :
    InBroximalAligned X t (compStrictMono g h) := by
  obtain ⟨hprop, hlsc_h, has1, has2⟩ := inBroximalAligned_iff.mp hBA
  obtain ⟨hf_prop, -, hf_as1, hf_as2⟩ := compStrictMono_preserves_as1_as2 hprop hg has1 has2
  exact inBroximalAligned_iff.mpr
    ⟨hf_prop, lowerSemicontinuous_compStrictMono_of_isClosed_effDom hprop hlsc_h hg hlsc_g hdom,
      hf_as1, hf_as2⟩

private lemma normSq_fin1_inBroximalAligned :
    InBroximalAligned (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) := by
  let h : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ ((‖x‖ ^ 2 : ℝ) : EReal)
  have hmin0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ globalMinimizers h :=
    mem_globalMinimizers_coe_iff.mpr fun _ ↦ by rw [norm_zero, zero_pow two_ne_zero]; positivity
  have hstep : ∀ x : EuclideanSpace ℝ (Fin 1), 0 < ‖x‖ →
      (1 - 1 / ‖x‖) • x ∈ xBall (1 : Matrix (Fin 1) (Fin 1) ℝ) x 1 := fun x hx ↦ by
    rw [mem_xBall_iff, xNorm_one, show (1 - 1 / ‖x‖) • x - x = (-1 / ‖x‖) • x by module,
      norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos hx, one_div,
      inv_mul_cancel₀ hx.ne']
  have hstep_norm : ∀ x : EuclideanSpace ℝ (Fin 1), 1 < ‖x‖ →
      ‖(1 - 1 / ‖x‖) • x‖ = ‖x‖ - 1 := fun x hx ↦ by
    have hx_pos := lt_trans zero_lt_one hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ((div_lt_one hx_pos).mpr hx)),
      sub_mul, one_mul, div_mul_cancel₀ _ hx_pos.ne']
  have has1 : SatisfiesAs1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 h := by
    refine satisfiesAs1_iff.mpr ⟨0, satisfiesAs1At_iff.mpr ⟨hmin0, fun x hx u hu ↦ ?_⟩⟩
    have hx_norm : 1 < ‖x‖ := by
      by_contra hle; push Not at hle; apply hx.2; rw [mem_globalMinimizers_add_xBall_iff]
      exact ⟨0, hmin0, by rw [mem_xBall_iff, xNorm_one, zero_sub, norm_neg]; exact hle⟩
    have hu_mem : ‖x - u‖ ≤ 1 := by
      have h1 := (mem_brox_iff.mp hu).1; rwa [mem_xBall_iff, xNorm_one, norm_sub_rev] at h1
    have hu_le_v : ‖u‖ ^ 2 ≤ (‖x‖ - 1) ^ 2 := by
      have h1 := (mem_brox_iff.mp hu).2 _ (hstep x (lt_trans zero_lt_one hx_norm))
      dsimp [h] at h1; rw [← hstep_norm x hx_norm]; exact_mod_cast h1
    have hdecomp : ‖x‖ ^ 2 = ‖x - u‖ ^ 2 + 2 * ⟪x - u, u⟫ + ‖u‖ ^ 2 := by
      conv_lhs => rw [show x = (x - u) + u by abel, norm_add_sq_real]
    rw [xInner_one, zero_sub, inner_neg_right]
    linarith only [hdecomp, (by nlinarith only [norm_nonneg (x - u), hu_mem] : ‖x - u‖ ^ 2 ≤ 1),
      hu_le_v, (show (‖x‖ - 1) ^ 2 = ‖x‖ ^ 2 - 2 * ‖x‖ + 1 by ring), hx_norm]
  have has2 : SatisfiesAs2 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 h := by
    rw [satisfiesAs2_iff]; intro x _ hbrox; by_cases hx0 : x = 0
    · rwa [hx0]
    · have hx_brox : x ∈ brox (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 h x := by
        rw [hbrox]; exact mem_singleton x
      have hx_pos := norm_pos_iff.mpr hx0
      by_cases hle : ‖x‖ ≤ 1
      · have h1 := (mem_brox_iff.mp hx_brox).2 0
          (by rw [mem_xBall_iff, xNorm_one, zero_sub, norm_neg]; exact hle)
        dsimp [h] at h1; rw [norm_zero, zero_pow two_ne_zero, EReal.coe_le_coe_iff] at h1
        exact absurd h1 (sq_pos_of_pos hx_pos).not_ge
      · push Not at hle
        have h1 := (mem_brox_iff.mp hx_brox).2 _ (hstep x hx_pos)
        dsimp [h] at h1; have hlev : ‖x‖ ^ 2 ≤ (‖x‖ - 1) ^ 2 := by
          rw [← hstep_norm x hle]; exact_mod_cast h1
        linarith only [hlev, show (‖x‖ - 1) ^ 2 = ‖x‖ ^ 2 - 2 * ‖x‖ + 1 by ring, hle]
  exact inBroximalAligned_iff.mpr ⟨VariationalAnalysis.isProperPotential_iff.mpr
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp (continuous_norm.pow 2)).lowerSemicontinuous, has1, has2⟩

/-- Counterexample showing that post-composition by an arbitrary strictly increasing real
function need not preserve lower semicontinuity or membership in
$\mathcal{F}_{\mathbf{I}}^{\mathrm{BA}}(1)$ without lower semicontinuity of the outer map. -/
theorem compStrictMono_not_lowerSemicontinuous_counterexample :
    ∃ (g : ℝ → ℝ) (h : EuclideanSpace ℝ (Fin 1) → EReal),
      StrictMono g ∧
      InBroximalAligned (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 h ∧
      ¬ LowerSemicontinuous (compStrictMono g h) ∧
      ¬ InBroximalAligned (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (compStrictMono g h) := by
  let g : ℝ → ℝ := fun y ↦ if y < 1 then y else y + 1
  let h : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ ((‖x‖ ^ 2 : ℝ) : EReal)
  have hnot_lsc : ¬ LowerSemicontinuous (compStrictMono g h) := by
    intro hlsc; let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    have hlt : ((3 / 2 : ℝ) : EReal) < compStrictMono g h x0 := by
      rw [compStrictMono_of_ne_top g (EReal.coe_ne_top _),
        show (h x0).toReal = 1 by dsimp [h]; rw [norm_fin1]; norm_num [x0]]
      norm_num [g]
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hlsc x0 ((3 / 2 : ℝ) : EReal) hlt)
    let r : ℝ := max 0 (1 - δ / 2)
    have hr_nonneg : 0 ≤ r := le_max_left _ _
    have hr_lt : r < 1 := max_lt zero_lt_one (by linarith)
    let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ r)
    have hz_gt : ((3 / 2 : ℝ) : EReal) < compStrictMono g h z := hball (by
      rw [dist_eq_norm, norm_fin1, PiLp.sub_apply]; change |r - 1| < δ
      rw [abs_of_neg (by linarith)]; linarith [le_max_right (0 : ℝ) (1 - δ / 2)])
    have hsq_lt : r ^ 2 < 1 := by nlinarith only [hr_nonneg, hr_lt]
    rw [compStrictMono_of_ne_top g (EReal.coe_ne_top _),
      show (h z).toReal = r ^ 2 by dsimp [h]; rw [norm_fin1, abs_of_nonneg hr_nonneg],
      EReal.coe_lt_coe_iff] at hz_gt
    dsimp [g] at hz_gt; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hsq_lt hn] at hz_gt
    linarith only [hz_gt, hsq_lt]
  exact ⟨g, h, fun _ _ hlt ↦ by dsimp [g]; split_ifs <;> linarith,
    normSq_fin1_inBroximalAligned, hnot_lsc,
    fun hBA ↦ hnot_lsc (inBroximalAligned_iff.mp hBA).2.1⟩

private noncomputable def arctanBarrier (x : EuclideanSpace ℝ (Fin 1)) : EReal := by
  classical exact if 0 < x 0 then ((max 0 (2 / x 0 - 1) : ℝ) : EReal) else ⊤

private lemma arctanBarrier_of_pos {x : EuclideanSpace ℝ (Fin 1)} (hx : 0 < x 0) :
    arctanBarrier x = ((max 0 (2 / x 0 - 1) : ℝ) : EReal) := by
  classical simp [arctanBarrier, hx]

private lemma arctanBarrier_of_nonpos {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ≤ 0) :
    arctanBarrier x = ⊤ := by classical simp [arctanBarrier, not_lt.mpr hx]

private lemma arctanBarrier_ne_bot (x : EuclideanSpace ℝ (Fin 1)) : arctanBarrier x ≠ ⊥ := by
  classical dsimp [arctanBarrier]; split_ifs <;> simp

private lemma arctanBarrier_lowerSemicontinuous : LowerSemicontinuous arctanBarrier := by
  intro x y hy; induction y using EReal.rec with
  | bot =>
    exact Filter.Eventually.of_forall fun z ↦ bot_lt_iff_ne_bot.mpr (arctanBarrier_ne_bot z)
  | top => exact absurd hy not_top_lt
  | coe r =>
    by_cases hx : 0 < x 0
    · have hy' : r < max 0 (2 / x 0 - 1) := by
        rw [arctanBarrier_of_pos hx] at hy; exact EReal.coe_lt_coe_iff.mp hy
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousAt (x := x)
      have hcont : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ max 0 (2 / z 0 - 1)) x :=
        continuousAt_const.max ((continuousAt_const.div hproj hx.ne').sub continuousAt_const)
      filter_upwards [hproj.eventually (isOpen_Ioi.mem_nhds hx),
        hcont.eventually (isOpen_Ioi.mem_nhds hy')] with z hz1 hz2
      rw [arctanBarrier_of_pos hz1]; exact EReal.coe_lt_coe_iff.mpr hz2
    · push Not at hx; let δ : ℝ := 2 / (max r 0 + 2)
      have hden_pos : 0 < max r 0 + 2 := by linarith only [le_max_right r 0]
      rw [Metric.eventually_nhds_iff]
      refine ⟨δ, div_pos two_pos hden_pos, fun z hz ↦ ?_⟩
      rw [dist_eq_norm, norm_fin1, PiLp.sub_apply] at hz
      by_cases hz_pos : 0 < z 0
      · have hz_lt : z 0 < δ := by linarith only [(abs_lt.mp hz).2, hx]
        have hinv : max r 0 + 2 < 2 / z 0 := by
          rw [lt_div_iff₀ hz_pos]
          linarith only [mul_lt_mul_of_pos_right hz_lt hden_pos,
            div_mul_cancel₀ (2 : ℝ) hden_pos.ne']
        rw [arctanBarrier_of_pos hz_pos]
        exact EReal.coe_lt_coe_iff.mpr
          (lt_of_lt_of_le (by linarith only [hinv, le_max_left r 0]) (le_max_right _ _))
      · rw [arctanBarrier_of_nonpos (not_lt.mp hz_pos)]; exact EReal.coe_lt_top r

private lemma arctanBarrier_inBroximalAligned :
    InBroximalAligned (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 arctanBarrier := by
  let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 2)
  have hxStar0 : xStar 0 = 2 := rfl
  have hh_prop : VariationalAnalysis.IsProperPotential arctanBarrier :=
    VariationalAnalysis.isProperPotential_iff.mpr ⟨arctanBarrier_ne_bot, xStar,
      by rw [arctanBarrier_of_pos (by rw [hxStar0]; exact two_pos)]; exact EReal.coe_ne_top _⟩
  have hmin_ge2 : ∀ y : EuclideanSpace ℝ (Fin 1),
      2 ≤ y 0 → y ∈ globalMinimizers arctanBarrier := fun y hy ↦ by
    have hy_pos : 0 < y 0 := lt_of_lt_of_le two_pos hy
    have hy_val : arctanBarrier y = (0 : EReal) := by
      rw [arctanBarrier_of_pos hy_pos,
        max_eq_left (sub_nonpos.mpr (div_le_one_of_le₀ hy hy_pos.le))]; norm_num
    refine mem_globalMinimizers_iff.mpr ⟨by rw [hy_val]; exact EReal.coe_ne_top _, fun z ↦ ?_⟩
    rw [hy_val]; by_cases hz : 0 < z 0
    · rw [arctanBarrier_of_pos hz, EReal.coe_nonneg]; exact le_max_left _ _
    · rw [arctanBarrier_of_nonpos (not_lt.mp hz)]; exact le_top
  have hmin_xStar : xStar ∈ globalMinimizers arctanBarrier := hmin_ge2 xStar (by rw [hxStar0])
  have has1 : SatisfiesAs1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 arctanBarrier := by
    refine satisfiesAs1_iff.mpr ⟨xStar, satisfiesAs1At_iff.mpr ⟨hmin_xStar, fun x hx u hu ↦ ?_⟩⟩
    have hx_pos : 0 < x 0 := by
      by_contra hle; exact (mem_effDom_iff.mp hx.1) (arctanBarrier_of_nonpos (not_lt.mp hle))
    have hx_lt1 : x 0 < 1 := by
      by_contra hle; push Not at hle; apply hx.2; rw [mem_globalMinimizers_add_xBall_iff]
      by_cases h2 : 2 ≤ x 0
      · exact ⟨x, hmin_ge2 x h2, self_mem_xBall _ x zero_le_one⟩
      · refine ⟨xStar, hmin_xStar, ?_⟩
        rw [mem_xBall_iff, xNorm_one_fin1, PiLp.sub_apply, hxStar0]
        exact abs_le.mpr ⟨by linarith only [not_le.mp h2], by linarith only [hle]⟩
    have hu_lt2 : u 0 < 2 := by
      have hux := (mem_brox_iff.mp hu).1
      rw [mem_xBall_iff, xNorm_one_fin1, PiLp.sub_apply] at hux
      linarith only [hx_lt1, (abs_le.mp hux).2]
    have hle_u : arctanBarrier u ≤ arctanBarrier x :=
      (mem_brox_iff.mp hu).2 x (self_mem_xBall _ x zero_le_one)
    have hu_pos : 0 < u 0 := by
      by_contra hle; exact ne_top_of_le_ne_top (mem_effDom_iff.mp hx.1) hle_u
        (arctanBarrier_of_nonpos (not_lt.mp hle))
    rw [arctanBarrier_of_pos hu_pos, arctanBarrier_of_pos hx_pos, EReal.coe_le_coe_iff] at hle_u
    have hxu : x 0 ≤ u 0 := by
      by_contra hlt; push Not at hlt
      rw [max_eq_right (sub_nonneg.mpr ((one_le_div hx_pos).mpr (by linarith only [hx_lt1])))]
        at hle_u
      linarith only [div_lt_div_of_pos_left two_pos hu_pos hlt,
        le_max_right 0 (2 / u 0 - 1), hle_u]
    rw [xInner_one_fin1, PiLp.sub_apply, PiLp.sub_apply, hxStar0]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxu) (sub_nonneg.mpr hu_lt2.le)
  have has2 : SatisfiesAs2 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 arctanBarrier := by
    rw [satisfiesAs2_iff]; intro x hx_dom hbrox
    have hx_pos : 0 < x 0 := by
      by_contra hle; exact (mem_effDom_iff.mp hx_dom) (arctanBarrier_of_nonpos (not_lt.mp hle))
    by_cases hx_ge2 : 2 ≤ x 0
    · exact hmin_ge2 x hx_ge2
    · push Not at hx_ge2
      let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ min 2 (x 0 + 1))
      have hy0 : y 0 = min 2 (x 0 + 1) := rfl
      have hy_pos : 0 < y 0 := by rw [hy0]; exact lt_min two_pos (by linarith only [hx_pos])
      have hy_gt : x 0 < y 0 := by rw [hy0]; exact lt_min hx_ge2 (by linarith only)
      have hle := (mem_brox_iff.mp (by rw [hbrox]; exact mem_singleton x)).2 y (by
        rw [mem_xBall_iff, xNorm_one_fin1, PiLp.sub_apply, hy0]
        exact abs_le.mpr ⟨by linarith only [le_min hx_ge2.le (by linarith only : x 0 ≤ x 0 + 1)],
          by linarith only [min_le_right 2 (x 0 + 1)]⟩)
      rw [arctanBarrier_of_pos hx_pos, arctanBarrier_of_pos hy_pos, EReal.coe_le_coe_iff,
        max_eq_right (sub_nonneg.mpr ((one_le_div hx_pos).mpr hx_ge2.le)),
        max_eq_right (sub_nonneg.mpr ((one_le_div hy_pos).mpr
          (by rw [hy0]; exact min_le_left _ _)))] at hle
      exact absurd (div_lt_div_of_pos_left two_pos hx_pos hy_gt) (by linarith only [hle])
  exact inBroximalAligned_iff.mpr ⟨hh_prop, arctanBarrier_lowerSemicontinuous, has1, has2⟩

/-- Counterexample showing that lower semicontinuity of the outer strictly increasing map `g`
alone does not suffice for `compStrictMono g h` to stay lower semicontinuous when `g` is bounded
above and `effDom h` is not closed (taking `g = Real.arctan` and the barrier
`h(x) = max 0 (2 / x - 1)` on `{x > 0}`). -/
theorem compStrictMono_bounded_not_lsc_counterexample :
    ∃ (g : ℝ → ℝ) (h : EuclideanSpace ℝ (Fin 1) → EReal),
      StrictMono g ∧
      LowerSemicontinuous g ∧
      ¬ Tendsto g atTop atTop ∧
      InBroximalAligned (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 h ∧
      ¬ IsClosed (effDom h) ∧
      ¬ LowerSemicontinuous (compStrictMono g h) ∧
      ¬ InBroximalAligned (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (compStrictMono g h) := by
  let g : ℝ → ℝ := Real.arctan
  have hg_not_top : ¬ Tendsto g atTop atTop := fun htop ↦ by
    obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htop (Real.pi / 2))
    linarith only [hb b le_rfl, Real.arctan_lt_pi_div_two b]
  have hh_not_closed : ¬ IsClosed (effDom arctanBarrier) := fun hcl ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl 0 (by
      rw [mem_compl_iff, mem_effDom_iff, not_not]; exact arctanBarrier_of_nonpos le_rfl)
    let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ δ / 2)
    have hz_top := hball (by rw [Metric.mem_ball, dist_zero_right, norm_fin1,
      show z 0 = δ / 2 from rfl, abs_of_pos (half_pos hδ)]; linarith only [hδ])
    rw [mem_compl_iff, mem_effDom_iff, not_not] at hz_top
    exact absurd hz_top (by rw [arctanBarrier_of_pos (half_pos hδ)]; exact EReal.coe_ne_top _)
  have hnot_lsc : ¬ LowerSemicontinuous (compStrictMono g arctanBarrier) := fun hlsc ↦ by
    have h0_gt : ((Real.pi / 2 : ℝ) : EReal) < compStrictMono g arctanBarrier 0 := by
      rw [compStrictMono_of_eq_top g (arctanBarrier_of_nonpos le_rfl)]; exact EReal.coe_lt_top _
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hlsc 0 _ h0_gt)
    let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ δ / 2)
    have hz_gt : ((Real.pi / 2 : ℝ) : EReal) < compStrictMono g arctanBarrier z := hball (by
      rw [dist_zero_right, norm_fin1, show z 0 = δ / 2 from rfl, abs_of_pos (half_pos hδ)]
      linarith only [hδ])
    rw [compStrictMono_of_ne_top g (by
      rw [arctanBarrier_of_pos (half_pos hδ)]; exact EReal.coe_ne_top _),
      EReal.coe_lt_coe_iff] at hz_gt
    linarith only [hz_gt, Real.arctan_lt_pi_div_two (arctanBarrier z).toReal]
  exact ⟨g, arctanBarrier, fun _ _ hlt ↦ Real.arctan_lt_arctan_iff.mpr hlt,
    Real.continuous_arctan.lowerSemicontinuous, hg_not_top, arctanBarrier_inBroximalAligned,
    hh_not_closed, hnot_lsc, fun hBA ↦ hnot_lsc (inBroximalAligned_iff.mp hBA).2.1⟩

end MonotoneTransform

/-! ### $\mathbf{X}$-orthogonal affine coordinate changes -/

section XOrthogonalAffine

variable {d : ℕ}

private lemma xInner_map_toEuclideanLin {X Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Qᵀ * X * Q = X) (u v : EuclideanSpace ℝ (Fin d)) :
    xInner X (Q.toEuclideanLin u) (Q.toEuclideanLin v) = xInner X u v := by
  rw [xInner_eq_dotProduct, xInner_eq_dotProduct]
  have hQ_apply : ∀ w : EuclideanSpace ℝ (Fin d),
      WithLp.ofLp (Q.toEuclideanLin w) = Q.mulVec (WithLp.ofLp w) := fun w ↦ by
    simp [Matrix.toEuclideanLin]
  rw [hQ_apply u, hQ_apply v, dotProduct_comm (Q.mulVec _), Matrix.dotProduct_mulVec,
    dotProduct_comm _ (WithLp.ofLp v), ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hQ]

private lemma bijective_xOrthogonalAffine {X Q : Matrix (Fin d) (Fin d) ℝ}
    (hX : X.PosDef) (hQ : Qᵀ * X * Q = X) (b : EuclideanSpace ℝ (Fin d)) :
    Function.Bijective (fun x : EuclideanSpace ℝ (Fin d) ↦ Q.toEuclideanLin x + b) := by
  have hinj_lin : Function.Injective Q.toEuclideanLin := fun u v huv ↦ by
    have hsub : Q.toEuclideanLin (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hnorm : xNorm X (u - v) = 0 := by
      rw [xNorm_def, ← xInner_map_toEuclideanLin hQ, hsub, xInner_zero_left, Real.sqrt_zero]
    exact sub_eq_zero.mp ((xNorm_eq_zero hX).mp hnorm)
  refine ⟨fun u v huv ↦ hinj_lin (add_right_cancel huv), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hinj_lin (y - b)
  exact ⟨x, by dsimp; rw [hx, sub_add_cancel]⟩

/-- Global minimizers transform by preimage under an $\mathbf{X}$-orthogonal affine change of
coordinates. -/
theorem xOrthogonalAffine_globalMinimizers {X Q : Matrix (Fin d) (Fin d) ℝ}
    (hX : X.PosDef) (hQ : Qᵀ * X * Q = X) (b : EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → EReal) :
    globalMinimizers (fun x ↦ h (Q.toEuclideanLin x + b)) =
      (fun x ↦ Q.toEuclideanLin x + b) ⁻¹' globalMinimizers h := by
  have hbij := bijective_xOrthogonalAffine hX hQ b
  ext x; rw [mem_globalMinimizers_iff, mem_preimage, mem_globalMinimizers_iff]
  refine ⟨fun ⟨hx_top, hx_min⟩ ↦ ⟨hx_top, fun w ↦ ?_⟩,
    fun ⟨hx_top, hx_min⟩ ↦ ⟨hx_top, fun y ↦ hx_min _⟩⟩
  obtain ⟨y, rfl⟩ := hbij.2 w; exact hx_min y

/-- Nonemptiness of the global minimizer set is preserved by $\mathbf{X}$-orthogonal affine
coordinate changes. -/
theorem xOrthogonalAffine_globalMinimizers_nonempty {X Q : Matrix (Fin d) (Fin d) ℝ}
    (hX : X.PosDef) (hQ : Qᵀ * X * Q = X) (b : EuclideanSpace ℝ (Fin d))
    {h : EuclideanSpace ℝ (Fin d) → EReal} (hne : (globalMinimizers h).Nonempty) :
    (globalMinimizers (fun x ↦ h (Q.toEuclideanLin x + b))).Nonempty := by
  rw [xOrthogonalAffine_globalMinimizers hX hQ b h]
  obtain ⟨yStar, hyStar⟩ := hne
  obtain ⟨xStar, hxStar⟩ := (bijective_xOrthogonalAffine hX hQ b).2 yStar
  dsimp at hxStar; exact ⟨xStar, by rwa [mem_preimage, hxStar]⟩

/-- Invariance of $\mathcal{F}_{\mathbf{X}}^{\mathrm{BA}}(t)$ under $\mathbf{X}$-orthogonal
affine coordinate changes $x \mapsto \mathbf{Q} x + b$ with
$\mathbf{Q}^\top \mathbf{X} \mathbf{Q} = \mathbf{X}$. -/
theorem xOrthogonalAffine_inBroximalAligned {X Q : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EReal}
    (hX : X.PosDef) (hBA : InBroximalAligned X t h) (hQ : Qᵀ * X * Q = X)
    (b : EuclideanSpace ℝ (Fin d)) :
    InBroximalAligned X t (fun x ↦ h (Q.toEuclideanLin x + b)) := by
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ Q.toEuclideanLin x + b
  let f : EuclideanSpace ℝ (Fin d) → EReal := fun x ↦ h (φ x)
  obtain ⟨hprop_h, hlsc_h, has1_h, has2_h⟩ := inBroximalAligned_iff.mp hBA
  have hbij : Function.Bijective φ := bijective_xOrthogonalAffine hX hQ b
  have hφ_inner : ∀ u v w z,
      xInner X (φ u - φ v) (φ w - φ z) = xInner X (u - v) (w - z) := fun u v w z ↦ by
    have hsub : ∀ a c, φ a - φ c = Q.toEuclideanLin (a - c) := fun a c ↦ by
      dsimp [φ]; rw [add_sub_add_right_eq_sub, map_sub]
    rw [hsub, hsub, xInner_map_toEuclideanLin hQ]
  have hφ_ball : ∀ x y, y ∈ xBall X x t ↔ φ y ∈ xBall X (φ x) t := fun x y ↦ by
    rw [mem_xBall_iff, mem_xBall_iff, xNorm_def, xNorm_def, hφ_inner]
  have hf_prop : VariationalAnalysis.IsProperPotential f := by
    rw [VariationalAnalysis.isProperPotential_iff]
    obtain ⟨w0, hw0⟩ := hprop_h.exists_ne_top; obtain ⟨z0, hz0⟩ := hbij.2 w0
    exact ⟨fun z ↦ hprop_h.ne_bot (φ z), z0, by dsimp [f]; rwa [hz0]⟩
  have hf_lsc : LowerSemicontinuous f := hlsc_h.comp
    ((LinearMap.continuous_of_finiteDimensional Q.toEuclideanLin).add continuous_const)
  have hf_min : globalMinimizers f = φ ⁻¹' globalMinimizers h :=
    xOrthogonalAffine_globalMinimizers hX hQ b h
  have hf_brox : ∀ x, brox X t f x = φ ⁻¹' brox X t h (φ x) := fun x ↦ by
    ext z; rw [mem_brox_iff, mem_preimage, mem_brox_iff, hφ_ball x z]
    refine ⟨fun ⟨hzB, hzM⟩ ↦ ⟨hzB, fun w hw ↦ ?_⟩,
      fun ⟨hzB, hzM⟩ ↦ ⟨hzB, fun y hy ↦ hzM (φ y) ((hφ_ball x y).mp hy)⟩⟩
    obtain ⟨y, rfl⟩ := hbij.2 w; exact hzM y ((hφ_ball x y).mpr hw)
  have hf_nbhd : ∀ x, x ∈ globalMinimizers f + xBall X 0 t ↔
      φ x ∈ globalMinimizers h + xBall X 0 t := fun x ↦ by
    rw [mem_globalMinimizers_add_xBall_iff, mem_globalMinimizers_add_xBall_iff, hf_min]
    refine ⟨fun ⟨z, hzM, hzB⟩ ↦ ⟨φ z, hzM, (hφ_ball x z).mp hzB⟩, fun ⟨w, hwM, hwB⟩ ↦ ?_⟩
    obtain ⟨z, rfl⟩ := hbij.2 w; exact ⟨z, hwM, (hφ_ball x z).mpr hwB⟩
  have hf_dom : ∀ z, z ∈ effDom f ↔ φ z ∈ effDom h := fun z ↦ by
    rw [mem_effDom_iff, mem_effDom_iff]
  refine inBroximalAligned_iff.mpr ⟨hf_prop, hf_lsc, ?_, ?_⟩
  · rw [satisfiesAs1_iff] at has1_h ⊢; obtain ⟨yStar, hyStar⟩ := has1_h
    rw [satisfiesAs1At_iff] at hyStar; obtain ⟨xStar, hxStar⟩ := hbij.2 yStar
    refine ⟨xStar, satisfiesAs1At_iff.mpr
      ⟨by rw [hf_min, mem_preimage, hxStar]; exact hyStar.1, fun x hx u hu ↦ ?_⟩⟩
    rw [← hφ_inner x u xStar u, hxStar]
    exact hyStar.2 (φ x) ⟨(hf_dom x).mp hx.1, fun hmem ↦ hx.2 ((hf_nbhd x).mpr hmem)⟩
      (φ u) (by rwa [hf_brox] at hu)
  · rw [satisfiesAs2_iff] at has2_h ⊢; intro x hx hbrox
    have hbrox_h : brox X t h (φ x) = {φ x} := by
      ext w; obtain ⟨z, rfl⟩ := hbij.2 w
      have h1 : φ z ∈ brox X t h (φ x) ↔ z ∈ brox X t f x := by rw [hf_brox, mem_preimage]
      rw [h1, hbrox, mem_singleton_iff, mem_singleton_iff]; exact hbij.1.eq_iff.symm
    rw [hf_min, mem_preimage]
    exact has2_h (φ x) ((hf_dom x).mp hx) hbrox_h

end XOrthogonalAffine

/-! ### Positive affine output transformations -/

section AffineOutput

variable {d : ℕ}

/-- For a proper function `g` and $a > 0$, the affine output transformation $x \mapsto a g(x)
+ b$ agrees with `compStrictMono (fun y ↦ a * y + b) g`. -/
theorem affineOutput_eq_compStrictMono {g : EuclideanSpace ℝ (Fin d) → EReal}
    (hprop : VariationalAnalysis.IsProperPotential g) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x ↦ (a : EReal) * g x + (b : EReal)) = compStrictMono (fun y ↦ a * y + b) g := by
  ext x; by_cases hx : g x = ⊤
  · rw [compStrictMono_of_eq_top _ hx, hx, EReal.coe_mul_top_of_pos ha, EReal.top_add_coe]
  · rw [compStrictMono_of_ne_top _ hx]
    conv_lhs => rw [← EReal.coe_toReal hx (hprop.ne_bot x)]
    norm_cast

/-- Positive affine output rescaling preserves the global minimizer set of a proper function. -/
theorem affineOutput_globalMinimizers {g : EuclideanSpace ℝ (Fin d) → EReal}
    (hprop : VariationalAnalysis.IsProperPotential g) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    globalMinimizers (fun x ↦ (a : EReal) * g x + (b : EReal)) = globalMinimizers g := by
  rw [affineOutput_eq_compStrictMono hprop ha b]
  have hmono : StrictMono (fun y : ℝ ↦ a * y + b) :=
    fun _ _ hlt ↦ add_lt_add_left (mul_lt_mul_of_pos_left hlt ha) b
  ext x; rw [mem_globalMinimizers_iff, mem_globalMinimizers_iff]
  have hdom_iff : compStrictMono (fun y ↦ a * y + b) g x ≠ ⊤ ↔ g x ≠ ⊤ := by
    rw [← mem_effDom_iff, compStrictMono_effDom, mem_effDom_iff]
  simp only [hdom_iff, compStrictMono_le_iff hprop hmono]

/-- Nonemptiness of the global minimizer set is preserved by positive affine output rescaling. -/
theorem affineOutput_globalMinimizers_nonempty {g : EuclideanSpace ℝ (Fin d) → EReal}
    (hprop : VariationalAnalysis.IsProperPotential g) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (hne : (globalMinimizers g).Nonempty) :
    (globalMinimizers (fun x ↦ (a : EReal) * g x + (b : EReal))).Nonempty := by
  rwa [affineOutput_globalMinimizers hprop ha b]

/-- Positive affine output rescaling preserves membership in
$\mathcal{F}_{\mathbf{X}}^{\mathrm{BA}}(t)$. -/
theorem affineOutput_inBroximalAligned {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EReal}
    (hBA : InBroximalAligned X t g) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    InBroximalAligned X t (fun x ↦ (a : EReal) * g x + (b : EReal)) := by
  have hprop : VariationalAnalysis.IsProperPotential g := (inBroximalAligned_iff.mp hBA).1
  rw [affineOutput_eq_compStrictMono hprop ha b]
  exact compStrictMono_inBroximalAligned hBA
    (fun _ _ hlt ↦ add_lt_add_left (mul_lt_mul_of_pos_left hlt ha) b)
    ((continuous_const.mul continuous_id).add continuous_const).lowerSemicontinuous
    (Filter.tendsto_atTop_add_const_right _ b (Filter.tendsto_id.const_mul_atTop ha))

end AffineOutput

end Papers.arxiv_2604_13483
