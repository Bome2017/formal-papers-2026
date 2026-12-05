module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.CollisionalInvariants

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Classification of FPUT Collisional Invariants

Formalizes Theorem 3 (Lukkarinen–Spohn $L^1(\mathbb{T})$ FPUT classification, plus the $g \equiv -1$
counterexample to the printed sign restriction) from Section 7.2 of Pierre Germain, Joonhyun La,
and Angeliki Menegaki, *A review on the kinetic theory of oscillator chains* (`arXiv:2606.01358v1`),
under standard Lean axioms. Theorem 4 (finite-dimensionality of nearest-neighbor $C^1$ collisional
invariants for $\delta \in (0, 1/2)$ and infinite-dimensionality at $\delta = 0$) is formalized in
`Papers.arxiv-2606.01358.NearestNeighborClassification`.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Manifold ContDiff

namespace Papers.arxiv_2606_01358

local instance instFactTwoPiPosCollClass : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOneLeOneCollClass : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

/-! ### 1. Theorem 3: Complete $L^1(\mathbb{T})$ Classification of FPUT Collisional Invariants -/

section FputClassification

private def IsTriangleSolution (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x₀ x₂ : ℝ⦄, 0 < x₂ → x₂ < x₀ → x₀ < 2 * Real.pi →
    f x₀ + f (fputBranchGt x₀ x₂ + 2 * Real.pi) - f x₂ - f (x₀ + fputBranchGt x₀ x₂ - x₂) = 0

private lemma isTriangleSolution_reflect {f : ℝ → ℝ} (hf : IsTriangleSolution f) :
    IsTriangleSolution (fun x ↦ f (2 * Real.pi - x)) := fun x₀ x₂ hx₂ hlt hx₀ ↦ by
  have h := hf (x₀ := 2 * Real.pi - x₂) (x₂ := 2 * Real.pi - x₀)
    (by linarith) (by linarith) (by linarith)
  rw [fputBranchGt_reflect, show -(x₀ + fputBranchGt x₀ x₂ - x₂) + 2 * Real.pi =
      2 * Real.pi - (x₀ + fputBranchGt x₀ x₂ - x₂) by ring,
    show 2 * Real.pi - x₂ + -(x₀ + fputBranchGt x₀ x₂ - x₂) - (2 * Real.pi - x₀) =
      2 * Real.pi - (fputBranchGt x₀ x₂ + 2 * Real.pi) by ring] at h
  linarith

private lemma isTriangleSolution_add {f₁ f₂ : ℝ → ℝ}
    (h₁ : IsTriangleSolution f₁) (h₂ : IsTriangleSolution f₂) :
    IsTriangleSolution (fun x ↦ f₁ x + f₂ x) :=
  fun _ _ hx₂ hlt hx₀ ↦ by linear_combination h₁ hx₂ hlt hx₀ + h₂ hx₂ hlt hx₀

private lemma isTriangleSolution_sub {f₁ f₂ : ℝ → ℝ}
    (h₁ : IsTriangleSolution f₁) (h₂ : IsTriangleSolution f₂) :
    IsTriangleSolution (fun x ↦ f₁ x - f₂ x) :=
  fun _ _ hx₂ hlt hx₀ ↦ by linear_combination h₁ hx₂ hlt hx₀ - h₂ hx₂ hlt hx₀

private lemma isTriangleSolution_smul (c : ℝ) {f : ℝ → ℝ} (hf : IsTriangleSolution f) :
    IsTriangleSolution (fun x ↦ c * f x) :=
  fun _ _ hx₂ hlt hx₀ ↦ by linear_combination c * hf hx₂ hlt hx₀

private lemma hasDerivAt_of_contDiffOn_one {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ioo 0 (2 * Real.pi))) {t : ℝ} (ht : t ∈ Ioo 0 (2 * Real.pi)) :
    HasDerivAt g (deriv g t) t :=
  ((hg.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt

private lemma triangle_deriv_fst {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ioo 0 (2 * Real.pi)))
    (heq : IsTriangleSolution g) {x₀ x₂ : ℝ}
    (hx₂ : 0 < x₂) (hlt : x₂ < x₀) (hx₀ : x₀ < 2 * Real.pi) :
    let d₁ := deriv (fun x ↦ fputBranchGt x x₂) x₀
    deriv g x₀ + deriv g (fputBranchGt x₀ x₂ + 2 * Real.pi) * d₁ -
      deriv g (x₀ + fputBranchGt x₀ x₂ - x₂) * (1 + d₁) = 0 := by
  intro d₁; have hb := fputBranchGt_bounds_on_triangle hx₂ hlt hx₀
  have hd_h : HasDerivAt (fun x ↦ fputBranchGt x x₂) d₁ x₀ :=
    (hasDerivAt_fputBranchGt_fst (mem_fputSmoothDom_of_triangle hx₂ hlt hx₀)
      ).differentiableAt.hasDerivAt
  have hd1 := hasDerivAt_of_contDiffOn_one hg ⟨hx₂.trans hlt, hx₀⟩
  have hd2 := HasDerivAt.comp (h₂ := g) x₀
    (hasDerivAt_of_contDiffOn_one hg ⟨hx₂.trans hb.1.1, hb.1.2⟩) (hd_h.add_const (2 * Real.pi))
  have hd3_in : HasDerivAt (fun x ↦ x + fputBranchGt x x₂ - x₂) (1 + d₁) x₀ :=
    (((hasDerivAt_id x₀).add hd_h).sub_const x₂).congr_deriv (by ring)
  have hd3 := HasDerivAt.comp (h₂ := g) x₀
    (hasDerivAt_of_contDiffOn_one hg ⟨hb.2.1, hb.2.2.trans hx₀⟩) hd3_in
  have hcomb : HasDerivAt (fun x ↦ g x + g (fputBranchGt x x₂ + 2 * Real.pi) - g x₂ -
      g (x + fputBranchGt x x₂ - x₂))
      (deriv g x₀ + deriv g (fputBranchGt x₀ x₂ + 2 * Real.pi) * d₁ - 0 -
        deriv g (x₀ + fputBranchGt x₀ x₂ - x₂) * (1 + d₁)) x₀ :=
    (((hd1.add hd2).sub (hasDerivAt_const x₀ (g x₂))).sub hd3).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hzero : HasDerivAt (fun x ↦ g x + g (fputBranchGt x x₂ + 2 * Real.pi) - g x₂ -
      g (x + fputBranchGt x x₂ - x₂)) 0 x₀ :=
    (hasDerivAt_const x₀ (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hlt, hx₀⟩) fun _ hx ↦ heq hx₂ hx.1 hx.2)
  linarith [hcomb.unique hzero]

private lemma triangle_deriv_snd {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ioo 0 (2 * Real.pi)))
    (heq : IsTriangleSolution g) {x₀ x₂ : ℝ}
    (hx₂ : 0 < x₂) (hlt : x₂ < x₀) (hx₀ : x₀ < 2 * Real.pi) :
    let d₂ := deriv (fun y ↦ fputBranchGt x₀ y) x₂
    deriv g (fputBranchGt x₀ x₂ + 2 * Real.pi) * d₂ - deriv g x₂ -
      deriv g (x₀ + fputBranchGt x₀ x₂ - x₂) * (d₂ - 1) = 0 := by
  intro d₂; have hb := fputBranchGt_bounds_on_triangle hx₂ hlt hx₀
  have hd_h : HasDerivAt (fun y ↦ fputBranchGt x₀ y) d₂ x₂ :=
    (hasDerivAt_fputBranchGt_snd (mem_fputSmoothDom_of_triangle hx₂ hlt hx₀)
      ).differentiableAt.hasDerivAt
  have hd2 := hasDerivAt_of_contDiffOn_one hg ⟨hx₂, hlt.trans hx₀⟩
  have hd1 := HasDerivAt.comp (h₂ := g) x₂
    (hasDerivAt_of_contDiffOn_one hg ⟨hx₂.trans hb.1.1, hb.1.2⟩) (hd_h.add_const (2 * Real.pi))
  have hd3_in : HasDerivAt (fun y ↦ x₀ + fputBranchGt x₀ y - y) (d₂ - 1) x₂ :=
    ((((hasDerivAt_const x₂ x₀).add hd_h).sub (hasDerivAt_id x₂)).congr_deriv
      (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd3 := HasDerivAt.comp (h := fun y ↦ x₀ + fputBranchGt x₀ y - y) (h₂ := g) x₂
    (hasDerivAt_of_contDiffOn_one hg ⟨hb.2.1, hb.2.2.trans hx₀⟩) hd3_in
  have hcomb : HasDerivAt (fun y ↦ g x₀ + g (fputBranchGt x₀ y + 2 * Real.pi) - g y -
      g (x₀ + fputBranchGt x₀ y - y))
      (0 + deriv g (fputBranchGt x₀ x₂ + 2 * Real.pi) * d₂ - deriv g x₂ -
        deriv g (x₀ + fputBranchGt x₀ x₂ - x₂) * (d₂ - 1)) x₂ :=
    ((((hasDerivAt_const x₂ (g x₀)).add hd1).sub hd2).sub hd3).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hzero : HasDerivAt (fun y ↦ g x₀ + g (fputBranchGt x₀ y + 2 * Real.pi) - g y -
      g (x₀ + fputBranchGt x₀ y - y)) 0 x₂ :=
    (hasDerivAt_const x₂ (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hx₂, hlt⟩) fun _ hy ↦ heq hy.1 hy.2 hx₀)
  linarith [hcomb.unique hzero]

private lemma contDiffAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 1 (deriv f) x := by
  obtain ⟨u, hu_mem, hcd⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨v, hv_sub, hv_open, hxv⟩ := _root_.mem_nhds_iff.mp hu_mem
  have hd : ContDiffOn ℝ 1 (fun y ↦ fderivWithin ℝ f v y 1) v :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff (n := 1)).comp_contDiffOn
      ((hcd.mono hv_sub).fderivWithin hv_open.uniqueDiffOn (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))
  exact (hd.contDiffAt (hv_open.mem_nhds hxv)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hv_open.mem_nhds hxv) fun y hy ↦ by
      have hfd := (((hcd.mono hv_sub).contDiffAt (hv_open.mem_nhds hy)).differentiableAt
        (by simp)).hasFDerivAt
      rw [fderivWithin_of_isOpen hv_open hy]; exact hfd.hasDerivAt.deriv)

private lemma fput_step1_eq {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ioo 0 (2 * Real.pi)))
    (heq : IsTriangleSolution g) {a b : ℝ}
    (ha : Tendsto (deriv g) (𝓝[>] 0) (𝓝 a)) (hb : Tendsto (deriv g) (𝓝[<] (2 * Real.pi)) (𝓝 b)) :
    ∃ c₁ : ℝ, ∀ x ∈ Ioo 0 (2 * Real.pi),
      g x = c₁ + (a + b) / 2 * x - (b - a) * Real.sin (x / 2) := by
  have hderiv_eq : ∀ x₂ ∈ Ioo 0 (2 * Real.pi),
      deriv g x₂ = (a + b) / 2 - (b - a) / 2 * Real.cos (x₂ / 2) := fun x₂ hx₂ ↦ by
    have hcd_h : ContDiffAt ℝ 2 (fun x ↦ fputBranchGt x x₂) (2 * Real.pi) :=
      (contDiffAt_fputBranchGt (mem_fputSmoothDom_two_pi hx₂) 2).comp (2 * Real.pi)
        (contDiffAt_id.prodMk contDiffAt_const)
    have hcont_h : ContinuousAt (fun x ↦ fputBranchGt x x₂) (2 * Real.pi) := hcd_h.continuousAt
    have hcont_d1 : ContinuousAt (deriv (fun x ↦ fputBranchGt x x₂)) (2 * Real.pi) :=
      (contDiffAt_deriv_of_contDiffAt_two hcd_h).continuousAt
    have hcont_dg : ContinuousAt (deriv g) x₂ :=
      (hg.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt (isOpen_Ioo.mem_nhds hx₂)
    set ψ₁ : ℝ → ℝ := fun x ↦ fputBranchGt x x₂ + 2 * Real.pi
    set ψ₂ : ℝ → ℝ := fun x ↦ x + fputBranchGt x x₂ - x₂
    have hψ₁_lim : Tendsto ψ₁ (𝓝[<] (2 * Real.pi)) (𝓝 x₂) := by
      have h0 : ψ₁ (2 * Real.pi) = x₂ := by dsimp [ψ₁]; rw [fputBranchGt_two_pi x₂ hx₂]; ring
      exact h0 ▸ (hcont_h.add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    have hψ₂_lim : Tendsto ψ₂ (𝓝[<] (2 * Real.pi)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : ψ₂ (2 * Real.pi) = 0 := by dsimp [ψ₂]; rw [fputBranchGt_two_pi x₂ hx₂]; ring
        exact h0 ▸ ((continuousAt_id.add hcont_h).sub continuousAt_const).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hx₂.2] with x hx
        exact (fputBranchGt_bounds_on_triangle hx₂.1 hx.1 hx.2).2.1
    set d₁ : ℝ → ℝ := deriv (fun x ↦ fputBranchGt x x₂)
    have hd₁_lim : Tendsto d₁ (𝓝[<] (2 * Real.pi))
        (𝓝 (-1 - Real.tan ((2 * Real.pi - x₂) / 4) ^ 2)) :=
      (deriv_fputBranchGt_two_pi hx₂).1 ▸ hcont_d1.tendsto.mono_left nhdsWithin_le_nhds
    have hlhs : Tendsto (fun x ↦ deriv g x + deriv g (ψ₁ x) * d₁ x -
        deriv g (ψ₂ x) * (1 + d₁ x)) (𝓝[<] (2 * Real.pi))
        (𝓝 (b + deriv g x₂ * (-1 - Real.tan ((2 * Real.pi - x₂) / 4) ^ 2) -
          a * (1 + (-1 - Real.tan ((2 * Real.pi - x₂) / 4) ^ 2)))) :=
      (hb.add ((hcont_dg.tendsto.comp hψ₁_lim).mul hd₁_lim)).sub
        ((ha.comp hψ₂_lim).mul (tendsto_const_nhds.add hd₁_lim))
    have hrhs : Tendsto (fun x ↦ deriv g x + deriv g (ψ₁ x) * d₁ x -
        deriv g (ψ₂ x) * (1 + d₁ x)) (𝓝[<] (2 * Real.pi)) (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hx₂.2)
        fun x hx ↦ (triangle_deriv_fst hg heq hx₂.1 hx.1 hx.2).symm)
    have hrel := tendsto_nhds_unique hlhs hrhs
    set t := x₂ / 4
    have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by dsimp [t]; linarith [hx₂.1])
      (by dsimp [t]; linarith [hx₂.2, Real.pi_pos])).ne'
    rw [show Real.tan ((2 * Real.pi - x₂) / 4) = Real.cos t / Real.sin t by
      rw [show (2 * Real.pi - x₂) / 4 = Real.pi / 2 - t by dsimp [t]; ring,
        Real.tan_pi_div_two_sub, inv_eq_one_div, Real.tan_eq_sin_div_cos, one_div_div]] at hrel
    have hsc := Real.sin_sq_add_cos_sq t
    have hmul : deriv g x₂ = b * Real.sin t ^ 2 + a * Real.cos t ^ 2 := by
      have hrel' : (b + deriv g x₂ * (-1 - (Real.cos t / Real.sin t) ^ 2) -
          a * (1 + (-1 - (Real.cos t / Real.sin t) ^ 2))) * Real.sin t ^ 2 = 0 := by
        rw [hrel, zero_mul]
      have hexp : (b + deriv g x₂ * (-1 - (Real.cos t / Real.sin t) ^ 2) -
          a * (1 + (-1 - (Real.cos t / Real.sin t) ^ 2))) * Real.sin t ^ 2 =
          b * Real.sin t ^ 2 + a * Real.cos t ^ 2 -
            deriv g x₂ * (Real.sin t ^ 2 + Real.cos t ^ 2) := by field_simp [hsin]; ring
      rw [hsc, mul_one] at hexp; linarith
    have hcos2 : Real.cos (x₂ / 2) = Real.cos t ^ 2 - Real.sin t ^ 2 := by
      rw [show x₂ / 2 = 2 * t by dsimp [t]; ring, Real.cos_two_mul']
    linear_combination hmul + (a + b) / 2 * hsc + (b - a) / 2 * hcos2
  set H : ℝ → ℝ := fun x ↦ g x - (a + b) / 2 * x + (b - a) * Real.sin (x / 2)
  have hH_deriv : ∀ x ∈ Ioo 0 (2 * Real.pi), HasDerivAt H 0 x := fun x hx ↦ by
    have hhalf : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id x).div_const 2
    have hsin : HasDerivAt (fun y ↦ Real.sin (y / 2)) (Real.cos (x / 2) * (1 / 2)) x :=
      (HasDerivAt.comp (h₂ := Real.sin) x (Real.hasDerivAt_sin (x / 2)) hhalf
        ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hd := (((hasDerivAt_of_contDiffOn_one hg hx).sub
      (by simpa using ((hasDerivAt_id x).const_mul ((a + b) / 2)))).add
      (hsin.const_mul (b - a))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact hd.congr_deriv (by rw [hderiv_eq x hx]; ring)
  refine ⟨H Real.pi, fun x hx ↦ ?_⟩
  have heqH : H x = H Real.pi := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy ↦ (hH_deriv y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (hH_deriv y hy).deriv) hx ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  dsimp [H] at heqH ⊢; linarith

private lemma fput_step2_odd_eq_zero {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ioo 0 (2 * Real.pi)))
    (heq : IsTriangleSolution g) (hodd : ∀ x, g (2 * Real.pi - x) = -g x) :
    ∀ x ∈ Ioo 0 (2 * Real.pi), g x = 0 := by
  have hg1 : ContDiffOn ℝ 1 g (Ioo 0 (2 * Real.pi)) := hg.of_le (by norm_num)
  have hper : ∀ y ∈ Ioo 0 Real.pi, g (y + Real.pi) = g y := fun y hy ↦ by
    have hbr : fputBranchGt (2 * Real.pi - y) y = y - Real.pi := by
      rw [fputBranchGt_def, show (2 * Real.pi - y + y) / 4 = Real.pi / 2 by ring,
        Real.cos_pi_div_two, mul_zero, Real.arcsin_zero]; ring
    have ht := heq (x₀ := 2 * Real.pi - y) (x₂ := y) hy.1 (by linarith [hy.2]) (by linarith [hy.1])
    rw [hbr, show y - Real.pi + 2 * Real.pi = y + Real.pi by ring,
      show 2 * Real.pi - y + (y - Real.pi) - y = Real.pi - y by ring, hodd y] at ht
    have hodd_pi := hodd (Real.pi - y)
    rw [show 2 * Real.pi - (Real.pi - y) = y + Real.pi by ring] at hodd_pi; linarith
  have hd_per : ∀ y ∈ Ioo 0 Real.pi, deriv g y = deriv g (y + Real.pi) := fun y hy ↦ by
    have hd1 := hasDerivAt_of_contDiffOn_one hg1 ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩
    have hadd_y : HasDerivAt (fun u ↦ u + Real.pi) (1 : ℝ) y := (hasDerivAt_id y).add_const Real.pi
    have hd2 := HasDerivAt.comp (h₂ := g) y
      (hasDerivAt_of_contDiffOn_one hg1 ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2]⟩)
      hadd_y
    linarith [hd1.unique (hd2.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy) fun u hu ↦ (hper u hu).symm))]
  have hd_odd : ∀ x ∈ Ioo 0 (2 * Real.pi), deriv g x = deriv g (2 * Real.pi - x) := fun x hx ↦ by
    have hd1 := hasDerivAt_of_contDiffOn_one hg1 hx
    have hsub : HasDerivAt (fun u ↦ 2 * Real.pi - u) (-1 : ℝ) x :=
      ((hasDerivAt_const x (2 * Real.pi)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hd2 := HasDerivAt.comp (h₂ := g) x
      (hasDerivAt_of_contDiffOn_one hg1 ⟨by linarith [hx.2], by linarith [hx.1]⟩) hsub
    have hneg : HasDerivAt (fun u ↦ -g (2 * Real.pi - u)) (deriv g (2 * Real.pi - x)) x :=
      ((hd2.neg).congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact hd1.unique (hneg.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by dsimp only; linarith [hodd u]))
  have hpi_mem : Real.pi ∈ Ioo 0 (2 * Real.pi) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hcont_pi : ContinuousAt (deriv g) Real.pi :=
    (hg1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt (isOpen_Ioo.mem_nhds hpi_mem)
  have ha : Tendsto (deriv g) (𝓝[>] 0) (𝓝 (deriv g Real.pi)) := by
    have hcont : Continuous (fun y : ℝ ↦ y + Real.pi) := continuous_id.add continuous_const
    have hadd : Tendsto (fun y : ℝ ↦ y + Real.pi) (𝓝[>] 0) (𝓝 Real.pi) := by
      simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    exact (hcont_pi.tendsto.comp hadd).congr'
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT Real.pi_pos) fun y hy ↦ (hd_per y hy).symm)
  have hb : Tendsto (deriv g) (𝓝[<] (2 * Real.pi)) (𝓝 (deriv g Real.pi)) := by
    have hcont : Continuous (fun x : ℝ ↦ 2 * Real.pi - x) := continuous_const.sub continuous_id
    have hsub : Tendsto (fun x : ℝ ↦ 2 * Real.pi - x) (𝓝[<] (2 * Real.pi)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using hcont.tendsto (2 * Real.pi) |>.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx; exact sub_pos.mpr (mem_Iio.mp hx)
    exact (ha.comp hsub).congr' (Filter.eventuallyEq_of_mem
      (Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : 0 < 2 * Real.pi))
      fun x hx ↦ (hd_odd x hx).symm)
  obtain ⟨c₁, hc₁⟩ := fput_step1_eq hg1 heq ha hb
  have hpi_zero : g Real.pi = 0 := by
    have := hodd Real.pi; rw [show 2 * Real.pi - Real.pi = Real.pi by ring] at this; linarith
  have hc₁_pi := hc₁ Real.pi hpi_mem
  have h1 := hc₁ (Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h2 := hc₁ (Real.pi / 2 + Real.pi) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hp_half := hper (Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hderiv_zero : deriv g Real.pi = 0 :=
    (mul_eq_zero.mp (show deriv g Real.pi * Real.pi = 0 by linarith)).resolve_right Real.pi_ne_zero
  have hc₁_zero : c₁ = 0 := by linarith [hpi_zero, hc₁_pi, hderiv_zero]
  intro x hx; rw [hc₁ x hx, hderiv_zero, hc₁_zero]; ring

private lemma hasDerivAt_deriv_fputBranchGt_snd_pi :
    HasDerivAt (fun x₀ ↦ deriv (fun y ↦ fputBranchGt x₀ y) Real.pi) 1 (2 * Real.pi) := by
  set φ : ℝ → ℝ := fun A ↦
    1 / 2 + Real.sin A ^ 3 / (2 * Real.cos A * Real.sqrt (Real.cos A ^ 2 - Real.sin A ^ 4))
  have hpi4_sin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hpi4_cos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hrad_val : Real.cos (Real.pi / 4) ^ 2 - Real.sin (Real.pi / 4) ^ 4 = 1 / 4 := by
    rw [hpi4_cos, hpi4_sin]; nlinarith [hsq2]
  have hsqrt_val : Real.sqrt (Real.cos (Real.pi / 4) ^ 2 - Real.sin (Real.pi / 4) ^ 4) = 1 / 2 := by
    rw [hrad_val, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd_num : HasDerivAt (fun A ↦ Real.sin A ^ 3)
      (3 * Real.sin (Real.pi / 4) ^ 2 * Real.cos (Real.pi / 4)) (Real.pi / 4) :=
    (((Real.hasDerivAt_sin (Real.pi / 4)).pow 3).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hd_rad : HasDerivAt (fun A ↦ Real.cos A ^ 2 - Real.sin A ^ 4)
      (2 * Real.cos (Real.pi / 4) * (-Real.sin (Real.pi / 4)) -
        4 * Real.sin (Real.pi / 4) ^ 3 * Real.cos (Real.pi / 4)) (Real.pi / 4) :=
    ((((Real.hasDerivAt_cos (Real.pi / 4)).pow 2).sub
      ((Real.hasDerivAt_sin (Real.pi / 4)).pow 4)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hd_sqrt : HasDerivAt (fun A ↦ Real.sqrt (Real.cos A ^ 2 - Real.sin A ^ 4))
      (-2 : ℝ) (Real.pi / 4) := by
    have hs := Real.hasDerivAt_sqrt (x := Real.cos (Real.pi / 4) ^ 2 - Real.sin (Real.pi / 4) ^ 4)
      (by rw [hrad_val]; norm_num)
    refine (HasDerivAt.comp (h₂ := Real.sqrt) (Real.pi / 4) hs hd_rad).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    rw [hsqrt_val, hpi4_cos, hpi4_sin]; nlinarith [hsq2]
  have hd_den : HasDerivAt (fun A ↦ 2 * Real.cos A * Real.sqrt (Real.cos A ^ 2 - Real.sin A ^ 4))
      (2 * (-Real.sin (Real.pi / 4)) * (1 / 2) + 2 * Real.cos (Real.pi / 4) * (-2))
      (Real.pi / 4) := by
    have hc2 : HasDerivAt (fun A ↦ 2 * Real.cos A) (2 * (-Real.sin (Real.pi / 4)))
        (Real.pi / 4) := (Real.hasDerivAt_cos (Real.pi / 4)).const_mul 2
    exact (hc2.mul hd_sqrt).congr_deriv (by rw [hsqrt_val])
  have hden_ne : 2 * Real.cos (Real.pi / 4) *
      Real.sqrt (Real.cos (Real.pi / 4) ^ 2 - Real.sin (Real.pi / 4) ^ 4) ≠ 0 := by
    rw [hsqrt_val, hpi4_cos]; positivity
  have hd_φ : HasDerivAt φ 4 (Real.pi / 4) := by
    refine ((hasDerivAt_const (Real.pi / 4) (1 / 2 : ℝ)).add
      (hd_num.div hd_den hden_ne)).congr_deriv ?_
    rw [hsqrt_val, hpi4_cos, hpi4_sin]
    have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs2_ne]; nlinarith [hsq2]
  have hd_comp : HasDerivAt (fun x₀ ↦ φ ((x₀ - Real.pi) / 4)) 1 (2 * Real.pi) := by
    have hA : HasDerivAt (fun x₀ ↦ (x₀ - Real.pi) / 4) (1 / 4 : ℝ) (2 * Real.pi) := by
      simpa using ((hasDerivAt_id (2 * Real.pi)).sub_const Real.pi).div_const 4
    have hd_φ' : HasDerivAt φ 4 ((2 * Real.pi - Real.pi) / 4) := by
      rwa [show (2 * Real.pi - Real.pi) / 4 = Real.pi / 4 by ring]
    exact (HasDerivAt.comp (h₂ := φ) (2 * Real.pi) hd_φ' hA).congr_deriv (by norm_num)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine hd_comp.congr_of_eventuallyEq ?_
  have hp0 : (2 * Real.pi, Real.pi) ∈ fputSmoothDom :=
    mem_fputSmoothDom_two_pi ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hopen_x : ((fun x₀ ↦ (x₀, Real.pi)) ⁻¹' fputSmoothDom) ∩
      Ioo Real.pi (3 * Real.pi) ∈ 𝓝 (2 * Real.pi) :=
    Filter.inter_mem ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (isOpen_fputSmoothDom.mem_nhds hp0))
      (isOpen_Ioo.mem_nhds ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  filter_upwards [hopen_x] with x₀ ⟨hp, hx₀⟩
  have hp' : (x₀, Real.pi) ∈ fputSmoothDom := hp
  rw [(hasDerivAt_fputBranchGt_snd hp').deriv]
  set A := (x₀ - Real.pi) / 4
  set R := Real.sqrt (1 - (Real.tan A * Real.cos ((x₀ + Real.pi) / 4)) ^ 2)
  have hR_pos : 0 < R := by
    rw [fputSmoothDom_def] at hp'; have hlt := abs_lt.mp hp'.2.2
    exact Real.sqrt_pos.mpr (by dsimp [A] at *; nlinarith)
  have hB : (x₀ + Real.pi) / 4 = A + Real.pi / 2 := by dsimp [A]; ring
  have hcosA : 0 < Real.cos A := Real.cos_pos_of_mem_Ioo
    ⟨by dsimp [A]; linarith [hx₀.1, Real.pi_pos], by dsimp [A]; linarith [hx₀.2]⟩
  have hcosB : Real.cos ((x₀ + Real.pi) / 4) = -Real.sin A := by rw [hB, Real.cos_add_pi_div_two]
  have hsinB : Real.sin ((x₀ + Real.pi) / 4) = Real.cos A := by rw [hB, Real.sin_add_pi_div_two]
  have hsqrt_eq : Real.sqrt (Real.cos A ^ 2 - Real.sin A ^ 4) = Real.cos A * R := by
    dsimp [R]; rw [hcosB, ← Real.sqrt_sq hcosA.le, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; rw [Real.sqrt_sq hcosA.le, Real.tan_eq_sin_div_cos]; field_simp [hcosA.ne']
  change 1 / 2 + (-Real.cos ((x₀ + Real.pi) / 4) / Real.cos A ^ 2 -
      Real.tan A * Real.sin ((x₀ + Real.pi) / 4)) / (2 * R) = φ A
  dsimp only [φ]; rw [hsqrt_eq, hcosB, hsinB, Real.tan_eq_sin_div_cos]
  field_simp [hcosA.ne', hR_pos.ne']
  rw [show Real.cos A ^ 2 = 1 - Real.sin A ^ 2 by linear_combination Real.sin_sq_add_cos_sq A]; ring

private lemma fput_step2_even_eq {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ioo 0 (2 * Real.pi)))
    (heq : IsTriangleSolution g) (heven : ∀ x, g (2 * Real.pi - x) = g x) :
    ∃ c₁ c₂ : ℝ, ∀ x ∈ Ioo 0 (2 * Real.pi), g x = c₁ + c₂ * Real.sin (x / 2) := by
  have hg1 : ContDiffOn ℝ 1 g (Ioo 0 (2 * Real.pi)) := hg.of_le (by norm_num)
  have hd_even : ∀ x ∈ Ioo 0 (2 * Real.pi), deriv g x = -deriv g (2 * Real.pi - x) := fun x hx ↦ by
    have hd1 := hasDerivAt_of_contDiffOn_one hg1 hx
    have hsub : HasDerivAt (fun u ↦ 2 * Real.pi - u) (-1 : ℝ) x :=
      ((hasDerivAt_const x (2 * Real.pi)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hd2 := HasDerivAt.comp (h₂ := g) x
      (hasDerivAt_of_contDiffOn_one hg1 ⟨by linarith [hx.2], by linarith [hx.1]⟩) hsub
    exact hd1.unique ((hd2.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (heven u).symm))
  have hpi_mem : Real.pi ∈ Ioo 0 (2 * Real.pi) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hd_pi : deriv g Real.pi = 0 := by
    have := hd_even Real.pi hpi_mem; rw [show 2 * Real.pi - Real.pi = Real.pi by ring] at this
    linarith
  set d₁ : ℝ → ℝ := fun x₀ ↦ deriv (fun x ↦ fputBranchGt x Real.pi) x₀
  set d₂ : ℝ → ℝ := fun x₀ ↦ deriv (fun y ↦ fputBranchGt x₀ y) Real.pi
  set ψ : ℝ → ℝ := fun x₀ ↦ fputBranchGt x₀ Real.pi + 2 * Real.pi
  have hrel : ∀ x₀ ∈ Ioo Real.pi (2 * Real.pi),
      (1 - d₂ x₀) * deriv g x₀ + (d₁ x₀ + d₂ x₀) * deriv g (ψ x₀) = 0 := fun x₀ hx₀ ↦ by
    have h1 := triangle_deriv_fst hg1 heq Real.pi_pos hx₀.1 hx₀.2
    have h2 := triangle_deriv_snd hg1 heq Real.pi_pos hx₀.1 hx₀.2
    dsimp only at h1 h2; rw [hd_pi] at h2; dsimp only [d₁, d₂, ψ]
    linear_combination (1 - d₂ x₀) * h1 + (1 + d₁ x₀) * h2
  have hp2 := mem_fputSmoothDom_two_pi hpi_mem
  have hd_2pi := deriv_fputBranchGt_two_pi hpi_mem
  have hd₁_val : d₁ (2 * Real.pi) = -2 := by
    dsimp [d₁]; rw [hd_2pi.1, show (2 * Real.pi - Real.pi) / 4 = Real.pi / 4 by ring,
      Real.tan_pi_div_four]; norm_num
  have hd₂_val : d₂ (2 * Real.pi) = 1 := hd_2pi.2
  have hcd_h : ContDiffAt ℝ 2 (fun x ↦ fputBranchGt x Real.pi) (2 * Real.pi) :=
    (contDiffAt_fputBranchGt hp2 2).comp (2 * Real.pi) (contDiffAt_id.prodMk contDiffAt_const)
  have hd₁_cont : ContinuousAt d₁ (2 * Real.pi) :=
    (contDiffAt_deriv_of_contDiffAt_two hcd_h).continuousAt
  have hd₂_hd : HasDerivAt d₂ 1 (2 * Real.pi) := hasDerivAt_deriv_fputBranchGt_snd_pi
  have hd₂_sub_hd : HasDerivAt (fun x₀ ↦ 1 - d₂ x₀) (-1 : ℝ) (2 * Real.pi) :=
    ((hasDerivAt_const (2 * Real.pi) (1 : ℝ)).sub hd₂_hd).congr_deriv (by ring)
  have hψ_val : ψ (2 * Real.pi) = Real.pi := by
    dsimp [ψ]; rw [fputBranchGt_two_pi Real.pi hpi_mem]; ring
  have hψ_hd : HasDerivAt ψ (-2 : ℝ) (2 * Real.pi) := by
    have h1 := (hasDerivAt_fputBranchGt_fst hp2).differentiableAt.hasDerivAt
    change HasDerivAt (fun x ↦ fputBranchGt x Real.pi) (d₁ (2 * Real.pi)) (2 * Real.pi) at h1
    rw [hd₁_val] at h1; exact h1.add_const (2 * Real.pi)
  have hdg_hd : HasDerivAt (deriv g) (deriv (deriv g) Real.pi) (ψ (2 * Real.pi)) := by
    rw [hψ_val]
    exact ((contDiffAt_deriv_of_contDiffAt_two (hg.contDiffAt (isOpen_Ioo.mem_nhds hpi_mem))
      ).differentiableAt one_ne_zero).hasDerivAt
  have hcomp_hd : HasDerivAt (fun x₀ ↦ deriv g (ψ x₀))
      (deriv (deriv g) Real.pi * (-2)) (2 * Real.pi) :=
    (HasDerivAt.comp (h₂ := deriv g) (2 * Real.pi) hdg_hd hψ_hd
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hslope_num : Tendsto (fun x₀ ↦ deriv g (ψ x₀) / (x₀ - 2 * Real.pi))
      (𝓝[≠] (2 * Real.pi)) (𝓝 (deriv (deriv g) Real.pi * (-2))) := by
    have h0 : deriv g (ψ (2 * Real.pi)) = 0 := by rw [hψ_val, hd_pi]
    exact (hasDerivAt_iff_tendsto_slope.mp hcomp_hd).congr fun x₀ ↦ by
      rw [slope_def_field, h0, sub_zero]
  have hslope_den : Tendsto (fun x₀ ↦ (1 - d₂ x₀) / (x₀ - 2 * Real.pi))
      (𝓝[≠] (2 * Real.pi)) (𝓝 (-1 : ℝ)) := by
    have h0 : 1 - d₂ (2 * Real.pi) = 0 := by rw [hd₂_val, sub_self]
    exact (hasDerivAt_iff_tendsto_slope.mp hd₂_sub_hd).congr fun x₀ ↦ by
      rw [slope_def_field, h0, sub_zero]
  have hsum_lim : Tendsto (fun x₀ ↦ -(d₁ x₀ + d₂ x₀)) (𝓝[<] (2 * Real.pi)) (𝓝 (1 : ℝ)) := by
    have hval : -(d₁ (2 * Real.pi) + d₂ (2 * Real.pi)) = 1 := by rw [hd₁_val, hd₂_val]; norm_num
    exact hval ▸ ((hd₁_cont.add hd₂_hd.continuousAt).neg).tendsto.mono_left nhdsWithin_le_nhds
  have hlt_le_ne : 𝓝[<] (2 * Real.pi) ≤ 𝓝[≠] (2 * Real.pi) :=
    nhdsWithin_mono _ fun _ hx ↦ (mem_Iio.mp hx).ne
  set b : ℝ := 2 * deriv (deriv g) Real.pi
  have hb : Tendsto (deriv g) (𝓝[<] (2 * Real.pi)) (𝓝 b) := by
    have hq_lim : Tendsto (fun x₀ ↦ -(d₁ x₀ + d₂ x₀) *
        ((deriv g (ψ x₀) / (x₀ - 2 * Real.pi)) / ((1 - d₂ x₀) / (x₀ - 2 * Real.pi))))
        (𝓝[<] (2 * Real.pi)) (𝓝 (1 * ((deriv (deriv g) Real.pi * (-2)) / (-1)))) :=
      hsum_lim.mul ((hslope_num.mono_left hlt_le_ne).div (hslope_den.mono_left hlt_le_ne)
        (by norm_num))
    rw [show 1 * ((deriv (deriv g) Real.pi * (-2)) / (-1)) = b by dsimp [b]; ring] at hq_lim
    refine hq_lim.congr' ?_
    have hden_neg : ∀ᶠ x₀ in 𝓝[<] (2 * Real.pi), (1 - d₂ x₀) / (x₀ - 2 * Real.pi) < 0 :=
      (hslope_den.mono_left hlt_le_ne).eventually (isOpen_Iio.mem_nhds (by norm_num))
    filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : Real.pi < 2 * Real.pi),
      hden_neg] with x₀ hx₀ hdn
    have hx_ne : x₀ - 2 * Real.pi ≠ 0 := sub_ne_zero.mpr hx₀.2.ne
    have hd₂_ne : 1 - d₂ x₀ ≠ 0 := fun h ↦ by simp [h] at hdn
    have hsol : deriv g x₀ = -(d₁ x₀ + d₂ x₀) * deriv g (ψ x₀) / (1 - d₂ x₀) := by
      rw [eq_div_iff hd₂_ne]; linarith [hrel x₀ hx₀]
    rw [hsol]; field_simp [hx_ne, hd₂_ne]
  have ha : Tendsto (deriv g) (𝓝[>] 0) (𝓝 (-b)) := by
    have hcont : Continuous (fun x : ℝ ↦ 2 * Real.pi - x) := continuous_const.sub continuous_id
    have hsub : Tendsto (fun x : ℝ ↦ 2 * Real.pi - x) (𝓝[>] 0) (𝓝[<] (2 * Real.pi)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx; exact sub_lt_self _ (mem_Ioi.mp hx)
    exact (hb.comp hsub).neg.congr' (Filter.eventuallyEq_of_mem
      (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)) fun x hx ↦ (hd_even x hx).symm)
  obtain ⟨c₁, hc₁⟩ := fput_step1_eq hg1 heq ha hb
  exact ⟨c₁, -2 * b, fun x hx ↦ by rw [hc₁ x hx]; ring⟩

private lemma c2_triangle_classification {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo 0 (2 * Real.pi))) (heq : IsTriangleSolution f) :
    ∃ c₁ c₂ : ℝ, ∀ x ∈ Ioo 0 (2 * Real.pi), f x = c₁ + c₂ * Real.sin (x / 2) := by
  have href_cd : ContDiffOn ℝ 2 (fun x ↦ f (2 * Real.pi - x)) (Ioo 0 (2 * Real.pi)) :=
    hf.comp (contDiff_const.sub contDiff_id).contDiffOn
      fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have href_eq := isTriangleSolution_reflect heq
  set f_even : ℝ → ℝ := fun x ↦ 1 / 2 * (f x + f (2 * Real.pi - x))
  set f_odd : ℝ → ℝ := fun x ↦ 1 / 2 * (f x - f (2 * Real.pi - x))
  have hodd_zero := fput_step2_odd_eq_zero (g := f_odd) (contDiffOn_const.mul (hf.sub href_cd))
    (isTriangleSolution_smul (1 / 2) (isTriangleSolution_sub heq href_eq))
    fun x ↦ by dsimp [f_odd]; rw [sub_sub_cancel]; ring
  obtain ⟨c₁, c₂, hev⟩ := fput_step2_even_eq (g := f_even) (contDiffOn_const.mul (hf.add href_cd))
    (isTriangleSolution_smul (1 / 2) (isTriangleSolution_add heq href_eq))
    fun x ↦ by dsimp [f_even]; rw [sub_sub_cancel]; ring
  refine ⟨c₁, c₂, fun x hx ↦ ?_⟩
  rw [show f x = f_even x + f_odd x by dsimp [f_even, f_odd]; ring,
    hev x hx, hodd_zero x hx, add_zero]

/-- **Theorem 3 (Lukkarinen–Spohn $L^1(\mathbb{T})$ classification of FPUT collisional
invariants)** (`\label{theo:FPU collisional_invar}`, Section 7.2, line 2350). -/
theorem fput_collisional_invariants_L1 {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : Integrable g PhononBoltzmann.brillouinMeasure) :
    IsCollisionalInvariantAE PhononBoltzmann.fputResonantMap g ↔
      ∃ c₁ c₂ : ℝ, g =ᵐ[PhononBoltzmann.brillouinMeasure]
        fun ξ ↦ c₁ + c₂ * PhononBoltzmann.fputDispersion ξ := by
  constructor
  · intro hinv
    obtain ⟨f, hf_cd, hf_ae, hf_eq⟩ :=
      exists_contDiffOn_two_rep_of_isCollisionalInvariantAE hg hinv
    obtain ⟨c₁, c₂, hform⟩ := c2_triangle_classification hf_cd hf_eq
    refine ⟨c₁, c₂, ?_⟩
    set g₀ := hg.1.mk g
    have hg₀_ae : g =ᵐ[PhononBoltzmann.brillouinMeasure] g₀ := hg.1.ae_eq_mk
    set rhs : AddCircle (2 * Real.pi) → ℝ := fun ξ ↦ c₁ + c₂ * PhononBoltzmann.fputDispersion ξ
    have hrhs_meas : Measurable rhs :=
      measurable_const.add (measurable_const.mul PhononBoltzmann.measurable_fputDispersion)
    have hg₀_eq_rhs : g₀ =ᵐ[PhononBoltzmann.brillouinMeasure] rhs := by
      rw [← measurePreserving_coe_Ioo.map_eq, EventuallyEq,
        ae_map_iff AddCircle.measurable_mk'.aemeasurable
          (measurableSet_eq_fun hg.1.stronglyMeasurable_mk.measurable hrhs_meas)]
      filter_upwards [hf_ae, measurePreserving_coe_Ioo.quasiMeasurePreserving.ae_eq_comp hg₀_ae,
        ae_restrict_mem measurableSet_Ioo] with x hfx hgx hxI
      dsimp only [Function.comp_apply, rhs] at hgx ⊢
      change g₀ (x : AddCircle (2 * Real.pi)) = _
      rw [← hgx, ← hfx, hform x hxI, PhononBoltzmann.fputDispersion_coe,
        abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hxI.1]) (by linarith [hxI.2]))]
    exact hg₀_ae.trans hg₀_eq_rhs
  · rintro ⟨c₁, c₂, heq⟩
    exact ((IsCollisionalInvariant.const _ c₁).add
      (isCollisionalInvariant_fputDispersion.smul c₂)).ae.congr_ae heq.symm

/-- `PhononBoltzmann.fputDispersion` belongs to $L^p(\mathbb{T})$ for every $p \in [0, \infty]$. -/
theorem memLp_fputDispersion (p : ℝ≥0∞) :
    MemLp PhononBoltzmann.fputDispersion p PhononBoltzmann.brillouinMeasure :=
  MemLp.of_bound PhononBoltzmann.continuous_fputDispersion.aestronglyMeasurable 1
    (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (PhononBoltzmann.fputDispersion_nonneg ξ)]
      exact PhononBoltzmann.fputDispersion_le_one ξ)

/-- Constant function $1$ as an element of $L^1(\mathbb{T})$. -/
def fputOneL1 : Lp ℝ 1 PhononBoltzmann.brillouinMeasure :=
  (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))

theorem fputOneL1_def : fputOneL1 = (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)) := by rfl

/-- Acoustic dispersion $\omega_{\mathrm{FPUT}}$ as an element of $L^1(\mathbb{T})$. -/
def fputDispersionL1 : Lp ℝ 1 PhononBoltzmann.brillouinMeasure :=
  (memLp_fputDispersion 1).toLp PhononBoltzmann.fputDispersion

theorem fputDispersionL1_def :
    fputDispersionL1 = (memLp_fputDispersion 1).toLp PhononBoltzmann.fputDispersion := by rfl

/-- Submodule form of Theorem 3: `l1FputCollisionalInvariantSubmodule` equals the $2$-dimensional
real span of $1$ and $\omega_{\mathrm{FPUT}}$ in $L^1(\mathbb{T})$. -/
theorem l1FputCollisionalInvariantSubmodule_eq_span :
    l1FputCollisionalInvariantSubmodule = Submodule.span ℝ {fputOneL1, fputDispersionL1} := by
  ext u
  rw [mem_l1FputCollisionalInvariantSubmodule,
    fput_collisional_invariants_L1 ((Lp.memLp u).integrable le_rfl), Submodule.mem_span_pair]
  have h1 : (fputOneL1 : AddCircle (2 * Real.pi) → ℝ) =ᵐ[PhononBoltzmann.brillouinMeasure]
      fun _ ↦ (1 : ℝ) := MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have h2 : (fputDispersionL1 : AddCircle (2 * Real.pi) → ℝ) =ᵐ[PhononBoltzmann.brillouinMeasure]
      PhononBoltzmann.fputDispersion := MemLp.coeFn_toLp (memLp_fputDispersion 1)
  constructor
  · rintro ⟨c₁, c₂, hu⟩
    refine ⟨c₁, c₂, Lp.ext_iff.mpr ?_⟩
    filter_upwards [Lp.coeFn_add (c₁ • fputOneL1) (c₂ • fputDispersionL1),
      Lp.coeFn_smul c₁ fputOneL1, Lp.coeFn_smul c₂ fputDispersionL1, h1, h2, hu]
      with ξ hadd hsm1 hsm2 hc1 hc2 huξ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsm1 hsm2
    rw [hadd, hsm1, hsm2, hc1, hc2, mul_one, huξ]
  · rintro ⟨c₁, c₂, rfl⟩
    refine ⟨c₁, c₂, ?_⟩
    filter_upwards [Lp.coeFn_add (c₁ • fputOneL1) (c₂ • fputDispersionL1),
      Lp.coeFn_smul c₁ fputOneL1, Lp.coeFn_smul c₂ fputDispersionL1, h1, h2]
      with ξ hadd hsm1 hsm2 hc1 hc2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsm1 hsm2
    rw [hadd, hsm1, hsm2, hc1, hc2, mul_one]

/-- The $L^1(\mathbb{T})$ FPUT collisional invariant subspace has exact dimension $2$. -/
theorem finrank_l1FputCollisionalInvariantSubmodule :
    Module.finrank ℝ l1FputCollisionalInvariantSubmodule = 2 := by
  rw [l1FputCollisionalInvariantSubmodule_eq_span]
  have hli : LinearIndependent ℝ ![fputOneL1, fputDispersionL1] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at hc
    have h0 := Lp.ext_iff.mp hc
    have h1 : (fputOneL1 : AddCircle (2 * Real.pi) → ℝ) =ᵐ[PhononBoltzmann.brillouinMeasure]
        fun _ ↦ (1 : ℝ) := MemLp.coeFn_toLp (memLp_const (1 : ℝ))
    have h2 : (fputDispersionL1 : AddCircle (2 * Real.pi) → ℝ) =ᵐ[PhononBoltzmann.brillouinMeasure]
        PhononBoltzmann.fputDispersion := MemLp.coeFn_toLp (memLp_fputDispersion 1)
    have hae : (fun ξ ↦ c 0 + c 1 * PhononBoltzmann.fputDispersion ξ)
        =ᵐ[PhononBoltzmann.brillouinMeasure] (0 : AddCircle (2 * Real.pi) → ℝ) := by
      filter_upwards [Lp.coeFn_add (c 0 • fputOneL1) (c 1 • fputDispersionL1),
        Lp.coeFn_smul (c 0) fputOneL1, Lp.coeFn_smul (c 1) fputDispersionL1,
        Lp.coeFn_zero ℝ 1 PhononBoltzmann.brillouinMeasure, h1, h2, h0]
        with ξ hadd hsm1 hsm2 hz hc1 hc2 h0ξ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hadd hsm1 hsm2 hz h0ξ ⊢
      rw [h0ξ, hz, hsm1, hsm2, hc1, hc2, mul_one] at hadd; exact hadd.symm
    have hp := measurePreserving_coe_Ioo.quasiMeasurePreserving.ae_eq_comp hae
    have hcont : ContinuousOn
        (fun x : ℝ ↦ c 0 + c 1 * PhononBoltzmann.fputDispersion (x : AddCircle (2 * Real.pi)))
        (Ioo 0 (2 * Real.pi)) :=
      (continuous_const.add (continuous_const.mul (PhononBoltzmann.continuous_fputDispersion.comp
        (AddCircle.continuous_mk' (2 * Real.pi))))).continuousOn
    have heq0 := Measure.eqOn_open_of_ae_eq hp isOpen_Ioo hcont continuousOn_const
    have h_at_pi := heq0 (show Real.pi ∈ Ioo 0 (2 * Real.pi) from
      ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩)
    have h_at_pi3 := heq0 (show Real.pi / 3 ∈ Ioo 0 (2 * Real.pi) from
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    simp only [Function.comp_apply, Pi.zero_apply, PhononBoltzmann.fputDispersion_pi] at h_at_pi
    simp only [Function.comp_apply, Pi.zero_apply, PhononBoltzmann.fputDispersion_coe,
      show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h_at_pi3
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    intro i; fin_cases i <;> [exact hc0; exact hc1]
  have hrange : Set.range ![fputOneL1, fputDispersionL1] = {fputOneL1, fputDispersionL1} := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- **Sign-Restriction Counterexample** (`arXiv:2606.01358v1`, Section 7.2, Theorem 3, line 2353):
$g \equiv -1$ solves the FPUT collisional invariant equation yet fails $c_1, c_2 \ge 0$. -/
theorem fput_collisional_invariant_neg_one_counterexample :
    let g : AddCircle (2 * Real.pi) → ℝ := fun _ ↦ -1
    Integrable g PhononBoltzmann.brillouinMeasure ∧
      IsCollisionalInvariant PhononBoltzmann.fputResonantMap g ∧
      IsCollisionalInvariantAE PhononBoltzmann.fputResonantMap g ∧
      ¬ ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
        g =ᵐ[PhononBoltzmann.brillouinMeasure]
          fun ξ ↦ c₁ + c₂ * PhononBoltzmann.fputDispersion ξ := by
  intro g
  have hinv : IsCollisionalInvariant PhononBoltzmann.fputResonantMap g :=
    IsCollisionalInvariant.const _ (-1)
  refine ⟨integrable_const (-1), hinv, hinv.ae, ?_⟩
  rintro ⟨c₁, c₂, hc₁, hc₂, hae⟩
  have hne : PhononBoltzmann.brillouinMeasure ≠ 0 := fun h0 ↦ by
    have hu := PhononBoltzmann.brillouinMeasure_univ
    rw [h0, FunLike.coe_zero, Pi.zero_apply, eq_comm, ENNReal.ofReal_eq_zero] at hu
    linarith [Real.two_pi_pos]
  have : Filter.NeBot (ae PhononBoltzmann.brillouinMeasure) := ae_neBot.mpr hne
  obtain ⟨ξ, hξ⟩ := hae.exists
  have hnn : 0 ≤ c₁ + c₂ * PhononBoltzmann.fputDispersion ξ :=
    add_nonneg hc₁ (mul_nonneg hc₂ (PhononBoltzmann.fputDispersion_nonneg ξ))
  dsimp [g] at hξ; linarith

end FputClassification


end Papers.arxiv_2606_01358

end
end
