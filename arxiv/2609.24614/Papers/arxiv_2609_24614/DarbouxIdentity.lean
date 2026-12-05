module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangfu Cao, Li He, Shuqing Zhang,
   "Compactness of Toeplitz Operators on the Bergman Space", arXiv:2609.24614 (2026-09-23),
   https://arxiv.org/abs/2609.24614. Original paper copyright (c) 2026 Guangfu Cao, Li He,
   Shuqing Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_24614.WeightedLineL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted $L^2$ Darboux Identity and Moving-Boundary Condition

This module establishes the pointwise and weighted-$L^2$ Darboux identities together with the
moving-boundary relation for disk averages on the upper half-plane from Section 3.2
(`\label{lem:halfplane-unique}`) of Guangfu Cao, Li He, and Shuqing Zhang, *Compactness of
Toeplitz Operators on the Bergman Space* (`arXiv:2609.24614`):

1. **Divergence-theorem Darboux identity**: $U_{rr} + \frac{3}{r} U_r = U_{xx} + U_{tt}$ in
   `WeightedLineL2` (`darboux_weighted`), proved via compactly supported cubic cutoff
   approximations on $[-1, 1]^2$ (`darboux_pointwise`).
2. **Shifted half-plane derivative bounds**: `HalfPlaneBounds`, `hbounds_shifted`, and
   `hbounds_shifted_seven`.
3. **Moving-boundary identity & partial derivatives**: $U_t(t_0, q t_0) + q U_r(t_0, q t_0) = 0$
   (`moving_boundary_eq_zero`), partial derivatives `hasDerivAt_weightedDiskAvg_t` and
   `hasDerivAt_weightedDiskAvg_r`, and local uniform bounds `exists_box_bound_r`.

## Source correspondence

* `arXiv:2609.24614`:
  - Section 3.2 (`\label{eq:single-movingboundary}`, `\label{eq:single-darboux}`,
    `\label{eq:single-wave}`): `HalfPlaneBounds`, `moving_boundary_eq_zero`, `avgU`, `avgUt`,
    `avgUr`, `avgUtt`, `avgUrt`, `avgUrr`, `avgUxx`, `darboux_weighted`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace ComplexConjugate SchwartzMap Interval

namespace Papers.arxiv_2609_24614

/-! ### 4. Darboux Identity and Moving-Boundary Condition -/

section DarbouxIdentity

private def cutPoly (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 1 else 3 * s ^ 2 - 2 * s ^ 3

private def cutPoly' (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else 6 * s * (1 - s)

private lemma cutPoly_of_nonpos {s : ℝ} (hs : s ≤ 0) : cutPoly s = 0 := by simp [cutPoly, hs]

private lemma cutPoly_of_one_le {s : ℝ} (hs : 1 ≤ s) : cutPoly s = 1 := by
  by_cases h0 : s ≤ 0; · linarith
  · simp [cutPoly, h0, hs]

private lemma cutPoly'_of_nonpos {s : ℝ} (hs : s ≤ 0) : cutPoly' s = 0 := by simp [cutPoly', hs]

private lemma cutPoly'_of_one_le {s : ℝ} (hs : 1 ≤ s) : cutPoly' s = 0 := by
  by_cases h0 : s ≤ 0; · linarith
  · simp [cutPoly', h0, hs]

private lemma cutPoly_nonneg (s : ℝ) : 0 ≤ cutPoly s := by
  dsimp only [cutPoly]; split_ifs <;> nlinarith [sq_nonneg s]

private lemma cutPoly_le_one (s : ℝ) : cutPoly s ≤ 1 := by
  dsimp only [cutPoly]; split_ifs <;> nlinarith [sq_nonneg s, sq_nonneg (1 - s)]

private lemma abs_mul_cutPoly'_le (s : ℝ) : |s * cutPoly' s| ≤ 6 := by
  dsimp only [cutPoly']; split_ifs with h0 h1
  · simp
  · simp
  · push Not at h0 h1; rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg s, sq_nonneg (1 - s)]

private lemma continuous_cutPoly' : Continuous cutPoly' := by
  have h1 : ContinuousOn cutPoly' (Iic 0) :=
    continuousOn_const.congr fun _ hs ↦ cutPoly'_of_nonpos hs
  have h2 : ContinuousOn cutPoly' (Icc 0 1) :=
    (by fun_prop : Continuous fun s : ℝ ↦ 6 * s * (1 - s)).continuousOn.congr fun s hs ↦ by
      dsimp only [cutPoly']; split_ifs with ha hb
      · rw [le_antisymm ha hs.1]; ring
      · rw [le_antisymm hs.2 hb]; ring
      · rfl
  have h3 : ContinuousOn cutPoly' (Ici 1) :=
    continuousOn_const.congr fun _ hs ↦ cutPoly'_of_one_le hs
  have huniv : (univ : Set ℝ) = Iic 0 ∪ (Icc 0 1 ∪ Ici 1) := by
    ext s; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ici, true_iff]
    rcases le_total s 0 with h0 | h0
    · exact Or.inl h0
    · rcases le_total s 1 with h1 | h1
      · exact Or.inr (Or.inl ⟨h0, h1⟩)
      · exact Or.inr (Or.inr h1)
  rw [← continuousOn_univ, huniv]
  exact h1.union_of_isClosed (h2.union_of_isClosed h3 isClosed_Icc isClosed_Ici)
    isClosed_Iic (isClosed_Icc.union isClosed_Ici)

private lemma hasDerivAt_cutPoly (s : ℝ) : HasDerivAt cutPoly (cutPoly' s) s := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · rw [cutPoly'_of_nonpos hs0.le]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs0] with u hu; exact cutPoly_of_nonpos (le_of_lt hu)
  · rw [cutPoly'_of_nonpos le_rfl, hasDerivAt_iff_tendsto_slope_zero,
      Metric.tendsto_nhdsWithin_nhds]
    intro ε hε; refine ⟨min (1 / 2) (ε / 4), by positivity, fun t ht0 ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt] at ht
    rw [Real.dist_eq, sub_zero, zero_add, cutPoly_of_nonpos le_rfl, sub_zero, smul_eq_mul]
    rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
    · rw [cutPoly_of_nonpos ht_neg.le, mul_zero, abs_zero]; exact hε
    · have ht_half : t < 1 / 2 := lt_of_lt_of_le ht.2 (min_le_left _ _)
      have ht_eps : t < ε / 4 := lt_of_lt_of_le ht.2 (min_le_right _ _)
      have hcp : cutPoly t = 3 * t ^ 2 - 2 * t ^ 3 := by
        simp [cutPoly, (by linarith : ¬ (1 ≤ t)), not_le.mpr ht_pos]
      rw [hcp, show t⁻¹ * (3 * t ^ 2 - 2 * t ^ 3) = t * (3 - 2 * t) by field_simp [ht_pos.ne'],
        abs_of_nonneg (by nlinarith)]
      nlinarith
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have hd : HasDerivAt (fun u : ℝ ↦ 3 * u ^ 2 - 2 * u ^ 3) (6 * s * (1 - s)) s := by
        convert (((hasDerivAt_pow 2 s).const_mul 3).sub ((hasDerivAt_pow 3 s).const_mul 2)) using 1
        ring
      have hcp' : cutPoly' s = 6 * s * (1 - s) := by
        simp [cutPoly', not_le.mpr hs0, not_le.mpr hs1]
      rw [hcp']; refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs0 hs1] with u hu
      simp [cutPoly, not_le.mpr hu.1, not_le.mpr hu.2]
    · rw [cutPoly'_of_one_le le_rfl, hasDerivAt_iff_tendsto_slope_zero,
        Metric.tendsto_nhdsWithin_nhds]
      intro ε hε; refine ⟨min (1 / 2) (ε / 5), by positivity, fun t ht0 ht ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_lt] at ht
      rw [Real.dist_eq, sub_zero, cutPoly_of_one_le le_rfl, smul_eq_mul]
      rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
      · have ht_half : -(1 / 2 : ℝ) < t := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1
        have ht_eps : -(ε / 5) < t := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1
        have hcp : cutPoly (1 + t) = 3 * (1 + t) ^ 2 - 2 * (1 + t) ^ 3 := by
          simp [cutPoly, (by linarith : ¬ (1 + t ≤ 0)), (by linarith : ¬ (1 ≤ 1 + t))]
        have hquot : t⁻¹ * (3 * (1 + t) ^ 2 - 2 * (1 + t) ^ 3 - 1) = (-t) * (3 + 2 * t) := by
          calc t⁻¹ * (3 * (1 + t) ^ 2 - 2 * (1 + t) ^ 3 - 1)
              = t⁻¹ * (t * ((-t) * (3 + 2 * t))) := by ring
            _ = (-t) * (3 + 2 * t) := inv_mul_cancel_left₀ ht_neg.ne _
        rw [hcp, hquot, abs_mul, abs_of_pos (neg_pos.mpr ht_neg), abs_of_pos (by linarith)]
        nlinarith
      · rw [cutPoly_of_one_le (by linarith), sub_self, mul_zero, abs_zero]; exact hε
    · rw [cutPoly'_of_one_le hs1.le]
      refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs1] with u hu; exact cutPoly_of_one_le (le_of_lt hu)

private lemma darboux_pointwise {H : ℝ × ℝ → ℂ} (hH : ContDiffOn ℝ (⊤ : ℕ∞) H upperHalfPlaneSet)
    (x : ℝ) {t r : ℝ} (hr : 0 < r) (hrt : r < t) :
    weightedDiskAvgFun (fun _ ↦ 1) (partialX (partialX H)) x t r +
      weightedDiskAvgFun (fun _ ↦ 1) (partialT (partialT H)) x t r =
    weightedDiskAvgFun (fun ab ↦ (ab.1 ^ 2 : ℂ)) (partialX (partialX H)) x t r +
      weightedDiskAvgFun (fun ab ↦ (2 * ab.1 * ab.2 : ℂ)) (partialT (partialX H)) x t r +
      weightedDiskAvgFun (fun ab ↦ (ab.2 ^ 2 : ℂ)) (partialT (partialT H)) x t r +
      ((3 / r : ℝ) : ℂ) *
        (weightedDiskAvgFun (fun ab ↦ (ab.1 : ℂ)) (partialX H) x t r +
         weightedDiskAvgFun (fun ab ↦ (ab.2 : ℂ)) (partialT H) x t r) := by
  let Hx := partialX H; let Ht := partialT H
  let Hxx := partialX Hx; let Hxt := partialT Hx; let Htt := partialT Ht
  have hHx_cd := contDiffOn_partialX hH; have hHt_cd := contDiffOn_partialT hH
  have hHxx_cd := contDiffOn_partialX hHx_cd; have hHxt_cd := contDiffOn_partialT hHx_cd
  have hHtt_cd := contDiffOn_partialT hHt_cd
  have hbox_uhp : ∀ a b : ℝ, b ∈ Icc (-1 : ℝ) 1 → (x + r * a, t + r * b) ∈ upperHalfPlaneSet := by
    intro a b hb; rw [mem_upperHalfPlaneSet_iff]; nlinarith [hb.1, hb.2]
  let fa : ℝ → ℝ → ℂ := fun a b ↦ (r : ℂ) * Hx (x + r * a, t + r * b)
  let fb : ℝ → ℝ → ℂ := fun a b ↦ (r : ℂ) * Ht (x + r * a, t + r * b)
  let faa : ℝ → ℝ → ℂ := fun a b ↦ ((r ^ 2 : ℝ) : ℂ) * Hxx (x + r * a, t + r * b)
  let fab : ℝ → ℝ → ℂ := fun a b ↦ ((r ^ 2 : ℝ) : ℂ) * Hxt (x + r * a, t + r * b)
  let fbb : ℝ → ℝ → ℂ := fun a b ↦ ((r ^ 2 : ℝ) : ℂ) * Htt (x + r * a, t + r * b)
  let V₁ : ℝ → ℝ → ℂ := fun a b ↦ ((1 - a ^ 2 : ℝ) : ℂ) * fa a b - ((a * b : ℝ) : ℂ) * fb a b
  let V₂ : ℝ → ℝ → ℂ := fun a b ↦ -((a * b : ℝ) : ℂ) * fa a b + ((1 - b ^ 2 : ℝ) : ℂ) * fb a b
  let divV : ℝ → ℝ → ℂ := fun a b ↦
    ((1 - a ^ 2 : ℝ) : ℂ) * faa a b - ((2 * a * b : ℝ) : ℂ) * fab a b +
      ((1 - b ^ 2 : ℝ) : ℂ) * fbb a b - ((3 : ℝ) : ℂ) * ((a : ℂ) * fa a b + (b : ℂ) * fb a b)
  let radV : ℝ → ℝ → ℂ := fun a b ↦ (a : ℂ) * fa a b + (b : ℂ) * fb a b
  have hslice_a : ∀ {K : ℝ × ℝ → ℂ}, ContDiffOn ℝ 1 K upperHalfPlaneSet → ∀ a b : ℝ,
      b ∈ Icc (-1 : ℝ) 1 →
      HasDerivAt (fun u ↦ K (x + r * u, t + r * b))
        ((r : ℂ) * partialX K (x + r * a, t + r * b)) a := fun hK a b hb ↦ by
    have hline_a : HasDerivAt (fun u ↦ x + r * u) r a := by
      simpa using ((hasDerivAt_id a).const_mul r).const_add x
    have hline : HasDerivAt (fun u ↦ (x + r * u, t + r * b)) (r, 0) a :=
      hline_a.prodMk (hasDerivAt_const a (t + r * b))
    simpa [Function.comp_def, Complex.real_smul] using
      (hasFDerivAt_of_contDiffOn hK (hbox_uhp a b hb)).comp_hasDerivAt a hline
  have hslice_b : ∀ {K : ℝ × ℝ → ℂ}, ContDiffOn ℝ 1 K upperHalfPlaneSet → ∀ a b : ℝ,
      b ∈ Icc (-1 : ℝ) 1 →
      HasDerivAt (fun v ↦ K (x + r * a, t + r * v))
        ((r : ℂ) * partialT K (x + r * a, t + r * b)) b := fun hK a b hb ↦ by
    have hline_b : HasDerivAt (fun v ↦ t + r * v) r b := by
      simpa using ((hasDerivAt_id b).const_mul r).const_add t
    have hline : HasDerivAt (fun v ↦ (x + r * a, t + r * v)) (0, r) b :=
      (hasDerivAt_const b (x + r * a)).prodMk hline_b
    simpa [Function.comp_def, Complex.real_smul] using
      (hasFDerivAt_of_contDiffOn hK (hbox_uhp a b hb)).comp_hasDerivAt b hline
  let χ : ℕ → ℝ → ℝ → ℝ := fun n a b ↦ cutPoly ((n + 1 : ℝ) * (1 - a ^ 2 - b ^ 2))
  let dχ : ℕ → ℝ → ℝ → ℝ := fun n a b ↦ (n + 1 : ℝ) * cutPoly' ((n + 1 : ℝ) * (1 - a ^ 2 - b ^ 2))
  have hχ_deriv_a : ∀ n a b, HasDerivAt (fun u ↦ χ n u b) (-2 * a * dχ n a b) a := fun n a b ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ (n + 1 : ℝ) * (1 - u ^ 2 - b ^ 2))
        ((n + 1 : ℝ) * (-2 * a)) a := by
      convert (((hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_pow 2 a)).sub
        (hasDerivAt_const a (b ^ 2))).const_mul (n + 1 : ℝ) using 1; ring
    convert (hasDerivAt_cutPoly _).comp a hlin using 1
    · dsimp only [Function.comp_def]
    · dsimp only [dχ]; ring
  have hχ_deriv_b : ∀ n a b, HasDerivAt (fun v ↦ χ n a v) (-2 * b * dχ n a b) b := fun n a b ↦ by
    have hlin : HasDerivAt (fun v : ℝ ↦ (n + 1 : ℝ) * (1 - a ^ 2 - v ^ 2))
        ((n + 1 : ℝ) * (-2 * b)) b := by
      convert (((hasDerivAt_const b (1 - a ^ 2)).sub (hasDerivAt_pow 2 b)).const_mul
        (n + 1 : ℝ)) using 1; ring
    convert (hasDerivAt_cutPoly _).comp b hlin using 1
    · dsimp only [Function.comp_def]
    · dsimp only [dχ]; ring
  let divV_a : ℝ → ℝ → ℂ := fun a b ↦
    ((1 - a ^ 2 : ℝ) : ℂ) * faa a b - ((a * b : ℝ) : ℂ) * fab a b -
      ((2 * a : ℝ) : ℂ) * fa a b - (b : ℂ) * fb a b
  let divV_b : ℝ → ℝ → ℂ := fun a b ↦
    -((a * b : ℝ) : ℂ) * fab a b + ((1 - b ^ 2 : ℝ) : ℂ) * fbb a b -
      (a : ℂ) * fa a b - ((2 * b : ℝ) : ℂ) * fb a b
  have hV₁_deriv : ∀ a b, b ∈ Icc (-1 : ℝ) 1 → HasDerivAt (fun u ↦ V₁ u b) (divV_a a b) a :=
    fun a b hb ↦ by
      have h1 : HasDerivAt (fun u ↦ ((1 - u ^ 2 : ℝ) : ℂ)) ((-2 * a : ℝ) : ℂ) a :=
        (by convert (hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_pow 2 a) using 1; ring :
          HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * a) a).ofReal_comp
      have h2 : HasDerivAt (fun u ↦ ((u * b : ℝ) : ℂ)) (b : ℂ) a :=
        (by simpa using (hasDerivAt_id a).mul_const b :
          HasDerivAt (fun u : ℝ ↦ u * b) b a).ofReal_comp
      have hfa : HasDerivAt (fun u ↦ fa u b) (faa a b) a := by
        convert (hslice_a (hHx_cd.of_le (by norm_num)) a b hb).const_mul (r : ℂ) using 1
        dsimp only [faa, Hxx]; push_cast; ring
      have hfb : HasDerivAt (fun u ↦ fb u b) (fab a b) a := by
        convert (hslice_a (hHt_cd.of_le (by norm_num)) a b hb).const_mul (r : ℂ) using 1
        rw [← partialT_partialX_eq hH (hbox_uhp a b hb)]; dsimp only [fab, Hxt]; push_cast; ring
      convert (h1.mul hfa).sub (h2.mul hfb) using 1; dsimp only [divV_a]; push_cast; ring
  have hV₂_deriv : ∀ a b, b ∈ Icc (-1 : ℝ) 1 → HasDerivAt (fun v ↦ V₂ a v) (divV_b a b) b :=
    fun a b hb ↦ by
      have h1 : HasDerivAt (fun v ↦ -((a * v : ℝ) : ℂ)) (-(a : ℂ)) b :=
        ((by simpa using (hasDerivAt_id b).const_mul a :
          HasDerivAt (fun v : ℝ ↦ a * v) a b).ofReal_comp).neg
      have h2 : HasDerivAt (fun v ↦ ((1 - v ^ 2 : ℝ) : ℂ)) ((-2 * b : ℝ) : ℂ) b :=
        (by convert (hasDerivAt_const b (1 : ℝ)).sub (hasDerivAt_pow 2 b) using 1; ring :
          HasDerivAt (fun v : ℝ ↦ 1 - v ^ 2) (-2 * b) b).ofReal_comp
      have hfa : HasDerivAt (fun v ↦ fa a v) (fab a b) b := by
        convert (hslice_b (hHx_cd.of_le (by norm_num)) a b hb).const_mul (r : ℂ) using 1
        dsimp only [fab, Hxt]; push_cast; ring
      have hfb : HasDerivAt (fun v ↦ fb a v) (fbb a b) b := by
        convert (hslice_b (hHt_cd.of_le (by norm_num)) a b hb).const_mul (r : ℂ) using 1
        dsimp only [fbb, Htt]; push_cast; ring
      convert (h1.mul hfa).add (h2.mul hfb) using 1; dsimp only [divV_b]; push_cast; ring
  let box := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hmap_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (x + r * p.1, t + r * p.2)) box := by fun_prop
  have hfa_c : ContinuousOn (fun p : ℝ × ℝ ↦ fa p.1 p.2) box :=
    continuousOn_const.mul (hHx_cd.continuousOn.comp hmap_cont fun p hp ↦ hbox_uhp p.1 p.2 hp.2)
  have hfb_c : ContinuousOn (fun p : ℝ × ℝ ↦ fb p.1 p.2) box :=
    continuousOn_const.mul (hHt_cd.continuousOn.comp hmap_cont fun p hp ↦ hbox_uhp p.1 p.2 hp.2)
  have hfaa_c : ContinuousOn (fun p : ℝ × ℝ ↦ faa p.1 p.2) box :=
    continuousOn_const.mul (hHxx_cd.continuousOn.comp hmap_cont fun p hp ↦ hbox_uhp p.1 p.2 hp.2)
  have hfab_c : ContinuousOn (fun p : ℝ × ℝ ↦ fab p.1 p.2) box :=
    continuousOn_const.mul (hHxt_cd.continuousOn.comp hmap_cont fun p hp ↦ hbox_uhp p.1 p.2 hp.2)
  have hfbb_c : ContinuousOn (fun p : ℝ × ℝ ↦ fbb p.1 p.2) box :=
    continuousOn_const.mul (hHtt_cd.continuousOn.comp hmap_cont fun p hp ↦ hbox_uhp p.1 p.2 hp.2)
  have hχ_c : ∀ n, Continuous (fun p : ℝ × ℝ ↦ χ n p.1 p.2) := fun n ↦
    (Differentiable.continuous fun s ↦ (hasDerivAt_cutPoly s).differentiableAt).comp (by fun_prop)
  have hdχ_c : ∀ n, Continuous (fun p : ℝ × ℝ ↦ dχ n p.1 p.2) := fun n ↦
    continuous_const.mul (continuous_cutPoly'.comp (by fun_prop))
  have hV₁_c : ContinuousOn (fun p : ℝ × ℝ ↦ V₁ p.1 p.2) box :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ ((1 - p.1 ^ 2 : ℝ) : ℂ)).continuousOn.mul hfa_c).sub
      ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ ((p.1 * p.2 : ℝ) : ℂ)).continuousOn.mul hfb_c)
  have hV₂_c : ContinuousOn (fun p : ℝ × ℝ ↦ V₂ p.1 p.2) box :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ -((p.1 * p.2 : ℝ) : ℂ)).continuousOn.mul hfa_c).add
      ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ ((1 - p.2 ^ 2 : ℝ) : ℂ)).continuousOn.mul hfb_c)
  let G₁ : ℕ → ℝ → ℝ → ℂ := fun n a b ↦
    (χ n a b : ℂ) * divV_a a b - ((2 * a * dχ n a b : ℝ) : ℂ) * V₁ a b
  let G₂ : ℕ → ℝ → ℝ → ℂ := fun n a b ↦
    (χ n a b : ℂ) * divV_b a b - ((2 * b * dχ n a b : ℝ) : ℂ) * V₂ a b
  have hG₁_cont : ∀ n, ContinuousOn (fun p : ℝ × ℝ ↦ G₁ n p.1 p.2) box := fun n ↦ by
    have hda : ContinuousOn (fun p : ℝ × ℝ ↦ divV_a p.1 p.2) box :=
      (((((by fun_prop : Continuous fun p : ℝ × ℝ ↦ ((1 - p.1 ^ 2 : ℝ) : ℂ)).continuousOn.mul
        hfaa_c).sub ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ ((p.1 * p.2 : ℝ) : ℂ)
        ).continuousOn.mul hfab_c)).sub ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        ((2 * p.1 : ℝ) : ℂ)).continuousOn.mul hfa_c)).sub
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.2 : ℂ)).continuousOn.mul hfb_c))
    exact ((Complex.continuous_ofReal.comp (hχ_c n)).continuousOn.mul hda).sub
      ((Complex.continuous_ofReal.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        2 * p.1 * dχ n p.1 p.2)).continuousOn.mul hV₁_c)
  have hG₂_cont : ∀ n, ContinuousOn (fun p : ℝ × ℝ ↦ G₂ n p.1 p.2) box := fun n ↦ by
    have hdb : ContinuousOn (fun p : ℝ × ℝ ↦ divV_b p.1 p.2) box :=
      (((((by fun_prop : Continuous fun p : ℝ × ℝ ↦ -((p.1 * p.2 : ℝ) : ℂ)).continuousOn.mul
        hfab_c).add ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ ((1 - p.2 ^ 2 : ℝ) : ℂ)
        ).continuousOn.mul hfbb_c)).sub ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        (p.1 : ℂ)).continuousOn.mul hfa_c)).sub
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ ((2 * p.2 : ℝ) : ℂ)).continuousOn.mul hfb_c))
    exact ((Complex.continuous_ofReal.comp (hχ_c n)).continuousOn.mul hdb).sub
      ((Complex.continuous_ofReal.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        2 * p.2 * dχ n p.1 p.2)).continuousOn.mul hV₂_c)
  have hG_sum : ∀ n a b, G₁ n a b + G₂ n a b =
      (χ n a b : ℂ) * divV a b -
        ((2 * (1 - a ^ 2 - b ^ 2) * dχ n a b : ℝ) : ℂ) * radV a b := fun n a b ↦ by
    dsimp only [G₁, G₂, divV_a, divV_b, V₁, V₂, divV, radV]; push_cast; ring
  have hint_sq : ∀ n, ∫ p in Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1,
      ((χ n p.1 p.2 : ℂ) * divV p.1 p.2 -
        ((2 * (1 - p.1 ^ 2 - p.2 ^ 2) * dχ n p.1 p.2 : ℝ) : ℂ) * radV p.1 p.2) = 0 := fun n ↦ by
    have hi₁ : IntegrableOn (fun p : ℝ × ℝ ↦ G₁ n p.1 p.2) (Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1) :=
      ((hG₁_cont n).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hi₂ : IntegrableOn (fun p : ℝ × ℝ ↦ G₂ n p.1 p.2) (Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1) :=
      ((hG₂_cont n).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hprod₁ : ∫ p in Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1, G₁ n p.1 p.2 = 0 := by
      have hi₁' : IntegrableOn (fun p : ℝ × ℝ ↦ G₁ n p.1 p.2)
          (Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1) (volume.prod volume) := by
        rwa [← Measure.volume_eq_prod]
      have hi₁'' : Integrable (Function.uncurry (G₁ n))
          ((volume.restrict (Ioc (-1 : ℝ) 1)).prod (volume.restrict (Ioc (-1 : ℝ) 1))) := by
        rw [Measure.prod_restrict]; exact hi₁'
      rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod (μ := volume) (ν := volume)
        _ hi₁', integral_integral_swap hi₁'']
      refine setIntegral_eq_zero_of_forall_eq_zero fun b hb ↦ ?_
      rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun a ↦ (χ n a b : ℂ) * V₁ a b) (f' := fun a ↦ G₁ n a b)
          (fun a _ ↦ by
            convert ((hχ_deriv_a n a b).ofReal_comp).mul (hV₁_deriv a b (Ioc_subset_Icc_self hb))
              using 1
            dsimp only [G₁]; push_cast; ring)
          (((hG₁_cont n).comp (continuous_id.prodMk continuous_const).continuousOn fun a ha ↦
            ⟨by rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ha,
              Ioc_subset_Icc_self hb⟩).intervalIntegrable)]
      have h0p : χ n 1 b = 0 := cutPoly_of_nonpos (by nlinarith [sq_nonneg b])
      have h0m : χ n (-1) b = 0 := cutPoly_of_nonpos (by nlinarith [sq_nonneg b])
      rw [h0p, h0m]; simp
    have hprod₂ : ∫ p in Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1, G₂ n p.1 p.2 = 0 := by
      have hi₂' : IntegrableOn (fun p : ℝ × ℝ ↦ G₂ n p.1 p.2)
          (Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1) (volume.prod volume) := by
        rwa [← Measure.volume_eq_prod]
      rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod (μ := volume) (ν := volume) _ hi₂']
      refine setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦ ?_
      rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun b ↦ (χ n a b : ℂ) * V₂ a b) (f' := fun b ↦ G₂ n a b)
          (fun b hb ↦ by
            have hb' : b ∈ Icc (-1 : ℝ) 1 := by
              rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hb
            convert ((hχ_deriv_b n a b).ofReal_comp).mul (hV₂_deriv a b hb') using 1
            dsimp only [G₂]; push_cast; ring)
          (((hG₂_cont n).comp (continuous_const.prodMk continuous_id).continuousOn fun b hb ↦
            ⟨Ioc_subset_Icc_self ha,
              by rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hb⟩).intervalIntegrable)]
      have h0p : χ n a 1 = 0 := cutPoly_of_nonpos (by nlinarith [sq_nonneg a])
      have h0m : χ n a (-1) = 0 := cutPoly_of_nonpos (by nlinarith [sq_nonneg a])
      rw [h0p, h0m]; simp
    simp_rw [← hG_sum n]; rw [integral_add hi₁ hi₂, hprod₁, hprod₂, add_zero]
  have hint_disk : ∀ n, ∫ p in unitOpenDisk,
      ((χ n p.1 p.2 : ℂ) * divV p.1 p.2 -
        ((2 * (1 - p.1 ^ 2 - p.2 ^ 2) * dχ n p.1 p.2 : ℝ) : ℂ) * radV p.1 p.2) = 0 := fun n ↦ by
    rw [← MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet
      (fun p hp ↦ ⟨⟨(unitOpenDisk_subset_Icc hp).1.1.lt_of_ne (fun h ↦ by
        have := mem_unitOpenDisk_iff.mp hp; rw [← h] at this; nlinarith [sq_nonneg p.2]),
        (unitOpenDisk_subset_Icc hp).1.2⟩,
        ⟨(unitOpenDisk_subset_Icc hp).2.1.lt_of_ne (fun h ↦ by
        have := mem_unitOpenDisk_iff.mp hp; rw [← h] at this; nlinarith [sq_nonneg p.1]),
        (unitOpenDisk_subset_Icc hp).2.2⟩⟩)]
    · exact hint_sq n
    · refine Eventually.of_forall fun p hp ↦ ?_
      have hnot : ¬ (p.1 ^ 2 + p.2 ^ 2 < 1) := hp.2; push Not at hnot
      have hle0 : (n + 1 : ℝ) * (1 - p.1 ^ 2 - p.2 ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      simp [χ, dχ, cutPoly_of_nonpos hle0, cutPoly'_of_nonpos hle0]
  have hsub_box : closedUnitDisk ⊆ box := fun _ hp ↦ closedUnitDisk_subset_Icc hp
  have hdivV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ divV p.1 p.2) closedUnitDisk :=
    (((((by fun_prop : Continuous fun p : ℝ × ℝ ↦ ((1 - p.1 ^ 2 : ℝ) : ℂ)).continuousOn.mul
      (hfaa_c.mono hsub_box)).sub ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      ((2 * p.1 * p.2 : ℝ) : ℂ)).continuousOn.mul (hfab_c.mono hsub_box))).add
      ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ ((1 - p.2 ^ 2 : ℝ) : ℂ)).continuousOn.mul
        (hfbb_c.mono hsub_box))).sub
      (continuousOn_const.mul
        (((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ)).continuousOn.mul
          (hfa_c.mono hsub_box)).add
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.2 : ℂ)).continuousOn.mul
          (hfb_c.mono hsub_box)))))
  have hradV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ radV p.1 p.2) closedUnitDisk :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ)).continuousOn.mul
      (hfa_c.mono hsub_box)).add
      ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.2 : ℂ)).continuousOn.mul (hfb_c.mono hsub_box))
  obtain ⟨B₁, hB₁⟩ := isCompact_closedUnitDisk.exists_bound_of_continuousOn hdivV_cont
  obtain ⟨B₂, hB₂⟩ := isCompact_closedUnitDisk.exists_bound_of_continuousOn hradV_cont
  have hlim_disk : Tendsto (fun n : ℕ ↦ ∫ p in unitOpenDisk,
      ((χ n p.1 p.2 : ℂ) * divV p.1 p.2 -
        ((2 * (1 - p.1 ^ 2 - p.2 ^ 2) * dχ n p.1 p.2 : ℝ) : ℂ) * radV p.1 p.2))
      atTop (𝓝 (∫ p in unitOpenDisk, divV p.1 p.2)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : ℝ × ℝ ↦ B₁ + 12 * B₂)
      (fun n ↦ (((Complex.continuous_ofReal.comp (hχ_c n)).continuousOn.mul hdivV_cont).sub
        (((Complex.continuous_ofReal.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          2 * (1 - p.1 ^ 2 - p.2 ^ 2) * dχ n p.1 p.2)).continuousOn).mul
          hradV_cont)).integrableOn_compact isCompact_closedUnitDisk |>.mono_set
        unitOpenDisk_subset_closedUnitDisk |>.aestronglyMeasurable)
      (integrableOn_const (by rw [volume_unitOpenDisk]; exact ENNReal.ofReal_ne_top))
      (fun n ↦ ?_) ?_
    · rw [ae_restrict_iff' measurableSet_unitOpenDisk]; refine Eventually.of_forall fun p hp ↦ ?_
      have hpc := unitOpenDisk_subset_closedUnitDisk hp
      have h12 : |2 * (1 - p.1 ^ 2 - p.2 ^ 2) * dχ n p.1 p.2| ≤ 12 := by
        have heq : 2 * (1 - p.1 ^ 2 - p.2 ^ 2) * dχ n p.1 p.2 =
            2 * (((n + 1 : ℝ) * (1 - p.1 ^ 2 - p.2 ^ 2)) *
              cutPoly' ((n + 1 : ℝ) * (1 - p.1 ^ 2 - p.2 ^ 2))) := by dsimp only [dχ]; ring
        rw [heq, abs_mul, abs_of_pos (by positivity)]
        linarith [abs_mul_cutPoly'_le ((n + 1 : ℝ) * (1 - p.1 ^ 2 - p.2 ^ 2))]
      calc ‖(χ n p.1 p.2 : ℂ) * divV p.1 p.2 -
              ((2 * (1 - p.1 ^ 2 - p.2 ^ 2) * dχ n p.1 p.2 : ℝ) : ℂ) * radV p.1 p.2‖
          ≤ ‖(χ n p.1 p.2 : ℂ)‖ * ‖divV p.1 p.2‖ +
              ‖((2 * (1 - p.1 ^ 2 - p.2 ^ 2) * dχ n p.1 p.2 : ℝ) : ℂ)‖ * ‖radV p.1 p.2‖ :=
            (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul])
        _ ≤ 1 * B₁ + 12 * B₂ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutPoly_nonneg _),
              Complex.norm_real, Real.norm_eq_abs]
            exact add_le_add (mul_le_mul (cutPoly_le_one _) (hB₁ p hpc) (norm_nonneg _) zero_le_one)
              (mul_le_mul h12 (hB₂ p hpc) (norm_nonneg _) (by positivity))
        _ = B₁ + 12 * B₂ := by ring
    · rw [ae_restrict_iff' measurableSet_unitOpenDisk]; refine Eventually.of_forall fun p hp ↦ ?_
      have hs : 0 < 1 - p.1 ^ 2 - p.2 ^ 2 := by have := mem_unitOpenDisk_iff.mp hp; linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - p.1 ^ 2 - p.2 ^ 2))
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hge1 : 1 ≤ (n + 1 : ℝ) * (1 - p.1 ^ 2 - p.2 ^ 2) := by
        have h1 := (div_lt_iff₀ hs).mp
          (hN.trans_le ((Nat.cast_le.mpr hn).trans (by linarith : (n : ℝ) ≤ n + 1)))
        linarith
      simp [χ, dχ, cutPoly_of_one_le hge1, cutPoly'_of_one_le hge1]
  simp_rw [hint_disk] at hlim_disk
  have hdiv_zero : ∫ p in unitOpenDisk, divV p.1 p.2 = 0 :=
    tendsto_nhds_unique hlim_disk tendsto_const_nhds
  have hscale : ((r ^ 2 : ℝ) : ℂ)⁻¹ * ∫ p in unitOpenDisk, divV p.1 p.2 = 0 := by
    rw [hdiv_zero, mul_zero]
  simp only [weightedDiskAvgFun_apply, one_mul]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrt_abs : |r| < t := by rw [abs_of_pos hr]; exact hrt
  have hi_xx := integrableOn_weightedDiskAvgFun (w := fun _ ↦ (1 : ℂ))
    continuous_const hHxx_cd.continuousOn hrt_abs x
  have hi_tt := integrableOn_weightedDiskAvgFun (w := fun _ ↦ (1 : ℂ))
    continuous_const hHtt_cd.continuousOn hrt_abs x
  have hi_a2xx := integrableOn_weightedDiskAvgFun (w := fun ab : ℝ × ℝ ↦ (ab.1 ^ 2 : ℂ))
    (by fun_prop) hHxx_cd.continuousOn hrt_abs x
  have hi_2abxt := integrableOn_weightedDiskAvgFun (w := fun ab : ℝ × ℝ ↦ (2 * ab.1 * ab.2 : ℂ))
    (by fun_prop) hHxt_cd.continuousOn hrt_abs x
  have hi_b2tt := integrableOn_weightedDiskAvgFun (w := fun ab : ℝ × ℝ ↦ (ab.2 ^ 2 : ℂ))
    (by fun_prop) hHtt_cd.continuousOn hrt_abs x
  have hi_ax := integrableOn_weightedDiskAvgFun (w := fun ab : ℝ × ℝ ↦ (ab.1 : ℂ))
    (by fun_prop) hHx_cd.continuousOn hrt_abs x
  have hi_bt := integrableOn_weightedDiskAvgFun (w := fun ab : ℝ × ℝ ↦ (ab.2 : ℂ))
    (by fun_prop) hHt_cd.continuousOn hrt_abs x
  simp only [one_mul] at hi_xx hi_tt
  have hsplit : (∫ ab in unitOpenDisk, ((r ^ 2 : ℝ) : ℂ)⁻¹ * divV ab.1 ab.2) =
      ((∫ ab in unitOpenDisk, Hxx (x + r * ab.1, t + r * ab.2)) +
        (∫ ab in unitOpenDisk, Htt (x + r * ab.1, t + r * ab.2))) -
      ((((∫ ab in unitOpenDisk, (ab.1 ^ 2 : ℂ) * Hxx (x + r * ab.1, t + r * ab.2)) +
        (∫ ab in unitOpenDisk, (2 * ab.1 * ab.2 : ℂ) * Hxt (x + r * ab.1, t + r * ab.2))) +
        (∫ ab in unitOpenDisk, (ab.2 ^ 2 : ℂ) * Htt (x + r * ab.1, t + r * ab.2))) +
        ((3 / r : ℝ) : ℂ) *
          ((∫ ab in unitOpenDisk, (ab.1 : ℂ) * Hx (x + r * ab.1, t + r * ab.2)) +
           (∫ ab in unitOpenDisk, (ab.2 : ℂ) * Ht (x + r * ab.1, t + r * ab.2)))) := by
    dsimp only [Hx, Ht, Hxx, Hxt, Htt]
    have h1 := integral_add hi_xx hi_tt
    have h2 := integral_add hi_a2xx hi_2abxt
    have h3 := integral_add (hi_a2xx.add hi_2abxt) hi_b2tt
    have h4 := integral_add hi_ax hi_bt
    have h5 := integral_add ((hi_a2xx.add hi_2abxt).add hi_b2tt)
      ((hi_ax.add hi_bt).const_mul ((3 / r : ℝ) : ℂ))
    have h6 := integral_sub (hi_xx.add hi_tt)
      (((hi_a2xx.add hi_2abxt).add hi_b2tt).add
        ((hi_ax.add hi_bt).const_mul ((3 / r : ℝ) : ℂ)))
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5 h6
    have hint_eq : ∫ ab in unitOpenDisk, ((r ^ 2 : ℝ) : ℂ)⁻¹ * divV ab.1 ab.2 =
        ∫ ab in unitOpenDisk,
          ((partialX (partialX H) (x + r * ab.1, t + r * ab.2) +
              partialT (partialT H) (x + r * ab.1, t + r * ab.2)) -
            ((((ab.1 ^ 2 : ℂ) * partialX (partialX H) (x + r * ab.1, t + r * ab.2) +
                (2 * ab.1 * ab.2 : ℂ) * partialT (partialX H) (x + r * ab.1, t + r * ab.2)) +
                (ab.2 ^ 2 : ℂ) * partialT (partialT H) (x + r * ab.1, t + r * ab.2)) +
              ((3 / r : ℝ) : ℂ) * ((ab.1 : ℂ) * partialX H (x + r * ab.1, t + r * ab.2) +
                (ab.2 : ℂ) * partialT H (x + r * ab.1, t + r * ab.2)))) := by
      refine setIntegral_congr_fun measurableSet_unitOpenDisk fun ab _ ↦ ?_
      dsimp only [divV, faa, fab, fbb, fa, fb]; push_cast; field_simp [hr_ne]; ring
    rw [hint_eq, h6, h1, h5, h3, h2, integral_const_mul, h4]
  rw [← integral_const_mul, hsplit, sub_eq_zero] at hscale
  have hmul_pi := congr_arg ((Real.pi : ℂ)⁻¹ * ·) hscale
  simpa [mul_add, mul_left_comm, mul_comm, Hx, Ht, Hxx, Hxt, Htt] using hmul_pi

private lemma shift_poly_bounds {u a : ℝ} :
    1 + |u + a| ≤ 2 * (1 + |a|) * (1 + u ^ 2) ∧
    1 + (u + a) ^ 2 ≤ 2 * (1 + a ^ 2) * (1 + u ^ 2) := by
  refine ⟨?_, ?_⟩
  · have h1 : 1 + |u| ≤ 2 * (1 + u ^ 2) := by
      have : |u| ^ 2 = u ^ 2 := sq_abs u; nlinarith [sq_nonneg (|u| - 1)]
    calc 1 + |u + a| ≤ 1 + (|u| + |a|) := by linarith [abs_add_le u a]
      _ ≤ (1 + |a|) * (1 + |u|) := by nlinarith [abs_nonneg u, abs_nonneg a]
      _ ≤ (1 + |a|) * (2 * (1 + u ^ 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * (1 + |a|) * (1 + u ^ 2) := by ring
  · have h2 := one_add_sq_le_two_mul (u + a) (-a)
    simp only [add_neg_cancel_right, neg_sq] at h2; linarith [mul_comm (1 + u ^ 2) (1 + a ^ 2)]

/-- Quantitative horizontal and vertical derivative growth bounds on the upper half-plane. -/
@[expose] def HalfPlaneBounds (G : ℝ × ℝ → ℂ) (C : ℝ) : Prop :=
  ∀ x : ℝ, ∀ s > 0,
    ‖G (x, s)‖ + ‖deriv (fun u ↦ G (u, s)) x‖ +
      ‖iteratedDeriv 2 (fun u ↦ G (u, s)) x‖ ≤ C ∧
    ‖deriv (fun v ↦ G (x, v)) s‖ ≤ C * (1 + |x|) / s ∧
    ‖deriv (fun v ↦ deriv (fun u ↦ G (u, v)) x) s‖ ≤ C * (1 + |x|) / s ∧
    ‖iteratedDeriv 2 (fun v ↦ G (x, v)) s‖ ≤ C * (1 + x ^ 2) / s ^ 2

@[simp, grind =]
theorem HalfPlaneBounds_iff {G : ℝ × ℝ → ℂ} {C : ℝ} :
    HalfPlaneBounds G C ↔
      ∀ x : ℝ, ∀ s > 0,
        ‖G (x, s)‖ + ‖deriv (fun u ↦ G (u, s)) x‖ +
          ‖iteratedDeriv 2 (fun u ↦ G (u, s)) x‖ ≤ C ∧
        ‖deriv (fun v ↦ G (x, v)) s‖ ≤ C * (1 + |x|) / s ∧
        ‖deriv (fun v ↦ deriv (fun u ↦ G (u, v)) x) s‖ ≤ C * (1 + |x|) / s ∧
        ‖iteratedDeriv 2 (fun v ↦ G (x, v)) s‖ ≤ C * (1 + x ^ 2) / s ^ 2 := Iff.rfl

/-- Shifted polynomial bounds on $G$ and its first and second partial derivatives over
`unitOpenDisk`. -/
theorem hbounds_shifted {G : ℝ × ℝ → ℂ} {C q t r : ℝ} (hC : 0 < C)
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) (hr : |r| ≤ q * t) (hbounds : HalfPlaneBounds G C)
    {x : ℝ} {ab : ℝ × ℝ} (hab : ab ∈ unitOpenDisk) :
    ‖G (x + r * ab.1, t + r * ab.2)‖ ≤ C * (1 + x ^ 2) ∧
    ‖partialX G (x + r * ab.1, t + r * ab.2)‖ ≤ C * (1 + x ^ 2) ∧
    ‖partialX (partialX G) (x + r * ab.1, t + r * ab.2)‖ ≤ C * (1 + x ^ 2) ∧
    ‖partialT G (x + r * ab.1, t + r * ab.2)‖ ≤
      (2 * C * (1 - q)⁻¹ * (1 + t) * t⁻¹) * (1 + x ^ 2) ∧
    ‖partialT (partialX G) (x + r * ab.1, t + r * ab.2)‖ ≤
      (2 * C * (1 - q)⁻¹ * (1 + t) * t⁻¹) * (1 + x ^ 2) ∧
    ‖partialT (partialT G) (x + r * ab.1, t + r * ab.2)‖ ≤
      (2 * C * (1 - q)⁻¹ ^ 2 * (1 + t ^ 2) * (t ^ 2)⁻¹) * (1 + x ^ 2) := by
  have hab_Icc := unitOpenDisk_subset_Icc hab
  have ha1 : |ab.1| ≤ 1 := abs_le.mpr hab_Icc.1
  have hb1 : |ab.2| ≤ 1 := abs_le.mpr hab_Icc.2
  have h1q : 0 < 1 - q := by linarith
  have hs_lo : (1 - q) * t ≤ t + r * ab.2 := by
    have hrb : |r * ab.2| ≤ q * t := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hb1 (abs_nonneg r)).trans (by simpa using hr)
    linarith [(abs_le.mp hrb).1]
  have hs_pos : 0 < t + r * ab.2 := lt_of_lt_of_le (mul_pos h1q ht) hs_lo
  have hinv_s : (t + r * ab.2)⁻¹ ≤ (1 - q)⁻¹ * t⁻¹ := by
    rw [← mul_inv, inv_le_inv₀ hs_pos (mul_pos h1q ht)]; exact hs_lo
  have hxb := hbounds (x + r * ab.1) (t + r * ab.2) hs_pos
  have h1x : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  have hpoly := shift_poly_bounds (u := x) (a := r * ab.1)
  have hra_abs : |r * ab.1| ≤ t := by
    rw [abs_mul]
    calc |r| * |ab.1| ≤ (q * t) * 1 := mul_le_mul hr ha1 (abs_nonneg _) (by positivity)
      _ ≤ 1 * t := by nlinarith
      _ = t := one_mul t
  have hra_sq : (r * ab.1) ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs (r * ab.1)]; exact pow_le_pow_left₀ (abs_nonneg _) hra_abs 2
  have hxx_eq : partialX (partialX G) (x + r * ab.1, t + r * ab.2) =
      iteratedDeriv 2 (fun u ↦ G (u, t + r * ab.2)) (x + r * ab.1) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
  have htt_eq : partialT (partialT G) (x + r * ab.1, t + r * ab.2) =
      iteratedDeriv 2 (fun v ↦ G (x + r * ab.1, v)) (t + r * ab.2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (by linarith [hxb.1, norm_nonneg (deriv (fun u ↦ G (u, t + r * ab.2)) (x + r * ab.1)),
      norm_nonneg (iteratedDeriv 2 (fun u ↦ G (u, t + r * ab.2)) (x + r * ab.1))] :
      ‖G (x + r * ab.1, t + r * ab.2)‖ ≤ C).trans (le_mul_of_one_le_right hC.le h1x)
  · exact (by rw [partialX_apply]; linarith [hxb.1,
      norm_nonneg (G (x + r * ab.1, t + r * ab.2)),
      norm_nonneg (iteratedDeriv 2 (fun u ↦ G (u, t + r * ab.2)) (x + r * ab.1))] :
      ‖partialX G (x + r * ab.1, t + r * ab.2)‖ ≤ C).trans (le_mul_of_one_le_right hC.le h1x)
  · rw [hxx_eq]
    exact (by linarith [hxb.1, norm_nonneg (G (x + r * ab.1, t + r * ab.2)),
      norm_nonneg (deriv (fun u ↦ G (u, t + r * ab.2)) (x + r * ab.1))] :
      ‖iteratedDeriv 2 (fun u ↦ G (u, t + r * ab.2)) (x + r * ab.1)‖ ≤ C).trans
      (le_mul_of_one_le_right hC.le h1x)
  · rw [partialT_apply]
    calc ‖deriv (fun v ↦ G (x + r * ab.1, v)) (t + r * ab.2)‖
        ≤ C * (1 + |x + r * ab.1|) * (t + r * ab.2)⁻¹ := by simpa [div_eq_mul_inv] using hxb.2.1
      _ ≤ C * (2 * (1 + t) * (1 + x ^ 2)) * ((1 - q)⁻¹ * t⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hpoly.1.trans (by nlinarith)) hC.le)
            hinv_s (inv_nonneg.mpr hs_pos.le) (by positivity)
      _ = (2 * C * (1 - q)⁻¹ * (1 + t) * t⁻¹) * (1 + x ^ 2) := by ring
  · simp only [partialT_apply, partialX_apply]
    calc ‖deriv (fun v ↦ deriv (fun u ↦ G (u, v)) (x + r * ab.1)) (t + r * ab.2)‖
        ≤ C * (1 + |x + r * ab.1|) * (t + r * ab.2)⁻¹ := by simpa [div_eq_mul_inv] using hxb.2.2.1
      _ ≤ C * (2 * (1 + t) * (1 + x ^ 2)) * ((1 - q)⁻¹ * t⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hpoly.1.trans (by nlinarith)) hC.le)
            hinv_s (inv_nonneg.mpr hs_pos.le) (by positivity)
      _ = (2 * C * (1 - q)⁻¹ * (1 + t) * t⁻¹) * (1 + x ^ 2) := by ring
  · rw [htt_eq]
    calc ‖iteratedDeriv 2 (fun v ↦ G (x + r * ab.1, v)) (t + r * ab.2)‖
        ≤ C * (1 + (x + r * ab.1) ^ 2) * ((t + r * ab.2)⁻¹) ^ 2 := by
          simpa [div_eq_mul_inv, inv_pow] using hxb.2.2.2
      _ ≤ C * (2 * (1 + t ^ 2) * (1 + x ^ 2)) * ((1 - q)⁻¹ * t⁻¹) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hpoly.2.trans (by nlinarith)) hC.le)
            (pow_le_pow_left₀ (inv_nonneg.mpr hs_pos.le) hinv_s 2) (sq_nonneg _) (by positivity)
      _ = (2 * C * (1 - q)⁻¹ ^ 2 * (1 + t ^ 2) * (t ^ 2)⁻¹) * (1 + x ^ 2) := by ring

/-- Uniform shifted polynomial bound $B(1 + x^2)$ for $G$ and all partial derivatives up to
order $2$. -/
theorem hbounds_shifted_seven {G : ℝ × ℝ → ℂ}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) {C q' s r B : ℝ}
    (hC : 0 < C) (hq'0 : 0 < q') (hq'1 : q' < 1) (hs : 0 < s) (hr : |r| ≤ q' * s)
    (hB1 : C ≤ B) (hB2 : 2 * C * (1 - q')⁻¹ * (1 + s) * s⁻¹ ≤ B)
    (hB3 : 2 * C * (1 - q')⁻¹ ^ 2 * (1 + s ^ 2) * (s ^ 2)⁻¹ ≤ B)
    (hbounds : HalfPlaneBounds G C) {x : ℝ} {ab : ℝ × ℝ} (hab : ab ∈ unitOpenDisk) :
    ‖G (x + r * ab.1, s + r * ab.2)‖ ≤ B * (1 + x ^ 2) ∧
    ‖partialX G (x + r * ab.1, s + r * ab.2)‖ ≤ B * (1 + x ^ 2) ∧
    ‖partialT G (x + r * ab.1, s + r * ab.2)‖ ≤ B * (1 + x ^ 2) ∧
    ‖partialX (partialX G) (x + r * ab.1, s + r * ab.2)‖ ≤ B * (1 + x ^ 2) ∧
    ‖partialT (partialX G) (x + r * ab.1, s + r * ab.2)‖ ≤ B * (1 + x ^ 2) ∧
    ‖partialX (partialT G) (x + r * ab.1, s + r * ab.2)‖ ≤ B * (1 + x ^ 2) ∧
    ‖partialT (partialT G) (x + r * ab.1, s + r * ab.2)‖ ≤ B * (1 + x ^ 2) := by
  have hsh := hbounds_shifted hC hq'0 hq'1 hs hr hbounds (x := x) hab
  have hrt : |r| < s := hr.trans_lt (by nlinarith)
  have hcomm : partialX (partialT G) (x + r * ab.1, s + r * ab.2) =
      partialT (partialX G) (x + r * ab.1, s + r * ab.2) :=
    (partialT_partialX_eq hG (shift_mem_upperHalfPlane_of_closedUnitDisk hrt
      (unitOpenDisk_subset_closedUnitDisk hab))).symm
  refine ⟨hsh.1.trans (by gcongr), hsh.2.1.trans (by gcongr), hsh.2.2.2.1.trans (by gcongr),
    hsh.2.2.1.trans (by gcongr), hsh.2.2.2.2.1.trans (by gcongr),
    by rw [hcomm]; exact hsh.2.2.2.2.1.trans (by gcongr), hsh.2.2.2.2.2.trans (by gcongr)⟩

/-- Congruence of `weightedDiskAvgWeighted` under pointwise equality on `unitOpenDisk`. -/
theorem weightedDiskAvgWeighted_congr {w₁ w₂ : ℝ × ℝ → ℂ} {H₁ H₂ : ℝ × ℝ → ℂ} {t r : ℝ}
    (h : ∀ x : ℝ, ∀ ab ∈ unitOpenDisk,
      w₁ ab * H₁ (x + r * ab.1, t + r * ab.2) = w₂ ab * H₂ (x + r * ab.1, t + r * ab.2)) :
    weightedDiskAvgWeighted w₁ H₁ t r = weightedDiskAvgWeighted w₂ H₂ t r := by
  rw [weightedDiskAvgWeighted_eq, weightedDiskAvgWeighted_eq]; congr 1; funext x
  rw [weightedDiskAvgFun_apply, weightedDiskAvgFun_apply]
  congr 1; exact setIntegral_congr_fun measurableSet_unitOpenDisk fun ab hab ↦ h x ab hab

private lemma weightedDiskAvgWeighted_smul (c : ℂ) {w : ℝ × ℝ → ℂ} (hw : Continuous w)
    {H : ℝ × ℝ → ℂ} (hH : ContinuousOn H upperHalfPlaneSet) {t r M : ℝ} (hrt : |r| < t)
    (hM : ∀ x : ℝ, ∀ ab ∈ unitOpenDisk, ‖H (x + r * ab.1, t + r * ab.2)‖ ≤ M * (1 + x ^ 2)) :
    c • weightedDiskAvgWeighted w H t r = weightedDiskAvgWeighted (fun ab ↦ c * w ab) H t r := by
  have hm := weightedDiskAvgWeighted_memLp hw hH hrt hM
  rw [weightedDiskAvgWeighted_eq, weightedDiskAvgWeighted_eq, toWeightedLineL2_eq_toLp hm,
    ← MemLp.toLp_const_smul c hm, ← toWeightedLineL2_eq_toLp (hm.const_smul c)]
  congr 1; funext x; simp only [Pi.smul_apply, smul_eq_mul, weightedDiskAvgFun_apply]
  rw [← mul_assoc, mul_comm c _, mul_assoc, ← integral_const_mul]
  congr 1; exact setIntegral_congr_fun measurableSet_unitOpenDisk fun ab _ ↦ by ring

private lemma weightedDiskAvgWeighted_zero_weight (H : ℝ × ℝ → ℂ) (t r : ℝ) :
    weightedDiskAvgWeighted (fun _ ↦ 0) H t r = 0 := by
  have h0 : MemLp (fun _ : ℝ ↦ (0 : ℂ)) 2 halfPlaneWeightMeasure :=
    MeasureTheory.MemLp.zero (p := 2) (μ := halfPlaneWeightMeasure) (ε := ℂ)
  have heq : (fun x ↦ weightedDiskAvgFun (fun _ ↦ 0) H x t r) = fun _ ↦ 0 := by
    ext x; simp
  rw [weightedDiskAvgWeighted_eq, heq, toWeightedLineL2_eq_toLp h0]
  refine Lp.ext ?_; filter_upwards [h0.coeFn_toLp, Lp.coeFn_zero ℂ 2 halfPlaneWeightMeasure]
    with x hx hz; rw [hx, hz]; rfl

open scoped Pointwise in
/-- Vanishing of disk averages on $D(x, t, q t)$ implies
`weightedDiskAvgWeighted (fun _ ↦ 1) G t (q * t) = 0`. -/
theorem weightedDiskAvg_eq_zero_of_havg {G : ℝ × ℝ → ℂ} {C q t : ℝ} (hC : 0 < C)
    (hG : ContinuousOn G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t)
    (hbounds : HalfPlaneBounds G C)
    (havg : ∀ x : ℝ, ∫ p in upperHalfPlaneDisk x t (q * t), G p ∂upperHalfPlaneMeasure = 0) :
    weightedDiskAvgWeighted (fun _ ↦ 1) G t (q * t) = 0 := by
  let r : ℝ := q * t; have hr : 0 < r := mul_pos hq0 ht; have hrt : r < t := by dsimp [r]; nlinarith
  have hmem := weightedDiskAvgWeighted_memLp (w := fun _ ↦ (1 : ℂ)) continuous_const hG
    (by rw [abs_of_pos hr]; exact hrt)
    fun x ab hab ↦ (hbounds_shifted hC hq0 hq1 ht (by rw [abs_of_pos hr]) hbounds hab).1
  rw [weightedDiskAvgWeighted_eq, toWeightedLineL2_eq_toLp hmem]; refine Lp.ext ?_
  filter_upwards [hmem.coeFn_toLp, Lp.coeFn_zero ℂ 2 halfPlaneWeightMeasure] with x hx hz
  rw [hx, hz]; simp only [Pi.zero_apply, weightedDiskAvgFun_apply, one_mul, mul_eq_zero]; right
  have hmeas_eq : ∫ p in upperHalfPlaneDisk x t r, G p ∂upperHalfPlaneMeasure =
      ∫ p in upperHalfPlaneDisk x t r, G p ∂volume := by
    rw [upperHalfPlaneMeasure_def, Measure.restrict_restrict_of_subset
      (upperHalfPlaneDisk_subset_upperHalfPlane ht hr.le hrt.le)]
  have htrans : ∫ q' in upperHalfPlaneDisk 0 0 r, G (x + q'.1, t + q'.2) ∂volume =
      ∫ p in upperHalfPlaneDisk x t r, G p ∂volume := by
    have hpre : (fun q' : ℝ × ℝ ↦ (x, t) + q') ⁻¹' upperHalfPlaneDisk x t r =
        upperHalfPlaneDisk 0 0 r := by ext q'; simp [upperHalfPlaneDisk_def]
    have heq := (measurePreserving_add_left volume (x, t)).setIntegral_preimage_emb
      (measurableEmbedding_addLeft (x, t)) G (upperHalfPlaneDisk x t r)
    rwa [hpre] at heq
  have hscale_mp : MeasurePreserving (fun ab : ℝ × ℝ ↦ r • ab)
      (ENNReal.ofReal (r ^ 2) • volume) volume := by
    refine ⟨(continuous_const_smul r).measurable, ?_⟩; ext s hs
    have hpre_s : (fun ab : ℝ × ℝ ↦ r • ab) ⁻¹' s = r⁻¹ • s := by
      ext ab; refine ⟨fun h ↦ ⟨r • ab, h, inv_smul_smul₀ hr.ne' ab⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩; simpa [smul_inv_smul₀ hr.ne'] using hy
    rw [Measure.map_apply (continuous_const_smul r).measurable hs, hpre_s,
      smul_apply, smul_eq_mul, Measure.addHaar_smul volume r⁻¹ s,
      ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg r),
      Module.finrank_prod, Module.finrank_self, abs_of_pos (by positivity)]
    have h1 : r ^ 2 * r⁻¹ ^ (1 + 1) = 1 := by
      rw [show (1 : ℕ) + 1 = 2 from rfl]; field_simp [hr.ne']
    rw [h1, ENNReal.ofReal_one, one_mul]
  have hpre_scale : (fun ab : ℝ × ℝ ↦ r • ab) ⁻¹' upperHalfPlaneDisk 0 0 r = unitOpenDisk := by
    ext ab; simp only [mem_preimage, mem_upperHalfPlaneDisk_iff, mem_unitOpenDisk_iff,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sub_zero]
    rw [show (r * ab.1) ^ 2 + (r * ab.2) ^ 2 = r ^ 2 * (ab.1 ^ 2 + ab.2 ^ 2) by ring]
    simpa using mul_lt_mul_iff_of_pos_left (sq_pos_of_pos hr) (b := ab.1 ^ 2 + ab.2 ^ 2) (c := 1)
  have hscale_int := hscale_mp.setIntegral_preimage_emb
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding
    (fun q' : ℝ × ℝ ↦ G (x + q'.1, t + q'.2)) (upperHalfPlaneDisk 0 0 r)
  rw [hpre_scale, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg r), htrans, ← hmeas_eq, havg x, smul_eq_zero] at hscale_int
  exact hscale_int.resolve_left (sq_pos_of_pos hr).ne'

/-- Moving-boundary identity $U_t(t_0, q t_0) + q U_r(t_0, q t_0) = 0$ in `WeightedLineL2`. -/
theorem moving_boundary_eq_zero {G : ℝ × ℝ → ℂ} {C q t₀ : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1) (ht₀ : 0 < t₀)
    (hbounds : HalfPlaneBounds G C)
    (havg : ∀ x : ℝ, ∀ s > 0,
      ∫ p in upperHalfPlaneDisk x s (q * s), G p ∂upperHalfPlaneMeasure = 0) :
    weightedDiskAvgWeighted (fun _ ↦ 1) (partialT G) t₀ (q * t₀) +
      (q : ℂ) • (weightedDiskAvgWeighted (fun ab ↦ (ab.1 : ℂ)) (partialX G) t₀ (q * t₀) +
        weightedDiskAvgWeighted (fun ab ↦ (ab.2 : ℂ)) (partialT G) t₀ (q * t₀)) = 0 := by
  let δ : ℝ := t₀ / 2; have hδ : 0 < δ := half_pos ht₀
  let M : ℝ := max C (2 * C * (1 - q)⁻¹ * (1 + 3 * t₀ / 2) * (t₀ / 2)⁻¹)
  have hM0 : 0 ≤ M := le_trans hC.le (le_max_left _ _)
  have hbox : ∀ τ ∈ Icc (-δ) δ, |q * t₀ + τ * q| < t₀ + τ * 1 := fun τ hτ ↦ by
    have htτ : 0 < t₀ + τ := by dsimp [δ] at hτ; linarith [hτ.1]
    rw [show q * t₀ + τ * q = q * (t₀ + τ) by ring, abs_of_pos (mul_pos hq0 htτ), mul_one]
    nlinarith
  have hd := hasDerivAt_weightedDiskAvgWeighted_dir (w := fun _ ↦ (1 : ℂ)) continuous_const hG
    (t₀ := t₀) (r₀ := q * t₀) (vt := 1) (vr := q) (δ := δ) (M := M) hδ hM0 hbox
    (fun τ hτ x ab hab ↦ by
      have htτ_lo : t₀ / 2 ≤ t₀ + τ := by dsimp [δ] at hτ; linarith [hτ.1]
      have htτ_hi : t₀ + τ ≤ 3 * t₀ / 2 := by dsimp [δ] at hτ; linarith [hτ.2]
      have htτ : 0 < t₀ + τ := by linarith
      have hr_eq : q * t₀ + τ * q = q * (t₀ + τ) := by ring
      have hsh := hbounds_shifted (r := q * t₀ + τ * q) hC hq0 hq1 htτ
        (by rw [hr_eq, abs_of_pos (mul_pos hq0 htτ)]) hbounds (x := x) hab
      simp only [mul_one, hr_eq] at hsh ⊢
      have hrate : 2 * C * (1 - q)⁻¹ * (1 + (t₀ + τ)) * (t₀ + τ)⁻¹ ≤ M :=
        (mul_le_mul (by gcongr) ((inv_le_inv₀ htτ (by positivity)).mpr htτ_lo)
          (inv_nonneg.mpr htτ.le) (by positivity)).trans (le_max_right _ _)
      refine ⟨hsh.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
        hsh.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
        hsh.2.2.2.1.trans (mul_le_mul_of_nonneg_right hrate (by positivity))⟩)
  have hev_zero : (fun τ ↦ weightedDiskAvgWeighted (fun _ ↦ 1) G (t₀ + τ * 1) (q * t₀ + τ * q))
      =ᶠ[𝓝 0] 0 := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with τ hτ
    have htτ : 0 < t₀ + τ := by dsimp [δ] at hτ; linarith [hτ.1]
    rw [mul_one, show q * t₀ + τ * q = q * (t₀ + τ) by ring]
    exact weightedDiskAvg_eq_zero_of_havg hC hG.continuousOn hq0 hq1 htτ hbounds
      (fun x ↦ havg x (t₀ + τ) htτ)
  have hderiv0 : deriv (fun τ ↦ weightedDiskAvgWeighted (fun _ ↦ 1) G (t₀ + τ * 1) (q * t₀ + τ * q))
      0 = 0 := by rw [hev_zero.deriv_eq]; simp
  rw [hd.deriv] at hderiv0
  have hrt0 : |q * t₀| < t₀ := by rw [abs_of_pos (mul_pos hq0 ht₀)]; nlinarith
  have hsh0 := fun (x : ℝ) (ab : ℝ × ℝ) (hab : ab ∈ unitOpenDisk) ↦ hbounds_shifted hC hq0 hq1 ht₀
    (by rw [abs_of_pos (mul_pos hq0 ht₀)]) hbounds (x := x) hab
  have hHx_c := (contDiffOn_partialX hG).continuousOn
  have hHt_c := (contDiffOn_partialT hG).continuousOn
  have h_w1 : weightedDiskAvgWeighted (fun ab ↦ 1 * (ab.1 : ℂ) * (q : ℂ))
      (partialX G) t₀ (q * t₀) =
      (q : ℂ) • weightedDiskAvgWeighted (fun ab ↦ (ab.1 : ℂ)) (partialX G) t₀ (q * t₀) := by
    rw [weightedDiskAvgWeighted_smul (q : ℂ) (by fun_prop) hHx_c hrt0
      fun x ab hab ↦ (hsh0 x ab hab).2.1]
    exact weightedDiskAvgWeighted_congr fun _ _ _ ↦ by ring
  have h_w2 : weightedDiskAvgWeighted (fun ab ↦ 1 * ((1 + q * ab.2 : ℝ) : ℂ))
      (partialT G) t₀ (q * t₀) =
      weightedDiskAvgWeighted (fun _ ↦ 1) (partialT G) t₀ (q * t₀) +
        (q : ℂ) • weightedDiskAvgWeighted (fun ab ↦ (ab.2 : ℂ)) (partialT G) t₀ (q * t₀) := by
    have hm1 := weightedDiskAvgWeighted_memLp (w := fun ab : ℝ × ℝ ↦ 1 * ((1 + q * ab.2 : ℝ) : ℂ))
      (by fun_prop) hHt_c hrt0 fun x ab hab ↦ (hsh0 x ab hab).2.2.2.1
    have hm2 := weightedDiskAvgWeighted_memLp (w := fun _ ↦ (1 : ℂ))
      continuous_const hHt_c hrt0 fun x ab hab ↦ (hsh0 x ab hab).2.2.2.1
    have hm3 := weightedDiskAvgWeighted_memLp (w := fun ab : ℝ × ℝ ↦ (ab.2 : ℂ))
      (by fun_prop) hHt_c hrt0 fun x ab hab ↦ (hsh0 x ab hab).2.2.2.1
    rw [weightedDiskAvgWeighted_eq, weightedDiskAvgWeighted_eq, weightedDiskAvgWeighted_eq]
    refine Lp.ext ?_
    filter_upwards [toWeightedLineL2_coeFn_ae hm1, toWeightedLineL2_coeFn_ae hm2,
      toWeightedLineL2_coeFn_ae hm3,
      Lp.coeFn_add (toWeightedLineL2 _) ((q : ℂ) • toWeightedLineL2 _),
      Lp.coeFn_smul (q : ℂ) (toWeightedLineL2 (fun x ↦ weightedDiskAvgFun
        (fun ab : ℝ × ℝ ↦ (ab.2 : ℂ)) (partialT G) x t₀ (q * t₀)))] with x h1 h2 h3 ha hs
    rw [h1, ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, h2, h3]
    simp only [weightedDiskAvgFun_apply]
    have hq_int : (q : ℂ) * ((Real.pi : ℂ)⁻¹ * ∫ ab in unitOpenDisk,
          (ab.2 : ℂ) * partialT G (x + q * t₀ * ab.1, t₀ + q * t₀ * ab.2)) =
        (Real.pi : ℂ)⁻¹ * ∫ ab in unitOpenDisk,
          (q : ℂ) * ((ab.2 : ℂ) * partialT G (x + q * t₀ * ab.1, t₀ + q * t₀ * ab.2)) := by
      rw [mul_left_comm, ← integral_const_mul]
    rw [hq_int, ← mul_add, ← integral_add
        (integrableOn_weightedDiskAvgFun continuous_const hHt_c hrt0 x)
        ((integrableOn_weightedDiskAvgFun (w := fun ab : ℝ × ℝ ↦ (ab.2 : ℂ))
          (by fun_prop) hHt_c hrt0 x).const_mul (q : ℂ))]
    congr 1; refine setIntegral_congr_fun measurableSet_unitOpenDisk fun ab _ ↦ ?_
    push_cast; ring
  rw [h_w1, h_w2, ← add_assoc, add_comm ((q : ℂ) • _), add_assoc, ← smul_add] at hderiv0
  exact hderiv0

/-- Disk-average family $U(t, r) \in X$. -/
@[expose] def avgU (G : ℝ × ℝ → ℂ) (t r : ℝ) : WeightedLineL2 :=
  weightedDiskAvgWeighted (fun _ ↦ 1) G t r

@[simp, grind =]
theorem avgU_apply (G : ℝ × ℝ → ℂ) (t r : ℝ) :
    avgU G t r = weightedDiskAvgWeighted (fun _ ↦ 1) G t r := rfl

/-- First $t$-derivative $U_t(t, r) \in X$. -/
@[expose] def avgUt (G : ℝ × ℝ → ℂ) (t r : ℝ) : WeightedLineL2 :=
  weightedDiskAvgWeighted (fun _ ↦ 1) (partialT G) t r

@[simp, grind =]
theorem avgUt_apply (G : ℝ × ℝ → ℂ) (t r : ℝ) :
    avgUt G t r = weightedDiskAvgWeighted (fun _ ↦ 1) (partialT G) t r := rfl

/-- First $r$-derivative $U_r(t, r) \in X$. -/
@[expose] def avgUr (G : ℝ × ℝ → ℂ) (t r : ℝ) : WeightedLineL2 :=
  weightedDiskAvgWeighted (fun ab ↦ (ab.1 : ℂ)) (partialX G) t r +
    weightedDiskAvgWeighted (fun ab ↦ (ab.2 : ℂ)) (partialT G) t r

@[simp, grind =]
theorem avgUr_apply (G : ℝ × ℝ → ℂ) (t r : ℝ) :
    avgUr G t r =
      weightedDiskAvgWeighted (fun ab ↦ (ab.1 : ℂ)) (partialX G) t r +
        weightedDiskAvgWeighted (fun ab ↦ (ab.2 : ℂ)) (partialT G) t r := rfl

/-- Second $t$-derivative $U_{tt}(t, r) \in X$. -/
@[expose] def avgUtt (G : ℝ × ℝ → ℂ) (t r : ℝ) : WeightedLineL2 :=
  weightedDiskAvgWeighted (fun _ ↦ 1) (partialT (partialT G)) t r

@[simp, grind =]
theorem avgUtt_apply (G : ℝ × ℝ → ℂ) (t r : ℝ) :
    avgUtt G t r = weightedDiskAvgWeighted (fun _ ↦ 1) (partialT (partialT G)) t r := rfl

/-- Mixed $(r, t)$-derivative $U_{rt}(t, r) \in X$. -/
@[expose] def avgUrt (G : ℝ × ℝ → ℂ) (t r : ℝ) : WeightedLineL2 :=
  weightedDiskAvgWeighted (fun ab ↦ (ab.1 : ℂ)) (partialT (partialX G)) t r +
    weightedDiskAvgWeighted (fun ab ↦ (ab.2 : ℂ)) (partialT (partialT G)) t r

@[simp, grind =]
theorem avgUrt_apply (G : ℝ × ℝ → ℂ) (t r : ℝ) :
    avgUrt G t r =
      weightedDiskAvgWeighted (fun ab ↦ (ab.1 : ℂ)) (partialT (partialX G)) t r +
        weightedDiskAvgWeighted (fun ab ↦ (ab.2 : ℂ)) (partialT (partialT G)) t r := rfl

/-- Second $r$-derivative $U_{rr}(t, r) \in X$. -/
@[expose] def avgUrr (G : ℝ × ℝ → ℂ) (t r : ℝ) : WeightedLineL2 :=
  weightedDiskAvgWeighted (fun ab ↦ (ab.1 ^ 2 : ℂ)) (partialX (partialX G)) t r +
    weightedDiskAvgWeighted (fun ab ↦ (2 * ab.1 * ab.2 : ℂ)) (partialT (partialX G)) t r +
    weightedDiskAvgWeighted (fun ab ↦ (ab.2 ^ 2 : ℂ)) (partialT (partialT G)) t r

@[simp, grind =]
theorem avgUrr_apply (G : ℝ × ℝ → ℂ) (t r : ℝ) :
    avgUrr G t r =
      weightedDiskAvgWeighted (fun ab ↦ (ab.1 ^ 2 : ℂ)) (partialX (partialX G)) t r +
        weightedDiskAvgWeighted (fun ab ↦ (2 * ab.1 * ab.2 : ℂ)) (partialT (partialX G)) t r +
        weightedDiskAvgWeighted (fun ab ↦ (ab.2 ^ 2 : ℂ)) (partialT (partialT G)) t r := rfl

/-- Second $x$-derivative $U_{xx}(t, r) \in X$. -/
@[expose] def avgUxx (G : ℝ × ℝ → ℂ) (t r : ℝ) : WeightedLineL2 :=
  weightedDiskAvgWeighted (fun _ ↦ 1) (partialX (partialX G)) t r

@[simp, grind =]
theorem avgUxx_apply (G : ℝ × ℝ → ℂ) (t r : ℝ) :
    avgUxx G t r = weightedDiskAvgWeighted (fun _ ↦ 1) (partialX (partialX G)) t r := rfl

/-- Weighted $L^2$ Darboux identity $U_{rr} + \frac{3}{r} U_r = U_{xx} + U_{tt}$ in
`WeightedLineL2`. -/
theorem darboux_weighted {G : ℝ × ℝ → ℂ} {C q t r : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1)
    (ht : 0 < t) (hr : 0 < r) (hrq : r ≤ q * t) (hbounds : HalfPlaneBounds G C) :
    avgUrr G t r + ((3 / r : ℝ) : ℂ) • avgUr G t r = avgUxx G t r + avgUtt G t r := by
  have hr_abs : |r| ≤ q * t := by rw [abs_of_pos hr]; exact hrq
  have hrt : r < t := by nlinarith
  have hrt_abs : |r| < t := by rw [abs_of_pos hr]; exact hrt
  have hsh := fun (x : ℝ) (ab : ℝ × ℝ) (hab : ab ∈ unitOpenDisk) ↦
    hbounds_shifted hC hq0 hq1 ht hr_abs hbounds (x := x) hab
  have hxx_c := (contDiffOn_partialX (contDiffOn_partialX hG)).continuousOn
  have htt_c := (contDiffOn_partialT (contDiffOn_partialT hG)).continuousOn
  have hxt_c := (contDiffOn_partialT (contDiffOn_partialX hG)).continuousOn
  have hm1 := weightedDiskAvgWeighted_memLp (w := fun ab : ℝ × ℝ ↦ (ab.1 ^ 2 : ℂ))
    (by fun_prop) hxx_c hrt_abs fun x ab hab ↦ (hsh x ab hab).2.2.1
  have hm2 := weightedDiskAvgWeighted_memLp (w := fun ab : ℝ × ℝ ↦ (2 * ab.1 * ab.2 : ℂ))
    (by fun_prop) hxt_c hrt_abs fun x ab hab ↦ (hsh x ab hab).2.2.2.2.1
  have hm3 := weightedDiskAvgWeighted_memLp (w := fun ab : ℝ × ℝ ↦ (ab.2 ^ 2 : ℂ))
    (by fun_prop) htt_c hrt_abs fun x ab hab ↦ (hsh x ab hab).2.2.2.2.2
  have hm4 := weightedDiskAvgWeighted_memLp (w := fun ab : ℝ × ℝ ↦ (ab.1 : ℂ))
    (by fun_prop) (contDiffOn_partialX hG).continuousOn hrt_abs fun x ab hab ↦ (hsh x ab hab).2.1
  have hm5 := weightedDiskAvgWeighted_memLp (w := fun ab : ℝ × ℝ ↦ (ab.2 : ℂ))
    (by fun_prop) (contDiffOn_partialT hG).continuousOn hrt_abs
    fun x ab hab ↦ (hsh x ab hab).2.2.2.1
  have hm6 := weightedDiskAvgWeighted_memLp (w := fun _ ↦ (1 : ℂ))
    continuous_const hxx_c hrt_abs fun x ab hab ↦ (hsh x ab hab).2.2.1
  have hm7 := weightedDiskAvgWeighted_memLp (w := fun _ ↦ (1 : ℂ))
    continuous_const htt_c hrt_abs fun x ab hab ↦ (hsh x ab hab).2.2.2.2.2
  rw [avgUrr_apply, avgUr_apply, avgUxx_apply, avgUtt_apply,
    weightedDiskAvgWeighted_eq, weightedDiskAvgWeighted_eq, weightedDiskAvgWeighted_eq,
    weightedDiskAvgWeighted_eq, weightedDiskAvgWeighted_eq, weightedDiskAvgWeighted_eq,
    weightedDiskAvgWeighted_eq]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (toWeightedLineL2 _ + toWeightedLineL2 _ + toWeightedLineL2 _)
      (((3 / r : ℝ) : ℂ) • (toWeightedLineL2 _ + toWeightedLineL2 _)),
    Lp.coeFn_add (toWeightedLineL2 _ + toWeightedLineL2 _) (toWeightedLineL2 _),
    Lp.coeFn_add (toWeightedLineL2 _) (toWeightedLineL2 _),
    Lp.coeFn_smul ((3 / r : ℝ) : ℂ) (toWeightedLineL2 _ + toWeightedLineL2 _),
    Lp.coeFn_add (toWeightedLineL2 (fun x ↦ weightedDiskAvgFun (fun ab : ℝ × ℝ ↦ (ab.1 : ℂ))
      (partialX G) x t r)) (toWeightedLineL2 (fun x ↦ weightedDiskAvgFun
      (fun ab : ℝ × ℝ ↦ (ab.2 : ℂ)) (partialT G) x t r)),
    Lp.coeFn_add (toWeightedLineL2 (fun x ↦ weightedDiskAvgFun (fun _ ↦ 1)
      (partialX (partialX G)) x t r)) (toWeightedLineL2 (fun x ↦ weightedDiskAvgFun (fun _ ↦ 1)
      (partialT (partialT G)) x t r)),
    toWeightedLineL2_coeFn_ae hm1, toWeightedLineL2_coeFn_ae hm2, toWeightedLineL2_coeFn_ae hm3,
    toWeightedLineL2_coeFn_ae hm4, toWeightedLineL2_coeFn_ae hm5, toWeightedLineL2_coeFn_ae hm6,
    toWeightedLineL2_coeFn_ae hm7]
    with x ha1 ha2 ha3 hs1 ha4 ha5 h1 h2 h3 h4 h5 h6 h7
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply, hs1, Pi.smul_apply, smul_eq_mul,
    ha4, Pi.add_apply, ha5, Pi.add_apply, h1, h2, h3, h4, h5, h6, h7]
  exact (darboux_pointwise hG x hr hrt).symm

private lemma hasDerivAt_shift_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {L : E} {s₀ : ℝ} (hd : HasDerivAt (fun τ ↦ g (s₀ + τ)) L 0) :
    HasDerivAt g L s₀ := by
  have hd' : HasDerivAt (fun τ ↦ g (s₀ + τ)) L (s₀ - s₀) := by simpa [sub_self] using hd
  have hsub : HasDerivAt (fun s : ℝ ↦ s - s₀) 1 s₀ := by
    simpa using (hasDerivAt_id s₀).sub_const s₀
  have hcomp := HasDerivAt.scomp (g₁ := fun τ ↦ g (s₀ + τ)) (h := fun s : ℝ ↦ s - s₀) s₀ hd' hsub
  simpa [Function.comp_def, add_sub_cancel] using hcomp

/-- Strong $t$-derivative of `weightedDiskAvgWeighted` in `WeightedLineL2`. -/
theorem hasDerivAt_weightedDiskAvg_t {w : ℝ × ℝ → ℂ} (hw : Continuous w)
    {H : ℝ × ℝ → ℂ} (hH : ContDiffOn ℝ (⊤ : ℕ∞) H upperHalfPlaneSet)
    {t₀ r δ M : ℝ} (hδ : 0 < δ) (hM0 : 0 ≤ M)
    (hbox : ∀ τ ∈ Icc (-δ) δ, |r| < t₀ + τ)
    (hM : ∀ τ ∈ Icc (-δ) δ, ∀ x : ℝ, ∀ ab ∈ unitOpenDisk,
      ‖H (x + r * ab.1, t₀ + τ + r * ab.2)‖ ≤ M * (1 + x ^ 2) ∧
      ‖partialX H (x + r * ab.1, t₀ + τ + r * ab.2)‖ ≤ M * (1 + x ^ 2) ∧
      ‖partialT H (x + r * ab.1, t₀ + τ + r * ab.2)‖ ≤ M * (1 + x ^ 2)) :
    HasDerivAt (fun t ↦ weightedDiskAvgWeighted w H t r)
      (weightedDiskAvgWeighted w (partialT H) t₀ r) t₀ := by
  have hd := hasDerivAt_weightedDiskAvgWeighted_dir hw hH
    (t₀ := t₀) (r₀ := r) (vt := 1) (vr := 0) (δ := δ) (M := M) hδ hM0
    (by simpa using hbox) (by simpa using hM)
  rw [show (fun ab : ℝ × ℝ ↦ w ab * (ab.1 : ℂ) * ((0 : ℝ) : ℂ)) = fun _ ↦ 0 by ext; simp,
    show (fun ab : ℝ × ℝ ↦ w ab * ((1 + 0 * ab.2 : ℝ) : ℂ)) = w by ext; simp,
    weightedDiskAvgWeighted_zero_weight, zero_add] at hd
  exact hasDerivAt_shift_zero (by simpa using hd)

/-- Strong $r$-derivative of `weightedDiskAvgWeighted` in `WeightedLineL2`. -/
theorem hasDerivAt_weightedDiskAvg_r {w : ℝ × ℝ → ℂ} (hw : Continuous w)
    {H : ℝ × ℝ → ℂ} (hH : ContDiffOn ℝ (⊤ : ℕ∞) H upperHalfPlaneSet)
    {t r₀ δ M : ℝ} (hδ : 0 < δ) (hM0 : 0 ≤ M)
    (hbox : ∀ τ ∈ Icc (-δ) δ, |r₀ + τ| < t)
    (hM : ∀ τ ∈ Icc (-δ) δ, ∀ x : ℝ, ∀ ab ∈ unitOpenDisk,
      ‖H (x + (r₀ + τ) * ab.1, t + (r₀ + τ) * ab.2)‖ ≤ M * (1 + x ^ 2) ∧
      ‖partialX H (x + (r₀ + τ) * ab.1, t + (r₀ + τ) * ab.2)‖ ≤ M * (1 + x ^ 2) ∧
      ‖partialT H (x + (r₀ + τ) * ab.1, t + (r₀ + τ) * ab.2)‖ ≤ M * (1 + x ^ 2)) :
    HasDerivAt (fun r ↦ weightedDiskAvgWeighted w H t r)
      (weightedDiskAvgWeighted (fun ab ↦ w ab * (ab.1 : ℂ)) (partialX H) t r₀ +
       weightedDiskAvgWeighted (fun ab ↦ w ab * (ab.2 : ℂ)) (partialT H) t r₀) r₀ := by
  have hd := hasDerivAt_weightedDiskAvgWeighted_dir hw hH
    (t₀ := t) (r₀ := r₀) (vt := 0) (vr := 1) (δ := δ) (M := M) hδ hM0
    (by simpa using hbox) (by simpa using hM)
  rw [show (fun ab : ℝ × ℝ ↦ w ab * (ab.1 : ℂ) * ((1 : ℝ) : ℂ)) = fun ab ↦ w ab * (ab.1 : ℂ) by
      ext; simp,
    show (fun ab : ℝ × ℝ ↦ w ab * ((0 + 1 * ab.2 : ℝ) : ℂ)) = fun ab ↦ w ab * (ab.2 : ℂ) by
      ext; simp] at hd
  exact hasDerivAt_shift_zero (by simpa using hd)

/-- Local uniform shifted derivative bounds in $r$ around $r_0 \in (0, q t]$. -/
theorem exists_box_bound_r {G : ℝ × ℝ → ℂ} {C q t r₀ : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1)
    (ht : 0 < t) (hr₀ : 0 < r₀) (hr₀q : r₀ ≤ q * t) (hbounds : HalfPlaneBounds G C) :
    ∃ δ > 0, ∃ M ≥ 0, (∀ τ ∈ Icc (-δ) δ, |r₀ + τ| < t) ∧
      ∀ τ ∈ Icc (-δ) δ, ∀ (x : ℝ) (ab : ℝ × ℝ), ab ∈ unitOpenDisk →
        ‖G (x + (r₀ + τ) * ab.1, t + (r₀ + τ) * ab.2)‖ ≤ M * (1 + x ^ 2) ∧
        ‖partialX G (x + (r₀ + τ) * ab.1, t + (r₀ + τ) * ab.2)‖ ≤ M * (1 + x ^ 2) ∧
        ‖partialT G (x + (r₀ + τ) * ab.1, t + (r₀ + τ) * ab.2)‖ ≤ M * (1 + x ^ 2) ∧
        ‖partialX (partialX G) (x + (r₀ + τ) * ab.1, t + (r₀ + τ) * ab.2)‖ ≤ M * (1 + x ^ 2) ∧
        ‖partialT (partialX G) (x + (r₀ + τ) * ab.1, t + (r₀ + τ) * ab.2)‖ ≤ M * (1 + x ^ 2) ∧
        ‖partialX (partialT G) (x + (r₀ + τ) * ab.1, t + (r₀ + τ) * ab.2)‖ ≤ M * (1 + x ^ 2) ∧
        ‖partialT (partialT G) (x + (r₀ + τ) * ab.1, t + (r₀ + τ) * ab.2)‖ ≤ M * (1 + x ^ 2) := by
  let q' : ℝ := (1 + q) / 2
  have hq'0 : 0 < q' := by dsimp [q']; linarith
  have hq'1 : q' < 1 := by dsimp [q']; linarith
  have hr₀q' : r₀ < q' * t := lt_of_le_of_lt hr₀q
    (mul_lt_mul_of_pos_right (by dsimp [q']; linarith) ht)
  let δ : ℝ := min (r₀ / 2) ((q' * t - r₀) / 2)
  let M : ℝ := max C (max (2 * C * (1 - q')⁻¹ * (1 + t) * t⁻¹)
    (2 * C * (1 - q')⁻¹ ^ 2 * (1 + t ^ 2) * (t ^ 2)⁻¹))
  have hbox : ∀ τ ∈ Icc (-δ) δ, |r₀ + τ| < t := fun τ hτ ↦ by
    have : -δ ≤ τ := hτ.1; have : δ ≤ r₀ / 2 := min_le_left _ _
    have : τ ≤ δ := hτ.2; have : δ ≤ (q' * t - r₀) / 2 := min_le_right _ _
    rw [abs_of_pos (by linarith)]; nlinarith
  refine ⟨δ, lt_min (half_pos hr₀) (half_pos (by linarith)), M, le_trans hC.le (le_max_left _ _),
    hbox, fun τ hτ x ab hab ↦ ?_⟩
  have : -δ ≤ τ := hτ.1; have : δ ≤ r₀ / 2 := min_le_left _ _
  have : τ ≤ δ := hτ.2; have : δ ≤ (q' * t - r₀) / 2 := min_le_right _ _
  exact hbounds_shifted_seven hG hC hq'0 hq'1 ht (by rw [abs_of_pos (by linarith)]; linarith)
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) hbounds hab

end DarbouxIdentity

end Papers.arxiv_2609_24614
