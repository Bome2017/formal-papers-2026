module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvan Arulandu, "Resolving the Edge of a
   Quantum Pyramid", arXiv:2606.14698 (v1), https://arxiv.org/abs/2606.14698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2606_14698.RolleCounting

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cutoff Dimension $d(\alpha)$ and Flat Regime Branch Comparison

This module formalizes the cutoff dimension $d(\alpha)$ — defined as the largest root of
$2^{1-\alpha} = d^{-\alpha}((d - 1)^\alpha + (d - 1)^{1-\alpha})$ — together with its existence,
uniqueness above $2$, regime comparison for $\min$ and $\max$, and $\alpha \to 1^-$ localization
$d(\alpha) \in (6, 7)$ from Appendix A.2 and Section 1 of `arXiv:2606.14698v1`
(*Resolving the Edge of a Quantum Pyramid* by Alvan Arulandu), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_14698.flatAsymBranch`: asymmetric branch value
  $d^{-\alpha}((d - 1)^\alpha + (d - 1)^{1-\alpha})$.
- `Papers.arxiv_2606_14698.cutoffDim`: cutoff dimension $d(\alpha)$.
- `Papers.arxiv_2606_14698.cutoffDim_gt_two`,
  `Papers.arxiv_2606_14698.flatAsymBranch_cutoffDim`,
  `Papers.arxiv_2606_14698.eq_cutoffDim_of_gt_two`: existence, root identity, and uniqueness
  above $2$.
- `Papers.arxiv_2606_14698.min_two_rpow_eq_ite`,
  `Papers.arxiv_2606_14698.max_two_rpow_eq_ite`: branch comparison across $d \le d(\alpha)$ and
  $d > d(\alpha)$ for $\alpha \in (1/2, 1)$ and $\alpha > 1$.
- `Papers.arxiv_2606_14698.exists_cutoffDim_mem_Ioo_six_seven`: localization
  $d(\alpha) \in (6, 7)$ for $\alpha < 1$ sufficiently close to $1$.

## Source correspondence

- `flat-x.tex`:
  - Unlabelled `fact` on $d(\alpha)$ (lines 25–93): `min_two_rpow_eq_ite`, `max_two_rpow_eq_ite`,
    `cutoffDim_gt_two`, `flatAsymBranch_cutoffDim`, `eq_cutoffDim_of_gt_two`
- `main.tex`:
  - Cutoff localization $d(\alpha) \in (6, 7)$ as $\alpha \to 1^-$ (line 250):
    `exists_cutoffDim_mem_Ioo_six_seven`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14698

open Filter Real Set
open scoped Topology

/-- Asymmetric branch value `d ^ (-α) * ((d - 1) ^ α + (d - 1) ^ (1 - α))` for real dimension
parameter `d` and exponent `α`. -/
def flatAsymBranch (d α : ℝ) : ℝ :=
  d ^ (-α) * ((d - 1) ^ α + (d - 1) ^ (1 - α))

/-- Unapplied definitional expansion of `flatAsymBranch`. -/
theorem flatAsymBranch_def :
    flatAsymBranch = fun d α ↦ d ^ (-α) * ((d - 1) ^ α + (d - 1) ^ (1 - α)) := by
  rfl

/-- Pointwise definitional expansion of `flatAsymBranch`. -/
theorem flatAsymBranch_eq (d α : ℝ) :
    flatAsymBranch d α = d ^ (-α) * ((d - 1) ^ α + (d - 1) ^ (1 - α)) := by
  rfl

/-- At `d = 2`, `flatAsymBranch 2 α` equals the symmetric branch `2 ^ (1 - α)`. -/
@[simp]
theorem flatAsymBranch_two (α : ℝ) : flatAsymBranch 2 α = 2 ^ (1 - α) := by
  rw [flatAsymBranch_eq]
  norm_num
  rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
  ring_nf

/-- Cutoff dimension `d(α)`, defined as the largest root in `(1, ∞)` of
`flatAsymBranch d α = 2 ^ (1 - α)`. -/
def cutoffDim (α : ℝ) : ℝ :=
  sSup {d : ℝ | 1 < d ∧ flatAsymBranch d α = 2 ^ (1 - α)}

/-- Unapplied definitional expansion of `cutoffDim`. -/
theorem cutoffDim_def :
    cutoffDim = fun α ↦ sSup {d : ℝ | 1 < d ∧ flatAsymBranch d α = 2 ^ (1 - α)} := by
  rfl

/-- Pointwise definitional expansion of `cutoffDim`. -/
theorem cutoffDim_eq (α : ℝ) :
    cutoffDim α = sSup {d : ℝ | 1 < d ∧ flatAsymBranch d α = 2 ^ (1 - α)} := by
  rfl

private def cutoffAux (α t : ℝ) : ℝ :=
  (1 + t) ^ (-α) * (1 + t ^ (2 * α - 1))

private def cutoffDerivNum (α t : ℝ) : ℝ :=
  (α - 1) * t ^ (2 * α - 1) + (2 * α - 1) * t ^ (2 * α - 2) - α

private lemma flatAsymBranch_eq_cutoffAux {d α : ℝ} (hd : 1 < d) :
    flatAsymBranch d α = cutoffAux α (d - 1)⁻¹ := by
  rw [flatAsymBranch_eq, cutoffAux]
  set t : ℝ := (d - 1)⁻¹
  have ht : 0 < t := inv_pos.2 (sub_pos.2 hd)
  have hd_eq : d = (1 + t) / t := by
    have hdm1 : d - 1 ≠ 0 := (sub_pos.2 hd).ne'
    dsimp [t]
    field_simp
    ring
  have hdm1_eq : d - 1 = t⁻¹ := (inv_inv (d - 1)).symm
  rw [hdm1_eq, hd_eq, Real.div_rpow (by linarith) ht.le, Real.inv_rpow ht.le,
    Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, ← Real.rpow_neg ht.le]
  have h1 : t ^ (-α) * t ^ (2 * α - 1) = t ^ (-(1 - α)) := by
    rw [← Real.rpow_add ht]
    congr 1; ring
  have h2 : t ^ α * t ^ (-α) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  calc
    (1 + t) ^ (-α) / t ^ (-α) * (t ^ (-α) + t ^ (-(1 - α)))
        = (1 + t) ^ (-α) / t ^ (-α) * (t ^ (-α) * (1 + t ^ (2 * α - 1))) := by
          rw [← h1]; ring
    _ = (1 + t) ^ (-α) * (t ^ α * t ^ (-α)) * (1 + t ^ (2 * α - 1)) := by
          nth_rw 1 [Real.rpow_neg ht.le]
          rw [div_inv_eq_mul]
          ring
    _ = (1 + t) ^ (-α) * (1 + t ^ (2 * α - 1)) := by rw [h2, mul_one]

private lemma cutoffAux_one (α : ℝ) : cutoffAux α 1 = 2 ^ (1 - α) := by
  rw [cutoffAux]
  norm_num
  rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
  ring_nf

private lemma hasDerivAt_cutoffAux {α t : ℝ} (ht : 0 < t) :
    HasDerivAt (cutoffAux α) ((1 + t) ^ (-α - 1) * cutoffDerivNum α t) t := by
  have h1t : (0 : ℝ) < 1 + t := by linarith
  have hd1 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (-α)) ((-α) * (1 + t) ^ (-α - 1)) t := by
    have h := ((hasDerivAt_id t).const_add 1).rpow_const (p := -α) (Or.inl h1t.ne')
    simpa using h
  have hd2 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ (2 * α - 1))
      ((2 * α - 1) * t ^ (2 * α - 2)) t := by
    have hpow := ((hasDerivAt_id t).rpow_const (p := 2 * α - 1) (Or.inl ht.ne')).const_add 1
    simpa [show (2 * α - 1) - 1 = 2 * α - 2 by ring] using hpow
  have hprod := hd1.mul hd2
  have hexp : (1 + t) ^ (-α) = (1 + t) ^ (-α - 1) * (1 + t) := by
    nth_rw 1 [show -α = (-α - 1) + 1 by ring]
    exact Real.rpow_add_one h1t.ne' _
  have hexpt : t ^ (2 * α - 1) = t ^ (2 * α - 2) * t := by
    nth_rw 1 [show 2 * α - 1 = (2 * α - 2) + 1 by ring]
    exact Real.rpow_add_one ht.ne' _
  convert hprod using 1
  · ext x; simp [cutoffAux]
  · rw [cutoffDerivNum, hexp, hexpt]
    ring

private lemma hasDerivAt_cutoffDerivNum {α t : ℝ} (ht : 0 < t) :
    HasDerivAt (cutoffDerivNum α)
      ((2 * α - 1) * (α - 1) * (t + 2) * t ^ (2 * α - 3)) t := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ (α - 1) * x ^ (2 * α - 1))
      ((α - 1) * ((2 * α - 1) * t ^ (2 * α - 2))) t := by
    have h := ((hasDerivAt_id t).rpow_const (p := 2 * α - 1) (Or.inl ht.ne')).const_mul (α - 1)
    simpa [show (2 * α - 1) - 1 = 2 * α - 2 by ring] using h
  have hd2 : HasDerivAt (fun x : ℝ ↦ (2 * α - 1) * x ^ (2 * α - 2))
      ((2 * α - 1) * ((2 * α - 2) * t ^ (2 * α - 3))) t := by
    have h := ((hasDerivAt_id t).rpow_const (p := 2 * α - 2) (Or.inl ht.ne')).const_mul (2 * α - 1)
    simpa [show (2 * α - 2) - 1 = 2 * α - 3 by ring] using h
  have hsub := (hd1.add hd2).sub_const α
  have hexp : t ^ (2 * α - 2) = t ^ (2 * α - 3) * t := by
    nth_rw 1 [show 2 * α - 2 = (2 * α - 3) + 1 by ring]
    exact Real.rpow_add_one ht.ne' _
  convert hsub using 1
  · ext x; simp [cutoffDerivNum]
  · rw [hexp]; ring

private lemma tendsto_cutoffAux_nhdsWithin_zero {α : ℝ} (hα : 1 / 2 < α) :
    Tendsto (cutoffAux α) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ ↦ (1 + t) ^ (-α)) (nhdsWithin 0 (Ioi 0))
      (𝓝 ((1 + 0) ^ (-α))) :=
    (((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by norm_num))).continuousWithinAt (s := Ioi 0)).tendsto
  have h2 : Tendsto (fun t : ℝ ↦ 1 + t ^ (2 * α - 1)) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    have hr : Tendsto (fun t : ℝ ↦ t ^ (2 * α - 1)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      have hc : ContinuousWithinAt (fun t : ℝ ↦ t ^ (2 * α - 1)) (Ioi 0) 0 :=
        (Real.continuousAt_rpow_const 0 (2 * α - 1) (Or.inr (by linarith))).continuousWithinAt
      simpa [Real.zero_rpow (by linarith : 2 * α - 1 ≠ 0)] using hc.tendsto
    simpa using tendsto_const_nhds.add hr
  have hmul := h1.mul h2
  change Tendsto (fun t : ℝ ↦ (1 + t) ^ (-α) * (1 + t ^ (2 * α - 1))) (nhdsWithin 0 (Ioi 0)) (𝓝 1)
  simpa using hmul

private lemma exists_unique_cutoff_root {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≠ 1) :
    ∃ t' ∈ Ioo (0 : ℝ) 1, cutoffAux α t' = 2 ^ (1 - α) ∧
      (∀ t ∈ Ioi (0 : ℝ),
        (α < 1 →
          (t < t' → cutoffAux α t < 2 ^ (1 - α)) ∧
          (t' < t → t < 1 → 2 ^ (1 - α) < cutoffAux α t) ∧
          (1 < t → cutoffAux α t < 2 ^ (1 - α))) ∧
        (1 < α →
          (t < t' → 2 ^ (1 - α) < cutoffAux α t) ∧
          (t' < t → t < 1 → cutoffAux α t < 2 ^ (1 - α)) ∧
          (1 < t → 2 ^ (1 - α) < cutoffAux α t))) := by
  rcases lt_or_gt_of_ne hα1 with hα_lt | hα_gt
  · have hg_anti : StrictAntiOn (cutoffDerivNum α) (Ioi 0) :=
      strictAntiOn_of_hasDerivAt_neg (convex_Ioi (0 : ℝ))
        (fun t ht ↦ hasDerivAt_cutoffDerivNum ht) fun t ht ↦ by
          rw [interior_Ioi] at ht
          have h1 : 0 < 2 * α - 1 := by linarith
          have h2 : α - 1 < 0 := by linarith
          have h3 : 0 < t + 2 := by linarith [ht.out]
          have h4 : 0 < t ^ (2 * α - 3) := Real.rpow_pos_of_pos ht _
          nlinarith [mul_neg_of_pos_of_neg h1 h2, mul_pos h3 h4]
    have hg_top : Tendsto (cutoffDerivNum α) (nhdsWithin 0 (Ioi 0)) atTop := by
      have hpow : Tendsto (fun t : ℝ ↦ t ^ (2 * α - 2)) (nhdsWithin 0 (Ioi 0)) atTop := by
        have hpos_exp : 0 < 2 - 2 * α := by linarith
        have h0 : Tendsto (fun t : ℝ ↦ t ^ (2 - 2 * α)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
          have hc : ContinuousWithinAt (fun t : ℝ ↦ t ^ (2 - 2 * α)) (Ioi 0) 0 :=
            (Real.continuousAt_rpow_const 0 (2 - 2 * α)
              (Or.inr hpos_exp.le)).continuousWithinAt
          simpa [Real.zero_rpow hpos_exp.ne'] using hc.tendsto
        have hgt : Tendsto (fun t : ℝ ↦ t ^ (2 - 2 * α)) (nhdsWithin 0 (Ioi 0))
            (nhdsWithin 0 (Ioi 0)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
            (eventually_nhdsWithin_of_forall fun t ht ↦ Real.rpow_pos_of_pos ht _)
        have hinv := Tendsto.inv_tendsto_nhdsGT_zero hgt
        refine hinv.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
        change (t ^ (2 - 2 * α))⁻¹ = t ^ (2 * α - 2)
        rw [← Real.rpow_neg (le_of_lt ht)]
        congr 1; ring
      have hlin : Tendsto (fun t : ℝ ↦ (α - 1) * t + (2 * α - 1)) (nhdsWithin 0 (Ioi 0))
          (𝓝 (2 * α - 1)) := by
        have hc : Continuous (fun t : ℝ ↦ (α - 1) * t + (2 * α - 1)) := by fun_prop
        have ht0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using ht0
      have hmul := Tendsto.atTop_mul_pos (by linarith : 0 < 2 * α - 1) hpow hlin
      refine (hmul.atTop_add (tendsto_const_nhds (x := -α))).congr'
        (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
      dsimp [cutoffDerivNum]
      have hexp : t ^ (2 * α - 1) = t ^ (2 * α - 2) * t := by
        nth_rw 1 [show 2 * α - 1 = (2 * α - 2) + 1 by ring]
        exact Real.rpow_add_one (ne_of_gt ht) _
      rw [hexp]
      ring
    obtain ⟨t₀, ht₀_oo, ht₀_pos⟩ : ∃ t₀ ∈ Ioo (0 : ℝ) 1, 0 < cutoffDerivNum α t₀ := by
      have hlt1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t < 1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
      have hev := ((hg_top.eventually_gt_atTop 0).and hlt1).and self_mem_nhdsWithin
      obtain ⟨t₀, ⟨ht₀_pos, ht₀_lt1⟩, ht₀_oi⟩ := hev.exists
      exact ⟨t₀, ⟨ht₀_oi, ht₀_lt1⟩, ht₀_pos⟩
    have hg1 : cutoffDerivNum α 1 < 0 := by
      dsimp [cutoffDerivNum]
      norm_num
      linarith
    have hg_cont : ContinuousOn (cutoffDerivNum α) (Icc t₀ 1) :=
      fun t ht ↦
        (hasDerivAt_cutoffDerivNum (ht₀_oo.1.trans_le ht.1)).continuousAt.continuousWithinAt
    obtain ⟨tStar, htStar_oo, htStar_eq⟩ :=
      intermediate_value_Ioo' ht₀_oo.2.le hg_cont ⟨hg1, ht₀_pos⟩
    have htStar_01 : tStar ∈ Ioo (0 : ℝ) 1 := ⟨ht₀_oo.1.trans htStar_oo.1, htStar_oo.2⟩
    have hf_mono : StrictMonoOn (cutoffAux α) (Ioc 0 tStar) :=
      strictMonoOn_of_hasDerivAt_pos (convex_Ioc 0 tStar)
        (fun t ht ↦ hasDerivAt_cutoffAux ht.1) fun t ht ↦ by
          rw [interior_Ioc] at ht
          have hpos_den : 0 < (1 + t) ^ (-α - 1) := Real.rpow_pos_of_pos (by linarith [ht.1]) _
          have hpos_num : 0 < cutoffDerivNum α t :=
            htStar_eq ▸ hg_anti ht.1 htStar_01.1 ht.2
          exact mul_pos hpos_den hpos_num
    have hf_anti : StrictAntiOn (cutoffAux α) (Ici tStar) :=
      strictAntiOn_of_hasDerivAt_neg (convex_Ici tStar)
        (fun t ht ↦ hasDerivAt_cutoffAux (htStar_01.1.trans_le ht))
        fun t ht ↦ by
          rw [interior_Ici] at ht
          have hpos_den : 0 < (1 + t) ^ (-α - 1) :=
            Real.rpow_pos_of_pos (by linarith [htStar_01.1.trans ht]) _
          have hneg_num : cutoffDerivNum α t < 0 :=
            htStar_eq ▸ hg_anti htStar_01.1 (htStar_01.1.trans ht) ht
          exact mul_neg_of_pos_of_neg hpos_den hneg_num
    have h2pow_gt1 : (1 : ℝ) < 2 ^ (1 - α) := Real.one_lt_rpow one_lt_two (by linarith)
    have hf_tStar_gt : 2 ^ (1 - α) < cutoffAux α tStar := by
      rw [← cutoffAux_one α]
      exact hf_anti (le_refl tStar) htStar_01.2.le htStar_01.2
    obtain ⟨t₁, ht₁_oo, ht₁_lt⟩ : ∃ t₁ ∈ Ioo (0 : ℝ) tStar, cutoffAux α t₁ < 2 ^ (1 - α) := by
      have hltS : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t < tStar :=
        nhdsWithin_le_nhds (Iio_mem_nhds htStar_01.1)
      have hev := (((tendsto_cutoffAux_nhdsWithin_zero hα).eventually
        (gt_mem_nhds h2pow_gt1)).and hltS).and self_mem_nhdsWithin
      obtain ⟨t₁, ⟨ht₁_lt, ht₁_ltStar⟩, ht₁_oi⟩ := hev.exists
      exact ⟨t₁, ⟨ht₁_oi, ht₁_ltStar⟩, ht₁_lt⟩
    have hf_cont : ContinuousOn (cutoffAux α) (Icc t₁ tStar) :=
      fun t ht ↦
        (hasDerivAt_cutoffAux (ht₁_oo.1.trans_le ht.1)).continuousAt.continuousWithinAt
    obtain ⟨t', ht'_oo, ht'_eq⟩ :=
      intermediate_value_Ioo ht₁_oo.2.le hf_cont ⟨ht₁_lt, hf_tStar_gt⟩
    have ht'_0Star : t' ∈ Ioo (0 : ℝ) tStar := ⟨ht₁_oo.1.trans ht'_oo.1, ht'_oo.2⟩
    refine ⟨t', ⟨ht'_0Star.1, ht'_0Star.2.trans htStar_01.2⟩, ht'_eq,
      fun t ht ↦ ⟨fun _ ↦ ⟨?_, ?_, ?_⟩, ?_⟩⟩
    · intro htt'
      rw [← ht'_eq]
      exact hf_mono ⟨ht, htt'.le.trans ht'_0Star.2.le⟩ ⟨ht'_0Star.1, ht'_0Star.2.le⟩ htt'
    · intro ht't ht1
      rcases le_total t tStar with htStar | htStart
      · rw [← ht'_eq]
        exact hf_mono ⟨ht'_0Star.1, ht'_0Star.2.le⟩ ⟨ht, htStar⟩ ht't
      · rw [← cutoffAux_one α]
        exact hf_anti htStart htStar_01.2.le ht1
    · intro h1t
      rw [← cutoffAux_one α]
      exact hf_anti htStar_01.2.le (htStar_01.2.le.trans h1t.le) h1t
    · intro h1α; exact absurd hα_lt (not_lt.2 h1α.le)
  · have hg_mono : StrictMonoOn (cutoffDerivNum α) (Ioi 0) :=
      strictMonoOn_of_hasDerivAt_pos (convex_Ioi (0 : ℝ))
        (fun t ht ↦ hasDerivAt_cutoffDerivNum ht) fun t ht ↦ by
          rw [interior_Ioi] at ht
          have h1 : 0 < 2 * α - 1 := by linarith
          have h2 : 0 < α - 1 := by linarith
          have h3 : 0 < t + 2 := by linarith [ht.out]
          have h4 : 0 < t ^ (2 * α - 3) := Real.rpow_pos_of_pos ht _
          positivity
    have hg_zero : Tendsto (cutoffDerivNum α) (nhdsWithin 0 (Ioi 0)) (𝓝 (-α)) := by
      have h1 : Tendsto (fun t : ℝ ↦ t ^ (2 * α - 1)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
        have hc : ContinuousWithinAt (fun t : ℝ ↦ t ^ (2 * α - 1)) (Ioi 0) 0 :=
          (Real.continuousAt_rpow_const 0 (2 * α - 1) (Or.inr (by linarith))).continuousWithinAt
        simpa [Real.zero_rpow (by linarith : 2 * α - 1 ≠ 0)] using hc.tendsto
      have h2 : Tendsto (fun t : ℝ ↦ t ^ (2 * α - 2)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
        have hc : ContinuousWithinAt (fun t : ℝ ↦ t ^ (2 * α - 2)) (Ioi 0) 0 :=
          (Real.continuousAt_rpow_const 0 (2 * α - 2) (Or.inr (by linarith))).continuousWithinAt
        simpa [Real.zero_rpow (by linarith : 2 * α - 2 ≠ 0)] using hc.tendsto
      have hcomb :=
        (((tendsto_const_nhds (x := α - 1)).mul h1).add
          ((tendsto_const_nhds (x := 2 * α - 1)).mul h2)).sub (tendsto_const_nhds (x := α))
      change Tendsto
        (fun x : ℝ ↦ (α - 1) * x ^ (2 * α - 1) + (2 * α - 1) * x ^ (2 * α - 2) - α)
        (nhdsWithin 0 (Ioi 0)) (𝓝 (-α))
      simpa using hcomb
    obtain ⟨t₀, ht₀_oo, ht₀_neg⟩ : ∃ t₀ ∈ Ioo (0 : ℝ) 1, cutoffDerivNum α t₀ < 0 := by
      have hlt1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t < 1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
      have hev := (((hg_zero.eventually
        (gt_mem_nhds (by linarith : -α < 0))).and hlt1)).and self_mem_nhdsWithin
      obtain ⟨t₀, ⟨ht₀_neg, ht₀_lt1⟩, ht₀_oi⟩ := hev.exists
      exact ⟨t₀, ⟨ht₀_oi, ht₀_lt1⟩, ht₀_neg⟩
    have hg1 : 0 < cutoffDerivNum α 1 := by
      dsimp [cutoffDerivNum]
      norm_num
      linarith
    have hg_cont : ContinuousOn (cutoffDerivNum α) (Icc t₀ 1) :=
      fun t ht ↦
        (hasDerivAt_cutoffDerivNum (ht₀_oo.1.trans_le ht.1)).continuousAt.continuousWithinAt
    obtain ⟨tStar, htStar_oo, htStar_eq⟩ :=
      intermediate_value_Ioo ht₀_oo.2.le hg_cont ⟨ht₀_neg, hg1⟩
    have htStar_01 : tStar ∈ Ioo (0 : ℝ) 1 := ⟨ht₀_oo.1.trans htStar_oo.1, htStar_oo.2⟩
    have hf_anti : StrictAntiOn (cutoffAux α) (Ioc 0 tStar) :=
      strictAntiOn_of_hasDerivAt_neg (convex_Ioc 0 tStar)
        (fun t ht ↦ hasDerivAt_cutoffAux ht.1) fun t ht ↦ by
          rw [interior_Ioc] at ht
          have hpos_den : 0 < (1 + t) ^ (-α - 1) := Real.rpow_pos_of_pos (by linarith [ht.1]) _
          have hneg_num : cutoffDerivNum α t < 0 :=
            htStar_eq ▸ hg_mono ht.1 htStar_01.1 ht.2
          exact mul_neg_of_pos_of_neg hpos_den hneg_num
    have hf_mono : StrictMonoOn (cutoffAux α) (Ici tStar) :=
      strictMonoOn_of_hasDerivAt_pos (convex_Ici tStar)
        (fun t ht ↦ hasDerivAt_cutoffAux (htStar_01.1.trans_le ht))
        fun t ht ↦ by
          rw [interior_Ici] at ht
          have hpos_den : 0 < (1 + t) ^ (-α - 1) :=
            Real.rpow_pos_of_pos (by linarith [htStar_01.1.trans ht]) _
          have hpos_num : 0 < cutoffDerivNum α t :=
            htStar_eq ▸ hg_mono htStar_01.1 (htStar_01.1.trans ht) ht
          exact mul_pos hpos_den hpos_num
    have h2pow_lt1 : 2 ^ (1 - α) < (1 : ℝ) :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hf_tStar_lt : cutoffAux α tStar < 2 ^ (1 - α) := by
      rw [← cutoffAux_one α]
      exact hf_mono (le_refl tStar) htStar_01.2.le htStar_01.2
    obtain ⟨t₁, ht₁_oo, ht₁_gt⟩ : ∃ t₁ ∈ Ioo (0 : ℝ) tStar, 2 ^ (1 - α) < cutoffAux α t₁ := by
      have hltS : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t < tStar :=
        nhdsWithin_le_nhds (Iio_mem_nhds htStar_01.1)
      have hev := (((tendsto_cutoffAux_nhdsWithin_zero hα).eventually
        (lt_mem_nhds h2pow_lt1)).and hltS).and self_mem_nhdsWithin
      obtain ⟨t₁, ⟨ht₁_gt, ht₁_ltStar⟩, ht₁_oi⟩ := hev.exists
      exact ⟨t₁, ⟨ht₁_oi, ht₁_ltStar⟩, ht₁_gt⟩
    have hf_cont : ContinuousOn (cutoffAux α) (Icc t₁ tStar) :=
      fun t ht ↦
        (hasDerivAt_cutoffAux (ht₁_oo.1.trans_le ht.1)).continuousAt.continuousWithinAt
    obtain ⟨t', ht'_oo, ht'_eq⟩ :=
      intermediate_value_Ioo' ht₁_oo.2.le hf_cont ⟨hf_tStar_lt, ht₁_gt⟩
    have ht'_0Star : t' ∈ Ioo (0 : ℝ) tStar := ⟨ht₁_oo.1.trans ht'_oo.1, ht'_oo.2⟩
    refine ⟨t', ⟨ht'_0Star.1, ht'_0Star.2.trans htStar_01.2⟩, ht'_eq,
      fun t ht ↦ ⟨?_, fun _ ↦ ⟨?_, ?_, ?_⟩⟩⟩
    · intro hα1; exact absurd hα_gt (not_lt.2 hα1.le)
    · intro htt'
      rw [← ht'_eq]
      exact hf_anti ⟨ht, htt'.le.trans ht'_0Star.2.le⟩ ⟨ht'_0Star.1, ht'_0Star.2.le⟩ htt'
    · intro ht't ht1
      rcases le_total t tStar with htStar | htStart
      · rw [← ht'_eq]
        exact hf_anti ⟨ht'_0Star.1, ht'_0Star.2.le⟩ ⟨ht, htStar⟩ ht't
      · rw [← cutoffAux_one α]
        exact hf_mono htStart htStar_01.2.le ht1
    · intro h1t
      rw [← cutoffAux_one α]
      exact hf_mono htStar_01.2.le (htStar_01.2.le.trans h1t.le) h1t

private lemma cutoffAux_anti_of_le_half {α : ℝ} (hα0 : 0 < α) (hα12 : α ≤ 1 / 2) :
    StrictAntiOn (cutoffAux α) (Ioi 0) :=
  strictAntiOn_of_hasDerivAt_neg (convex_Ioi (0 : ℝ))
    (fun t ht ↦ hasDerivAt_cutoffAux ht) fun t ht ↦ by
      rw [interior_Ioi] at ht
      have hden : 0 < (1 + t) ^ (-α - 1) := Real.rpow_pos_of_pos (by linarith [ht.out]) _
      have hnum : cutoffDerivNum α t < 0 := by
        dsimp [cutoffDerivNum]
        have hp1 : 0 < t ^ (2 * α - 1) := Real.rpow_pos_of_pos ht _
        have hp2 : 0 < t ^ (2 * α - 2) := Real.rpow_pos_of_pos ht _
        have h1 : (α - 1) * t ^ (2 * α - 1) < 0 := mul_neg_of_neg_of_pos (by linarith) hp1
        have h2 : (2 * α - 1) * t ^ (2 * α - 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) hp2.le
        linarith
      exact mul_neg_of_pos_of_neg hden hnum

/-- For `α ∈ (0, 1/2]`, `cutoffDim α = 2`. -/
theorem cutoffDim_eq_two_of_le_half {α : ℝ} (hα0 : 0 < α) (hα12 : α ≤ 1 / 2) :
    cutoffDim α = 2 := by
  have hanti := cutoffAux_anti_of_le_half hα0 hα12
  have hset : {d : ℝ | 1 < d ∧ flatAsymBranch d α = 2 ^ (1 - α)} = {2} := by
    ext d
    simp only [Set.mem_singleton_iff]
    change (1 < d ∧ flatAsymBranch d α = 2 ^ (1 - α)) ↔ d = 2
    constructor
    · rintro ⟨hd1, heq⟩
      rw [flatAsymBranch_eq_cutoffAux hd1, ← cutoffAux_one α] at heq
      have hinv : (d - 1)⁻¹ = 1 := hanti.injOn (inv_pos.2 (sub_pos.2 hd1)) one_pos heq
      have hdm1 : d - 1 = 1 := inv_inj.1 (by simpa using hinv)
      linarith
    · rintro rfl
      exact ⟨by norm_num, flatAsymBranch_two α⟩
  rw [cutoffDim_eq, hset, csSup_singleton]

/-- For `α ∈ (1/2, 1) ∪ (1, ∞)`, the cutoff dimension satisfies `2 < cutoffDim α`. -/
theorem cutoffDim_gt_two {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≠ 1) : 2 < cutoffDim α := by
  obtain ⟨t', ht', ht'_eq, hcases⟩ := exists_unique_cutoff_root hα hα1
  let dStar : ℝ := 1 + t'⁻¹
  have hdStar_gt2 : 2 < dStar := by
    have h1 : 1 < t'⁻¹ := one_lt_inv₀ ht'.1 |>.2 ht'.2
    linarith
  have hdStar_inv : (dStar - 1)⁻¹ = t' := by
    dsimp [dStar]
    rw [add_sub_cancel_left, inv_inv]
  have hdStar_eq : flatAsymBranch dStar α = 2 ^ (1 - α) := by
    rw [flatAsymBranch_eq_cutoffAux (by linarith : 1 < dStar), hdStar_inv, ht'_eq]
  have hmem : dStar ∈ {d : ℝ | 1 < d ∧ flatAsymBranch d α = 2 ^ (1 - α)} :=
    ⟨by linarith, hdStar_eq⟩
  have hbdd : BddAbove {d : ℝ | 1 < d ∧ flatAsymBranch d α = 2 ^ (1 - α)} := by
    refine ⟨dStar, fun d ⟨hd1, hdeq⟩ ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hinv_lt : (d - 1)⁻¹ < t' := by
      rw [← hdStar_inv]
      exact inv_strictAnti₀ (by linarith) (sub_lt_sub_right hlt 1)
    have hinv_pos : 0 < (d - 1)⁻¹ := inv_pos.2 (sub_pos.2 hd1)
    rw [flatAsymBranch_eq_cutoffAux hd1] at hdeq
    rcases lt_or_gt_of_ne hα1 with h1 | h1
    · exact ((hcases (d - 1)⁻¹ hinv_pos).1 h1).1 hinv_lt |>.ne hdeq
    · exact ((hcases (d - 1)⁻¹ hinv_pos).2 h1).1 hinv_lt |>.ne.symm hdeq
  exact hdStar_gt2.trans_le (le_csSup hbdd hmem)

/-- For all `α ∈ (0, 1) ∪ (1, ∞)`, `2 ≤ cutoffDim α`. -/
theorem two_le_cutoffDim {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) : 2 ≤ cutoffDim α := by
  rcases le_or_gt α (1 / 2) with hle | hgt
  · rw [cutoffDim_eq_two_of_le_half hα0 hle]
  · exact (cutoffDim_gt_two hgt hα1).le

/-- The asymmetric branch equals `2 ^ (1 - α)` at the cutoff dimension `d = cutoffDim α`. -/
theorem flatAsymBranch_cutoffDim {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    flatAsymBranch (cutoffDim α) α = 2 ^ (1 - α) := by
  rcases le_or_gt α (1 / 2) with hle | hgt
  · rw [cutoffDim_eq_two_of_le_half hα0 hle, flatAsymBranch_two]
  · obtain ⟨t', ht', ht'_eq, hcases⟩ := exists_unique_cutoff_root hgt hα1
    let dStar : ℝ := 1 + t'⁻¹
    have hdStar_gt2 : 2 < dStar := by
      have h1 : 1 < t'⁻¹ := one_lt_inv₀ ht'.1 |>.2 ht'.2
      linarith
    have hdStar_inv : (dStar - 1)⁻¹ = t' := by
      dsimp [dStar]; rw [add_sub_cancel_left, inv_inv]
    have hdStar_eq : flatAsymBranch dStar α = 2 ^ (1 - α) := by
      rw [flatAsymBranch_eq_cutoffAux (by linarith : 1 < dStar), hdStar_inv, ht'_eq]
    have hmem : dStar ∈ {d : ℝ | 1 < d ∧ flatAsymBranch d α = 2 ^ (1 - α)} :=
      ⟨by linarith, hdStar_eq⟩
    have hbdd : BddAbove {d : ℝ | 1 < d ∧ flatAsymBranch d α = 2 ^ (1 - α)} := by
      refine ⟨dStar, fun d ⟨hd1, hdeq⟩ ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hinv_lt : (d - 1)⁻¹ < t' := by
        rw [← hdStar_inv]
        exact inv_strictAnti₀ (by linarith) (sub_lt_sub_right hlt 1)
      have hinv_pos : 0 < (d - 1)⁻¹ := inv_pos.2 (sub_pos.2 hd1)
      rw [flatAsymBranch_eq_cutoffAux hd1] at hdeq
      rcases lt_or_gt_of_ne hα1 with h1 | h1
      · exact ((hcases (d - 1)⁻¹ hinv_pos).1 h1).1 hinv_lt |>.ne hdeq
      · exact ((hcases (d - 1)⁻¹ hinv_pos).2 h1).1 hinv_lt |>.ne.symm hdeq
    have hsup_eq : cutoffDim α = dStar :=
      le_antisymm (csSup_le ⟨dStar, hmem⟩ fun d ⟨hd1, hdeq⟩ ↦ by
        by_contra hlt
        push Not at hlt
        have hinv_lt : (d - 1)⁻¹ < t' := by
          rw [← hdStar_inv]
          exact inv_strictAnti₀ (by linarith) (sub_lt_sub_right hlt 1)
        have hinv_pos : 0 < (d - 1)⁻¹ := inv_pos.2 (sub_pos.2 hd1)
        rw [flatAsymBranch_eq_cutoffAux hd1] at hdeq
        rcases lt_or_gt_of_ne hα1 with h1 | h1
        · exact ((hcases (d - 1)⁻¹ hinv_pos).1 h1).1 hinv_lt |>.ne hdeq
        · exact ((hcases (d - 1)⁻¹ hinv_pos).2 h1).1 hinv_lt |>.ne.symm hdeq)
        (le_csSup hbdd hmem)
    rw [hsup_eq, hdStar_eq]

/-- Uniqueness of the root above `2`: any `d > 2` solving `flatAsymBranch d α = 2 ^ (1 - α)`
equals `cutoffDim α`. -/
theorem eq_cutoffDim_of_gt_two {α d : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hd : 2 < d)
    (heq : flatAsymBranch d α = 2 ^ (1 - α)) : d = cutoffDim α := by
  rcases le_or_gt α (1 / 2) with hle | hgt
  · have hanti := cutoffAux_anti_of_le_half hα0 hle
    rw [flatAsymBranch_eq_cutoffAux (by linarith), ← cutoffAux_one α] at heq
    have hinv : (d - 1)⁻¹ = 1 := hanti.injOn (inv_pos.2 (by linarith)) one_pos heq
    have hdm1 : d - 1 = 1 := inv_inj.1 (by simpa using hinv)
    linarith
  · obtain ⟨t', ht', ht'_eq, hcases⟩ := exists_unique_cutoff_root hgt hα1
    have hd_cut := flatAsymBranch_cutoffDim hα0 hα1
    have hcut_gt2 := cutoffDim_gt_two hgt hα1
    rw [flatAsymBranch_eq_cutoffAux (by linarith)] at heq hd_cut
    have hinv_d : (d - 1)⁻¹ = t' := by
      have hpos : 0 < (d - 1)⁻¹ := inv_pos.2 (by linarith)
      have hlt1 : (d - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      rcases lt_trichotomy (d - 1)⁻¹ t' with hlt | heq' | hgt'
      · rcases lt_or_gt_of_ne hα1 with h1 | h1
        · exact False.elim (((hcases _ hpos).1 h1).1 hlt |>.ne heq)
        · exact False.elim (((hcases _ hpos).2 h1).1 hlt |>.ne.symm heq)
      · exact heq'
      · rcases lt_or_gt_of_ne hα1 with h1 | h1
        · exact False.elim (((hcases _ hpos).1 h1).2.1 hgt' hlt1 |>.ne.symm heq)
        · exact False.elim (((hcases _ hpos).2 h1).2.1 hgt' hlt1 |>.ne heq)
    have hinv_cut : (cutoffDim α - 1)⁻¹ = t' := by
      have hpos : 0 < (cutoffDim α - 1)⁻¹ := inv_pos.2 (by linarith)
      have hlt1 : (cutoffDim α - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      rcases lt_trichotomy (cutoffDim α - 1)⁻¹ t' with hlt | heq' | hgt'
      · rcases lt_or_gt_of_ne hα1 with h1 | h1
        · exact False.elim (((hcases _ hpos).1 h1).1 hlt |>.ne hd_cut)
        · exact False.elim (((hcases _ hpos).2 h1).1 hlt |>.ne.symm hd_cut)
      · exact heq'
      · rcases lt_or_gt_of_ne hα1 with h1 | h1
        · exact False.elim (((hcases _ hpos).1 h1).2.1 hgt' hlt1 |>.ne.symm hd_cut)
        · exact False.elim (((hcases _ hpos).2 h1).2.1 hgt' hlt1 |>.ne hd_cut)
    have hdm1 : d - 1 = cutoffDim α - 1 := inv_inj.1 (hinv_d.trans hinv_cut.symm)
    linarith

/-- Strict branch comparison trichotomy for `flatAsymBranch d α` versus `2 ^ (1 - α)` for
`1 / 2 < α` and `α ≠ 1`. -/
theorem flatAsymBranch_trichotomy {α d : ℝ} (hα : 1 / 2 < α) (hα1 : α ≠ 1) :
    (d = 2 → flatAsymBranch d α = 2 ^ (1 - α)) ∧
    (2 < d → d < cutoffDim α →
      (α < 1 → 2 ^ (1 - α) < flatAsymBranch d α) ∧
      (1 < α → flatAsymBranch d α < 2 ^ (1 - α))) ∧
    (d = cutoffDim α → flatAsymBranch d α = 2 ^ (1 - α)) ∧
    (cutoffDim α < d →
      (α < 1 → flatAsymBranch d α < 2 ^ (1 - α)) ∧
      (1 < α → 2 ^ (1 - α) < flatAsymBranch d α)) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨t', ht', ht'_eq, hcases⟩ := exists_unique_cutoff_root hα hα1
  have hcut_gt2 := cutoffDim_gt_two hα hα1
  have ht'_inv : t' = (cutoffDim α - 1)⁻¹ := by
    have hcut_eq := flatAsymBranch_cutoffDim hα0 hα1
    rw [flatAsymBranch_eq_cutoffAux (by linarith)] at hcut_eq
    have hpos : 0 < (cutoffDim α - 1)⁻¹ := inv_pos.2 (by linarith)
    have hlt1 : (cutoffDim α - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    rcases lt_trichotomy (cutoffDim α - 1)⁻¹ t' with h1 | heq | h1
    · rcases lt_or_gt_of_ne hα1 with hα' | hα'
      · exact False.elim (((hcases _ hpos).1 hα').1 h1 |>.ne hcut_eq)
      · exact False.elim (((hcases _ hpos).2 hα').1 h1 |>.ne.symm hcut_eq)
    · exact heq.symm
    · rcases lt_or_gt_of_ne hα1 with hα' | hα'
      · exact False.elim (((hcases _ hpos).1 hα').2.1 h1 hlt1 |>.ne.symm hcut_eq)
      · exact False.elim (((hcases _ hpos).2 hα').2.1 h1 hlt1 |>.ne hcut_eq)
  refine ⟨fun h2 ↦ h2 ▸ flatAsymBranch_two α, fun hd2 hd_cut ↦ ?_,
    fun hcut ↦ hcut ▸ flatAsymBranch_cutoffDim hα0 hα1, fun hcut_d ↦ ?_⟩
  · have hinv_gt : t' < (d - 1)⁻¹ := by
      rw [ht'_inv]
      exact inv_strictAnti₀ (by linarith) (sub_lt_sub_right hd_cut 1)
    have hinv_lt1 : (d - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hinv_pos : 0 < (d - 1)⁻¹ := inv_pos.2 (by linarith)
    rw [flatAsymBranch_eq_cutoffAux (by linarith)]
    exact ⟨fun h1 ↦ ((hcases _ hinv_pos).1 h1).2.1 hinv_gt hinv_lt1,
      fun h1 ↦ ((hcases _ hinv_pos).2 h1).2.1 hinv_gt hinv_lt1⟩
  · have hd1 : 1 < d := by linarith
    have hinv_pos : 0 < (d - 1)⁻¹ := inv_pos.2 (sub_pos.2 hd1)
    have hinv_lt : (d - 1)⁻¹ < t' := by
      rw [ht'_inv]
      exact inv_strictAnti₀ (by linarith) (sub_lt_sub_right hcut_d 1)
    rw [flatAsymBranch_eq_cutoffAux hd1]
    exact ⟨fun h1 ↦ ((hcases _ hinv_pos).1 h1).1 hinv_lt,
      fun h1 ↦ ((hcases _ hinv_pos).2 h1).1 hinv_lt⟩

/-- For `α ∈ (0, 1/2]` and `2 ≤ d`, `2 ^ (1 - α) ≤ flatAsymBranch d α` (with strict inequality
for `2 < d`). -/
theorem two_rpow_le_flatAsymBranch_of_le_half {α d : ℝ} (hα0 : 0 < α) (hα12 : α ≤ 1 / 2)
    (hd : 2 ≤ d) : 2 ^ (1 - α) ≤ flatAsymBranch d α := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp
  · have hanti := cutoffAux_anti_of_le_half hα0 hα12
    rw [flatAsymBranch_eq_cutoffAux (by linarith), ← cutoffAux_one α]
    exact (hanti (inv_pos.2 (by linarith)) one_pos (inv_lt_one_of_one_lt₀ (by linarith))).le

/-- For `α ∈ (1/2, 1)` and `d ≥ 2`, `min (2 ^ (1 - α)) (flatAsymBranch d α)` equals `2 ^ (1 - α)`
if `d ≤ cutoffDim α` and `flatAsymBranch d α` otherwise. -/
theorem min_two_rpow_eq_ite {α d : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) (hd : 2 ≤ d) :
    min (2 ^ (1 - α)) (flatAsymBranch d α) =
      if d ≤ cutoffDim α then 2 ^ (1 - α) else flatAsymBranch d α := by
  have htri := flatAsymBranch_trichotomy (d := d) hα hα1.ne
  split_ifs with hdc
  · rcases eq_or_lt_of_le hd with rfl | hd2
    · simp
    · rcases eq_or_lt_of_le hdc with rfl | hd_cut
      · rw [htri.2.2.1 rfl, min_self]
      · exact min_eq_left ((htri.2.1 hd2 hd_cut).1 hα1).le
  · push Not at hdc
    exact min_eq_right ((htri.2.2.2 hdc).1 hα1).le

/-- For `α > 1` and `d ≥ 2`, `max (2 ^ (1 - α)) (flatAsymBranch d α)` equals `2 ^ (1 - α)` if
`d ≤ cutoffDim α` and `flatAsymBranch d α` otherwise. -/
theorem max_two_rpow_eq_ite {α d : ℝ} (hα1 : 1 < α) (hd : 2 ≤ d) :
    max (2 ^ (1 - α)) (flatAsymBranch d α) =
      if d ≤ cutoffDim α then 2 ^ (1 - α) else flatAsymBranch d α := by
  have hα : 1 / 2 < α := by linarith
  have htri := flatAsymBranch_trichotomy (d := d) hα hα1.ne'
  split_ifs with hdc
  · rcases eq_or_lt_of_le hd with rfl | hd2
    · simp
    · rcases eq_or_lt_of_le hdc with rfl | hd_cut
      · rw [htri.2.2.1 rfl, max_self]
      · exact max_eq_left ((htri.2.1 hd2 hd_cut).2 hα1).le
  · push Not at hdc
    exact max_eq_right ((htri.2.2.2 hdc).2 hα1).le

private lemma hasDerivAt_flatAsymBranch_sub_two_rpow {d : ℝ} (hd : 1 < d) :
    HasDerivAt (fun α : ℝ ↦ flatAsymBranch d α - 2 ^ (1 - α))
      (-Real.log d + ((d - 1) * Real.log (d - 1) - Real.log (d - 1)) / d + Real.log 2) 1 := by
  have hd0 : 0 < d := by linarith
  have hdm0 : 0 < d - 1 := by linarith
  have h1 : HasDerivAt (fun α : ℝ ↦ d ^ (-α)) (-Real.log d / d) 1 := by
    have hfun : (fun α : ℝ ↦ d ^ (-α)) = fun α : ℝ ↦ Real.exp ((-Real.log d) * α) := by
      ext α; rw [Real.rpow_def_of_pos hd0]; ring_nf
    rw [hfun]
    have hd_exp := ((hasDerivAt_id (1 : ℝ)).const_mul (-Real.log d)).exp
    convert hd_exp using 1
    · ext x; simp
    · simp [Real.exp_neg, Real.exp_log hd0]
      ring
  have h2 : HasDerivAt (fun α : ℝ ↦ (d - 1) ^ α) ((d - 1) * Real.log (d - 1)) 1 := by
    have hfun : (fun α : ℝ ↦ (d - 1) ^ α) = fun α : ℝ ↦ Real.exp (Real.log (d - 1) * α) := by
      ext α; rw [Real.rpow_def_of_pos hdm0]
    rw [hfun]
    have hd_exp := ((hasDerivAt_id (1 : ℝ)).const_mul (Real.log (d - 1))).exp
    convert hd_exp using 1
    · ext x; simp
    · simp [Real.exp_log hdm0]
  have h3 : HasDerivAt (fun α : ℝ ↦ (d - 1) ^ (1 - α)) (-Real.log (d - 1)) 1 := by
    have hfun : (fun α : ℝ ↦ (d - 1) ^ (1 - α)) =
        fun α : ℝ ↦ (d - 1) * Real.exp ((-Real.log (d - 1)) * α) := by
      ext α
      rw [Real.rpow_def_of_pos hdm0, mul_sub, mul_one, Real.exp_sub, Real.exp_log hdm0,
        neg_mul, Real.exp_neg]
      ring
    rw [hfun]
    have hd_exp :=
      (((hasDerivAt_id (1 : ℝ)).const_mul (-Real.log (d - 1))).exp).const_mul (d - 1)
    convert hd_exp using 1
    · ext x; simp
    · simp [Real.exp_neg, Real.exp_log hdm0]
      have hdm_ne : d - 1 ≠ 0 := hdm0.ne'
      field_simp [hdm_ne]
  have h4 : HasDerivAt (fun α : ℝ ↦ (2 : ℝ) ^ (1 - α)) (-Real.log 2) 1 := by
    have hfun : (fun α : ℝ ↦ (2 : ℝ) ^ (1 - α)) =
        fun α : ℝ ↦ 2 * Real.exp ((-Real.log 2) * α) := by
      ext α
      rw [Real.rpow_def_of_pos zero_lt_two, mul_sub, mul_one, Real.exp_sub,
        Real.exp_log zero_lt_two, neg_mul, Real.exp_neg]
      ring
    rw [hfun]
    have hd_exp := (((hasDerivAt_id (1 : ℝ)).const_mul (-Real.log 2)).exp).const_mul 2
    convert hd_exp using 1
    · ext x; simp
    · simp [Real.exp_neg, Real.exp_log zero_lt_two]
  have hprod := (h1.mul (h2.add h3)).sub h4
  convert hprod using 1
  · ext α; simp [flatAsymBranch_eq]
  · simp only [Pi.add_apply, sub_self, Real.rpow_zero, Real.rpow_one, Real.rpow_neg_one]
    have hd_ne : d ≠ 0 := hd0.ne'
    field_simp [hd_ne]
    ring

/-- Cutoff localization: for `α < 1` sufficiently close to `1`, `cutoffDim α ∈ Ioo 6 7`. -/
theorem exists_cutoffDim_mem_Ioo_six_seven :
    ∃ δ ∈ Ioo (1 / 2 : ℝ) 1, ∀ α ∈ Ioo δ 1, cutoffDim α ∈ Ioo 6 7 := by
  let F : ℝ → ℝ → ℝ := fun d α ↦ flatAsymBranch d α - 2 ^ (1 - α)
  have hF1 : ∀ d : ℝ, 1 < d → F d 1 = 0 := fun d hd ↦ by
    dsimp [F]
    rw [flatAsymBranch_eq, sub_self, Real.rpow_zero, Real.rpow_one, Real.rpow_neg_one]
    have hd_ne : d ≠ 0 := by linarith
    field_simp [hd_ne]
    ring
  have hd6 : HasDerivAt (F 6)
      (-Real.log 6 + ((6 - 1) * Real.log (6 - 1) - Real.log (6 - 1)) / 6 + Real.log 2) 1 :=
    hasDerivAt_flatAsymBranch_sub_two_rpow (by norm_num)
  have hd6_neg : -Real.log 6 + ((6 - 1) * Real.log (6 - 1) - Real.log (6 - 1)) / 6 +
      Real.log 2 < 0 := by
    have hlog_eq : 3 * (-Real.log 6 + ((6 - 1) * Real.log (6 - 1) - Real.log (6 - 1)) / 6 +
        Real.log 2) = Real.log (200 / 216) := by
      rw [show (200 : ℝ) / 216 = 2 ^ 3 * 5 ^ 2 / 6 ^ 3 by norm_num,
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      norm_num
      ring
    have hlog_neg : Real.log (200 / 216) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  have hd7 : HasDerivAt (F 7)
      (-Real.log 7 + ((7 - 1) * Real.log (7 - 1) - Real.log (7 - 1)) / 7 + Real.log 2) 1 :=
    hasDerivAt_flatAsymBranch_sub_two_rpow (by norm_num)
  have hd7_pos : 0 < -Real.log 7 + ((7 - 1) * Real.log (7 - 1) - Real.log (7 - 1)) / 7 +
      Real.log 2 := by
    have hlog_eq : 7 * (-Real.log 7 + ((7 - 1) * Real.log (7 - 1) - Real.log (7 - 1)) / 7 +
        Real.log 2) = Real.log (995328 / 823543) := by
      rw [show (995328 : ℝ) / 823543 = 2 ^ 7 * 6 ^ 5 / 7 ^ 7 by norm_num,
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      norm_num
      ring
    have hlog_pos : 0 < Real.log (995328 / 823543) := Real.log_pos (by norm_num)
    linarith
  have hslope6 : Tendsto (fun α : ℝ ↦ (F 6 α - F 6 1) / (α - 1))
      (nhdsWithin 1 (Iio 1))
      (𝓝 (-Real.log 6 + ((6 - 1) * Real.log (6 - 1) - Real.log (6 - 1)) / 6 + Real.log 2)) := by
    have hs := (hasDerivAt_iff_tendsto_slope.1 hd6).mono_left
      (nhdsWithin_mono 1 fun _ (hx : _ ∈ Iio (1 : ℝ)) ↦ ne_of_lt hx)
    refine hs.congr fun α ↦ ?_
    simp [slope_def_field]
  have hslope7 : Tendsto (fun α : ℝ ↦ (F 7 α - F 7 1) / (α - 1))
      (nhdsWithin 1 (Iio 1))
      (𝓝 (-Real.log 7 + ((7 - 1) * Real.log (7 - 1) - Real.log (7 - 1)) / 7 + Real.log 2)) := by
    have hs := (hasDerivAt_iff_tendsto_slope.1 hd7).mono_left
      (nhdsWithin_mono 1 fun _ (hx : _ ∈ Iio (1 : ℝ)) ↦ ne_of_lt hx)
    refine hs.congr fun α ↦ ?_
    simp [slope_def_field]
  have hgt_half : ∀ᶠ α : ℝ in nhdsWithin 1 (Iio 1), 1 / 2 < α :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hev : ∀ᶠ α : ℝ in nhdsWithin 1 (Iio 1),
      1 / 2 < α ∧ (F 6 α - F 6 1) / (α - 1) < 0 ∧ 0 < (F 7 α - F 7 1) / (α - 1) :=
    hgt_half.and
      ((hslope6.eventually (gt_mem_nhds hd6_neg)).and
        (hslope7.eventually (lt_mem_nhds hd7_pos)))
  obtain ⟨a, b, hab1, hab_prop⟩ :=
    mem_nhds_iff_exists_Ioo_subset.1 (eventually_nhdsWithin_iff.1 hev)
  let δ : ℝ := max (3 / 4) a
  have hδ_gt : 1 / 2 < δ :=
    (by norm_num : (1 / 2 : ℝ) < 3 / 4).trans_le (le_max_left _ _)
  have hδ_lt : δ < 1 := max_lt (by norm_num) hab1.1
  refine ⟨δ, ⟨hδ_gt, hδ_lt⟩, fun α hα ↦ ?_⟩
  obtain ⟨hα_half, hs6, hs7⟩ :=
    hab_prop ⟨(le_max_right _ _).trans_lt hα.1, hα.2.trans hab1.2⟩ hα.2
  have hα_neg : α - 1 < 0 := sub_neg.2 hα.2
  have hF6_pos : 0 < F 6 α := by
    rw [hF1 6 (by norm_num), sub_zero, div_neg_iff] at hs6
    rcases hs6 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith
  have hF7_neg : F 7 α < 0 := by
    rw [hF1 7 (by norm_num), sub_zero, div_pos_iff] at hs7
    rcases hs7 with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · exact h1
  have h6_gt : 2 ^ (1 - α) < flatAsymBranch 6 α := by
    dsimp [F] at hF6_pos; linarith
  have h7_lt : flatAsymBranch 7 α < 2 ^ (1 - α) := by
    dsimp [F] at hF7_neg; linarith
  have h6_cut : 6 < cutoffDim α := by
    by_contra hle
    push Not at hle
    have htri6 := flatAsymBranch_trichotomy (d := 6) hα_half hα.2.ne
    rcases eq_or_lt_of_le hle with heq | hlt
    · linarith [htri6.2.2.1 heq.symm]
    · linarith [(htri6.2.2.2 hlt).1 hα.2]
  have hcut_7 : cutoffDim α < 7 := by
    by_contra hle
    push Not at hle
    have htri7 := flatAsymBranch_trichotomy (d := 7) hα_half hα.2.ne
    rcases eq_or_lt_of_le hle with heq | hlt
    · linarith [htri7.2.2.1 heq]
    · linarith [(htri7.2.1 (by norm_num) hlt).1 hα.2]
  exact ⟨h6_cut, hcut_7⟩

end Papers.arxiv_2606_14698

end

end
