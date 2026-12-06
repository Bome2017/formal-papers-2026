module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Istrate, "On the Cauchy-Hamel
   Continuity of Real Functions", arXiv:2608.16942v2, https://arxiv.org/abs/2608.16942v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2608_16942.Defs

import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Order.IntermediateValue

/-!
# Baire Class One Tests and Darboux Properties

This module formalizes the Baire class one separation tests, continuity theorems, and Darboux
results from Gabriel Istrate's paper *"On the Cauchy-Hamel Continuity of Real Functions"*
(`arXiv:2608.16942`), proved under standard Lean axioms:

1. **Uniform limits of Darboux functions for $\mathbb{Q}$-continuity** (`s03_candidates.tex`):
   every $\mathbb{Q}$-continuous function (and hence every bilaterally $\mathbb{Q}$-continuous
   function) belongs to the class $\mathcal{U}$ of uniform limits of Darboux functions
   (`IsQContinuous.isUnifLimDarboux`, `IsBilaterallyQContinuous.isUnifLimDarboux`).
2. **Failures of weak continuity candidates on Baire class one functions** (`first_results.tex`):
   explicit Baire class one discontinuous witnesses for graph continuity (`thomae`), symmetric
   second differences (`sinInvOrZero`), and local almost quasicontinuity (`unitStep`), combined
   in `baireClassOne_candidate_failures`.
3. **Continuity of Baire class one locally almost continuous functions** (`s05_baire.tex`):
   `mem_closure_of_continuousAt_of_mem_closure_preimage`,
   `continuous_of_isBaireClassOne_of_isLocallyAlmostContinuous`, and corollaries for
   $\tau_{\mathbb{Q}}$-continuous, $\tau_{\mathcal{H}}$-continuous, $\mathbb{Q}$-continuous, and
   bilaterally $\mathbb{Q}$-continuous functions.
4. **Darboux failure for $\tau_{\mathcal{H}}$- and $\tau_{\mathbb{Q}}$-continuity**
   (`s06_darboux.tex`): uniform limits of Darboux functions map open intervals densely into the
   corresponding value interval (`IsUnifLimDarboux.uIoo_subset_closure_image_Ioo`), while an
   indicator of a Hamel-coordinate half-space witnesses
   `exists_isTauHContinuous_not_isUnifLimDarboux`,
   `exists_isTauQContinuous_not_isUnifLimDarboux`, and
   `exists_isLocallyAlmostContinuous_not_isUnifLimDarboux`.

## Main declarations

* `IsQContinuous.isUnifLimDarboux`, `IsBilaterallyQContinuous.isUnifLimDarboux`.
* `thomae`, `thomae_isBaireClassOne`, `thomae_not_continuous`, `thomae_isGraphContinuous`,
  `exists_isBaireClassOne_not_continuous_isGraphContinuous`.
* `sinInvOrZero`, `sinInvOrZero_isBaireClassOne`, `sinInvOrZero_not_continuous`,
  `sinInvOrZero_isSymmetric`, `exists_isBaireClassOne_not_continuous_isSymmetric`.
* `unitStep`, `unitStep_isBaireClassOne`, `unitStep_not_continuous`,
  `unitStep_isLocallyAlmostQuasicontinuous`,
  `exists_isBaireClassOne_not_continuous_isLocallyAlmostQuasicontinuous`.
* `baireClassOne_candidate_failures`.
* `mem_closure_of_continuousAt_of_mem_closure_preimage`,
  `continuous_of_isBaireClassOne_of_isLocallyAlmostContinuous`,
  `continuous_of_isBaireClassOne_of_isTauQContinuous`,
  `continuous_of_isBaireClassOne_of_isTauHContinuous`,
  `continuous_of_isBaireClassOne_of_isQContinuous`,
  `continuous_of_isBaireClassOne_of_isBilaterallyQContinuous`.
* `IsUnifLimDarboux.uIoo_subset_closure_image_Ioo`,
  `not_isUnifLimDarboux_indicator_of_range`,
  `exists_isTauHContinuous_not_isUnifLimDarboux`,
  `exists_isTauQContinuous_not_isUnifLimDarboux`,
  `exists_isLocallyAlmostContinuous_not_isUnifLimDarboux`.

## Source correspondence

* `s03_candidates.tex` (lines 75–78):
  `IsQContinuous.isUnifLimDarboux`, `IsBilaterallyQContinuous.isUnifLimDarboux`.
* `first_results.tex` (lines 5–110):
  `thomae`, `sinInvOrZero`, `unitStep`, and `baireClassOne_candidate_failures`.
* `s05_baire.tex` (lines 5–84):
  Lemma 5.2 (`mem_closure_of_continuousAt_of_mem_closure_preimage`),
  `continuous_of_isBaireClassOne_of_isLocallyAlmostContinuous`, and corollaries.
* `s06_darboux.tex` (lines 8–32):
  `IsUnifLimDarboux.uIoo_subset_closure_image_Ioo`, Theorem 6.1
  (`exists_isTauHContinuous_not_isUnifLimDarboux`), `exists_isTauQContinuous_not_isUnifLimDarboux`,
  `exists_isLocallyAlmostContinuous_not_isUnifLimDarboux`.

-/

public section

namespace Papers.arxiv_2608_16942

open Filter Function Metric Set TopologicalSpace
open scoped Cardinal Topology

/-! ### 1. $\mathbb{Q}$-Continuous Functions Belong to $\mathcal{U}$ (`s03_candidates.tex`) -/

section QContinuousInU

private lemma mem_ratSeg_add_mul {a z : ℝ} {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    a + (q : ℝ) * (z - a) ∈ ratSeg a z := by
  refine ⟨1 - q, sub_nonneg.mpr hq1, sub_le_self _ hq0, ?_⟩
  push_cast
  ring

private lemma exists_dist_lt_of_isQContinuous_of_lt {f : ℝ → ℝ} (hf : IsQContinuous f)
    {a b y ε : ℝ} (hab : a < b) (hε : 0 < ε)
    (hy : y ∈ Set.uIoo (f a) (f b) ∨ |y - f a| < ε ∨ |y - f b| < ε) :
    ∃ x ∈ Set.Ioo a b, |f x - y| < ε := by
  by_cases ha : |y - f a| < ε
  · let η : ℝ := ε - |y - f a|
    have hη : 0 < η := sub_pos.mpr ha
    obtain ⟨δ, hδ, hright⟩ := (hf a).2
    let z : ℝ := (a + min b (a + δ)) / 2
    have hamin : a < min b (a + δ) := lt_min hab (by linarith)
    have haz : a < z := by dsimp [z]; linarith
    have hzb : z < b := by dsimp [z]; linarith [min_le_left b (a + δ)]
    have hzd : z < a + δ := by dsimp [z]; linarith [min_le_right b (a + δ)]
    obtain ⟨g, hgc, hgeq⟩ := hright a z le_rfl haz hzd
    have hga : g a = f a := hgeq a (left_mem_ratSeg a z)
    have hcwa : ContinuousWithinAt g (Set.Icc a z) a := hgc a (Set.left_mem_Icc.mpr haz.le)
    obtain ⟨ρ, hρ, hρdist⟩ := Metric.continuousWithinAt_iff.mp hcwa η hη
    have hbound : 0 < min 1 (ρ / (z - a)) := lt_min zero_lt_one (div_pos hρ (sub_pos.mpr haz))
    obtain ⟨q, hq0, hqlt⟩ := exists_rat_btwn hbound
    have hq1 : q ≤ 1 := by exact_mod_cast (hqlt.le.trans (min_le_left _ _))
    have hqρ : (q : ℝ) < ρ / (z - a) := hqlt.trans_le (min_le_right _ _)
    let t : ℝ := a + (q : ℝ) * (z - a)
    have ht_seg : t ∈ ratSeg a z := mem_ratSeg_add_mul (by exact_mod_cast hq0.le) hq1
    have ht_Icc : t ∈ Set.Icc a z := ratSeg_subset_Icc haz.le ht_seg
    have ht_Ioo : t ∈ Set.Ioo a b := by
      refine ⟨by dsimp [t]; nlinarith, ?_⟩
      exact ht_Icc.2.trans_lt hzb
    have htdist : dist t a < ρ := by
      rw [Real.dist_eq, show t - a = (q : ℝ) * (z - a) by dsimp [t]; ring,
        abs_mul, abs_of_pos hq0, abs_of_pos (sub_pos.mpr haz)]
      exact (mul_lt_mul_of_pos_right hqρ (sub_pos.mpr haz)).trans_eq
        (div_mul_cancel₀ ρ (sub_pos.mpr haz).ne')
    have hgta : |g t - g a| < η := by
      simpa only [Real.dist_eq] using hρdist ht_Icc htdist
    have hft : |f t - y| < ε := by
      rw [← hgeq t ht_seg]
      calc
        |g t - y| = |(g t - g a) + (g a - y)| := by ring_nf
        _ ≤ |g t - g a| + |g a - y| := abs_add_le _ _
        _ < η + |y - f a| := by rw [hga] at hgta ⊢; rw [abs_sub_comm (f a) y]; linarith [hgta]
        _ = ε := sub_add_cancel ε _
    exact ⟨t, ht_Ioo, hft⟩
  · by_cases hb : |y - f b| < ε
    · let η : ℝ := ε - |y - f b|
      have hη : 0 < η := sub_pos.mpr hb
      obtain ⟨δ, hδ, hleft⟩ := (hf b).1
      let z : ℝ := (max a (b - δ) + b) / 2
      have hmaxb : max a (b - δ) < b := max_lt hab (by linarith)
      have hzb : z < b := by dsimp [z]; linarith
      have haz : a < z := by dsimp [z]; linarith [le_max_left a (b - δ)]
      have hdz : b - δ < z := by dsimp [z]; linarith [le_max_right a (b - δ)]
      obtain ⟨g, hgc, hgeq⟩ := hleft z b hdz hzb le_rfl
      have hgb : g b = f b := hgeq b (right_mem_ratSeg z b)
      have hcwb : ContinuousWithinAt g (Set.Icc z b) b := hgc b (Set.right_mem_Icc.mpr hzb.le)
      obtain ⟨ρ, hρ, hρdist⟩ := Metric.continuousWithinAt_iff.mp hcwb η hη
      have hbound : 0 < min 1 (ρ / (b - z)) := lt_min zero_lt_one (div_pos hρ (sub_pos.mpr hzb))
      obtain ⟨q, hq0, hqlt⟩ := exists_rat_btwn hbound
      have hq1 : q ≤ 1 := by exact_mod_cast (hqlt.le.trans (min_le_left _ _))
      have hqρ : (q : ℝ) < ρ / (b - z) := hqlt.trans_le (min_le_right _ _)
      let t : ℝ := (q : ℝ) * z + (1 - (q : ℝ)) * b
      have ht_seg : t ∈ ratSeg z b := ⟨q, by exact_mod_cast hq0.le, hq1, rfl⟩
      have ht_Icc : t ∈ Set.Icc z b := ratSeg_subset_Icc hzb.le ht_seg
      have ht_Ioo : t ∈ Set.Ioo a b := by
        refine ⟨haz.trans_le ht_Icc.1, ?_⟩
        have hbt : b - t = (q : ℝ) * (b - z) := by dsimp [t]; ring
        have hpos : 0 < (q : ℝ) * (b - z) := mul_pos hq0 (sub_pos.mpr hzb)
        linarith
      have htdist : dist t b < ρ := by
        rw [Real.dist_eq, show t - b = -((q : ℝ) * (b - z)) by dsimp [t]; ring,
          abs_neg, abs_mul, abs_of_pos hq0, abs_of_pos (sub_pos.mpr hzb)]
        exact (mul_lt_mul_of_pos_right hqρ (sub_pos.mpr hzb)).trans_eq
          (div_mul_cancel₀ ρ (sub_pos.mpr hzb).ne')
      have hgtb : |g t - g b| < η := by
        simpa only [Real.dist_eq] using hρdist ht_Icc htdist
      have hft : |f t - y| < ε := by
        rw [← hgeq t ht_seg]
        calc
          |g t - y| = |(g t - g b) + (g b - y)| := by ring_nf
          _ ≤ |g t - g b| + |g b - y| := abs_add_le _ _
          _ < η + |y - f b| := by rw [hgb] at hgtb ⊢; rw [abs_sub_comm (f b) y]; linarith [hgtb]
          _ = ε := sub_add_cancel ε _
      exact ⟨t, ht_Ioo, hft⟩
    · have hy_uIoo : y ∈ Set.uIoo (f a) (f b) := by
        rcases hy with h | h | h
        · exact h
        · exact absurd h ha
        · exact absurd h hb
      by_contra hall
      push Not at hall
      have hIcc : ∀ x ∈ Set.Icc a b, ε ≤ |f x - y| := by
        intro x hx
        rcases eq_or_lt_of_le hx.1 with rfl | hax
        · rw [abs_sub_comm]; exact le_of_not_gt ha
        · rcases eq_or_lt_of_le hx.2 with rfl | hxb
          · rw [abs_sub_comm]; exact le_of_not_gt hb
          · exact hall x ⟨hax, hxb⟩
      have hchord : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
          (∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc u v) ∧ ∀ w ∈ ratSeg u v, g w = f w) →
          (f u < y ↔ f v < y) := by
        intro u v hau huv hvb ⟨g, hgc, hgeq⟩
        have hg_away : ∀ t ∈ Set.Icc u v, ε ≤ |g t - y| := by
          intro t ht
          by_contra hlt
          push Not at hlt
          let η : ℝ := ε - |g t - y|
          have hη : 0 < η := sub_pos.mpr hlt
          obtain ⟨ρ, hρ, hρdist⟩ := Metric.continuousWithinAt_iff.mp (hgc t ht) η hη
          have ht_cl : t ∈ closure (ratSeg u v) := by
            rw [closure_ratSeg huv.le]; exact ht
          obtain ⟨w, hw_seg, hw_dist⟩ := Metric.mem_closure_iff.mp ht_cl ρ hρ
          have hw_Icc : w ∈ Set.Icc u v := ratSeg_subset_Icc huv.le hw_seg
          have hw_ab : w ∈ Set.Icc a b := ⟨hau.trans hw_Icc.1, hw_Icc.2.trans hvb⟩
          have hgw : |g w - g t| < η := by
            simpa only [Real.dist_eq] using hρdist hw_Icc (by simpa [dist_comm] using hw_dist)
          have hfw : |f w - y| < ε := by
            rw [← hgeq w hw_seg]
            calc
              |g w - y| = |(g w - g t) + (g t - y)| := by ring_nf
              _ ≤ |g w - g t| + |g t - y| := abs_add_le _ _
              _ < η + |g t - y| := by linarith
              _ = ε := sub_add_cancel ε _
          exact (hIcc w hw_ab).not_gt hfw
        have hg_ne : ∀ t ∈ Set.Icc u v, g t ≠ y := fun t ht hgt ↦ by
          have h1 := hg_away t ht
          rw [hgt, sub_self, abs_zero] at h1
          linarith
        have hgu : g u = f u := hgeq u (left_mem_ratSeg u v)
        have hgv : g v = f v := hgeq v (right_mem_ratSeg u v)
        have hfu_ne : f u ≠ y := hgu ▸ hg_ne u (Set.left_mem_Icc.mpr huv.le)
        have hfv_ne : f v ≠ y := hgv ▸ hg_ne v (Set.right_mem_Icc.mpr huv.le)
        constructor
        · intro hfu
          by_contra hfv
          have hfv_gt : y < g v := by
            rw [hgv]; exact lt_of_le_of_ne (not_lt.mp hfv) hfv_ne.symm
          have hgu_lt : g u < y := by rw [hgu]; exact hfu
          obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc huv.le hgc ⟨hgu_lt.le, hfv_gt.le⟩
          exact hg_ne t ht hgt
        · intro hfv
          by_contra hfu
          have hfu_gt : y < g u := by
            rw [hgu]; exact lt_of_le_of_ne (not_lt.mp hfu) hfu_ne.symm
          have hgv_lt : g v < y := by rw [hgv]; exact hfv
          obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' huv.le hgc ⟨hgv_lt.le, hfu_gt.le⟩
          exact hg_ne t ht hgt
      let P : Set ℝ := {t : ℝ | a ≤ t ∧ t ≤ b ∧ ∀ S : Set ℝ, a ∈ S →
        (∀ u v : ℝ, u ∈ S → a ≤ u → u < v → v ≤ b →
          (∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc u v) ∧ ∀ w ∈ ratSeg u v, g w = f w) →
          v ∈ S) → t ∈ S}
      have haP : a ∈ P := ⟨le_rfl, hab.le, fun _ haS _ ↦ haS⟩
      have hPbdd : BddAbove P := ⟨b, fun _ ht ↦ ht.2.1⟩
      let c : ℝ := sSup P
      have hac : a ≤ c := le_csSup hPbdd haP
      have hcb : c ≤ b := csSup_le ⟨a, haP⟩ fun _ ht ↦ ht.2.1
      have hcP : c ∈ P := by
        refine ⟨hac, hcb, fun S haS hstep ↦ ?_⟩
        rcases eq_or_lt_of_le hac with hca | hac_lt
        · rw [← hca]; exact haS
        · obtain ⟨δ, hδ, hleft⟩ := (hf c).1
          have hlt_c : max a (c - δ) < c := max_lt hac_lt (by linarith)
          obtain ⟨u, huP, hmaxu⟩ := exists_lt_of_lt_csSup ⟨a, haP⟩ hlt_c
          have hu_le_c : u ≤ c := le_csSup hPbdd huP
          rcases eq_or_lt_of_le hu_le_c with rfl | huc_lt
          · exact huP.2.2 S haS hstep
          · have hcu : c - δ < u := (le_max_right a (c - δ)).trans_lt hmaxu
            exact hstep u c (huP.2.2 S haS hstep) huP.1 huc_lt hcb
              (hleft u c hcu huc_lt le_rfl)
      have hcb_eq : c = b := by
        by_contra hne
        have hcb_lt : c < b := lt_of_le_of_ne hcb hne
        obtain ⟨δ, hδ, hright⟩ := (hf c).2
        let v : ℝ := min b (c + δ / 2)
        have hcv : c < v := lt_min hcb_lt (by linarith)
        have hvb : v ≤ b := min_le_left _ _
        have hvd : v < c + δ := (min_le_right b (c + δ / 2)).trans_lt (by linarith)
        have hvP : v ∈ P := by
          refine ⟨hac.trans hcv.le, hvb, fun S haS hstep ↦ ?_⟩
          exact hstep c v (hcP.2.2 S haS hstep) hac hcv hvb (hright c v le_rfl hcv hvd)
        have hvc : v ≤ c := le_csSup hPbdd hvP
        linarith
      have hbP : b ∈ P := hcb_eq ▸ hcP
      have hiff : f a < y ↔ f b < y := by
        let S : Set ℝ := {t : ℝ | f a < y ↔ f t < y}
        have haS : a ∈ S := Iff.rfl
        exact hbP.2.2 S haS fun u v huS hau huv hvb hgood ↦ huS.trans (hchord u v hau huv hvb hgood)
      rw [Set.uIoo_eq_union] at hy_uIoo
      rcases hy_uIoo with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hfb : f b < y := hiff.mp h1
        linarith
      · have hfa : f a < y := hiff.mpr h1
        linarith

private lemma card_dist_lt_of_mem_Ioo {f : ℝ → ℝ} (hf : IsQContinuous f)
    {a b x₀ y ε : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b) (hfx₀ : |f x₀ - y| < ε) :
    #{x : ℝ // x ∈ Set.Ioo a b ∧ |f x - y| < ε} = 𝔠 := by
  refine le_antisymm ?_ ?_
  · rw [← Cardinal.mk_real]
    exact Cardinal.mk_set_le {x : ℝ | x ∈ Set.Ioo a b ∧ |f x - y| < ε}
  · obtain ⟨δ, hδ, hright⟩ := (hf x₀).2
    let r : ℝ := min b (x₀ + δ) - x₀
    have hr : 0 < r := sub_pos.mpr (lt_min hx₀.2 (by linarith))
    let J : Set ℝ := Set.Ioo x₀ (x₀ + r)
    let rel : ↥J → ↥J → Prop :=
      fun z₁ z₂ ↦ ∃ q : ℚ, q ≠ 0 ∧ (z₂ : ℝ) - x₀ = (q : ℝ) * ((z₁ : ℝ) - x₀)
    have hrel : Equivalence rel := by
      refine ⟨fun z ↦ ⟨1, one_ne_zero, by simp⟩, ?_, ?_⟩
      · rintro z₁ z₂ ⟨q, hq, h⟩
        refine ⟨q⁻¹, inv_ne_zero hq, ?_⟩
        push_cast
        rw [h, ← mul_assoc, inv_mul_cancel₀ (Rat.cast_ne_zero.mpr hq), one_mul]
      · rintro z₁ z₂ z₃ ⟨q₁, hq₁, h₁⟩ ⟨q₂, hq₂, h₂⟩
        refine ⟨q₂ * q₁, mul_ne_zero hq₂ hq₁, ?_⟩
        push_cast
        rw [h₂, h₁, mul_assoc]
    let s : Setoid ↥J := ⟨rel, hrel⟩
    let Q := Quotient s
    have hQ : 𝔠 ≤ #Q := by
      by_contra hlt
      push Not at hlt
      let fiber (c : Q) := {z : ↥J // Quotient.mk s z = c}
      have hfib_le (c : Q) : #(fiber c) ≤ ℵ₀ := by
        let z₀ : ↥J := Quotient.out c
        have hspec : ∀ z : fiber c, rel z₀ z.1 := fun z ↦
          Quotient.exact ((Quotient.out_eq c).trans z.2.symm)
        let toRat : fiber c → ℚ := fun z ↦ Classical.choose (hspec z)
        have hinj : Function.Injective toRat := by
          intro z₁ z₂ hz
          have h1 := (Classical.choose_spec (hspec z₁)).2
          have h2 := (Classical.choose_spec (hspec z₂)).2
          have hsub : (z₁.1 : ℝ) - x₀ = (z₂.1 : ℝ) - x₀ := by
            rw [h1, h2]
            change ((toRat z₁ : ℚ) : ℝ) * ((z₀ : ℝ) - x₀) = ((toRat z₂ : ℚ) : ℝ) * ((z₀ : ℝ) - x₀)
            rw [hz]
          exact Subtype.ext (Subtype.ext (by linarith))
        rw [← Cardinal.mkRat]
        exact Cardinal.mk_le_of_injective hinj
      let e : ↥J ≃ Σ c : Q, fiber c :=
        { toFun := fun z ↦ ⟨Quotient.mk s z, z, rfl⟩
          invFun := fun p ↦ p.2.1
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨c, z, hz⟩ ↦ by subst hz; rfl }
      have hle_mul : #(↥J) ≤ #Q * ℵ₀ := by
        calc
          #(↥J) = #(Σ c : Q, fiber c) := Cardinal.mk_congr e
          _ = Cardinal.sum (fun c : Q ↦ #(fiber c)) := Cardinal.mk_sigma _
          _ ≤ Cardinal.sum (fun _ : Q ↦ ℵ₀) := Cardinal.sum_le_sum _ _ hfib_le
          _ = #Q * ℵ₀ := Cardinal.sum_const' Q ℵ₀
      have hJ_card : #(↥J) = 𝔠 := Cardinal.mk_Ioo_real (by linarith)
      have hmul_lt : #Q * ℵ₀ < 𝔠 :=
        Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hlt Cardinal.aleph0_lt_continuum
      exact (hJ_card ▸ hle_mul).not_gt hmul_lt
    have hchoose : ∀ c : Q, ∃ t : ℝ, t ∈ Set.Ioo a b ∧ |f t - y| < ε ∧
        ∃ htJ : t ∈ J, Quotient.mk s ⟨t, htJ⟩ = c := by
      intro c
      let z : ↥J := Quotient.out c
      have hz_mem : (z : ℝ) ∈ J := z.2
      have hxz : x₀ < (z : ℝ) := hz_mem.1
      have hzr : (z : ℝ) < x₀ + r := hz_mem.2
      have hzb : (z : ℝ) < b := hzr.trans_le (by dsimp [r]; linarith [min_le_left b (x₀ + δ)])
      have hzd : (z : ℝ) < x₀ + δ := hzr.trans_le (by dsimp [r]; linarith [min_le_right b (x₀ + δ)])
      obtain ⟨g, hgc, hgeq⟩ := hright x₀ (z : ℝ) le_rfl hxz hzd
      have hgx₀ : g x₀ = f x₀ := hgeq x₀ (left_mem_ratSeg x₀ (z : ℝ))
      let η : ℝ := ε - |f x₀ - y|
      have hη : 0 < η := sub_pos.mpr hfx₀
      have hcwa : ContinuousWithinAt g (Set.Icc x₀ (z : ℝ)) x₀ :=
        hgc x₀ (Set.left_mem_Icc.mpr hxz.le)
      obtain ⟨ρ, hρ, hρdist⟩ := Metric.continuousWithinAt_iff.mp hcwa η hη
      have hbound : 0 < min 1 (ρ / ((z : ℝ) - x₀)) :=
        lt_min zero_lt_one (div_pos hρ (sub_pos.mpr hxz))
      obtain ⟨q, hq0, hqlt⟩ := exists_rat_btwn hbound
      have hq1 : q ≤ 1 := by exact_mod_cast (hqlt.le.trans (min_le_left _ _))
      have hqρ : (q : ℝ) < ρ / ((z : ℝ) - x₀) := hqlt.trans_le (min_le_right _ _)
      let t : ℝ := x₀ + (q : ℝ) * ((z : ℝ) - x₀)
      have ht_seg : t ∈ ratSeg x₀ (z : ℝ) := mem_ratSeg_add_mul (by exact_mod_cast hq0.le) hq1
      have ht_Icc : t ∈ Set.Icc x₀ (z : ℝ) := ratSeg_subset_Icc hxz.le ht_seg
      have htJ : t ∈ J := by
        refine ⟨by dsimp [t]; nlinarith, ht_Icc.2.trans_lt hzr⟩
      have ht_Ioo : t ∈ Set.Ioo a b := ⟨hx₀.1.trans htJ.1, ht_Icc.2.trans_lt hzb⟩
      have htdist : dist t x₀ < ρ := by
        rw [Real.dist_eq, show t - x₀ = (q : ℝ) * ((z : ℝ) - x₀) by dsimp [t]; ring,
          abs_mul, abs_of_pos hq0, abs_of_pos (sub_pos.mpr hxz)]
        exact (mul_lt_mul_of_pos_right hqρ (sub_pos.mpr hxz)).trans_eq
          (div_mul_cancel₀ ρ (sub_pos.mpr hxz).ne')
      have hgt : |g t - g x₀| < η := by
        simpa only [Real.dist_eq] using hρdist ht_Icc htdist
      have hft : |f t - y| < ε := by
        rw [← hgeq t ht_seg]
        calc
          |g t - y| = |(g t - g x₀) + (g x₀ - y)| := by ring_nf
          _ ≤ |g t - g x₀| + |g x₀ - y| := abs_add_le _ _
          _ < η + |f x₀ - y| := by rw [hgx₀] at hgt ⊢; linarith [hgt]
          _ = ε := sub_add_cancel ε _
      have hq_ne : q ≠ 0 := by exact_mod_cast hq0.ne'
      have hrel_zt : rel z ⟨t, htJ⟩ := ⟨q, hq_ne, by dsimp [t]; ring⟩
      have hmk : Quotient.mk s ⟨t, htJ⟩ = c :=
        (Quotient.sound hrel_zt).symm.trans (Quotient.out_eq c)
      exact ⟨t, ht_Ioo, hft, htJ, hmk⟩
    let pick : Q → {x : ℝ // x ∈ Set.Ioo a b ∧ |f x - y| < ε} :=
      fun c ↦ ⟨Classical.choose (hchoose c), (Classical.choose_spec (hchoose c)).1,
        (Classical.choose_spec (hchoose c)).2.1⟩
    have hpick_inj : Function.Injective pick := by
      intro c₁ c₂ hc
      have hspec₁ := Classical.choose_spec (hchoose c₁)
      have hspec₂ := Classical.choose_spec (hchoose c₂)
      have hval : Classical.choose (hchoose c₁) = Classical.choose (hchoose c₂) :=
        congrArg Subtype.val hc
      have hsub : (⟨Classical.choose (hchoose c₁), hspec₁.2.2.1⟩ : ↥J) =
          ⟨Classical.choose (hchoose c₂), hspec₂.2.2.1⟩ := Subtype.ext hval
      rw [← hspec₁.2.2.2, ← hspec₂.2.2.2, hsub]
    exact hQ.trans (Cardinal.mk_le_of_injective hpick_inj)

private lemma exists_isDarboux_abs_sub_lt {f : ℝ → ℝ} (hf : IsQContinuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, IsDarboux g ∧ ∀ x : ℝ, |g x - f x| < ε := by
  classical
  let T : Set (ℝ × ℝ × ℝ) := {p | p.1 < p.2.1 ∧
    (p.2.2 ∈ Set.uIoo (f p.1) (f p.2.1) ∨ |p.2.2 - f p.1| < ε ∨ |p.2.2 - f p.2.1| < ε)}
  have hT0 : ((0 : ℝ), (1 : ℝ), f 0) ∈ T :=
    ⟨zero_lt_one, Or.inr (Or.inl (by simpa using hε))⟩
  let I : Type := (𝔠 : Cardinal.{0}).ord.ToType
  have hcardI : #I = 𝔠 := by simp [I]
  have hcardT : #↥T ≤ #I := by
    rw [hcardI]
    calc
      #↥T ≤ #(ℝ × ℝ × ℝ) := Cardinal.mk_set_le T
      _ = #ℝ * (#ℝ * #ℝ) := by simp only [Cardinal.mk_prod, Cardinal.lift_id]
      _ = 𝔠 * (𝔠 * 𝔠) := by rw [Cardinal.mk_real]
      _ = 𝔠 := by
        rw [Cardinal.mul_eq_self Cardinal.aleph0_le_continuum,
          Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]
  obtain ⟨e⟩ := (Cardinal.le_def ↥T I).mp hcardT
  let φ : I → ↥T := fun i ↦ if h : ∃ p : ↥T, e p = i then h.choose else ⟨(0, 1, f 0), hT0⟩
  have hφ_surj : ∀ p : ↥T, φ (e p) = p := fun p ↦ by
    dsimp [φ]
    split_ifs with h
    · exact e.injective h.choose_spec
    · exact absurd ⟨p, rfl⟩ h
  let S (i : I) : Set ℝ :=
    {x : ℝ | x ∈ Set.Ioo (φ i).1.1 (φ i).1.2.1 ∧ |f x - (φ i).1.2.2| < ε}
  have hS_card : ∀ i : I, #(↥(S i)) = 𝔠 := fun i ↦ by
    obtain ⟨x₀, hx₀, hfx₀⟩ := exists_dist_lt_of_isQContinuous_of_lt hf (φ i).2.1 hε (φ i).2.2
    exact card_dist_lt_of_mem_Ioo hf hx₀ hfx₀
  have hstep : ∀ (i : I) (rec : ∀ j : I, j < i → ℝ),
      ∃ x : ℝ, x ∈ S i ∧ ∀ j (hj : j < i), x ≠ rec j hj := by
    intro i rec
    by_contra hnone
    push Not at hnone
    have hsub : S i ⊆ Set.range (fun j : Set.Iio i ↦ rec j.1 j.2) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := hnone x hx
      exact ⟨⟨j, hj⟩, rfl⟩
    have hIio : #(Set.Iio i) < 𝔠 := by
      simpa only [hcardI] using Cardinal.mk_Iio_lt i (by rw [hcardI, Ordinal.type_toType])
    have hle : #(↥(S i)) ≤ #(Set.Iio i) :=
      (Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_range_le
    exact (hS_card i ▸ hle).not_gt hIio
  let xseq : I → ℝ := WellFounded.fix (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop))
    fun i rec ↦ Classical.choose (hstep i rec)
  have hxseq_eq (i : I) : xseq i = Classical.choose (hstep i (fun j _ ↦ xseq j)) :=
    WellFounded.fix_eq _ _ i
  have hxseq_mem (i : I) : xseq i ∈ S i := by
    rw [hxseq_eq i]
    exact (Classical.choose_spec (hstep i (fun j _ ↦ xseq j))).1
  have hxseq_ne (i : I) : ∀ j, j < i → xseq i ≠ xseq j := by
    intro j hj
    rw [hxseq_eq i]
    exact (Classical.choose_spec (hstep i (fun j _ ↦ xseq j))).2 j hj
  have hxseq_inj : Function.Injective xseq := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij.symm (hxseq_ne j i hlt)
    · rfl
    · exact absurd hij (hxseq_ne i j hgt)
  let g : ℝ → ℝ := fun x ↦ if h : ∃ i : I, xseq i = x then (φ h.choose).1.2.2 else f x
  have hdist : ∀ x : ℝ, |g x - f x| < ε := by
    intro x
    dsimp [g]
    split_ifs with h
    · have hmem := hxseq_mem h.choose
      rw [h.choose_spec] at hmem
      rw [abs_sub_comm]
      exact hmem.2
    · simpa using hε
  refine ⟨g, isDarboux_iff_Ioo.mpr ?_, hdist⟩
  intro a b hab y hy
  have hyT : (a, b, y) ∈ T := by
    refine ⟨hab, ?_⟩
    by_cases ha : |y - f a| < ε
    · exact Or.inr (Or.inl ha)
    · by_cases hb : |y - f b| < ε
      · exact Or.inr (Or.inr hb)
      · left
        have hga := hdist a
        have hgb := hdist b
        rw [abs_sub_lt_iff] at hga hgb
        rw [not_lt, le_abs] at ha hb
        rw [Set.uIoo_eq_union] at hy
        rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hfa_lt : f a < y := by
            rcases ha with hya | hya <;> linarith
          have hy_lt_fb : y < f b := by
            rcases hb with hyb | hyb <;> linarith
          exact Set.Ioo_subset_uIoo ⟨hfa_lt, hy_lt_fb⟩
        · have hfb_lt : f b < y := by
            rcases hb with hyb | hyb <;> linarith
          have hy_lt_fa : y < f a := by
            rcases ha with hya | hya <;> linarith
          exact Set.Ioo_subset_uIoo' ⟨hfb_lt, hy_lt_fa⟩
  let p : ↥T := ⟨(a, b, y), hyT⟩
  let i : I := e p
  have hi_mem : xseq i ∈ Set.Ioo a b := by
    have hm := (hxseq_mem i).1
    rwa [show φ i = p from hφ_surj p] at hm
  refine ⟨xseq i, hi_mem, ?_⟩
  dsimp [g]
  split_ifs with h
  · have hchoose_eq : h.choose = i := hxseq_inj h.choose_spec
    rw [hchoose_eq, show φ i = p from hφ_surj p]
  · exact absurd ⟨i, rfl⟩ h

/-- Every $\mathbb{Q}$-continuous function `f : ℝ → ℝ` is a uniform limit of a sequence of
Darboux functions. -/
theorem IsQContinuous.isUnifLimDarboux {f : ℝ → ℝ} (hf : IsQContinuous f) :
    IsUnifLimDarboux f := by
  have hstep : ∀ n : ℕ, ∃ g : ℝ → ℝ, IsDarboux g ∧ ∀ x : ℝ, |g x - f x| < 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_isDarboux_abs_sub_lt hf (by positivity)
  choose g hgD hgd using hstep
  refine ⟨g, hgD, Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
  have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    gcongr
  rw [Real.dist_eq, abs_sub_comm]
  exact (hgd n x).trans (hle.trans_lt hN)

/-- Every bilaterally $\mathbb{Q}$-continuous function `f : ℝ → ℝ` is a uniform limit of a
sequence of Darboux functions. -/
theorem IsBilaterallyQContinuous.isUnifLimDarboux {f : ℝ → ℝ}
    (hf : IsBilaterallyQContinuous f) : IsUnifLimDarboux f :=
  hf.isQContinuous.isUnifLimDarboux

end QContinuousInU

/-! ### 2. Candidate Failures on Baire Class One Functions (`first_results.tex`) -/

section FirstResultsCandidates

/-- Thomae's function (the popcorn function): `1 / q.den` at a rational `x = q`, and `0` at every
irrational `x`. -/
@[expose]
noncomputable def thomae (x : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if hx : ∃ q : ℚ, (q : ℝ) = x then (1 : ℝ) / (hx.choose.den : ℝ) else 0

theorem thomae_def (x : ℝ) :
    thomae x =
      (let _ := Classical.propDecidable
      if hx : ∃ q : ℚ, (q : ℝ) = x then (1 : ℝ) / (hx.choose.den : ℝ) else 0) := rfl

@[simp]
theorem thomae_rat (q : ℚ) : thomae (q : ℝ) = (1 : ℝ) / (q.den : ℝ) := by
  dsimp [thomae]
  split_ifs with h
  · have hq' : h.choose = q := Rat.cast_injective h.choose_spec
    rw [hq']
  · exact absurd ⟨q, rfl⟩ h

@[simp]
theorem thomae_of_irrational {x : ℝ} (hx : Irrational x) : thomae x = 0 := by
  dsimp [thomae]
  split_ifs with h
  · exact absurd h hx
  · rfl

theorem thomae_nonneg (x : ℝ) : 0 ≤ thomae x := by
  dsimp [thomae]
  split_ifs with hx
  · have hpos : (0 : ℝ) < hx.choose.den := by exact_mod_cast hx.choose.pos
    positivity
  · exact le_rfl

theorem thomae_le_one (x : ℝ) : thomae x ≤ 1 := by
  dsimp [thomae]
  split_ifs with hx
  · have hd : (1 : ℝ) ≤ (hx.choose.den : ℝ) := by exact_mod_cast hx.choose.pos
    exact div_le_one_of_le₀ hd (by positivity)
  · exact zero_le_one

private noncomputable def thomaeTent (q : ℚ) (δ x : ℝ) : ℝ :=
  (1 / (q.den : ℝ)) * max 0 (1 - |x - (q : ℝ)| / δ)

private lemma continuous_thomaeTent (q : ℚ) (δ : ℝ) : Continuous (thomaeTent q δ) :=
  continuous_const.mul
    (continuous_const.max
      (continuous_const.sub (((continuous_id.sub continuous_const).abs).div_const δ)))

private lemma thomaeTent_eq_zero_of_le {q : ℚ} {δ x : ℝ} (hδ : 0 < δ)
    (hx : δ ≤ |x - (q : ℝ)|) : thomaeTent q δ x = 0 := by
  dsimp [thomaeTent]
  have hle : 1 ≤ |x - (q : ℝ)| / δ := (one_le_div hδ).mpr hx
  have hmax : max (0 : ℝ) (1 - |x - (q : ℝ)| / δ) = 0 := max_eq_left (by linarith)
  rw [hmax, mul_zero]

private lemma thomaeTent_le {q : ℚ} {δ x : ℝ} (hδ : 0 < δ) :
    0 ≤ thomaeTent q δ x ∧ thomaeTent q δ x ≤ 1 / (q.den : ℝ) := by
  dsimp [thomaeTent]
  have hqpos : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have h0 : 0 ≤ max (0 : ℝ) (1 - |x - (q : ℝ)| / δ) := le_max_left _ _
  have h1 : max (0 : ℝ) (1 - |x - (q : ℝ)| / δ) ≤ 1 := by
    refine max_le zero_le_one ?_
    have hnn : 0 ≤ |x - (q : ℝ)| / δ := by positivity
    linarith
  refine ⟨mul_nonneg (one_div_nonneg.mpr hqpos.le) h0, ?_⟩
  calc
    (1 / (q.den : ℝ)) * max 0 (1 - |x - (q : ℝ)| / δ)
        ≤ (1 / (q.den : ℝ)) * 1 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hqpos.le)
    _ = 1 / (q.den : ℝ) := mul_one _

private lemma rat_sep_of_den_le {q₁ q₂ : ℚ} {n : ℕ} (hq₁ : q₁.den ≤ n + 1)
    (hq₂ : q₂.den ≤ n + 1) (hne : q₁ ≠ q₂) :
    1 / ((n : ℝ) + 1) ^ 2 ≤ |(q₁ : ℝ) - (q₂ : ℝ)| := by
  have hq₁_cast : (q₁ : ℝ) = (q₁.num : ℝ) / (q₁.den : ℝ) := Rat.cast_def q₁
  have hq₂_cast : (q₂ : ℝ) = (q₂.num : ℝ) / (q₂.den : ℝ) := Rat.cast_def q₂
  have hd₁ : (q₁.den : ℝ) ≠ 0 := by exact_mod_cast q₁.pos.ne'
  have hd₂ : (q₂.den : ℝ) ≠ 0 := by exact_mod_cast q₂.pos.ne'
  let m : ℤ := q₁.num * (q₂.den : ℤ) - q₂.num * (q₁.den : ℤ)
  have hsub : (q₁ : ℝ) - (q₂ : ℝ) = (m : ℝ) / ((q₁.den : ℝ) * (q₂.den : ℝ)) := by
    rw [hq₁_cast, hq₂_cast]
    dsimp [m]
    push_cast
    field_simp [hd₁, hd₂]
  have hm_ne : m ≠ 0 := by
    intro hm0
    apply hne
    exact Rat.cast_injective (α := ℝ) (by rw [← sub_eq_zero, hsub, hm0]; simp)
  have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
    exact_mod_cast this
  have hden_pos : 0 < (q₁.den : ℝ) * (q₂.den : ℝ) := by positivity
  have hden_le : (q₁.den : ℝ) * (q₂.den : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have h1 : (q₁.den : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hq₁
    have h2 : (q₂.den : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hq₂
    nlinarith
  rw [hsub, abs_div, abs_of_pos hden_pos]
  calc
    1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / ((q₁.den : ℝ) * (q₂.den : ℝ)) := by gcongr
    _ ≤ |(m : ℝ)| / ((q₁.den : ℝ) * (q₂.den : ℝ)) := by gcongr

private noncomputable def ratFinset (M K : ℕ) : Finset ℚ :=
  ((Finset.Icc (-((M : ℤ))) M ×ˢ Finset.Icc 1 K).image
    (fun p : ℤ × ℕ ↦ (p.1 : ℚ) / (p.2 : ℚ))).filter (fun q : ℚ ↦ q.den ≤ K)

private lemma mem_ratFinset_of_le {M K : ℕ} {q : ℚ} (hnum : Int.natAbs q.num ≤ M)
    (hden : q.den ≤ K) : q ∈ ratFinset M K := by
  rw [ratFinset, Finset.mem_filter, Finset.mem_image]
  refine ⟨⟨(q.num, q.den), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_,
    Finset.mem_Icc.mpr ⟨q.pos, hden⟩⟩, ?_⟩, hden⟩
  · have hle : |q.num| ≤ (M : ℤ) := by
      simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hnum
    exact abs_le.mp hle
  · exact_mod_cast Rat.num_div_den q

private lemma den_le_of_mem_ratFinset {M K : ℕ} {q : ℚ} (hq : q ∈ ratFinset M K) :
    q.den ≤ K :=
  (Finset.mem_filter.mp hq).2

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s has ih =>
    have hc : Continuous (fun x ↦ f a x + ∑ i ∈ s, f i x) :=
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert has] using hc

/-- Thomae's function is of Baire class one. -/
theorem thomae_isBaireClassOne : IsBaireClassOne thomae := by
  rw [isBaireClassOne_iff]
  let S (n : ℕ) : Finset ℚ := ratFinset ((n + 1) ^ 2) (n + 1)
  let r (n : ℕ) : ℝ := 1 / (3 * ((n : ℝ) + 1) ^ 2)
  let g (n : ℕ) (x : ℝ) : ℝ := ∑ q ∈ S n, thomaeTent q (r n) x
  refine ⟨g, fun n ↦ continuous_sum_finset _ fun q _ ↦ continuous_thomaeTent q (r n), fun x ↦ ?_⟩
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by dsimp [r]; positivity
  by_cases hrat : ∃ q₀ : ℚ, (q₀ : ℝ) = x
  · obtain ⟨q₀, rfl⟩ := hrat
    let N : ℕ := max q₀.den (Int.natAbs q₀.num)
    have hev : ∀ᶠ n in Filter.atTop, g n (q₀ : ℝ) = thomae (q₀ : ℝ) := by
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hq₀_den : q₀.den ≤ n + 1 :=
        (le_max_left _ _).trans (hn.trans (Nat.le_succ n))
      have hq₀_num : Int.natAbs q₀.num ≤ (n + 1) ^ 2 := by
        have h1 : Int.natAbs q₀.num ≤ n + 1 :=
          (le_max_right _ _).trans (hn.trans (Nat.le_succ n))
        exact h1.trans (Nat.le_self_pow (by norm_num) (n + 1))
      have hq₀_mem : q₀ ∈ S n := mem_ratFinset_of_le hq₀_num hq₀_den
      have hsum : g n (q₀ : ℝ) = thomaeTent q₀ (r n) (q₀ : ℝ) := by
        dsimp [g]
        refine Finset.sum_eq_single_of_mem q₀ hq₀_mem fun q hq hne ↦ ?_
        have hsep := rat_sep_of_den_le hq₀_den (den_le_of_mem_ratFinset hq) hne.symm
        have hr_le : r n ≤ |(q₀ : ℝ) - (q : ℝ)| := by
          have : r n ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
            dsimp [r]
            gcongr
            nlinarith
          exact this.trans hsep
        exact thomaeTent_eq_zero_of_le (hr_pos n) hr_le
      rw [hsum, thomae_rat]
      dsimp [thomaeTent]
      simp [sub_self]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · have hx_irr : Irrational x := hrat
    rw [thomae_of_irrational hx_irr, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    let M : ℕ := Nat.ceil (|x| + 1)
    let F : Finset ℚ := ratFinset (M * K) K
    let δ : ℝ := if hF : F.Nonempty then F.inf' hF (fun q ↦ |x - (q : ℝ)|) else 1
    have hδ : 0 < δ := by
      dsimp [δ]
      split_ifs with hF
      · rw [Finset.lt_inf'_iff hF]
        intro q _
        exact abs_pos.mpr (sub_ne_zero.mpr (hx_irr.ne_rat q))
      · exact zero_lt_one
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min zero_lt_one hδ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hrn_lt : r n < min 1 δ := by
      have h1 : r n ≤ 1 / ((N : ℝ) + 1) := by
        dsimp [r]
        have hN1 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
        have hsq : ((N : ℝ) + 1) ≤ 3 * ((n : ℝ) + 1) ^ 2 := by
          nlinarith
        exact one_div_le_one_div_of_le (by positivity) hsq
      exact h1.trans_lt (by simpa [one_div] using hN)
    have hg_nonneg : 0 ≤ g n x :=
      Finset.sum_nonneg fun q _ ↦ (thomaeTent_le (q := q) (x := x) (hr_pos n)).1
    have hg_lt : g n x < ε := by
      by_cases hex : ∃ q ∈ S n, |x - (q : ℝ)| < r n
      · obtain ⟨q, hqS, hq_dist⟩ := hex
        have huniq : ∀ q' ∈ S n, q' ≠ q → r n ≤ |x - (q' : ℝ)| := by
          intro q' hq'S hne
          by_contra hlt
          push Not at hlt
          have hsep := rat_sep_of_den_le (den_le_of_mem_ratFinset hqS)
            (den_le_of_mem_ratFinset hq'S) (Ne.symm hne)
          rw [abs_sub_comm (q : ℝ) (q' : ℝ)] at hsep
          have htri : |(q' : ℝ) - (q : ℝ)| ≤ |x - (q' : ℝ)| + |x - (q : ℝ)| := by
            calc
              |(q' : ℝ) - (q : ℝ)| = |((q' : ℝ) - x) + (x - (q : ℝ))| := by ring_nf
              _ ≤ |(q' : ℝ) - x| + |x - (q : ℝ)| := abs_add_le _ _
              _ = |x - (q' : ℝ)| + |x - (q : ℝ)| := by rw [abs_sub_comm (q' : ℝ) x]
          have h2r : 2 * r n < 1 / ((n : ℝ) + 1) ^ 2 := by
            dsimp [r]
            have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
            rw [mul_one_div, div_lt_div_iff₀ (by positivity) hpos]
            nlinarith
          linarith
        have hsum : g n x = thomaeTent q (r n) x :=
          Finset.sum_eq_single_of_mem q hqS fun q' hq' hne ↦
            thomaeTent_eq_zero_of_le (hr_pos n) (huniq q' hq' hne)
        have hq_den_gt : K < q.den := by
          by_contra hle
          push Not at hle
          have hq_abs : |(q : ℝ)| < |x| + 1 := by
            calc
              |(q : ℝ)| = |x - (x - (q : ℝ))| := by ring_nf
              _ ≤ |x| + |x - (q : ℝ)| := abs_sub _ _
              _ < |x| + 1 := by linarith [hq_dist.trans_le (hrn_lt.le.trans (min_le_left _ _))]
          have hq_num : Int.natAbs q.num ≤ M * K := by
            have hM : |x| + 1 ≤ (M : ℝ) := Nat.le_ceil _
            have hcast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
            have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
            have hnum_lt : (Int.natAbs q.num : ℝ) ≤ (M : ℝ) * (K : ℝ) := by
              have h1 : (Int.natAbs q.num : ℝ) = |(q.num : ℝ)| := by simp [Int.cast_abs]
              have h2 : |(q.num : ℝ)| = |(q : ℝ)| * (q.den : ℝ) := by
                rw [hcast, abs_div, abs_of_pos hden_pos]
                field_simp
              have h3 : (q.den : ℝ) ≤ (K : ℝ) := by exact_mod_cast hle
              nlinarith [abs_nonneg (q : ℝ)]
            exact_mod_cast hnum_lt
          have hqF : q ∈ F := mem_ratFinset_of_le hq_num hle
          have hFne : F.Nonempty := ⟨q, hqF⟩
          have hδ_le : δ ≤ |x - (q : ℝ)| := by
            dsimp [δ]
            split_ifs
            exact Finset.inf'_le _ hqF
          have hltδ : |x - (q : ℝ)| < δ := hq_dist.trans (hrn_lt.trans_le (min_le_right _ _))
          linarith
        have hK1 : (K : ℝ) + 1 ≤ (q.den : ℝ) := by exact_mod_cast hq_den_gt
        have hle_inv : (1 : ℝ) / (q.den : ℝ) ≤ 1 / ((K : ℝ) + 1) := by gcongr
        rw [hsum]
        exact ((thomaeTent_le (hr_pos n)).2.trans hle_inv).trans_lt (by simpa [one_div] using hK)
      · push Not at hex
        have hsum0 : g n x = 0 :=
          Finset.sum_eq_zero fun q hqS ↦ thomaeTent_eq_zero_of_le (hr_pos n) (hex q hqS)
        rw [hsum0]
        exact hε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hg_nonneg]
    exact hg_lt

/-- Thomae's function is discontinuous (for instance at `0`). -/
theorem thomae_not_continuous : ¬ Continuous thomae := by
  intro hc
  let x : ℕ → ℝ := fun n ↦ √2 / ((n : ℝ) + 1)
  have hx_tend : Tendsto x Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hx_irr : ∀ n : ℕ, Irrational (x n) := fun n ↦ by
    have hq : ((n : ℚ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have hmul : Irrational (√2 * ((((n : ℚ) + 1)⁻¹ : ℚ) : ℝ)) :=
      irrational_sqrt_two.mul_ratCast hq
    simpa [x, div_eq_mul_inv] using hmul
  have hlim : Tendsto (fun n ↦ thomae (x n)) Filter.atTop (𝓝 (thomae 0)) :=
    (hc.continuousAt (x := 0)).tendsto.comp hx_tend
  have hzero : (fun n ↦ thomae (x n)) = fun _ ↦ 0 := funext fun n ↦ thomae_of_irrational (hx_irr n)
  have h0 : thomae 0 = 1 := by simpa using thomae_rat 0
  rw [hzero, h0] at hlim
  exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℝ))) hlim)

/-- Thomae's function is graph continuous (witnessed by the zero function). -/
theorem thomae_isGraphContinuous : IsGraphContinuous thomae := by
  refine ⟨fun _ ↦ 0, continuous_const, fun ⟨u, v⟩ huv ↦ ?_⟩
  change v = 0 at huv
  subst huv
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x, hx_irr, hx_ball⟩ := dense_irrational.exists_mem_open Metric.isOpen_ball
    ⟨u, Metric.mem_ball_self hε⟩
  refine ⟨(x, thomae x), rfl, ?_⟩
  rw [thomae_of_irrational hx_irr, Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa [dist_comm] using hx_ball, by simpa using hε⟩

theorem exists_isBaireClassOne_not_continuous_isGraphContinuous :
    ∃ f : ℝ → ℝ, IsBaireClassOne f ∧ ¬ Continuous f ∧ IsGraphContinuous f :=
  ⟨thomae, thomae_isBaireClassOne, thomae_not_continuous, thomae_isGraphContinuous⟩

/-- The topologist's sine curve completed by `0` at `0`: `sin (1 / x)` for `x ≠ 0` and `0` at
`0`. -/
@[expose]
noncomputable def sinInvOrZero (x : ℝ) : ℝ :=
  if x = 0 then 0 else Real.sin (1 / x)

theorem sinInvOrZero_def (x : ℝ) :
    sinInvOrZero x = if x = 0 then 0 else Real.sin (1 / x) := rfl

@[simp]
theorem sinInvOrZero_zero : sinInvOrZero 0 = 0 := by simp [sinInvOrZero]

@[simp]
theorem sinInvOrZero_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    sinInvOrZero x = Real.sin (1 / x) := by
  simp [sinInvOrZero, hx]

/-- `sinInvOrZero` is of Baire class one. -/
theorem sinInvOrZero_isBaireClassOne : IsBaireClassOne sinInvOrZero := by
  rw [isBaireClassOne_iff]
  let g (n : ℕ) (x : ℝ) : ℝ :=
    if |x| < 1 / ((n : ℝ) + 1) then ((n : ℝ) + 1) * x * Real.sin ((n : ℝ) + 1)
    else Real.sin (1 / x)
  refine ⟨g, fun n ↦ ?_, fun x ↦ ?_⟩
  · let δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hIic : ContinuousOn (g n) (Set.Iic (-δ)) := by
      have hc : ContinuousOn (fun t : ℝ ↦ Real.sin (1 / t)) (Set.Iic (-δ)) :=
        Real.continuous_sin.comp_continuousOn
          (continuousOn_const.div continuousOn_id fun t ht ↦ by linarith [Set.mem_Iic.mp ht])
      refine hc.congr fun t ht ↦ ?_
      have ht_le : t ≤ -δ := ht
      have hnot : ¬ |t| < δ := by rw [abs_of_nonpos (by linarith)]; linarith
      dsimp [g]
      split_ifs with h
      · exact absurd h hnot
      · rfl
    have hIcc : ContinuousOn (g n) (Set.Icc (-δ) δ) := by
      have hc : ContinuousOn (fun t : ℝ ↦ ((n : ℝ) + 1) * t * Real.sin ((n : ℝ) + 1))
          (Set.Icc (-δ) δ) :=
        ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
      refine hc.congr fun t ht ↦ ?_
      have hle : |t| ≤ δ := abs_le.mpr ht
      dsimp [g]
      split_ifs with h
      · rfl
      · have heq : |t| = δ := le_antisymm hle (not_lt.mp h)
        rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl
        · dsimp [δ]
          rw [one_div_one_div]
          field_simp
        · dsimp [δ]
          rw [div_neg, one_div_one_div, Real.sin_neg]
          field_simp
    have hIci : ContinuousOn (g n) (Set.Ici δ) := by
      have hc : ContinuousOn (fun t : ℝ ↦ Real.sin (1 / t)) (Set.Ici δ) :=
        Real.continuous_sin.comp_continuousOn
          (continuousOn_const.div continuousOn_id fun t ht ↦ by linarith [Set.mem_Ici.mp ht])
      refine hc.congr fun t ht ↦ ?_
      have ht_ge : δ ≤ t := ht
      have hnot : ¬ |t| < δ := by rw [abs_of_nonneg (by linarith)]; linarith
      dsimp [g]
      split_ifs with h
      · exact absurd h hnot
      · rfl
    have h12 : ContinuousOn (g n) (Set.Iic (-δ) ∪ Set.Icc (-δ) δ) :=
      hIic.union_of_isClosed hIcc isClosed_Iic isClosed_Icc
    have h123 : ContinuousOn (g n) ((Set.Iic (-δ) ∪ Set.Icc (-δ) δ) ∪ Set.Ici δ) :=
      h12.union_of_isClosed hIci (isClosed_Iic.union isClosed_Icc) isClosed_Ici
    have huniv : (Set.Iic (-δ) ∪ Set.Icc (-δ) δ) ∪ Set.Ici δ = Set.univ := by
      ext t
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
      rcases le_or_gt t (-δ) with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases le_or_gt t δ with h2 | h2
        · exact Or.inl (Or.inr ⟨h1.le, h2⟩)
        · exact Or.inr h2.le
    rw [huniv] at h123
    exact continuousOn_univ.mp h123
  · by_cases hx : x = 0
    · subst hx
      have h0 : (fun n : ℕ ↦ g n 0) = fun _ ↦ 0 := by
        ext n
        dsimp [g]
        split_ifs with h
        · simp
        · exact absurd (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) (by simpa using h)
      rw [h0, sinInvOrZero_zero]
      exact tendsto_const_nhds
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (abs_pos.mpr hx)
      have hev : ∀ᶠ n in Filter.atTop, g n x = sinInvOrZero x := by
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
        have hnot : ¬ |x| < 1 / ((n : ℝ) + 1) := not_lt.mpr (hle.trans hN.le)
        dsimp [g]
        split_ifs
        exact (sinInvOrZero_of_ne_zero hx).symm
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- `sinInvOrZero` is not continuous (it oscillates between `-1` and `1` near `0`). -/
theorem sinInvOrZero_not_continuous : ¬ Continuous sinInvOrZero := by
  intro hc
  let x : ℕ → ℝ := fun n ↦ 1 / (Real.pi / 2 + (n : ℝ) * (2 * Real.pi))
  have hx_tend : Tendsto x Filter.atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ Real.pi / 2 + (n : ℝ) * (2 * Real.pi))
        Filter.atTop Filter.atTop :=
      tendsto_const_nhds.add_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < 2 * Real.pi))
    exact tendsto_const_nhds.div_atTop hden
  have hlim : Tendsto (fun n ↦ sinInvOrZero (x n)) Filter.atTop (𝓝 (sinInvOrZero 0)) :=
    (hc.continuousAt (x := 0)).tendsto.comp hx_tend
  have hval : ∀ n : ℕ, sinInvOrZero (x n) = 1 := fun n ↦ by
    have hne : x n ≠ 0 := by dsimp [x]; positivity
    rw [sinInvOrZero_of_ne_zero hne]
    have hinv : 1 / x n = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by dsimp [x]; simp
    rw [hinv, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hconst : (fun n ↦ sinInvOrZero (x n)) = fun _ ↦ 1 := funext hval
  rw [hconst, sinInvOrZero_zero] at hlim
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim)

/-- `sinInvOrZero` is symmetric at every `x : ℝ`. -/
theorem sinInvOrZero_isSymmetric : ∀ x : ℝ, IsSymmetricAt sinInvOrZero x := by
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [isSymmetricAt_iff]
    have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
        sinInvOrZero (0 + h) + sinInvOrZero (0 - h) - 2 * sinInvOrZero 0 = 0 := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : h ≠ 0 := hh
      have hneg : -h ≠ 0 := neg_ne_zero.mpr hh'
      rw [zero_add, zero_sub, sinInvOrZero_of_ne_zero hh', sinInvOrZero_of_ne_zero hneg,
        sinInvOrZero_zero, div_neg, Real.sin_neg]
      ring
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · refine continuousAt_isSymmetricAt ?_
    have hc : ContinuousAt (fun t : ℝ ↦ Real.sin (1 / t)) x :=
      (Real.continuous_sin.continuousAt).comp (continuousAt_const.div continuousAt_id hx)
    refine hc.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with t ht
    exact (sinInvOrZero_of_ne_zero ht).symm

theorem exists_isBaireClassOne_not_continuous_isSymmetric :
    ∃ f : ℝ → ℝ, IsBaireClassOne f ∧ ¬ Continuous f ∧ ∀ x, IsSymmetricAt f x :=
  ⟨sinInvOrZero, sinInvOrZero_isBaireClassOne, sinInvOrZero_not_continuous,
    sinInvOrZero_isSymmetric⟩

/-- The unit step function: `0` for `x < 0` and `1` for `0 ≤ x`. -/
@[expose]
noncomputable def unitStep (x : ℝ) : ℝ :=
  if x < 0 then 0 else 1

theorem unitStep_def (x : ℝ) : unitStep x = if x < 0 then 0 else 1 := rfl

@[simp]
theorem unitStep_of_neg {x : ℝ} (hx : x < 0) : unitStep x = 0 := by
  simp [unitStep, hx]

@[simp]
theorem unitStep_of_nonneg {x : ℝ} (hx : 0 ≤ x) : unitStep x = 1 := by
  simp [unitStep, not_lt.mpr hx]

/-- `unitStep` is of Baire class one. -/
theorem unitStep_isBaireClassOne : IsBaireClassOne unitStep := by
  rw [isBaireClassOne_iff]
  let g (n : ℕ) (x : ℝ) : ℝ := max 0 (min 1 ((n : ℝ) * x + 1))
  refine ⟨g, fun n ↦ continuous_const.max (continuous_const.min
      ((continuous_const.mul continuous_id).add continuous_const)), fun x ↦ ?_⟩
  by_cases hx : x < 0
  · obtain ⟨N, hN⟩ := exists_nat_ge (1 / (-x))
    have hev : ∀ᶠ n in Filter.atTop, g n x = unitStep x := by
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hNx : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnx : (n : ℝ) * x + 1 ≤ 0 := by
        have hpos : 0 < -x := neg_pos.mpr hx
        have h1 : 1 / (-x) ≤ (n : ℝ) := hN.trans hNx
        have h2 : 1 ≤ (n : ℝ) * (-x) := (div_le_iff₀ hpos).mp h1
        linarith
      have hmin : min (1 : ℝ) ((n : ℝ) * x + 1) = (n : ℝ) * x + 1 := min_eq_right (by linarith)
      dsimp [g]
      rw [hmin, max_eq_left hnx, unitStep_of_neg hx]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · have hx0 : 0 ≤ x := not_lt.mp hx
    have hconst : (fun n : ℕ ↦ g n x) = fun _ ↦ unitStep x := by
      ext n
      have h1 : 1 ≤ (n : ℝ) * x + 1 := by nlinarith
      dsimp [g]
      rw [min_eq_left h1, max_eq_right zero_le_one, unitStep_of_nonneg hx0]
    rw [hconst]
    exact tendsto_const_nhds

/-- `unitStep` is not continuous (it jumps at `0`). -/
theorem unitStep_not_continuous : ¬ Continuous unitStep := by
  intro hc
  let x : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) + 1))
  have hx_tend : Tendsto x Filter.atTop (𝓝 0) := by
    dsimp [x]
    simp only [one_div]
    simpa using (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).neg
  have hlim : Tendsto (fun n ↦ unitStep (x n)) Filter.atTop (𝓝 (unitStep 0)) :=
    (hc.continuousAt (x := 0)).tendsto.comp hx_tend
  have hval : (fun n ↦ unitStep (x n)) = fun _ ↦ 0 := funext fun n ↦
    unitStep_of_neg (by dsimp [x]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  rw [hval, unitStep_of_nonneg le_rfl] at hlim
  exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℝ))) hlim)

/-- `unitStep` is locally almost quasicontinuous on `ℝ`. -/
theorem unitStep_isLocallyAlmostQuasicontinuous : IsLocallyAlmostQuasicontinuous unitStep := by
  rw [isLocallyAlmostQuasicontinuous_iff_isOpen]
  intro x V hVo hxV
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hsub : Set.Iio (0 : ℝ) ⊆ unitStep ⁻¹' V := fun y hy ↦ by
      rw [Set.mem_preimage, unitStep_of_neg hy]
      simpa [unitStep_of_neg hx] using hxV
    have hint : Set.Iio (0 : ℝ) ⊆ interior (closure (unitStep ⁻¹' V)) :=
      interior_maximal (hsub.trans subset_closure) isOpen_Iio
    exact subset_closure (hint hx)
  · have hsub : Set.Ici (0 : ℝ) ⊆ unitStep ⁻¹' V := fun y hy ↦ by
      rw [Set.mem_preimage, unitStep_of_nonneg hy]
      simpa [unitStep_of_nonneg le_rfl] using hxV
    have hint : Set.Ioi (0 : ℝ) ⊆ interior (closure (unitStep ⁻¹' V)) :=
      interior_maximal ((Set.Ioi_subset_Ici le_rfl).trans (hsub.trans subset_closure)) isOpen_Ioi
    have h0 : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by simp [closure_Ioi]
    exact closure_mono hint h0
  · have hsub : Set.Ioi (0 : ℝ) ⊆ unitStep ⁻¹' V := fun y hy ↦ by
      rw [Set.mem_preimage, unitStep_of_nonneg hy.le]
      simpa [unitStep_of_nonneg hx.le] using hxV
    have hint : Set.Ioi (0 : ℝ) ⊆ interior (closure (unitStep ⁻¹' V)) :=
      interior_maximal (hsub.trans subset_closure) isOpen_Ioi
    exact subset_closure (hint hx)

theorem exists_isBaireClassOne_not_continuous_isLocallyAlmostQuasicontinuous :
    ∃ f : ℝ → ℝ, IsBaireClassOne f ∧ ¬ Continuous f ∧ IsLocallyAlmostQuasicontinuous f :=
  ⟨unitStep, unitStep_isBaireClassOne, unitStep_not_continuous,
    unitStep_isLocallyAlmostQuasicontinuous⟩

/-- Three candidate weak continuity properties—graph continuity, symmetric second differences,
and local almost quasicontinuity—each admit discontinuous Baire class one witnesses. -/
theorem baireClassOne_candidate_failures :
    (∃ f : ℝ → ℝ, IsBaireClassOne f ∧ ¬ Continuous f ∧ IsGraphContinuous f) ∧
    (∃ f : ℝ → ℝ, IsBaireClassOne f ∧ ¬ Continuous f ∧ ∀ x, IsSymmetricAt f x) ∧
    (∃ f : ℝ → ℝ, IsBaireClassOne f ∧ ¬ Continuous f ∧ IsLocallyAlmostQuasicontinuous f) :=
  ⟨exists_isBaireClassOne_not_continuous_isGraphContinuous,
    exists_isBaireClassOne_not_continuous_isSymmetric,
    exists_isBaireClassOne_not_continuous_isLocallyAlmostQuasicontinuous⟩

end FirstResultsCandidates

/-! ### 3. Continuity of Baire Class One Locally Almost Continuous Maps (`s05_baire.tex`) -/

section BaireLocallyAlmostContinuous

/-- If `f` is continuous at `c` and `c ∈ closure (f ⁻¹' V)`, then `f c ∈ closure V`. -/
theorem mem_closure_of_continuousAt_of_mem_closure_preimage {f : ℝ → ℝ} {c : ℝ} {V : Set ℝ}
    (hf : ContinuousAt f c) (hc : c ∈ closure (f ⁻¹' V)) :
    f c ∈ closure V := by
  by_contra hnot
  have hnhds : f ⁻¹' (closure V)ᶜ ∈ 𝓝 c :=
    hf.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hnot)
  obtain ⟨U, hUV, hUo, hcU⟩ := _root_.mem_nhds_iff.mp hnhds
  obtain ⟨y, hyU, hypre⟩ := (_root_.mem_closure_iff.mp hc) U hUo hcU
  exact (hUV hyU) (subset_closure hypre)

/-- Every Baire class one, locally almost continuous function `f : ℝ → ℝ` is continuous. -/
theorem continuous_of_isBaireClassOne_of_isLocallyAlmostContinuous {f : ℝ → ℝ}
    (hf1 : IsBaireClassOne f) (hf2 : IsLocallyAlmostContinuous f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  let Vx : Set ℝ := Metric.ball (f x) (ε / 3)
  have hx_int : x ∈ interior (closure (f ⁻¹' Vx)) :=
    hf2 x Vx (Metric.ball_mem_nhds (f x) (by positivity))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
  by_contra hge
  push Not at hge
  let Vy : Set ℝ := Metric.ball (f y) (ε / 3)
  have hy_int : y ∈ interior (closure (f ⁻¹' Vy)) :=
    hf2 y Vy (Metric.ball_mem_nhds (f y) (by positivity))
  let J : Set ℝ := Metric.ball x δ ∩ interior (closure (f ⁻¹' Vy))
  have hJ_open : IsOpen J := Metric.isOpen_ball.inter isOpen_interior
  obtain ⟨c, hc_cont, hcJ⟩ := (baire_continuity_real hf1).2.exists_mem_open hJ_open ⟨y, hy, hy_int⟩
  have hcx : c ∈ closure (f ⁻¹' Vx) := interior_subset (hball hcJ.1)
  have hcy : c ∈ closure (f ⁻¹' Vy) := interior_subset hcJ.2
  have hfcx : f c ∈ closure Vx :=
    mem_closure_of_continuousAt_of_mem_closure_preimage hc_cont hcx
  have hfcy : f c ∈ closure Vy :=
    mem_closure_of_continuousAt_of_mem_closure_preimage hc_cont hcy
  have hdx : dist (f c) (f x) ≤ ε / 3 :=
    Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hfcx)
  have hdy : dist (f c) (f y) ≤ ε / 3 :=
    Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hfcy)
  have htri : dist (f y) (f x) ≤ dist (f c) (f y) + dist (f c) (f x) := by
    calc
      dist (f y) (f x) ≤ dist (f y) (f c) + dist (f c) (f x) := dist_triangle _ _ _
      _ = dist (f c) (f y) + dist (f c) (f x) := by rw [dist_comm (f y) (f c)]
  linarith

theorem continuous_of_isBaireClassOne_of_isTauQContinuous {f : ℝ → ℝ}
    (hf1 : IsBaireClassOne f) (hf2 : IsTauQContinuous f) : Continuous f :=
  continuous_of_isBaireClassOne_of_isLocallyAlmostContinuous hf1 hf2.isLocallyAlmostContinuous

theorem continuous_of_isBaireClassOne_of_isTauHContinuous {f : ℝ → ℝ}
    (hf1 : IsBaireClassOne f) (hf2 : IsTauHContinuous f) : Continuous f :=
  continuous_of_isBaireClassOne_of_isTauQContinuous hf1 hf2.isTauQContinuous

theorem continuous_of_isBaireClassOne_of_isQContinuous {f : ℝ → ℝ}
    (hf1 : IsBaireClassOne f) (hf2 : IsQContinuous f) : Continuous f :=
  continuous_of_isBaireClassOne_of_isTauQContinuous hf1 hf2.isTauQContinuous

theorem continuous_of_isBaireClassOne_of_isBilaterallyQContinuous {f : ℝ → ℝ}
    (hf1 : IsBaireClassOne f) (hf2 : IsBilaterallyQContinuous f) : Continuous f :=
  continuous_of_isBaireClassOne_of_isQContinuous hf1 hf2.isQContinuous

end BaireLocallyAlmostContinuous

/-! ### 4. Darboux Failure Beyond $\mathbb{Q}$-Continuity (`s06_darboux.tex`) -/

section DarbouxSeparation

/-- Every uniform limit of Darboux functions maps each open interval `(a, b)` with `f a ≠ f b`
into a subset whose closure contains the open interval between `f a` and `f b`. -/
theorem IsUnifLimDarboux.uIoo_subset_closure_image_Ioo {f : ℝ → ℝ} (hf : IsUnifLimDarboux f)
    {a b : ℝ} (hab : a < b) (hfab : f a ≠ f b) :
    Set.uIoo (f a) (f b) ⊆ closure (f '' Set.Ioo a b) := by
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g, hgD, hgt⟩ := hf
  have hya : f a ≠ y := fun h ↦ by subst h; exact Set.left_notMem_uIoo hy
  have hyb : f b ≠ y := fun h ↦ by subst h; exact Set.right_notMem_uIoo hy
  let δ : ℝ := min (ε / 2) (min |y - f a| |y - f b| / 2)
  have hδ : 0 < δ := by
    have ha_pos : 0 < |y - f a| := abs_pos.mpr (sub_ne_zero.mpr hya.symm)
    have hb_pos : 0 < |y - f b| := abs_pos.mpr (sub_ne_zero.mpr hyb.symm)
    exact lt_min (by positivity) (by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hgt δ hδ)
  have hda : |f a - g N a| < δ := by
    simpa [Real.dist_eq] using hN N le_rfl a
  have hdb : |f b - g N b| < δ := by
    simpa [Real.dist_eq] using hN N le_rfl b
  have hy_uIoo : y ∈ Set.uIoo (g N a) (g N b) := by
    have hδa : δ ≤ |y - f a| / 2 := (min_le_right _ _).trans (by gcongr; exact min_le_left _ _)
    have hδb : δ ≤ |y - f b| / 2 := (min_le_right _ _).trans (by gcongr; exact min_le_right _ _)
    rw [abs_sub_lt_iff] at hda hdb
    rcases lt_or_gt_of_ne hfab with hfab_lt | hfab_gt
    · rw [Set.uIoo_of_lt hfab_lt] at hy
      have hga : g N a < y := by
        rw [abs_of_pos (sub_pos.mpr hy.1)] at hδa
        linarith
      have hgb : y < g N b := by
        rw [abs_of_neg (sub_neg.mpr hy.2)] at hδb
        linarith
      exact Set.Ioo_subset_uIoo ⟨hga, hgb⟩
    · rw [Set.uIoo_of_gt hfab_gt] at hy
      have hgb : g N b < y := by
        rw [abs_of_pos (sub_pos.mpr hy.1)] at hδb
        linarith
      have hga : y < g N a := by
        rw [abs_of_neg (sub_neg.mpr hy.2)] at hδa
        linarith
      exact Set.Ioo_subset_uIoo' ⟨hgb, hga⟩
  obtain ⟨x, hx, hgx⟩ := isDarboux_iff_Ioo.mp (hgD N) a b hab hy_uIoo
  refine ⟨f x, Set.mem_image_of_mem f hx, ?_⟩
  have hdx : dist (f x) (g N x) < δ := hN N le_rfl x
  rw [hgx, dist_comm] at hdx
  exact lt_trans hdx (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))

/-- Any `{0, 1}`-valued function taking distinct values at endpoints `a < b` cannot be a uniform
limit of Darboux functions. -/
theorem not_isUnifLimDarboux_indicator_of_range {f : ℝ → ℝ}
    (hrange : Set.range f ⊆ {(0 : ℝ), 1}) {a b : ℝ} (hab : a < b) (hfab : f a ≠ f b) :
    ¬ IsUnifLimDarboux f := by
  intro hf
  have hsub := hf.uIoo_subset_closure_image_Ioo hab hfab
  have himg : f '' Set.Ioo a b ⊆ {(0 : ℝ), 1} :=
    (Set.image_subset_range f (Set.Ioo a b)).trans hrange
  have hcl : closure (f '' Set.Ioo a b) ⊆ {(0 : ℝ), 1} :=
    closure_minimal himg (isClosed_singleton.union isClosed_singleton)
  have hmem : (1 / 2 : ℝ) ∈ Set.uIoo (f a) (f b) := by
    have hfa : f a = 0 ∨ f a = 1 := hrange (Set.mem_range_self a)
    have hfb : f b = 0 ∨ f b = 1 := hrange (Set.mem_range_self b)
    rcases hfa with ha0 | ha1 <;> rcases hfb with hb0 | hb1
    · exact absurd (ha0.trans hb0.symm) hfab
    · rw [ha0, hb1]; exact Set.Ioo_subset_uIoo ⟨by norm_num, by norm_num⟩
    · rw [ha1, hb0]; exact Set.Ioo_subset_uIoo' ⟨by norm_num, by norm_num⟩
    · exact absurd (ha1.trans hb1.symm) hfab
  have h01 : (1 / 2 : ℝ) ∈ ({(0 : ℝ), 1} : Set ℝ) := hcl (hsub hmem)
  norm_num at h01

/-- There exists a $\tau_{\mathcal{H}}$-continuous function that does not belong to
$\mathcal{U}$. -/
theorem exists_isTauHContinuous_not_isUnifLimDarboux :
    ∃ f : ℝ → ℝ, IsTauHContinuous f ∧ ¬ IsUnifLimDarboux f := by
  obtain ⟨HB, h1HB, b, hb_eq⟩ := Real.exists_hamelBasis_one_mem
  let b₀ : HB := ⟨1, h1HB⟩
  let H : ℝ →+ ℝ := hamelCoordAddMonoidHom b b₀
  have hH_rat : ∀ x : ℝ, ∃ q : ℚ, H x = (q : ℝ) := fun x ↦ ⟨hamelCoord b b₀ x, rfl⟩
  have hH_sqrt2 : √2 ∉ Set.range H := by
    rintro ⟨x, hx⟩
    obtain ⟨q, hq⟩ := hH_rat x
    exact irrational_sqrt_two ⟨q, hq.symm.trans hx⟩
  let A : Set ℝ := H ⁻¹' Set.Iio (√2)
  let f : ℝ → ℝ := Set.indicator A 1
  have hA_open : IsOpen[tauH] A :=
    @Continuous.isOpen_preimage ℝ ℝ tauH inferInstance H
      (continuous_tauH_of_addMonoidHom H) (Set.Iio (√2)) isOpen_Iio
  have hAc_eq : Aᶜ = H ⁻¹' Set.Ioi (√2) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, not_lt, A]
    constructor
    · intro hle
      exact lt_of_le_of_ne hle fun heq ↦ hH_sqrt2 ⟨x, heq.symm⟩
    · exact le_of_lt
  have hAc_open : IsOpen[tauH] Aᶜ := by
    rw [hAc_eq]
    exact @Continuous.isOpen_preimage ℝ ℝ tauH inferInstance H
      (continuous_tauH_of_addMonoidHom H) (Set.Ioi (√2)) isOpen_Ioi
  have hf_tauH : IsTauHContinuous f := by
    rw [isTauHContinuous_iff_isOpen]
    intro V _
    by_cases h1 : (1 : ℝ) ∈ V <;> by_cases h0 : (0 : ℝ) ∈ V
    · have hpre : f ⁻¹' V = Set.univ := by
        ext x; by_cases hx : x ∈ A <;> simp [f, hx, h1, h0]
      rw [hpre]; exact @isOpen_univ ℝ tauH
    · have hpre : f ⁻¹' V = A := by
        ext x; by_cases hx : x ∈ A <;> simp [f, hx, h1, h0]
      rw [hpre]; exact hA_open
    · have hpre : f ⁻¹' V = Aᶜ := by
        ext x; by_cases hx : x ∈ A <;> simp [f, hx, h1, h0]
      rw [hpre]; exact hAc_open
    · have hpre : f ⁻¹' V = ∅ := by
        ext x; by_cases hx : x ∈ A <;> simp [f, hx, h1, h0]
      rw [hpre]; exact @isOpen_empty ℝ tauH
  have hH1 : H 1 = 1 := by
    have h1 : hamelCoord b b₀ 1 = 1 := by
      simpa [hb_eq b₀] using hamelCoord_basis_self b b₀
    change (hamelCoord b b₀ 1 : ℝ) = 1
    simp [h1]
  have hH2 : H 2 = 2 := by
    calc
      H 2 = H (1 + 1) := by norm_num
      _ = H 1 + H 1 := H.map_add 1 1
      _ = 2 := by rw [hH1]; norm_num
  have hsqrt_gt1 : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt_lt2 : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have haA : (1 : ℝ) ∈ A := by
    change H 1 < √2
    rw [hH1]
    exact hsqrt_gt1
  have hbA : (2 : ℝ) ∉ A := by
    change ¬ H 2 < √2
    rw [hH2]
    exact not_lt.mpr hsqrt_lt2.le
  have hrange : Set.range f ⊆ {(0 : ℝ), 1} := by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ A <;> simp [f, hx]
  have hf_not_U : ¬ IsUnifLimDarboux f :=
    not_isUnifLimDarboux_indicator_of_range hrange (by norm_num : (1 : ℝ) < 2)
      (by simp [f, haA, hbA])
  exact ⟨f, hf_tauH, hf_not_U⟩

/-- There exists a $\tau_{\mathbb{Q}}$-continuous function that does not belong to $\mathcal{U}$. -/
theorem exists_isTauQContinuous_not_isUnifLimDarboux :
    ∃ f : ℝ → ℝ, IsTauQContinuous f ∧ ¬ IsUnifLimDarboux f :=
  let ⟨f, hfH, hfU⟩ := exists_isTauHContinuous_not_isUnifLimDarboux
  ⟨f, hfH.isTauQContinuous, hfU⟩

/-- There exists a locally almost continuous function that does not belong to $\mathcal{U}$. -/
theorem exists_isLocallyAlmostContinuous_not_isUnifLimDarboux :
    ∃ f : ℝ → ℝ, IsLocallyAlmostContinuous f ∧ ¬ IsUnifLimDarboux f :=
  let ⟨f, hfQ, hfU⟩ := exists_isTauQContinuous_not_isUnifLimDarboux
  ⟨f, hfQ.isLocallyAlmostContinuous, hfU⟩

end DarbouxSeparation

end Papers.arxiv_2608_16942

end
