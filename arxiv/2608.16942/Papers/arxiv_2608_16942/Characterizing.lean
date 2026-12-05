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

public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.DiscreteSubset
public import Papers.arxiv_2608_16942.Defs

import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Characterizing $\mathbb{Q}$-Continuity Notions on Rational Lines

This module formalizes the rational-line and rational-segment characterizations of
$\tau_{\mathbb{Q}}$-continuity, bilateral $\mathbb{Q}$-continuity, and $\mathbb{Q}$-continuity
from Section 4 (`s12_characterizing.tex`) of Gabriel Istrate's paper *"On the Cauchy-Hamel
Continuity of Real Functions"* (`arXiv:2608.16942`):

1. **Characterization of $\tau_{\mathbb{Q}}$-continuity**: a function `f : ℝ → ℝ` is
   $\tau_{\mathbb{Q}}$-continuous if and only if its restriction to every rational affine line
   `ratLine x y` (`x < y`) is continuous in the subspace topology, if and only if its restriction to
   every rational affine segment `ratSeg x y` (`x < y`) is continuous in the subspace topology
   (`isTauQContinuous_tfae`).
2. **Global chordwise characterization of bilateral $\mathbb{Q}$-continuity**: `f : ℝ → ℝ` is
   bilaterally $\mathbb{Q}$-continuous if and only if for every `x < y` there exists a globally
   continuous function `G : ℝ → ℝ` agreeing with `f` on `ratLine x y`
   (`isBilaterallyQContinuous_iff_forall_exists_continuous_ratLine`), realized constructively via
   the line-restricted limit `bilateralQWitness`.
3. **Global chordwise characterization of $\mathbb{Q}$-continuity**: `f : ℝ → ℝ` is
   $\mathbb{Q}$-continuous if and only if there exists a family `G : ℝ → ℝ → ℝ → ℝ` such that for
   every `x < y`, `G x y` agrees with `f` on `ratLine x y`, every point of `ratLine x y` is a
   continuity point of `G x y`, and the joint discontinuity locus
   `{z : ℝ | ∃ x y : ℝ, x < y ∧ ¬ ContinuousAt (G x y) z}` is closed and discrete — equivalently
   has no accumulation points in `ℝ` (`isQContinuous_iff_forall_exists_witness`,
   `isQContinuous_tfae_line_witness`), realized constructively via the two-sided line-limit
   witness `qWitness`.

## Main declarations

* `ratSeg_eq_ratLine_inter_Icc_of_mem`, `exists_mem_ratLine_btwn`.
* `isClosed_and_isDiscrete_iff_not_accPt`,
  `isClosed_and_isDiscrete_iff_forall_exists_Ioo`.
* `isTauQContinuous_tfae`, `isTauQContinuous_iff_forall_continuous_ratLine`,
  `isTauQContinuous_iff_forall_continuous_ratSeg`,
  `isTauQContinuous_iff_forall_continuousOn_ratLine`,
  `isTauQContinuous_iff_forall_continuousOn_ratSeg`.
* `bilateralQWitness`, `isBilaterallyQContinuous_iff_forall_exists_continuous_ratLine`.
* `qWitness`, `qWitnessDiscontinuitySet`, `qWitness_eq_and_continuousAt_of_mem_ratLine`,
  `disjoint_qWitnessDiscontinuitySet_Ioo_left`, `disjoint_qWitnessDiscontinuitySet_Ioo_right`,
  `isQContinuous_iff_forall_exists_witness`, `isQContinuous_tfae_line_witness`.

## Source correspondence

* `s12_characterizing.tex`:
  - `\label{thm:qcont-char}`: `isTauQContinuous_tfae`,
    `isTauQContinuous_iff_forall_continuous_ratLine`,
    `isTauQContinuous_iff_forall_continuous_ratSeg`,
    `isTauQContinuous_iff_forall_continuousOn_ratLine`,
    `isTauQContinuous_iff_forall_continuousOn_ratSeg`.
  - `\label{character-qcont}` parts (1) & (2):
    `bilateralQWitness`, `isBilaterallyQContinuous_iff_forall_exists_continuous_ratLine`.
  - `\label{character-qcont}` parts (3) & (4):
    `qWitness`, `qWitnessDiscontinuitySet`,
    `\label{lem:Gab-continuous-on-line}` (`qWitness_eq_and_continuousAt_of_mem_ratLine`),
    `\label{lem:D-no-left-accumulation}` (`disjoint_qWitnessDiscontinuitySet_Ioo_left` and right
    analog `disjoint_qWitnessDiscontinuitySet_Ioo_right`),
    `isBilaterallyQContinuousAt_of_not_mem_discontinuitySet`,
    `isQContinuousAt_of_isolated_discontinuitySet`,
    `isQContinuous_iff_forall_exists_witness`, `isQContinuous_tfae_line_witness`.

-/

@[expose] public section

namespace Papers.arxiv_2608_16942

open Filter Function Metric Set TopologicalSpace
open scoped Topology

/-! ### 1. Rational Line Helpers and Discreteness Criteria -/

section Helpers

/-- For any two points `u ≤ v` on the rational affine line `ratLine a b`, the rational segment
`ratSeg u v` equals `ratLine a b ∩ Set.Icc u v`. -/
theorem ratSeg_eq_ratLine_inter_Icc_of_mem {a b u v : ℝ}
    (hu : u ∈ ratLine a b) (hv : v ∈ ratLine a b) (huv : u ≤ v) :
    ratSeg u v = ratLine a b ∩ Set.Icc u v := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · ext t
    simp only [mem_ratSeg, mem_inter_iff, mem_Icc]
    constructor
    · rintro ⟨q, _, _, rfl⟩
      have htu : (q : ℝ) * u + (1 - (q : ℝ)) * u = u := by ring
      rw [htu]
      exact ⟨hu, le_rfl, le_rfl⟩
    · rintro ⟨_, h1, h2⟩
      rw [le_antisymm h2 h1]
      exact ⟨1, zero_le_one, le_rfl, by ring⟩
  · rw [ratSeg_eq_ratLine_inter_Icc hlt.le, ratLine_eq_of_mem hu hv hlt.ne]

/-- Every nondegenerate open interval `(u, v)` meets `ratLine a b` whenever `a ≠ b`. -/
theorem exists_mem_ratLine_btwn {a b u v : ℝ} (hab : a ≠ b) (huv : u < v) :
    ∃ t ∈ ratLine a b, u < t ∧ t < v := by
  obtain ⟨t, htL, htu, htv⟩ := (dense_ratLine hab).exists_mem_open
    (isOpen_Ioo (a := u) (b := v)) ⟨(u + v) / 2, by linarith, by linarith⟩
  exact ⟨t, htL, htu, htv⟩

private lemma nhdsWithin_ratLine_neBot {a b z : ℝ} (hab : a ≠ b) :
    (𝓝[ratLine a b] z).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (dense_ratLine hab z)

private lemma nhdsWithin_ratLine_Iio_neBot {a b z : ℝ} (hab : a ≠ b) :
    (𝓝[ratLine a b ∩ Set.Iio z] z).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, _root_.mem_closure_iff]
  intro U hUo hzU
  obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.mp hUo z hzU
  obtain ⟨t, htL, htl, htr⟩ := exists_mem_ratLine_btwn hab (sub_lt_self z hr)
  refine ⟨t, hrball ?_, htL, htr⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

private lemma nhdsWithin_ratLine_Ioi_neBot {a b z : ℝ} (hab : a ≠ b) :
    (𝓝[ratLine a b ∩ Set.Ioi z] z).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, _root_.mem_closure_iff]
  intro U hUo hzU
  obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.mp hUo z hzU
  obtain ⟨t, htL, htl, htr⟩ := exists_mem_ratLine_btwn hab (lt_add_of_pos_right z hr)
  refine ⟨t, hrball ?_, htL, htl⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- A subset `D : Set ℝ` is closed and discrete if and only if it has no accumulation points in
`ℝ`. -/
theorem isClosed_and_isDiscrete_iff_not_accPt (D : Set ℝ) :
    (IsClosed D ∧ IsDiscrete D) ↔ ∀ z : ℝ, ¬ AccPt z (𝓟 D) := by
  rw [isClosed_and_discrete_iff]
  refine forall_congr' fun z ↦ ?_
  rw [AccPt, not_neBot, disjoint_iff]

/-- A subset `D : Set ℝ` is closed and discrete if and only if every `w : ℝ` admits an open
interval `(w - ε, w + ε)` intersecting `D` in at most `{w}`. -/
theorem isClosed_and_isDiscrete_iff_forall_exists_Ioo (D : Set ℝ) :
    (IsClosed D ∧ IsDiscrete D) ↔
      ∀ w : ℝ, ∃ ε : ℝ, 0 < ε ∧ D ∩ Set.Ioo (w - ε) (w + ε) ⊆ {w} := by
  constructor
  · rintro ⟨hclosed, hdisc⟩ w
    by_cases hw : w ∈ D
    · obtain ⟨U, hUo, hUD⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hdisc w hw
      have hwU : w ∈ U := (hUD.symm.subset (Set.mem_singleton w)).1
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo w hwU
      rw [Real.ball_eq_Ioo] at hball
      refine ⟨ε, hε, (Set.inter_subset_inter_right D hball).trans ?_⟩
      rw [Set.inter_comm] at hUD
      exact hUD.subset
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl w hw
      rw [Real.ball_eq_Ioo] at hball
      refine ⟨ε, hε, fun z hz ↦ False.elim (hball hz.2 hz.1)⟩
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro w hw
      obtain ⟨ε, hε, hsub⟩ := h w
      refine ⟨ε, hε, fun z hz hzw ↦ ?_⟩
      rw [Real.ball_eq_Ioo] at hz
      have hzw' : z = w := hsub ⟨hzw, hz⟩
      exact hw (hzw' ▸ hzw)
    · rw [isDiscrete_iff_forall_mem_exists_isOpen]
      intro w hw
      obtain ⟨ε, hε, hsub⟩ := h w
      refine ⟨Set.Ioo (w - ε) (w + ε), isOpen_Ioo, Subset.antisymm ?_ ?_⟩
      · rw [Set.inter_comm]
        exact hsub
      · intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        exact ⟨⟨by linarith, by linarith⟩, hw⟩

end Helpers

/-! ### 2. Characterization of $\tau_{\mathbb{Q}}$-Continuity (`\label{thm:qcont-char}`) -/

section TauQCharacterization

/-- **Characterization of $\tau_{\mathbb{Q}}$-continuity on rational lines and segments**:
for `f : ℝ → ℝ`, the following are equivalent:
1. `f` is $\tau_{\mathbb{Q}}$-continuous;
2. for every `x < y`, `f` restricted to `ratLine x y` is continuous in the subspace topology;
3. for every `x < y`, `f` restricted to `ratSeg x y` is continuous in the subspace topology. -/
theorem isTauQContinuous_tfae (f : ℝ → ℝ) :
    List.TFAE [
      IsTauQContinuous f,
      ∀ x y : ℝ, x < y → Continuous (fun t : ratLine x y ↦ f t.1),
      ∀ x y : ℝ, x < y → Continuous (fun t : ratSeg x y ↦ f t.1)] := by
  tfae_have 1 → 2 := by
    intro hf x y hxy
    rw [continuous_def]
    intro V hVo
    have hVtau : IsOpen[tauQ] (f ⁻¹' V) := isTauQContinuous_iff_isOpen.mp hf V hVo
    rw [Metric.isOpen_iff]
    rintro ⟨a, haL⟩ haV
    have hdne : x - y ≠ 0 := sub_ne_zero.mpr hxy.ne
    obtain ⟨ε, hε, hdir⟩ := isOpen_tauQ_iff_abs.mp hVtau a haV (x - y) hdne
    have hdp : 0 < |x - y| := abs_pos.mpr hdne
    refine ⟨ε * |x - y|, mul_pos hε hdp, fun ⟨t, htL⟩ hdist ↦ ?_⟩
    rw [mem_preimage]
    obtain ⟨qa, rfl⟩ := mem_ratLine_iff_exists_add_mul.mp haL
    obtain ⟨qt, rfl⟩ := mem_ratLine_iff_exists_add_mul.mp htL
    have hsub : x + (qt : ℝ) * (y - x) =
        (x + (qa : ℝ) * (y - x)) + ((qa - qt : ℚ) : ℝ) * (x - y) := by
      push_cast; ring
    have hq_abs : |((qa - qt : ℚ) : ℝ)| < ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hdist
      have hdiff : x + (qt : ℝ) * (y - x) - (x + (qa : ℝ) * (y - x)) =
          ((qa - qt : ℚ) : ℝ) * (x - y) := by
        push_cast; ring
      rw [hdiff, abs_mul] at hdist
      exact lt_of_mul_lt_mul_right hdist hdp.le
    simpa [hsub] using hdir (qa - qt) hq_abs
  tfae_have 2 → 1 := by
    intro hf
    rw [isTauQContinuous_iff_isOpen]
    intro V hVo a ha h hh
    rcases lt_or_gt_of_ne hh with hh_neg | hh_pos
    · have hcont := hf (a + h) a (by linarith)
      have haL : a ∈ ratLine (a + h) a := right_mem_ratLine (a + h) a
      have haV : (fun t : ratLine (a + h) a ↦ f t.1) ⟨a, haL⟩ ∈ V := ha
      have hnhds : (fun t : ratLine (a + h) a ↦ f t.1) ⁻¹' V ∈ 𝓝 ⟨a, haL⟩ :=
        (hcont.continuousAt (x := ⟨a, haL⟩)).preimage_mem_nhds (hVo.mem_nhds haV)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      have hhabs : 0 < |h| := abs_pos.mpr hh
      refine ⟨δ / |h|, div_pos hδ hhabs, fun q hq0 hq ↦ ?_⟩
      have hmemL : a + (q : ℝ) * h ∈ ratLine (a + h) a := by
        refine mem_ratLine.mpr ⟨q, ?_⟩
        ring
      have hdist : dist (⟨a + (q : ℝ) * h, hmemL⟩ : ratLine (a + h) a) ⟨a, haL⟩ < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hq0]
        exact (mul_lt_mul_of_pos_right hq hhabs).trans_eq (div_mul_cancel₀ _ hhabs.ne')
      exact hball hdist
    · have hcont := hf a (a + h) (by linarith)
      have haL : a ∈ ratLine a (a + h) := left_mem_ratLine a (a + h)
      have haV : (fun t : ratLine a (a + h) ↦ f t.1) ⟨a, haL⟩ ∈ V := ha
      have hnhds : (fun t : ratLine a (a + h) ↦ f t.1) ⁻¹' V ∈ 𝓝 ⟨a, haL⟩ :=
        (hcont.continuousAt (x := ⟨a, haL⟩)).preimage_mem_nhds (hVo.mem_nhds haV)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      have hhabs : 0 < |h| := abs_pos.mpr hh
      refine ⟨δ / |h|, div_pos hδ hhabs, fun q hq0 hq ↦ ?_⟩
      have hmemL : a + (q : ℝ) * h ∈ ratLine a (a + h) := by
        refine mem_ratLine_iff_exists_add_mul.mpr ⟨q, ?_⟩
        ring
      have hdist : dist (⟨a + (q : ℝ) * h, hmemL⟩ : ratLine a (a + h)) ⟨a, haL⟩ < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hq0]
        exact (mul_lt_mul_of_pos_right hq hhabs).trans_eq (div_mul_cancel₀ _ hhabs.ne')
      exact hball hdist
  tfae_have 2 → 3 := by
    intro hf x y hxy
    have hcont : ContinuousOn f (ratLine x y) :=
      continuousOn_iff_continuous_domRestrict.mpr (hf x y hxy)
    exact continuousOn_iff_continuous_domRestrict.mp (hcont.mono (ratSeg_subset_ratLine x y))
  tfae_have 3 → 2 := by
    intro hf x y hxy
    refine continuousOn_iff_continuous_domRestrict.mp ?_
    intro a ha
    obtain ⟨u, huL, -, hua⟩ := exists_mem_ratLine_btwn hxy.ne (sub_lt_self a zero_lt_one)
    obtain ⟨v, hvL, hav, -⟩ := exists_mem_ratLine_btwn hxy.ne (lt_add_of_pos_right a zero_lt_one)
    have hcu : ContinuousWithinAt f (ratSeg u a) a :=
      (continuousOn_iff_continuous_domRestrict.mpr (hf u a hua)) a (right_mem_ratSeg u a)
    have hcv : ContinuousWithinAt f (ratSeg a v) a :=
      (continuousOn_iff_continuous_domRestrict.mpr (hf a v hav)) a (left_mem_ratSeg a v)
    have hc_union : ContinuousWithinAt f (ratSeg u a ∪ ratSeg a v) a := hcu.union hcv
    have hsub : ratLine x y ∩ Set.Ioo u v ⊆ ratSeg u a ∪ ratSeg a v := by
      rintro t ⟨htL, htu, htv⟩
      rcases le_total t a with hta | hat
      · left
        rw [ratSeg_eq_ratLine_inter_Icc_of_mem huL ha hua.le]
        exact ⟨htL, htu.le, hta⟩
      · right
        rw [ratSeg_eq_ratLine_inter_Icc_of_mem ha hvL hav.le]
        exact ⟨htL, hat, htv.le⟩
    have hc_inter : ContinuousWithinAt f (ratLine x y ∩ Set.Ioo u v) a :=
      hc_union.mono hsub
    exact (continuousWithinAt_inter'
      (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hua, hav⟩))).mp hc_inter
  tfae_finish

/-- A function `f : ℝ → ℝ` is $\tau_{\mathbb{Q}}$-continuous if and only if its restriction to every
rational affine line `ratLine x y` (`x < y`) is continuous in the subspace topology. -/
theorem isTauQContinuous_iff_forall_continuous_ratLine (f : ℝ → ℝ) :
    IsTauQContinuous f ↔ ∀ x y : ℝ, x < y → Continuous (fun t : ratLine x y ↦ f t.1) :=
  (isTauQContinuous_tfae f).out 1 2

/-- A function `f : ℝ → ℝ` is $\tau_{\mathbb{Q}}$-continuous if and only if its restriction to every
rational affine segment `ratSeg x y` (`x < y`) is continuous in the subspace topology. -/
theorem isTauQContinuous_iff_forall_continuous_ratSeg (f : ℝ → ℝ) :
    IsTauQContinuous f ↔ ∀ x y : ℝ, x < y → Continuous (fun t : ratSeg x y ↦ f t.1) :=
  (isTauQContinuous_tfae f).out 1 3

/-- `ContinuousOn` formulation of $\tau_{\mathbb{Q}}$-continuity on rational lines. -/
theorem isTauQContinuous_iff_forall_continuousOn_ratLine (f : ℝ → ℝ) :
    IsTauQContinuous f ↔ ∀ x y : ℝ, x < y → ContinuousOn f (ratLine x y) := by
  rw [isTauQContinuous_iff_forall_continuous_ratLine]
  exact forall₃_congr fun _ _ _ ↦ continuousOn_iff_continuous_domRestrict.symm

/-- `ContinuousOn` formulation of $\tau_{\mathbb{Q}}$-continuity on rational segments. -/
theorem isTauQContinuous_iff_forall_continuousOn_ratSeg (f : ℝ → ℝ) :
    IsTauQContinuous f ↔ ∀ x y : ℝ, x < y → ContinuousOn f (ratSeg x y) := by
  rw [isTauQContinuous_iff_forall_continuous_ratSeg]
  exact forall₃_congr fun _ _ _ ↦ continuousOn_iff_continuous_domRestrict.symm

end TauQCharacterization

/-! ### 3. Bilateral $\mathbb{Q}$-Continuity via Global Continuous Chordwise Witnesses -/

section BilateralCharacterization

/-- The limit `lim_{z → t, z ∈ ratLine a b} f z` used to extend `f|_{ratLine a b}` to a globally
continuous witness when `f` is bilaterally $\mathbb{Q}$-continuous. -/
noncomputable def bilateralQWitness (f : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  limUnder (𝓝[ratLine a b] t) f

theorem bilateralQWitness_def (f : ℝ → ℝ) (a b t : ℝ) :
    bilateralQWitness f a b t = limUnder (𝓝[ratLine a b] t) f := rfl

private lemma bilateralQWitness_eqOn_Ioo {f g : ℝ → ℝ} {a b u v : ℝ} (hab : a ≠ b)
    (hu : u ∈ ratLine a b) (hv : v ∈ ratLine a b) (huv : u < v)
    (hg : ContinuousOn g (Set.Icc u v)) (hgeq : ∀ s ∈ ratSeg u v, g s = f s) :
    ∀ w ∈ Set.Ioo u v, bilateralQWitness f a b w = g w := by
  intro w hw
  have : (𝓝[ratLine a b] w).NeBot := nhdsWithin_ratLine_neBot hab
  have hg_at : ContinuousAt g w := hg.continuousAt (Icc_mem_nhds hw.1 hw.2)
  have ht_g : Tendsto g (𝓝[ratLine a b] w) (𝓝 (g w)) :=
    hg_at.tendsto.mono_left nhdsWithin_le_nhds
  have hev : g =ᶠ[𝓝[ratLine a b] w] f := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [isOpen_Ioo.mem_nhds hw] with s hsIoo hsL
    apply hgeq
    rw [ratSeg_eq_ratLine_inter_Icc_of_mem hu hv huv.le]
    exact ⟨hsL, hsIoo.1.le, hsIoo.2.le⟩
  exact (ht_g.congr' hev).limUnder_eq

/-- If `f` is bilaterally $\mathbb{Q}$-continuous and `a < b`, then `bilateralQWitness f a b` is
continuous on `ℝ` and agrees with `f` on `ratLine a b`. -/
theorem continuous_bilateralQWitness_of_isBilaterallyQContinuous {f : ℝ → ℝ}
    (hf : IsBilaterallyQContinuous f) {a b : ℝ} (hab : a < b) :
    Continuous (bilateralQWitness f a b) ∧ ∀ t ∈ ratLine a b, bilateralQWitness f a b t = f t := by
  have hcont : Continuous (bilateralQWitness f a b) := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨ε, hε, hbil⟩ := hf t
    obtain ⟨x, hxL, hxt1, hxt2⟩ := exists_mem_ratLine_btwn hab.ne (sub_lt_self t hε)
    obtain ⟨y, hyL, hty1, hty2⟩ := exists_mem_ratLine_btwn hab.ne (lt_add_of_pos_right t hε)
    obtain ⟨g, hg, hgeq⟩ := hbil x y hxt1.le (hxt2.trans hty1) hty2.le
    have heq : ∀ w ∈ Set.Ioo x y, bilateralQWitness f a b w = g w :=
      bilateralQWitness_eqOn_Ioo hab.ne hxL hyL (hxt2.trans hty1) hg hgeq
    have hgat : ContinuousAt g t := hg.continuousAt (Icc_mem_nhds hxt2 hty1)
    exact hgat.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hxt2, hty1⟩) heq)
  refine ⟨hcont, fun t htL ↦ ?_⟩
  obtain ⟨ε, hε, hbil⟩ := hf t
  obtain ⟨x, hxL, hxt1, hxt2⟩ := exists_mem_ratLine_btwn hab.ne (sub_lt_self t hε)
  obtain ⟨y, hyL, hty1, hty2⟩ := exists_mem_ratLine_btwn hab.ne (lt_add_of_pos_right t hε)
  obtain ⟨g, hg, hgeq⟩ := hbil x y hxt1.le (hxt2.trans hty1) hty2.le
  rw [bilateralQWitness_eqOn_Ioo hab.ne hxL hyL (hxt2.trans hty1) hg hgeq t ⟨hxt2, hty1⟩]
  apply hgeq
  rw [ratSeg_eq_ratLine_inter_Icc_of_mem hxL hyL (hxt2.trans hty1).le]
  exact ⟨htL, hxt2.le, hty1.le⟩

/-- **Global chordwise characterization of bilateral $\mathbb{Q}$-continuity**: `f : ℝ → ℝ` is
bilaterally $\mathbb{Q}$-continuous if and only if for every `x < y` there exists a continuous
function `G : ℝ → ℝ` matching `f` on `ratLine x y`. -/
theorem isBilaterallyQContinuous_iff_forall_exists_continuous_ratLine (f : ℝ → ℝ) :
    IsBilaterallyQContinuous f ↔
      ∀ x y : ℝ, x < y → ∃ G : ℝ → ℝ, Continuous G ∧ ∀ t ∈ ratLine x y, G t = f t := by
  constructor
  · intro hf x y hxy
    exact ⟨bilateralQWitness f x y,
      continuous_bilateralQWitness_of_isBilaterallyQContinuous hf hxy⟩
  · intro h x₀
    refine ⟨1, zero_lt_one, fun y z _ hyz _ ↦ ?_⟩
    obtain ⟨G, hGc, hGeq⟩ := h y z hyz
    exact ⟨G, hGc.continuousOn, fun t ht ↦ hGeq t (ratSeg_subset_ratLine y z ht)⟩

end BilateralCharacterization

/-! ### 4. $\mathbb{Q}$-Continuity via Chordwise Witnesses with Closed Discrete Discontinuity
Locus -/

section QContinuityCharacterization

/-- Two-sided line-limit witness `G_{a,b}(z)` constructed from `f : ℝ → ℝ`: equals `α` when both
the left and right limits of `f` along `ratLine a b` at `z` exist and equal `α`, and `0`
otherwise. -/
noncomputable def qWitness (f : ℝ → ℝ) (a b z : ℝ) : ℝ := by
  classical
  exact if h : ∃ α : ℝ,
      Tendsto f (𝓝[ratLine a b ∩ Set.Iio z] z) (𝓝 α) ∧
      Tendsto f (𝓝[ratLine a b ∩ Set.Ioi z] z) (𝓝 α)
    then Classical.choose h else 0

/-- The joint discontinuity set `{z : ℝ | ∃ x y : ℝ, x < y ∧ ¬ ContinuousAt (G x y) z}` of a
chordwise family `G : ℝ → ℝ → ℝ → ℝ`. -/
def qWitnessDiscontinuitySet (G : ℝ → ℝ → ℝ → ℝ) : Set ℝ :=
  {z : ℝ | ∃ x y : ℝ, x < y ∧ ¬ ContinuousAt (G x y) z}

theorem qWitnessDiscontinuitySet_def (G : ℝ → ℝ → ℝ → ℝ) :
    qWitnessDiscontinuitySet G = {z : ℝ | ∃ x y : ℝ, x < y ∧ ¬ ContinuousAt (G x y) z} := rfl

@[simp, grind =]
theorem mem_qWitnessDiscontinuitySet {G : ℝ → ℝ → ℝ → ℝ} {z : ℝ} :
    z ∈ qWitnessDiscontinuitySet G ↔ ∃ x y : ℝ, x < y ∧ ¬ ContinuousAt (G x y) z := Iff.rfl

theorem qWitness_eq_of_tendsto {f : ℝ → ℝ} {a b z α : ℝ} (hab : a ≠ b)
    (hL : Tendsto f (𝓝[ratLine a b ∩ Set.Iio z] z) (𝓝 α))
    (hR : Tendsto f (𝓝[ratLine a b ∩ Set.Ioi z] z) (𝓝 α)) :
    qWitness f a b z = α := by
  dsimp only [qWitness]
  split_ifs with h'
  · have : (𝓝[ratLine a b ∩ Set.Iio z] z).NeBot := nhdsWithin_ratLine_Iio_neBot hab
    exact tendsto_nhds_unique (Classical.choose_spec h').1 hL
  · exact False.elim (h' ⟨α, hL, hR⟩)

/-- When the two-sided rational-line limits at `z` do not both exist and agree, `qWitness f a b z`
takes the fallback value `0`. -/
theorem qWitness_eq_zero_of_not_tendsto {f : ℝ → ℝ} {a b z : ℝ}
    (h : ¬ ∃ α : ℝ,
      Tendsto f (𝓝[ratLine a b ∩ Set.Iio z] z) (𝓝 α) ∧
      Tendsto f (𝓝[ratLine a b ∩ Set.Ioi z] z) (𝓝 α)) :
    qWitness f a b z = 0 := by
  dsimp only [qWitness]
  split_ifs
  rfl

private lemma qWitness_eqOn_Ioo_of_continuousOn {f h : ℝ → ℝ} {a b u v : ℝ} (hab : a ≠ b)
    (hu : u ∈ ratLine a b) (hv : v ∈ ratLine a b) (huv : u < v)
    (hh : ContinuousOn h (Set.Icc u v)) (hheq : ∀ t ∈ ratSeg u v, h t = f t) :
    (∀ z ∈ Set.Ioo u v, qWitness f a b z = h z) ∧
      (∀ z ∈ Set.Ioo u v, ContinuousAt (qWitness f a b) z) := by
  have heq : ∀ z ∈ Set.Ioo u v, qWitness f a b z = h z := by
    intro z hz
    have hhat : ContinuousAt h z := hh.continuousAt (Icc_mem_nhds hz.1 hz.2)
    have hev_left : h =ᶠ[𝓝[ratLine a b ∩ Set.Iio z] z] f := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [isOpen_Ioo.mem_nhds hz] with s hsIoo hs
      apply hheq
      rw [ratSeg_eq_ratLine_inter_Icc_of_mem hu hv huv.le]
      exact ⟨hs.1, hsIoo.1.le, hsIoo.2.le⟩
    have hev_right : h =ᶠ[𝓝[ratLine a b ∩ Set.Ioi z] z] f := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [isOpen_Ioo.mem_nhds hz] with s hsIoo hs
      apply hheq
      rw [ratSeg_eq_ratLine_inter_Icc_of_mem hu hv huv.le]
      exact ⟨hs.1, hsIoo.1.le, hsIoo.2.le⟩
    have hL : Tendsto f (𝓝[ratLine a b ∩ Set.Iio z] z) (𝓝 (h z)) :=
      (hhat.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_left
    have hR : Tendsto f (𝓝[ratLine a b ∩ Set.Ioi z] z) (𝓝 (h z)) :=
      (hhat.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_right
    exact qWitness_eq_of_tendsto hab hL hR
  refine ⟨heq, fun z hz ↦ ?_⟩
  have hhat : ContinuousAt h z := hh.continuousAt (Icc_mem_nhds hz.1 hz.2)
  exact hhat.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hz) heq)

/-- If `f` is $\mathbb{Q}$-continuous at `w ∈ ratLine a b` (`a < b`), then `qWitness f a b w = f w`
and `qWitness f a b` is continuous at `w`. -/
theorem qWitness_eq_and_continuousAt_of_mem_ratLine {f : ℝ → ℝ} {a b w : ℝ}
    (hw : IsQContinuousAt f w) (hab : a < b) (hwL : w ∈ ratLine a b) :
    qWitness f a b w = f w ∧ ContinuousAt (qWitness f a b) w := by
  obtain ⟨εL, hεL, hleft⟩ := hw.1
  obtain ⟨εR, hεR, hright⟩ := hw.2
  obtain ⟨u, huL, hu1, hu2⟩ := exists_mem_ratLine_btwn hab.ne (sub_lt_self w hεL)
  obtain ⟨v, hvL, hv1, hv2⟩ := exists_mem_ratLine_btwn hab.ne (lt_add_of_pos_right w hεR)
  obtain ⟨hL_fn, hhLc, hhLeq⟩ := hleft u w hu1 hu2 le_rfl
  obtain ⟨hR_fn, hhRc, hhReq⟩ := hright w v le_rfl hv1 hv2
  have hhLw : hL_fn w = f w := hhLeq w (right_mem_ratSeg u w)
  have hhRw : hR_fn w = f w := hhReq w (left_mem_ratSeg w v)
  have hG_left : ∀ z ∈ Set.Ioo u w, qWitness f a b z = hL_fn z :=
    (qWitness_eqOn_Ioo_of_continuousOn hab.ne huL hwL hu2 hhLc hhLeq).1
  have hG_right : ∀ z ∈ Set.Ioo w v, qWitness f a b z = hR_fn z :=
    (qWitness_eqOn_Ioo_of_continuousOn hab.ne hwL hvL hv1 hhRc hhReq).1
  have hIoo_l_nhds_line : Set.Ioo u w ∈ 𝓝[ratLine a b ∩ Set.Iio w] w := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Ioi u, isOpen_Ioi, hu2, fun s hs ↦ ⟨hs.1, hs.2.2⟩⟩
  have hIoo_r_nhds_line : Set.Ioo w v ∈ 𝓝[ratLine a b ∩ Set.Ioi w] w := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio v, isOpen_Iio, hv1, fun s hs ↦ ⟨hs.2.2, hs.1⟩⟩
  have hL : Tendsto f (𝓝[ratLine a b ∩ Set.Iio w] w) (𝓝 (f w)) := by
    have ht1 : Tendsto hL_fn (𝓝[Set.Icc u w] w) (𝓝 (f w)) := by
      rw [← hhLw]
      exact hhLc w ⟨hu2.le, le_rfl⟩
    have hle : 𝓝[ratLine a b ∩ Set.Iio w] w ≤ 𝓝[Set.Icc u w] w :=
      nhdsWithin_le_iff.mpr (mem_of_superset hIoo_l_nhds_line Set.Ioo_subset_Icc_self)
    have hev : hL_fn =ᶠ[𝓝[ratLine a b ∩ Set.Iio w] w] f := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [isOpen_Ioi.mem_nhds hu2] with s hsIoi hs
      apply hhLeq
      rw [ratSeg_eq_ratLine_inter_Icc_of_mem huL hwL hu2.le]
      exact ⟨hs.1, hsIoi.le, hs.2.le⟩
    exact (ht1.mono_left hle).congr' hev
  have hR : Tendsto f (𝓝[ratLine a b ∩ Set.Ioi w] w) (𝓝 (f w)) := by
    have ht1 : Tendsto hR_fn (𝓝[Set.Icc w v] w) (𝓝 (f w)) := by
      rw [← hhRw]
      exact hhRc w ⟨le_rfl, hv1.le⟩
    have hle : 𝓝[ratLine a b ∩ Set.Ioi w] w ≤ 𝓝[Set.Icc w v] w :=
      nhdsWithin_le_iff.mpr (mem_of_superset hIoo_r_nhds_line Set.Ioo_subset_Icc_self)
    have hev : hR_fn =ᶠ[𝓝[ratLine a b ∩ Set.Ioi w] w] f := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [isOpen_Iio.mem_nhds hv1] with s hsIio hs
      apply hhReq
      rw [ratSeg_eq_ratLine_inter_Icc_of_mem hwL hvL hv1.le]
      exact ⟨hs.1, hs.2.le, hsIio.le⟩
    exact (ht1.mono_left hle).congr' hev
  have hGw : qWitness f a b w = f w := qWitness_eq_of_tendsto hab.ne hL hR
  refine ⟨hGw, ?_⟩
  have hG_Iio : Tendsto (qWitness f a b) (𝓝[Set.Iio w] w) (𝓝 (f w)) := by
    have ht1 : Tendsto hL_fn (𝓝[Set.Icc u w] w) (𝓝 (f w)) := by
      rw [← hhLw]; exact hhLc w ⟨hu2.le, le_rfl⟩
    have hmem_l : Set.Ioo u w ∈ 𝓝[Set.Iio w] w := by
      rw [mem_nhdsWithin]
      exact ⟨Set.Ioi u, isOpen_Ioi, hu2, fun s hs ↦ ⟨hs.1, hs.2⟩⟩
    have hle : 𝓝[Set.Iio w] w ≤ 𝓝[Set.Icc u w] w :=
      nhdsWithin_le_iff.mpr (mem_of_superset hmem_l Set.Ioo_subset_Icc_self)
    have hev : hL_fn =ᶠ[𝓝[Set.Iio w] w] qWitness f a b :=
      Filter.eventually_of_mem hmem_l fun z hz ↦ (hG_left z hz).symm
    exact (ht1.mono_left hle).congr' hev
  have hG_Ioi : Tendsto (qWitness f a b) (𝓝[Set.Ioi w] w) (𝓝 (f w)) := by
    have ht1 : Tendsto hR_fn (𝓝[Set.Icc w v] w) (𝓝 (f w)) := by
      rw [← hhRw]; exact hhRc w ⟨le_rfl, hv1.le⟩
    have hmem_r : Set.Ioo w v ∈ 𝓝[Set.Ioi w] w := by
      rw [mem_nhdsWithin]
      exact ⟨Set.Iio v, isOpen_Iio, hv1, fun s hs ↦ ⟨hs.2, hs.1⟩⟩
    have hle : 𝓝[Set.Ioi w] w ≤ 𝓝[Set.Icc w v] w :=
      nhdsWithin_le_iff.mpr (mem_of_superset hmem_r Set.Ioo_subset_Icc_self)
    have hev : hR_fn =ᶠ[𝓝[Set.Ioi w] w] qWitness f a b :=
      Filter.eventually_of_mem hmem_r fun z hz ↦ (hG_right z hz).symm
    exact (ht1.mono_left hle).congr' hev
  have hG_Iic : ContinuousWithinAt (qWitness f a b) (Set.Iic w) w := by
    have hins : Set.Iic w = insert w (Set.Iio w) := by
      ext z; simp [le_iff_lt_or_eq, eq_comm]
    rw [ContinuousWithinAt, hins, nhdsWithin_insert, tendsto_sup]
    exact ⟨pure_le_nhds _, by rwa [hGw]⟩
  have hG_Ici : ContinuousWithinAt (qWitness f a b) (Set.Ici w) w := by
    have hins : Set.Ici w = insert w (Set.Ioi w) := by
      ext z; simp [le_iff_lt_or_eq]
    rw [ContinuousWithinAt, hins, nhdsWithin_insert, tendsto_sup]
    exact ⟨pure_le_nhds _, by rwa [hGw]⟩
  rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici]
  exact hG_Iic.union hG_Ici

/-- If `ε > 0` witnesses left $\mathbb{Q}$-continuity of `f` at `w`, then
`qWitnessDiscontinuitySet (qWitness f)` is disjoint from `(w - ε, w)`. -/
theorem disjoint_qWitnessDiscontinuitySet_Ioo_left {f : ℝ → ℝ} {w ε : ℝ}
    (hleft : ∀ y z : ℝ, w - ε < y → y < z → z ≤ w →
      ∃ h : ℝ → ℝ, ContinuousOn h (Set.Icc y z) ∧ ∀ t ∈ ratSeg y z, h t = f t) :
    Disjoint (qWitnessDiscontinuitySet (qWitness f)) (Set.Ioo (w - ε) w) := by
  rw [Set.disjoint_left]
  rintro t htD ⟨ht1, ht2⟩
  obtain ⟨a, b, hab, hnot⟩ := htD
  obtain ⟨a₁, ha₁L, ha₁l, ha₁r⟩ := exists_mem_ratLine_btwn hab.ne ht1
  obtain ⟨a₂, ha₂L, ha₂l, ha₂r⟩ := exists_mem_ratLine_btwn hab.ne ht2
  obtain ⟨h, hhc, hheq⟩ := hleft a₁ a₂ ha₁l (ha₁r.trans ha₂l) ha₂r.le
  exact hnot ((qWitness_eqOn_Ioo_of_continuousOn hab.ne ha₁L ha₂L (ha₁r.trans ha₂l) hhc hheq).2
    t ⟨ha₁r, ha₂l⟩)

/-- If `ε > 0` witnesses right $\mathbb{Q}$-continuity of `f` at `w`, then
`qWitnessDiscontinuitySet (qWitness f)` is disjoint from `(w, w + ε)`. -/
theorem disjoint_qWitnessDiscontinuitySet_Ioo_right {f : ℝ → ℝ} {w ε : ℝ}
    (hright : ∀ y z : ℝ, w ≤ y → y < z → z < w + ε →
      ∃ h : ℝ → ℝ, ContinuousOn h (Set.Icc y z) ∧ ∀ t ∈ ratSeg y z, h t = f t) :
    Disjoint (qWitnessDiscontinuitySet (qWitness f)) (Set.Ioo w (w + ε)) := by
  rw [Set.disjoint_left]
  rintro t htD ⟨ht1, ht2⟩
  obtain ⟨a, b, hab, hnot⟩ := htD
  obtain ⟨b₁, hb₁L, hb₁l, hb₁r⟩ := exists_mem_ratLine_btwn hab.ne ht1
  obtain ⟨b₂, hb₂L, hb₂l, hb₂r⟩ := exists_mem_ratLine_btwn hab.ne ht2
  obtain ⟨h, hhc, hheq⟩ := hright b₁ b₂ hb₁l.le (hb₁r.trans hb₂l) hb₂r
  exact hnot ((qWitness_eqOn_Ioo_of_continuousOn hab.ne hb₁L hb₂L (hb₁r.trans hb₂l) hhc hheq).2
    t ⟨hb₁r, hb₂l⟩)

/-- For a $\mathbb{Q}$-continuous function `f`, the joint discontinuity set of `qWitness f` is
closed and discrete. -/
theorem isClosed_and_isDiscrete_qWitnessDiscontinuitySet {f : ℝ → ℝ}
    (hf : IsQContinuous f) :
    IsClosed (qWitnessDiscontinuitySet (qWitness f)) ∧
      IsDiscrete (qWitnessDiscontinuitySet (qWitness f)) := by
  rw [isClosed_and_isDiscrete_iff_forall_exists_Ioo]
  intro w
  obtain ⟨εL, hεL, hleft⟩ := (hf w).1
  obtain ⟨εR, hεR, hright⟩ := (hf w).2
  have hdl := disjoint_qWitnessDiscontinuitySet_Ioo_left hleft
  have hdr := disjoint_qWitnessDiscontinuitySet_Ioo_right hright
  refine ⟨min εL εR, lt_min hεL hεR, fun z ⟨hzD, hz1, hz2⟩ ↦ ?_⟩
  rw [Set.mem_singleton_iff]
  by_contra hzw
  rcases lt_or_gt_of_ne hzw with hlt | hgt
  · exact Set.disjoint_left.mp hdl hzD
      ⟨by linarith [min_le_left εL εR], hlt⟩
  · exact Set.disjoint_left.mp hdr hzD
      ⟨hgt, by linarith [min_le_right εL εR]⟩

/-- If `w` lies outside the closed joint discontinuity set of a chordwise extension family `G`,
then `f` is bilaterally $\mathbb{Q}$-continuous (and hence $\mathbb{Q}$-continuous) at `w`. -/
theorem isBilaterallyQContinuousAt_of_not_mem_discontinuitySet {f : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ → ℝ}
    (h_eq : ∀ x y : ℝ, x < y → ∀ t ∈ ratLine x y, G x y t = f t)
    (h_closed : IsClosed (qWitnessDiscontinuitySet G))
    {w : ℝ} (hw : w ∉ qWitnessDiscontinuitySet G) :
    IsBilaterallyQContinuousAt f w := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h_closed.isOpen_compl w hw
  rw [Real.ball_eq_Ioo] at hball
  refine ⟨ε / 2, half_pos hε, fun y z hy hyz hz ↦ ?_⟩
  refine ⟨G y z, ?_, fun t ht ↦ h_eq y z hyz t (ratSeg_subset_ratLine y z ht)⟩
  intro u hu
  have huIoo : u ∈ Set.Ioo (w - ε) (w + ε) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have huNotD : u ∉ qWitnessDiscontinuitySet G := hball huIoo
  by_contra hnot
  exact huNotD ⟨y, z, hyz, fun hcat ↦ hnot hcat.continuousWithinAt⟩

/-- If `w` is an isolated point (or outside) of `qWitnessDiscontinuitySet G` and every `G x y` is
continuous at every point of `ratLine x y`, then `f` is $\mathbb{Q}$-continuous at `w`. -/
theorem isQContinuousAt_of_isolated_discontinuitySet {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    (h_eq : ∀ x y : ℝ, x < y → ∀ t ∈ ratLine x y, G x y t = f t)
    (h_cont : ∀ x y : ℝ, x < y → ∀ t ∈ ratLine x y, ContinuousAt (G x y) t)
    {w ε : ℝ} (hε : 0 < ε)
    (hiso : qWitnessDiscontinuitySet G ∩ Set.Ioo (w - ε) (w + ε) ⊆ {w}) :
    IsQContinuousAt f w := by
  refine ⟨⟨ε, hε, fun y z hy hyz hz ↦ ?_⟩, ⟨ε, hε, fun y z hy hyz hz ↦ ?_⟩⟩
  · refine ⟨G y z, ?_, fun t ht ↦ h_eq y z hyz t (ratSeg_subset_ratLine y z ht)⟩
    intro u hu
    rcases eq_or_lt_of_le (hu.2.trans hz) with huw | huw
    · have huz : u = z := le_antisymm hu.2 (huw ▸ hz)
      have hcat : ContinuousAt (G y z) u := huz ▸ h_cont y z hyz z (right_mem_ratLine y z)
      exact hcat.continuousWithinAt
    · have hu_notD : u ∉ qWitnessDiscontinuitySet G := fun huD ↦
        huw.ne (hiso ⟨huD, by linarith [hu.1], by linarith⟩)
      by_contra hnot
      exact hu_notD ⟨y, z, hyz, fun hcat ↦ hnot hcat.continuousWithinAt⟩
  · refine ⟨G y z, ?_, fun t ht ↦ h_eq y z hyz t (ratSeg_subset_ratLine y z ht)⟩
    intro u hu
    rcases eq_or_lt_of_le (hy.trans hu.1) with hwu | hwu
    · have huy : u = y := le_antisymm (hwu ▸ hy) hu.1
      have hcat : ContinuousAt (G y z) u := huy ▸ h_cont y z hyz y (left_mem_ratLine y z)
      exact hcat.continuousWithinAt
    · have hu_notD : u ∉ qWitnessDiscontinuitySet G := fun huD ↦
        hwu.ne' (hiso ⟨huD, by linarith, by linarith [hu.2]⟩)
      by_contra hnot
      exact hu_notD ⟨y, z, hyz, fun hcat ↦ hnot hcat.continuousWithinAt⟩

/-- **Global chordwise characterization of $\mathbb{Q}$-continuity**: `f : ℝ → ℝ` is
$\mathbb{Q}$-continuous if and only if there exists a family `G : ℝ → ℝ → ℝ → ℝ` such that for
every `x < y`, `G x y` agrees with `f` on `ratLine x y`, every point of `ratLine x y` is a
continuity point of `G x y`, and the joint discontinuity locus
`{z : ℝ | ∃ x y : ℝ, x < y ∧ ¬ ContinuousAt (G x y) z}` is closed and discrete. -/
theorem isQContinuous_iff_forall_exists_witness (f : ℝ → ℝ) :
    IsQContinuous f ↔
      ∃ G : ℝ → ℝ → ℝ → ℝ,
        (∀ x y : ℝ, x < y → ∀ t ∈ ratLine x y, G x y t = f t) ∧
        (∀ x y : ℝ, x < y → ∀ t ∈ ratLine x y, ContinuousAt (G x y) t) ∧
        IsClosed {z : ℝ | ∃ x y : ℝ, x < y ∧ ¬ ContinuousAt (G x y) z} ∧
        IsDiscrete {z : ℝ | ∃ x y : ℝ, x < y ∧ ¬ ContinuousAt (G x y) z} := by
  constructor
  · intro hf
    have hc := isClosed_and_isDiscrete_qWitnessDiscontinuitySet hf
    refine ⟨qWitness f, ?_, ?_, hc.1, hc.2⟩
    · intro x y hxy t htL
      exact (qWitness_eq_and_continuousAt_of_mem_ratLine (hf t) hxy htL).1
    · intro x y hxy t htL
      exact (qWitness_eq_and_continuousAt_of_mem_ratLine (hf t) hxy htL).2
  · rintro ⟨G, h_eq, h_cont, h_closed, h_disc⟩ w
    have hdisj := (isClosed_and_isDiscrete_iff_forall_exists_Ioo
      (qWitnessDiscontinuitySet G)).mp ⟨h_closed, h_disc⟩ w
    obtain ⟨ε, hε, hiso⟩ := hdisj
    exact isQContinuousAt_of_isolated_discontinuitySet h_eq h_cont hε hiso

/-- Equivalent formulations of the global chordwise characterization of $\mathbb{Q}$-continuity
using Mathlib's `IsDiscrete` and absence of accumulation points (`AccPt`). -/
theorem isQContinuous_tfae_line_witness (f : ℝ → ℝ) :
    List.TFAE [
      IsQContinuous f,
      ∃ G : ℝ → ℝ → ℝ → ℝ,
        (∀ x y : ℝ, x < y → ∀ t ∈ ratLine x y, G x y t = f t) ∧
        (∀ x y : ℝ, x < y → ∀ t ∈ ratLine x y, ContinuousAt (G x y) t) ∧
        IsClosed (qWitnessDiscontinuitySet G) ∧
        IsDiscrete (qWitnessDiscontinuitySet G),
      ∃ G : ℝ → ℝ → ℝ → ℝ,
        (∀ x y : ℝ, x < y → ∀ t ∈ ratLine x y, G x y t = f t) ∧
        (∀ x y : ℝ, x < y → ∀ t ∈ ratLine x y, ContinuousAt (G x y) t) ∧
        ∀ z : ℝ, ¬ AccPt z (𝓟 (qWitnessDiscontinuitySet G))] := by
  tfae_have 1 ↔ 2 := isQContinuous_iff_forall_exists_witness f
  tfae_have 2 ↔ 3 := by
    refine exists_congr fun G ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    exact isClosed_and_isDiscrete_iff_not_accPt (qWitnessDiscontinuitySet G)
  tfae_finish

end QContinuityCharacterization

end Papers.arxiv_2608_16942

end
