module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Y. Zhong, "Contact Large Deviations of
   Stochastic Vector Bundles", arXiv:2609.19679 (v1), https://arxiv.org/abs/2609.19679. Original
   paper copyright (c) 2026 D. Y. Zhong, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.IntervalGartnerEllis

import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Basic
import TauCeti.Data.EReal.Operations

/-!
# Essential-Smoothness Bridge for the Interval Gärtner–Ellis Theorem

Bridges the paper's essential-smoothness hypothesis on an open interval `(a, b) ⊆ [-∞, +∞]`
containing `0` (Theorem 4.18 of `arXiv:2609.19679v1`) to the canonical
`PaperLib` Gärtner–Ellis module `PaperLib.Probability.LargeDeviations.IntervalGartnerEllis`,
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19679

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

/-- **Essential smoothness** on `D : Set ℝ`: `D` is open, convex, and nonempty, `Λ` is
differentiable on `D`, and `|deriv Λ q| → ∞` along `𝓝[D] b` for every boundary point
`b ∈ frontier D`. -/
def IsEssentiallySmoothOn (D : Set ℝ) (Λ : ℝ → ℝ) : Prop :=
  IsOpen D ∧ Convex ℝ D ∧ D.Nonempty ∧ DifferentiableOn ℝ Λ D ∧
    ∀ b ∈ frontier D, Tendsto (fun q ↦ |deriv Λ q|) (𝓝[D] b) atTop

/-- Definitional unfolding of `IsEssentiallySmoothOn`. -/
theorem isEssentiallySmoothOn_def (D : Set ℝ) (Λ : ℝ → ℝ) :
    IsEssentiallySmoothOn D Λ ↔
      IsOpen D ∧ Convex ℝ D ∧ D.Nonempty ∧ DifferentiableOn ℝ Λ D ∧
        ∀ b ∈ frontier D, Tendsto (fun q ↦ |deriv Λ q|) (𝓝[D] b) atTop := by rfl

/-- Openness of the real open interval `{t : ℝ | a < (t : EReal) ∧ (t : EReal) < b}`. -/
theorem isOpen_ereal_Ioo (a b : EReal) :
    IsOpen {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b} := by
  have h1 : IsOpen {t : ℝ | a < (t : EReal)} := by
    cases a with
    | bot => simp [EReal.bot_lt_coe]
    | coe r => simp only [EReal.coe_lt_coe_iff]; exact isOpen_Ioi
    | top => simp
  have h2 : IsOpen {t : ℝ | (t : EReal) < b} := by
    cases b with
    | bot => simp
    | coe r => simp only [EReal.coe_lt_coe_iff]; exact isOpen_Iio
    | top => simp [EReal.coe_lt_top]
  exact h1.inter h2

/-- Convexity of the real open interval `{t : ℝ | a < (t : EReal) ∧ (t : EReal) < b}`. -/
theorem convex_ereal_Ioo (a b : EReal) :
    Convex ℝ {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b} := by
  have h1 : Convex ℝ {t : ℝ | a < (t : EReal)} := by
    cases a with
    | bot => simp [EReal.bot_lt_coe, convex_univ]
    | coe r => simp only [EReal.coe_lt_coe_iff]; exact convex_Ioi r
    | top => simp [convex_empty]
  have h2 : Convex ℝ {t : ℝ | (t : EReal) < b} := by
    cases b with
    | bot => simp [convex_empty]
    | coe r => simp only [EReal.coe_lt_coe_iff]; exact convex_Iio r
    | top => simp [EReal.coe_lt_top, convex_univ]
  exact h1.inter h2

/-- Every globally differentiable function `Λ : ℝ → ℝ` is essentially smooth on `Set.univ`. -/
theorem isEssentiallySmoothOn_univ_of_differentiable {Λ : ℝ → ℝ} (hΛ : Differentiable ℝ Λ) :
    IsEssentiallySmoothOn Set.univ Λ :=
  ⟨isOpen_univ, convex_univ, ⟨0, trivial⟩, hΛ.differentiableOn, fun _ hb ↦ by simp at hb⟩

/-- Convex combination inequality for `ProbabilityTheory.legendreIntervalRate a b Λ`. -/
theorem legendreIntervalRate_combo_le (a b : EReal) (Λ : ℝ → ℝ) {x y : ℝ} {p q : ℝ≥0}
    (hpq : p + q = 1) :
    ProbabilityTheory.legendreIntervalRate a b Λ ((p : ℝ) * x + (q : ℝ) * y) ≤
      (p : ℝ≥0∞) * ProbabilityTheory.legendreIntervalRate a b Λ x +
        (q : ℝ≥0∞) * ProbabilityTheory.legendreIntervalRate a b Λ y := by
  rw [ProbabilityTheory.legendreIntervalRate_def]
  refine sSup_le ?_
  rintro _ ⟨t, hta, htb, rfl⟩
  have hpqR : (p : ℝ) + (q : ℝ) = 1 := by exact_mod_cast hpq
  have hsplit : t * ((p : ℝ) * x + (q : ℝ) * y) - Λ t =
      (p : ℝ) * (t * x - Λ t) + (q : ℝ) * (t * y - Λ t) := by
    calc t * ((p : ℝ) * x + (q : ℝ) * y) - Λ t
        = t * ((p : ℝ) * x + (q : ℝ) * y) - ((p : ℝ) + (q : ℝ)) * Λ t := by rw [hpqR, one_mul]
      _ = (p : ℝ) * (t * x - Λ t) + (q : ℝ) * (t * y - Λ t) := by ring
  calc ENNReal.ofReal (t * ((p : ℝ) * x + (q : ℝ) * y) - Λ t)
      ≤ ENNReal.ofReal ((p : ℝ) * (t * x - Λ t)) +
          ENNReal.ofReal ((q : ℝ) * (t * y - Λ t)) := hsplit ▸ ENNReal.ofReal_add_le
    _ = (p : ℝ≥0∞) * ENNReal.ofReal (t * x - Λ t) +
          (q : ℝ≥0∞) * ENNReal.ofReal (t * y - Λ t) := by
        rw [ENNReal.ofReal_mul p.coe_nonneg, ENNReal.ofReal_mul q.coe_nonneg,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    _ ≤ (p : ℝ≥0∞) * ProbabilityTheory.legendreIntervalRate a b Λ x +
          (q : ℝ≥0∞) * ProbabilityTheory.legendreIntervalRate a b Λ y := by
        gcongr
        · exact ProbabilityTheory.le_legendreIntervalRate hta htb x
        · exact ProbabilityTheory.le_legendreIntervalRate hta htb y

private lemma exists_pos_neg_in_ereal_Ioo {a b : EReal} (ha : a < 0) (hb : 0 < b) :
    ∃ δ > 0, (a < ((δ : ℝ) : EReal) ∧ ((δ : ℝ) : EReal) < b) ∧
      (a < ((-δ : ℝ) : EReal) ∧ ((-δ : ℝ) : EReal) < b) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_ereal_Ioo a b) 0 ⟨ha, hb⟩
  refine ⟨r / 2, half_pos hr, hball ?_, hball ?_⟩ <;>
    simp [Metric.mem_ball, abs_of_pos hr, half_lt_self hr]

/-- When `a < 0 < b`, `Λ 0 = 0`, and `HasDerivAt Λ x₀ 0`, `legendreIntervalRate a b Λ x > 0`
for every `x ≠ x₀`. -/
theorem legendreIntervalRate_pos_of_ne_deriv_zero {a b : EReal} {Λ : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b) (hΛ0 : Λ 0 = 0) {x₀ : ℝ} (hderiv : HasDerivAt Λ x₀ 0)
    {x : ℝ} (hx : x ≠ x₀) :
    0 < ProbabilityTheory.legendreIntervalRate a b Λ x := by
  let D : Set ℝ := {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b}
  let η : ℝ := |x - x₀| / 2
  have hη : 0 < η := half_pos (abs_pos.mpr (sub_ne_zero.mpr hx))
  have hopen : IsOpen D := isOpen_ereal_Ioo a b
  have hslope : Tendsto (fun q ↦ q⁻¹ * Λ q) (𝓝[≠] 0) (𝓝 x₀) := by
    simpa [slope_def_field, hΛ0, div_eq_inv_mul] using hderiv.tendsto_slope_zero
  have hev : ∀ᶠ q in 𝓝[≠] 0, q ∈ D ∧ |q⁻¹ * Λ q - x₀| < η := by
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨ha, hb⟩),
      Metric.tendsto_nhds.mp hslope η hη] with q hq1 hq2
    exact ⟨hq1, by simpa [Real.dist_eq] using hq2⟩
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  let s : ℝ := if x₀ < x then δ / 2 else -(δ / 2)
  have hs_ne : s ≠ 0 := by dsimp only [s]; split_ifs <;> linarith
  obtain ⟨hs_mem, hs_bound⟩ := hδ_spec (by
    dsimp only [s]; rw [Real.dist_eq, sub_zero]
    split_ifs <;> simp only [abs_neg, abs_of_pos (half_pos hδ), half_lt_self hδ]) hs_ne
  have hs_abs : |Λ s - s * x₀| < η * |s| := by
    have h1 := mul_lt_mul_of_pos_left hs_bound (abs_pos.mpr hs_ne)
    rwa [← abs_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul, mul_comm |s| η] at h1
  have hs_prod : s * (x - x₀) = 2 * η * |s| := by
    dsimp only [s, η]; rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [ite_eq_right hlt.not_gt, abs_of_neg (sub_neg.mpr hlt), abs_neg,
        abs_of_pos (half_pos hδ)]; ring
    · rw [ite_eq_left hgt, abs_of_pos (sub_pos.mpr hgt), abs_of_pos (half_pos hδ)]; ring
  have hpos : 0 < s * x - Λ s := by
    have hrew : s * x - Λ s = s * (x - x₀) - (Λ s - s * x₀) := by ring
    linarith [le_abs_self (Λ s - s * x₀), mul_pos hη (abs_pos.mpr hs_ne)]
  exact (ENNReal.ofReal_pos.mpr hpos).trans_le
    (ProbabilityTheory.le_legendreIntervalRate hs_mem.1 hs_mem.2 x)

private lemma mem_closure_deriv_image_of_legendreIntervalRate_ne_top {a b : EReal} {Λ : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b)
    (hsmooth : IsEssentiallySmoothOn {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b} Λ)
    (hconv : ConvexOn ℝ {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b} Λ)
    {x : ℝ} (hx : ProbabilityTheory.legendreIntervalRate a b Λ x ≠ ∞) :
    x ∈ closure (deriv Λ '' {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b}) := by
  let D : Set ℝ := {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b}
  have h0 : (0 : ℝ) ∈ D := ⟨ha, hb⟩
  have hdiff_at : ∀ q ∈ D, DifferentiableAt ℝ Λ q := fun q hq ↦
    hsmooth.2.2.2.1.differentiableAt (hsmooth.1.mem_nhds hq)
  have hJ_ord : (deriv Λ '' D).OrdConnected := hsmooth.2.1.ordConnected.image_deriv hdiff_at
  by_contra hx_not
  rw [Metric.mem_closure_iff] at hx_not; push Not at hx_not
  obtain ⟨r, hr, hball_disj⟩ := hx_not
  have hside : (∀ q ∈ D, deriv Λ q ≤ x - r) ∨ (∀ q ∈ D, x + r ≤ deriv Λ q) := by
    have hsplit : ∀ y ∈ deriv Λ '' D, y ≤ x - r ∨ x + r ≤ y := fun y hy ↦ by
      have hyb := hball_disj y hy
      rw [Real.dist_eq] at hyb
      exact (le_abs'.1 hyb).symm.imp (fun h ↦ by linarith) (fun h ↦ by linarith)
    by_cases hleft : ∀ q ∈ D, deriv Λ q ≤ x - r
    · exact Or.inl hleft
    · push Not at hleft
      obtain ⟨q₁, hq₁, hq₁_gt⟩ := hleft
      have hq₁_ge : x + r ≤ deriv Λ q₁ :=
        (hsplit _ (mem_image_of_mem _ hq₁)).resolve_left (not_le.2 hq₁_gt)
      refine Or.inr fun q₂ hq₂ ↦ (hsplit _ (mem_image_of_mem _ hq₂)).resolve_left fun hle ↦ ?_
      have hx_mem : x ∈ deriv Λ '' D :=
        hJ_ord.out (mem_image_of_mem _ hq₂) (mem_image_of_mem _ hq₁) ⟨by linarith, by linarith⟩
      exact hr.not_ge (by simpa using hball_disj x hx_mem)
  obtain ⟨δ₀, hδ₀, hδ₀_mem, hnδ₀_mem⟩ := exists_pos_neg_in_ereal_Ioo ha hb
  rcases hside with hle | hge
  · by_cases hbdd : BddAbove D
    · let b₀ : ℝ := sSup D
      have hb_cl : b₀ ∈ closure D := csSup_mem_closure ⟨0, h0⟩ hbdd
      have hb_not : b₀ ∉ interior D := fun hmem ↦ by
        obtain ⟨s, hs, hs_sub⟩ := Metric.isOpen_iff.1 hsmooth.1 b₀ (hsmooth.1.interior_eq ▸ hmem)
        exact (by linarith : b₀ < b₀ + s / 2).not_ge (le_csSup hbdd (hs_sub (by
          simp [Metric.mem_ball, abs_of_pos hs, half_lt_self hs])))
      have hb_pos : 0 < b₀ := hδ₀.trans_le (le_csSup hbdd hδ₀_mem)
      have hne : (𝓝[D] b₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hb_cl
      have hev_bd : ∀ᶠ q in 𝓝[D] b₀, |deriv Λ q| ≤ max |deriv Λ 0| |x - r| := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hb_pos)]
          with q hq hq0
        have hm1 : deriv Λ 0 ≤ deriv Λ q := hconv.monotoneOn_deriv hdiff_at h0 hq hq0.le
        have hm2 : deriv Λ q ≤ x - r := hle q hq
        exact abs_le.2 ⟨by linarith [neg_abs_le (deriv Λ 0), le_max_left |deriv Λ 0| |x - r|],
          hm2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
      have hev_top := (tendsto_atTop.1 (hsmooth.2.2.2.2 b₀ ⟨hb_cl, hb_not⟩))
        (max |deriv Λ 0| |x - r| + 1)
      obtain ⟨q, hq1, hq2⟩ := @Filter.Eventually.exists _ _ _ hne (hev_bd.and hev_top)
      linarith
    · have hIci : Ici (0 : ℝ) ⊆ D := fun q hq ↦ by
        rcases eq_or_lt_of_le hq with rfl | _
        · exact h0
        · obtain ⟨q', hq', hqq'⟩ := not_bddAbove_iff.1 hbdd q
          exact hsmooth.2.1.ordConnected.out h0 hq' ⟨hq, hqq'.le⟩
      lift ProbabilityTheory.legendreIntervalRate a b Λ x to ℝ≥0 using hx with R hR
      obtain ⟨q, hq⟩ := exists_nat_gt (((R : ℝ) + |Λ 0| + 1) / r)
      have hq_pos : 0 < ((q : ℝ) + 1) := by positivity
      obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_slope Λ hq_pos
        (hsmooth.2.2.2.1.continuousOn.mono (Icc_subset_Ici_self.trans hIci))
        (hsmooth.2.2.2.1.mono (Ioo_subset_Icc_self.trans (Icc_subset_Ici_self.trans hIci)))
      have hc_le : deriv Λ c ≤ x - r := hle c (hIci hc.1.le)
      rw [hderiv_c, sub_zero, div_le_iff₀ hq_pos, sub_mul, mul_comm x _, mul_comm r _] at hc_le
      have hge_R : ((q : ℝ) + 1) * x - Λ ((q : ℝ) + 1) ≤ (R : ℝ) := by
        have hq_mem := hIci hq_pos.le
        have hle_R := ProbabilityTheory.le_legendreIntervalRate (Λ := Λ) hq_mem.1 hq_mem.2 x
        rwa [← hR, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_le_ofReal_iff R.coe_nonneg] at hle_R
      have hr_q : (R : ℝ) + |Λ 0| + 1 < ((q : ℝ) + 1) * r := by
        have := (div_lt_iff₀ hr).1 hq; nlinarith
      linarith [le_abs_self (Λ 0)]
  · by_cases hbdd : BddBelow D
    · let a₀ : ℝ := sInf D
      have ha_cl : a₀ ∈ closure D := csInf_mem_closure ⟨0, h0⟩ hbdd
      have ha_not : a₀ ∉ interior D := fun hmem ↦ by
        obtain ⟨s, hs, hs_sub⟩ := Metric.isOpen_iff.1 hsmooth.1 a₀ (hsmooth.1.interior_eq ▸ hmem)
        exact (by linarith : a₀ - s / 2 < a₀).not_ge (csInf_le hbdd (hs_sub (by
          simp [Metric.mem_ball, abs_of_pos hs, half_lt_self hs])))
      have ha_neg : a₀ < 0 := (csInf_le hbdd hnδ₀_mem).trans_lt (by linarith)
      have hne : (𝓝[D] a₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 ha_cl
      have hev_bd : ∀ᶠ q in 𝓝[D] a₀, |deriv Λ q| ≤ max |deriv Λ 0| |x + r| := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ha_neg)]
          with q hq hq0
        have hm1 : deriv Λ q ≤ deriv Λ 0 := hconv.monotoneOn_deriv hdiff_at hq h0 hq0.le
        have hm2 : x + r ≤ deriv Λ q := hge q hq
        exact abs_le.2 ⟨by linarith [neg_abs_le (x + r), le_max_right |deriv Λ 0| |x + r|],
          hm1.trans ((le_abs_self _).trans (le_max_left _ _))⟩
      have hev_top := (tendsto_atTop.1 (hsmooth.2.2.2.2 a₀ ⟨ha_cl, ha_not⟩))
        (max |deriv Λ 0| |x + r| + 1)
      obtain ⟨q, hq1, hq2⟩ := @Filter.Eventually.exists _ _ _ hne (hev_bd.and hev_top)
      linarith
    · have hIic : Iic (0 : ℝ) ⊆ D := fun q hq ↦ by
        rcases eq_or_lt_of_le hq with rfl | _
        · exact h0
        · obtain ⟨q', hq', hq'q⟩ := not_bddBelow_iff.1 hbdd q
          exact hsmooth.2.1.ordConnected.out hq' h0 ⟨hq'q.le, hq⟩
      lift ProbabilityTheory.legendreIntervalRate a b Λ x to ℝ≥0 using hx with R hR
      obtain ⟨q, hq⟩ := exists_nat_gt (((R : ℝ) + |Λ 0| + 1) / r)
      have hq_neg : -((q : ℝ) + 1) < 0 := by linarith
      obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_slope Λ hq_neg
        (hsmooth.2.2.2.1.continuousOn.mono (Icc_subset_Iic_self.trans hIic))
        (hsmooth.2.2.2.1.mono (Ioo_subset_Icc_self.trans (Icc_subset_Iic_self.trans hIic)))
      have hc_ge : x + r ≤ deriv Λ c := hge c (hIic hc.2.le)
      rw [hderiv_c, zero_sub, neg_neg, le_div_iff₀ (by positivity), add_mul, mul_comm x _,
        mul_comm r _] at hc_ge
      have hge_R : (-((q : ℝ) + 1)) * x - Λ (-((q : ℝ) + 1)) ≤ (R : ℝ) := by
        have hq_mem := hIic hq_neg.le
        have hle_R := ProbabilityTheory.le_legendreIntervalRate (Λ := Λ) hq_mem.1 hq_mem.2 x
        rwa [← hR, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_le_ofReal_iff R.coe_nonneg] at hle_R
      have hr_q : (R : ℝ) + |Λ 0| + 1 < ((q : ℝ) + 1) * r := by
        have := (div_lt_iff₀ hr).1 hq; nlinarith
      linarith [le_abs_self (Λ 0)]

private lemma legendreIntervalRate_open_lower_bound {ι : Type*} {l : Filter ι} [l.NeBot]
    {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < (ε i : ℝ))
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {a b : EReal} {Λ : ℝ → ℝ} (ha : a < 0) (hb : 0 < b)
    (htendsto : ∀ t : ℝ, a < (t : EReal) → (t : EReal) < b →
      (∀ᶠ i in l, t / (ε i : ℝ) ∈ ProbabilityTheory.integrableExpSet id (μ i)) ∧
      Tendsto (fun i ↦ (ε i : ℝ) * ProbabilityTheory.cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t)))
    (hsmooth : IsEssentiallySmoothOn {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b} Λ)
    {G : Set ℝ} (hG : IsOpen G) :
    -(↑(sInf (ProbabilityTheory.legendreIntervalRate a b Λ '' G)) : EReal) ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l := by
  let D : Set ℝ := {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b}
  have h0 : (0 : ℝ) ∈ D := ⟨ha, hb⟩
  have hconv : ConvexOn ℝ D Λ := ProbabilityTheory.convexOn_of_tendsto_scaledCgf hε_pos htendsto
  have hΛ0 : Λ 0 = 0 := ProbabilityTheory.tendsto_scaledCgf_zero_eq ha hb htendsto
  have hdiff_at : ∀ q ∈ D, DifferentiableAt ℝ Λ q := fun q hq ↦
    hsmooth.2.2.2.1.differentiableAt (hsmooth.1.mem_nhds hq)
  rw [EReal.neg_le, sInf_image, EReal.coe_ennreal_iInf]
  refine le_iInf fun x ↦ ?_
  rw [EReal.coe_ennreal_iInf]
  refine le_iInf fun hxG ↦ EReal.neg_le.1 ?_
  by_cases hx_top : ProbabilityTheory.legendreIntervalRate a b Λ x = ∞
  · rw [hx_top, EReal.coe_ennreal_top, EReal.neg_top]; exact bot_le
  have hcl := mem_closure_deriv_image_of_legendreIntervalRate_ne_top ha hb hsmooth hconv hx_top
  have hexposed_open : ∀ {q : ℝ}, q ∈ D → deriv Λ q ∈ G →
      -(ProbabilityTheory.legendreIntervalRate a b Λ (deriv Λ q) : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l := fun {q} hq hqG ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hG _ hqG
    have hderiv : HasDerivAt Λ (deriv Λ q) q := (hdiff_at q hq).hasDerivAt
    have hrate := ProbabilityTheory.legendreIntervalRate_eq_of_hasDerivAt hconv hq.1 hq.2 hderiv
    have hlim := ProbabilityTheory.le_liminf_mul_log_ball_of_hasDerivAt hε hε_pos htendsto
      hq.1 hq.2 hderiv hδ
    have hmono :
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball (deriv Λ q) δ))) l ≤
          liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l :=
      liminf_le_liminf (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone (measure_mono hball)) (by exact_mod_cast (ε i).2))
    have hrate_ge : -(ProbabilityTheory.legendreIntervalRate a b Λ (deriv Λ q) : EReal) ≤
        ((-(q * deriv Λ q - Λ q) : ℝ) : EReal) := by
      rw [hrate, EReal.coe_ennreal_ofReal, ← EReal.coe_neg]
      exact EReal.coe_le_coe_iff.mpr (neg_le_neg (le_max_left _ _))
    exact hrate_ge.trans (hlim.trans hmono)
  by_cases hx_in : x ∈ deriv Λ '' D
  · obtain ⟨q, hq, rfl⟩ := hx_in
    exact hexposed_open hq hxG
  · let y₀ : ℝ := deriv Λ 0
    have hy₀_mem : y₀ ∈ deriv Λ '' D := mem_image_of_mem _ h0
    have hy₀_rate : ProbabilityTheory.legendreIntervalRate a b Λ y₀ = 0 := by
      rw [ProbabilityTheory.legendreIntervalRate_eq_of_hasDerivAt hconv ha hb
        (hdiff_at 0 h0).hasDerivAt, zero_mul, hΛ0, sub_zero, ENNReal.ofReal_zero]
    have hJ_ord : (deriv Λ '' D).OrdConnected := hsmooth.2.1.ordConnected.image_deriv hdiff_at
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hG x hxG
    have hy₀_ne : y₀ ≠ x := fun h ↦ hx_in (h ▸ hy₀_mem)
    let t : ℝ := max (1 / 2) (1 - δ / (2 * |y₀ - x|))
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ht1 : t < 1 := max_lt (by norm_num) (by
      have hpos : 0 < δ / (2 * |y₀ - x|) := div_pos hδ (by positivity)
      linarith)
    let x_t : ℝ := (1 - t) * y₀ + t * x
    have hx_t_G : x_t ∈ G := by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, show x_t - x = (1 - t) * (y₀ - x) by dsimp [x_t]; ring,
        abs_mul, abs_of_pos (sub_pos.2 ht1)]
      have h1t : 1 - t ≤ δ / (2 * |y₀ - x|) := by
        linarith [le_max_right (1 / 2 : ℝ) (1 - δ / (2 * |y₀ - x|))]
      calc (1 - t) * |y₀ - x|
          ≤ δ / (2 * |y₀ - x|) * |y₀ - x| := mul_le_mul_of_nonneg_right h1t (abs_nonneg _)
        _ = δ / 2 := by field_simp [abs_pos.2 (sub_ne_zero.2 hy₀_ne)]
        _ < δ := half_lt_self hδ
    have hx_t_exposed : x_t ∈ deriv Λ '' D := by
      rcases lt_or_gt_of_ne hy₀_ne with hy_lt | hy_gt
      · have hyt : y₀ < x_t := by dsimp [x_t]; nlinarith
        have htx : x_t < x := by dsimp [x_t]; nlinarith
        obtain ⟨z, hzJ, hzx⟩ := Metric.mem_closure_iff.1 hcl (x - x_t) (sub_pos.2 htx)
        rw [Real.dist_eq] at hzx
        exact hJ_ord.out hy₀_mem hzJ ⟨hyt.le, by linarith [(abs_lt.1 hzx).2]⟩
      · have htx : x < x_t := by dsimp [x_t]; nlinarith
        have hty : x_t < y₀ := by dsimp [x_t]; nlinarith
        obtain ⟨z, hzJ, hzx⟩ := Metric.mem_closure_iff.1 hcl (x_t - x) (sub_pos.2 htx)
        rw [Real.dist_eq] at hzx
        exact hJ_ord.out hzJ hy₀_mem ⟨by linarith [(abs_lt.1 hzx).1], hty.le⟩
    obtain ⟨q_t, hq_t, hq_t_eq⟩ := hx_t_exposed
    let p : ℝ≥0 := ⟨1 - t, (sub_pos.2 ht1).le⟩
    let q : ℝ≥0 := ⟨t, ht0.le⟩
    have hab : p + q = 1 := NNReal.eq (sub_add_cancel 1 t)
    have hrate_le : ProbabilityTheory.legendreIntervalRate a b Λ x_t ≤
        ProbabilityTheory.legendreIntervalRate a b Λ x := by
      refine (legendreIntervalRate_combo_le a b Λ (x := y₀) (y := x) hab).trans ?_
      rw [hy₀_rate, mul_zero, zero_add]
      exact mul_le_of_le_one_left' (by exact_mod_cast ht1.le)
    refine (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hrate_le)).trans ?_
    rw [← hq_t_eq]
    exact hexposed_open hq_t (hq_t_eq ▸ hx_t_G)

/-- **Interval Gärtner–Ellis theorem under essential smoothness**: combines
`IntervalGartnerEllis` upper bounds and exponential tightness with the essential-smoothness open
lower bound to obtain `HasLDP l ε μ (ProbabilityTheory.legendreIntervalRate a b Λ)`. -/
theorem hasLDP_of_essentiallySmooth_scaledCgf {ι : Type*} {l : Filter ι} [l.NeBot]
    {ε : ι → ℝ≥0} (hε_tendsto : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < (ε i : ℝ))
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {a b : EReal} {Λ : ℝ → ℝ} (ha : a < 0) (hb : 0 < b)
    (htendsto : ∀ t : ℝ, a < (t : EReal) → (t : EReal) < b →
      (∀ᶠ i in l, t / (ε i : ℝ) ∈ ProbabilityTheory.integrableExpSet id (μ i)) ∧
      Tendsto (fun i ↦ (ε i : ℝ) * ProbabilityTheory.cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t)))
    (hsmooth : IsEssentiallySmoothOn {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b} Λ) :
    HasLDP l ε μ (ProbabilityTheory.legendreIntervalRate a b Λ) := by
  let hweak : HasWeakLDP l ε μ (ProbabilityTheory.legendreIntervalRate a b Λ) :=
    { lowerSemicontinuous := ProbabilityTheory.lowerSemicontinuous_legendreIntervalRate a b Λ
      lower_bound := fun _ hG ↦
        legendreIntervalRate_open_lower_bound hε_tendsto hε_pos ha hb htendsto hsmooth hG
      upper_bound := fun _ hK ↦
        ProbabilityTheory.limsup_mul_log_isCompact_le_of_tendsto_scaledCgf
          hε_tendsto hε_pos ha hb htendsto hK }
  exact hweak.hasLDP_of_isExponentiallyTight hε_tendsto
    (ProbabilityTheory.isExponentiallyTight_of_tendsto_scaledCgf hε_tendsto hε_pos ha hb htendsto)

/-- Continuous-time `atTop` wrapper for `hasLDP_of_essentiallySmooth_scaledCgf` on pushforward
laws `(P t).map (eBar t)` at speed `t ↦ t.toNNReal⁻¹`. -/
theorem hasLDP_of_essentiallySmooth_atTop_real {Ω : ℝ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (P : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (P t)]
    (eBar : ∀ t, Ω t → ℝ) (heBar : ∀ t, Measurable (eBar t))
    {a b : EReal} (ha : a < 0) (hb : 0 < b) {Λ : ℝ → ℝ}
    (hsmooth : IsEssentiallySmoothOn {q : ℝ | a < (q : EReal) ∧ (q : EReal) < b} Λ)
    (hΛ : ∀ q : ℝ, a < (q : EReal) → (q : EReal) < b →
      (∀ᶠ t : ℝ in atTop, Integrable (fun ω ↦ Real.exp (q * t * eBar t ω)) (P t)) ∧
      Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (∫ ω, Real.exp (q * t * eBar t ω) ∂(P t)))
        atTop (𝓝 (Λ q))) :
    HasLDP atTop (fun t : ℝ ↦ t.toNNReal⁻¹) (fun t ↦ (P t).map (eBar t))
      (ProbabilityTheory.legendreIntervalRate a b Λ) := by
  let μ : ℝ → Measure ℝ := fun t ↦ (P t).map (eBar t)
  have hprob : ∀ t : ℝ, IsProbabilityMeasure (μ t) := fun t ↦
    (Measure.isProbabilityMeasure_map_iff (heBar t).aemeasurable).2 inferInstance
  let ε : ℝ → ℝ≥0 := fun t ↦ t.toNNReal⁻¹
  have hε_coe : (fun t : ℝ ↦ (ε t : ℝ)) =ᶠ[atTop] fun t ↦ t⁻¹ :=
    (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by simp [ε, Real.coe_toNNReal t ht.le]
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    NNReal.tendsto_coe.1 (tendsto_inv_atTop_zero.congr' hε_coe.symm)
  have hε_pos : ∀ᶠ t : ℝ in atTop, 0 < (ε t : ℝ) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by simp [ε, Real.coe_toNNReal t ht.le, ht]
  have htendsto : ∀ q : ℝ, a < (q : EReal) → (q : EReal) < b →
      (∀ᶠ t : ℝ in atTop, q / (ε t : ℝ) ∈ ProbabilityTheory.integrableExpSet id (μ t)) ∧
      Tendsto (fun t ↦ (ε t : ℝ) * ProbabilityTheory.cgf id (μ t) (q / (ε t : ℝ)))
        atTop (𝓝 (Λ q)) := fun q hqa hqb ↦ by
    have hcont_exp : ∀ t : ℝ, Continuous (fun x : ℝ ↦ Real.exp (q / (ε t : ℝ) * id x)) :=
      fun t ↦ Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hint : ∀ᶠ t : ℝ in atTop,
        q / (ε t : ℝ) ∈ ProbabilityTheory.integrableExpSet id (μ t) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), (hΛ q hqa hqb).1] with t ht hit
      change Integrable (fun x : ℝ ↦ Real.exp (q / (ε t : ℝ) * id x)) ((P t).map (eBar t))
      rw [integrable_map_measure (hcont_exp t).aestronglyMeasurable (heBar t).aemeasurable]
      refine hit.congr (.of_forall fun ω ↦ ?_)
      simp only [Function.comp_apply, id_eq, ε, NNReal.coe_inv, Real.coe_toNNReal t ht.le,
        div_inv_eq_mul]
    refine ⟨hint, (hΛ q hqa hqb).2.congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hεt : (ε t : ℝ) = t⁻¹ := by simp [ε, Real.coe_toNNReal t ht.le]
    have hmgf : ProbabilityTheory.mgf id (μ t) (q / (ε t : ℝ)) =
        ∫ ω, Real.exp (q * t * eBar t ω) ∂(P t) := by
      rw [ProbabilityTheory.mgf, integral_map (heBar t).aemeasurable
        (hcont_exp t).aestronglyMeasurable]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [id_eq, hεt, div_inv_eq_mul]
    rw [ProbabilityTheory.cgf, hmgf, hεt]
  exact hasLDP_of_essentiallySmooth_scaledCgf hε_tendsto hε_pos ha hb htendsto hsmooth

end Papers.arxiv_2609_19679
end
