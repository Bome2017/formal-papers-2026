module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmed, Heather Cihak, Gregory Handy,
   "Stability and Wandering of Bumps in Neural Fields with Interneuron Subtypes",
   arXiv:2609.13074, https://arxiv.org/abs/2609.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13074.IntervalExp
public import Papers.arxiv_2609_13074.StationaryBumps
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Certified Stationary Bump Existence Engine

This module proves interval-certified monotonicity and tail decay criteria for symmetric
single-active-region stationary bumps at `benchmarkHalfwidths = (7 / 4, 5 / 4, 3 / 2)` using
`IntervalExp` enclosures under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_13074.CertBumpSpec`,
  `Papers.arxiv_2609_13074.isSymmetricLineBump_of_specs` — certified verification of symmetric
  stationary line bumps on `ℝ`.

## Source correspondence

* Certified verification engine supporting Figure 1C, Section 3, and Section 5 of
  `arXiv:2609.13074`.

## Formalization Notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2609_13074

/-! ### Certified bump existence and threshold verification (Figure 1C, Section 3 & Section 5) -/

private lemma strictAntiOn_Icc_of_deriv_neg {f : ℝ → ℝ} {c d : ℝ}
    (hf : Continuous f) (hderiv : ∀ x ∈ Ioo c d, deriv f x < 0) :
    StrictAntiOn f (Icc c d) :=
  strictAntiOn_of_deriv_neg (convex_Icc c d) hf.continuousOn fun x hx ↦ by
    rw [interior_Icc] at hx
    exact hderiv x hx

private lemma strictAntiOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : StrictAntiOn f (Icc a b)) (h2 : StrictAntiOn f (Icc b c)) :
    StrictAntiOn f (Icc a c) := by
  intro x hx y hy hxy
  rcases le_total x b with hxb | hbx <;> rcases le_total y b with hyb | hby
  · exact h1 ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy
  · rcases eq_or_lt_of_le hxb with hxb_eq | hxb_lt
    · subst hxb_eq
      exact h2 ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩ hxy
    · have hleft : f b < f x := h1 (a := x) (b := b) ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb_lt
      have hright : f y ≤ f b := h2.antitoneOn (a := b) (b := y) ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩ hby
      exact lt_of_le_of_lt hright hleft
  · linarith
  · exact h2 ⟨hbx, hx.2⟩ ⟨hby, hy.2⟩ hxy

private lemma sinh_mul_le_mul_sinh {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx : 0 ≤ x) :
    Real.sinh (c * x) ≤ c * Real.sinh x := by
  let g : ℝ → ℝ := fun t ↦ c * Real.sinh t - Real.sinh (c * t)
  have hg : ∀ t, HasDerivAt g (c * (Real.cosh t - Real.cosh (c * t))) t := fun t ↦ by
    have h1 : HasDerivAt (fun u ↦ c * Real.sinh u) (c * Real.cosh t) t :=
      (Real.hasDerivAt_sinh t).const_mul c
    have h2 : HasDerivAt (fun u ↦ Real.sinh (c * u)) (Real.cosh (c * t) * c) t :=
      (Real.hasDerivAt_sinh (c * t)).comp t (by
        simpa using (hasDerivAt_id t).const_mul c)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hg t).deriv]
    refine mul_nonneg hc0 (sub_nonneg.mpr (Real.cosh_le_cosh.mpr ?_))
    rw [abs_of_nonneg (mul_nonneg hc0 ht.le), abs_of_nonneg ht.le]
    nlinarith
  have h0 : g 0 ≤ g x := hmono (mem_Ici.mpr le_rfl) hx hx
  simp only [g, Real.sinh_zero, mul_zero, sub_zero, sub_nonneg] at h0
  exact h0

private lemma sinh_le_secant_on {b x : ℝ} (hb : 0 < b) (hx0 : 0 ≤ x) (hxb : x ≤ b) :
    Real.sinh x ≤ (Real.sinh b / b) * x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  · have h := sinh_mul_le_mul_sinh (c := x / b) (div_nonneg hx_pos.le hb.le)
      ((div_le_one hb).mpr hxb) hb.le
    rw [div_mul_cancel₀ _ hb.ne'] at h
    calc Real.sinh x ≤ (x / b) * Real.sinh b := h
      _ = (Real.sinh b / b) * x := by ring

private lemma deriv_expKernel_pos_of_le {A σ c x : ℝ} (hx0 : 0 ≤ x) (hxc : x ≤ c) :
    A * (Real.exp (-|x + c| / σ) - Real.exp (-|x - c| / σ)) =
      -2 * A * Real.exp (-c / σ) * Real.sinh (x / σ) := by
  have hc0 : 0 ≤ c := hx0.trans hxc
  rw [abs_of_nonneg (add_nonneg hx0 hc0), abs_of_nonpos (sub_nonpos.mpr hxc), neg_sub]
  have h1 : -(x + c) / σ = -c / σ + -(x / σ) := by ring
  have h2 : -(c - x) / σ = -c / σ + x / σ := by ring
  rw [h1, h2, Real.exp_add, Real.exp_add, Real.sinh_eq]
  ring

private lemma deriv_expKernel_pos_of_ge {A σ c x : ℝ} (hc0 : 0 ≤ c) (hcx : c ≤ x) :
    A * (Real.exp (-|x + c| / σ) - Real.exp (-|x - c| / σ)) =
      -2 * A * Real.sinh (c / σ) * Real.exp (-x / σ) := by
  have hx0 : 0 ≤ x := hc0.trans hcx
  rw [abs_of_nonneg (add_nonneg hx0 hc0), abs_of_nonneg (sub_nonneg.mpr hcx)]
  have h1 : -(x + c) / σ = -x / σ + -(c / σ) := by ring
  have h2 : -(x - c) / σ = -x / σ + c / σ := by ring
  rw [h1, h2, Real.exp_add, Real.exp_add, Real.sinh_eq]
  ring

private lemma symmetricLineBump_of_benchmarkHalfwidths {P : NeuralFieldParams}
    (hscale : ∀ m n, 0 < P.scale m n)
    (hx0 : SubtypePop → ℝ)
    (hx0_gt : ∀ m, 7 / 4 ≤ hx0 m)
    (h1 : ∀ m, ∀ x ∈ Ioo (0 : ℝ) (5 / 4),
      deriv (stationaryBumpProfile P benchmarkHalfwidths m) x < 0)
    (h2a : ∀ m, ∀ x ∈ Ioo (5 / 4 : ℝ) (11 / 8),
      deriv (stationaryBumpProfile P benchmarkHalfwidths m) x < 0)
    (h2b : ∀ m, ∀ x ∈ Ioo (11 / 8 : ℝ) (3 / 2),
      deriv (stationaryBumpProfile P benchmarkHalfwidths m) x < 0)
    (h3 : ∀ m, ∀ x ∈ Ioo (3 / 2 : ℝ) (7 / 4),
      deriv (stationaryBumpProfile P benchmarkHalfwidths m) x < 0)
    (h4 : ∀ m, ∀ x ∈ Ioo (7 / 4 : ℝ) (hx0 m),
      deriv (stationaryBumpProfile P benchmarkHalfwidths m) x < 0)
    (htail : ∀ m, ∀ x, hx0 m ≤ x →
      stationaryBumpProfile P benchmarkHalfwidths m x <
        piecewiseThreshold P benchmarkHalfwidths m) :
    IsSymmetricLineBump P (piecewiseThreshold P benchmarkHalfwidths) benchmarkHalfwidths
      (stationaryBumpProfile P benchmarkHalfwidths) := by
  refine isSymmetricLineBump_stationaryBumpProfile benchmarkHalfwidths_pos
    (fun m ↦ (stationaryBumpProfile_at_halfwidth_eq_piecewiseThreshold
      hscale benchmarkHalfwidths_nonneg m).symm) ?_ ?_
  · have hanti : ∀ m, StrictAntiOn (stationaryBumpProfile P benchmarkHalfwidths m)
        (Icc 0 (benchmarkHalfwidths m)) := by
      intro m
      have hcont : Continuous (stationaryBumpProfile P benchmarkHalfwidths m) :=
        (contDiff_one_stationaryBumpProfile P benchmarkHalfwidths m).continuous
      have h0_54 : StrictAntiOn (stationaryBumpProfile P benchmarkHalfwidths m) (Icc 0 (5 / 4)) :=
        strictAntiOn_Icc_of_deriv_neg hcont (h1 m)
      have h54_118 : StrictAntiOn (stationaryBumpProfile P benchmarkHalfwidths m)
          (Icc (5 / 4) (11 / 8)) :=
        strictAntiOn_Icc_of_deriv_neg hcont (h2a m)
      have h118_32 : StrictAntiOn (stationaryBumpProfile P benchmarkHalfwidths m)
          (Icc (11 / 8) (3 / 2)) :=
        strictAntiOn_Icc_of_deriv_neg hcont (h2b m)
      have h32_74 : StrictAntiOn (stationaryBumpProfile P benchmarkHalfwidths m)
          (Icc (3 / 2) (7 / 4)) :=
        strictAntiOn_Icc_of_deriv_neg hcont (h3 m)
      have h0_118 := strictAntiOn_Icc_union (by norm_num) (by norm_num) h0_54 h54_118
      have h0_32 := strictAntiOn_Icc_union (by norm_num) (by norm_num) h0_118 h118_32
      cases m
      · rw [benchmarkHalfwidths_exc]
        exact strictAntiOn_Icc_union (by norm_num) (by norm_num) h0_32 h32_74
      · simpa only [benchmarkHalfwidths_pv] using h0_54
      · simpa only [benchmarkHalfwidths_sst] using h0_32
    intro m x hx
    rw [← stationaryBumpProfile_at_halfwidth_eq_piecewiseThreshold hscale
      benchmarkHalfwidths_nonneg m]
    rcases le_total 0 x with hx_nonneg | hx_neg
    · exact hanti m ⟨hx_nonneg, hx.2.le⟩ ⟨benchmarkHalfwidths_nonneg m, le_rfl⟩ hx.2
    · rw [← stationaryBumpProfile_neg P benchmarkHalfwidths m x]
      exact hanti m ⟨neg_nonneg.mpr hx_neg, (by linarith [hx.1] : -x ≤ benchmarkHalfwidths m)⟩
        ⟨benchmarkHalfwidths_nonneg m, le_rfl⟩ (by linarith [hx.1])
  · have hanti_out : ∀ m, StrictAntiOn (stationaryBumpProfile P benchmarkHalfwidths m)
        (Icc (benchmarkHalfwidths m) (hx0 m)) := by
      intro m
      have hcont : Continuous (stationaryBumpProfile P benchmarkHalfwidths m) :=
        (contDiff_one_stationaryBumpProfile P benchmarkHalfwidths m).continuous
      have h54_118 : StrictAntiOn (stationaryBumpProfile P benchmarkHalfwidths m)
          (Icc (5 / 4) (11 / 8)) :=
        strictAntiOn_Icc_of_deriv_neg hcont (h2a m)
      have h118_32 : StrictAntiOn (stationaryBumpProfile P benchmarkHalfwidths m)
          (Icc (11 / 8) (3 / 2)) :=
        strictAntiOn_Icc_of_deriv_neg hcont (h2b m)
      have h32_74 : StrictAntiOn (stationaryBumpProfile P benchmarkHalfwidths m)
          (Icc (3 / 2) (7 / 4)) :=
        strictAntiOn_Icc_of_deriv_neg hcont (h3 m)
      have h74_x0 : StrictAntiOn (stationaryBumpProfile P benchmarkHalfwidths m)
          (Icc (7 / 4) (hx0 m)) :=
        strictAntiOn_Icc_of_deriv_neg hcont (h4 m)
      have h54_32 := strictAntiOn_Icc_union (by norm_num) (by norm_num) h54_118 h118_32
      have h54_74 := strictAntiOn_Icc_union (by norm_num) (by norm_num) h54_32 h32_74
      cases m
      · simpa only [benchmarkHalfwidths_exc] using h74_x0
      · rw [benchmarkHalfwidths_pv]
        exact strictAntiOn_Icc_union (by norm_num) (hx0_gt .pv) h54_74 h74_x0
      · rw [benchmarkHalfwidths_sst]
        exact strictAntiOn_Icc_union (by norm_num) (hx0_gt .sst) h32_74 h74_x0
    have hbm_le_x0 : ∀ m, benchmarkHalfwidths m ≤ hx0 m := fun m ↦ by
      have hle : benchmarkHalfwidths m ≤ 7 / 4 := by cases m <;> norm_num
      exact hle.trans (hx0_gt m)
    intro m x hx
    wlog hx_nonneg : 0 ≤ x generalizing x
    · have hneg := this (-x) (by simpa [abs_neg] using hx) (by linarith)
      rwa [stationaryBumpProfile_neg] at hneg
    rw [abs_of_nonneg hx_nonneg] at hx
    rcases lt_or_ge x (hx0 m) with hlt_x0 | hge_x0
    · rw [← stationaryBumpProfile_at_halfwidth_eq_piecewiseThreshold hscale
        benchmarkHalfwidths_nonneg m]
      exact hanti_out m ⟨le_rfl, hbm_le_x0 m⟩ ⟨hx.le, hlt_x0.le⟩ hx
    · exact htail m x hge_x0

private lemma deriv_profile_eq_three_terms (P : NeuralFieldParams) (m : SubtypePop) (x : ℝ) :
    deriv (stationaryBumpProfile P benchmarkHalfwidths m) x =
      P.amp m .exc * (Real.exp (-|x + 7 / 4| / P.scale m .exc) -
        Real.exp (-|x - 7 / 4| / P.scale m .exc)) -
      P.amp m .pv * (Real.exp (-|x + 5 / 4| / P.scale m .pv) -
        Real.exp (-|x - 5 / 4| / P.scale m .pv)) -
      P.amp m .sst * (Real.exp (-|x + 3 / 2| / P.scale m .sst) -
        Real.exp (-|x - 3 / 2| / P.scale m .sst)) := by
  rw [deriv_stationaryBumpProfile, sum_subtypePop]
  simp only [popSign_exc, popSign_pv, popSign_sst, expWeightKernel_def,
    benchmarkHalfwidths_exc, benchmarkHalfwidths_pv, benchmarkHalfwidths_sst]
  ring

private lemma bump_tail_le_exc_at {P : NeuralFieldParams} (hamp : ∀ m n, 0 ≤ P.amp m n)
    (hscale : ∀ m n, 0 < P.scale m n) (m : SubtypePop) {x₀ x : ℝ}
    (hx0 : 7 / 4 ≤ x₀) (hx : x₀ ≤ x) :
    stationaryBumpProfile P benchmarkHalfwidths m x ≤
      2 * P.amp m .exc * P.scale m .exc * Real.exp (-x₀ / P.scale m .exc) *
        Real.sinh ((7 / 4 : ℝ) / P.scale m .exc) := by
  rw [stationaryBumpProfile_eq_three_terms]
  have hAe : 0 ≤ P.amp m .exc := hamp m .exc
  have hse : 0 < P.scale m .exc := hscale m .exc
  have hAp : 0 ≤ P.amp m .pv := hamp m .pv
  have hsp : 0 < P.scale m .pv := hscale m .pv
  have hAs : 0 ≤ P.amp m .sst := hamp m .sst
  have hss : 0 < P.scale m .sst := hscale m .sst
  have he : (∫ y in (-benchmarkHalfwidths .exc)..benchmarkHalfwidths .exc,
      expWeightKernel P m .exc (x - y)) ≤
      2 * P.amp m .exc * P.scale m .exc * Real.exp (-x₀ / P.scale m .exc) *
        Real.sinh ((7 / 4 : ℝ) / P.scale m .exc) := by
    rw [intervalIntegral_expWeightKernel_of_ge hse (benchmarkHalfwidths_nonneg .exc)
      (by simpa [benchmarkHalfwidths_exc] using hx0.trans hx), benchmarkHalfwidths_exc]
    refine mul_le_mul_of_nonneg_right ?_
      (Real.sinh_nonneg_iff.mpr (div_nonneg (by norm_num) hse.le))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (mul_nonneg (by norm_num) hAe) hse.le)
    exact div_le_div_of_nonneg_right (neg_le_neg hx) hse.le
  have hp : 0 ≤ ∫ y in (-benchmarkHalfwidths .pv)..benchmarkHalfwidths .pv,
      expWeightKernel P m .pv (x - y) := by
    rw [intervalIntegral_expWeightKernel_of_ge hsp (benchmarkHalfwidths_nonneg .pv)
      (by rw [benchmarkHalfwidths_pv]; linarith)]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hAp) hsp.le)
      (Real.exp_nonneg _)) (Real.sinh_nonneg_iff.mpr (div_nonneg (by norm_num) hsp.le))
  have hs : 0 ≤ ∫ y in (-benchmarkHalfwidths .sst)..benchmarkHalfwidths .sst,
      expWeightKernel P m .sst (x - y) := by
    rw [intervalIntegral_expWeightKernel_of_ge hss (benchmarkHalfwidths_nonneg .sst)
      (by rw [benchmarkHalfwidths_sst]; linarith)]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hAs) hss.le)
      (Real.exp_nonneg _)) (Real.sinh_nonneg_iff.mpr (div_nonneg (by norm_num) hss.le))
  linarith

/-- Rational parameter and tail-cutoff specification `(num, den)` for certifying monotonicity and
subthreshold tail decay of row `m` of `stationaryBumpProfile` at `benchmarkHalfwidths`. -/
structure CertBumpSpec where
  /-- Rational excitatory amplitude `A_{me}`. -/
  ampExc : ℤ × ℕ
  /-- Rational excitatory spatial scale `\sigma_{me}`. -/
  scaleExc : ℤ × ℕ
  /-- Rational PV amplitude `A_{mp}`. -/
  ampPv : ℤ × ℕ
  /-- Rational PV spatial scale `\sigma_{mp}`. -/
  scalePv : ℤ × ℕ
  /-- Rational SST amplitude `A_{ms}`. -/
  ampSst : ℤ × ℕ
  /-- Rational SST spatial scale `\sigma_{ms}`. -/
  scaleSst : ℤ × ℕ
  /-- Rational tail-decay cutoff point `x₀ ≥ 7 / 4`. -/
  x0 : ℤ × ℕ
  /-- Rational active half-width `a_m` of population `m`. -/
  halfwidth : ℤ × ℕ

/-- Real quotient `(pq.1 : ℝ) / (pq.2 : ℝ)` represented by `pq : ℤ × ℕ`. -/
noncomputable def certRat (pq : ℤ × ℕ) : ℝ := (pq.1 : ℝ) / (pq.2 : ℝ)

/-- Unfolds `certRat`. -/
theorem certRat_def (pq : ℤ × ℕ) : certRat pq = (pq.1 : ℝ) / (pq.2 : ℝ) := by rfl

/-- Fixed-point interval enclosure `fpRat pq.1 pq.2` of `certRat pq`. -/
def certFp (pq : ℤ × ℕ) : ScaledInterval := fpRat pq.1 pq.2

/-- Unfolds `certFp`. -/
theorem certFp_def (pq : ℤ × ℕ) : certFp pq = fpRat pq.1 pq.2 := by rfl

private lemma mem_certRat (pq : ℤ × ℕ) (hq : 0 < pq.2) :
    (certFp pq).mem fpScaleN (certRat pq) := by
  simpa only [certRat_def, certFp_def] using mem_fpRat pq.1 hq

private lemma mem_fpRat_one : (fpRat 1 1).mem fpScaleN (1 : ℝ) := by
  simpa using mem_fpRat 1 one_pos

private lemma mem_fpRat_two : (fpRat 2 1).mem fpScaleN (2 : ℝ) := by
  simpa using mem_fpRat 2 one_pos

private lemma mem_fpRat_neg_two : (fpRat (-2) 1).mem fpScaleN (-2 : ℝ) := by
  simpa using mem_fpRat (-2) one_pos

private lemma mem_fpRat_four_fifths : (fpRat 4 5).mem fpScaleN (4 / 5 : ℝ) := by
  simpa using mem_fpRat 4 (by decide : 0 < 5)

private lemma lt_zero_of_mem_hi_neg {iv : ScaledInterval} {x : ℝ} (hx : iv.mem fpScaleN x)
    (h : iv.hi < 0) : x < 0 :=
  ScaledInterval.neg_of_isNeg fpScaleN_pos ((ScaledInterval.isNeg_eq_true iv).mpr h) hx

/-- Exact integer/natural ratio representation of `(a.1 / a.2) / (b.1 / b.2)` when `0 < b.1`. -/
def certDivRatio (a b : ℤ × ℕ) : ℤ × ℕ :=
  (a.1 * (b.2 : ℤ), a.2 * b.1.natAbs)

/-- Unfolds `certDivRatio`. -/
theorem certDivRatio_def (a b : ℤ × ℕ) :
    certDivRatio a b = (a.1 * (b.2 : ℤ), a.2 * b.1.natAbs) := by rfl

private lemma certRat_div (a b : ℤ × ℕ) (hb : 0 < b.1) :
    certRat a / certRat b = certRat (certDivRatio a b) := by
  have hb1 : (b.1.natAbs : ℝ) = (b.1 : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hb.le]
  dsimp [certRat, certDivRatio]
  push_cast
  rw [hb1]
  field_simp

private lemma certRat_neg_div (a b : ℤ × ℕ) (hb : 0 < b.1) :
    -certRat a / certRat b = -((certDivRatio a b).1 : ℝ) / ((certDivRatio a b).2 : ℝ) := by
  have h := certRat_div a b hb
  dsimp [certRat] at h ⊢
  rw [neg_div, h, neg_div]

/-- Certified upper-bound interval for `U_m'(x) / x` on `(0, 5 / 4)`. -/
def certDerivUpperI1 (S : CertBumpSpec) : ScaledInterval :=
  let re := certDivRatio (7, 4) S.scaleExc
  let rp := certDivRatio (5, 4) S.scalePv
  let rs := certDivRatio (5, 4) S.scaleSst
  let rsb := certDivRatio (3, 2) S.scaleSst
  let c_e := ((fpRat (-2) 1).mul fpScaleN (certFp S.ampExc)).mul fpScaleN
    ((fpExp (-re.1) re.2).mul fpScaleN (certFp (S.scaleExc.2, S.scaleExc.1.natAbs)))
  let c_p := ((fpRat 2 1).mul fpScaleN (certFp S.ampPv)).mul fpScaleN
    ((fpExp (-rp.1) rp.2).mul fpScaleN ((fpSinh rp.1 rp.2).mul fpScaleN (fpRat 4 5)))
  let c_s := ((fpRat 2 1).mul fpScaleN (certFp S.ampSst)).mul fpScaleN
    ((fpExp (-rsb.1) rsb.2).mul fpScaleN ((fpSinh rs.1 rs.2).mul fpScaleN (fpRat 4 5)))
  c_e.add (c_p.add c_s)

/-- Certified upper-bound interval for `U_m'(x)` on subintervals `(lo, hi) ⊆ [5 / 4, 3 / 2]`. -/
def certDerivUpperI2 (S : CertBumpSpec) (lo hi : ℤ × ℕ) : ScaledInterval :=
  let re := certDivRatio (7, 4) S.scaleExc
  let relo := certDivRatio lo S.scaleExc
  let rp := certDivRatio (5, 4) S.scalePv
  let rplo := certDivRatio lo S.scalePv
  let rs := certDivRatio (3, 2) S.scaleSst
  let rshi := certDivRatio hi S.scaleSst
  let t_e := ((fpRat (-2) 1).mul fpScaleN (certFp S.ampExc)).mul fpScaleN
    ((fpExp (-re.1) re.2).mul fpScaleN (fpSinh relo.1 relo.2))
  let t_p := ((fpRat 2 1).mul fpScaleN (certFp S.ampPv)).mul fpScaleN
    ((fpSinh rp.1 rp.2).mul fpScaleN (fpExp (-rplo.1) rplo.2))
  let t_s := ((fpRat 2 1).mul fpScaleN (certFp S.ampSst)).mul fpScaleN
    ((fpExp (-rs.1) rs.2).mul fpScaleN (fpSinh rshi.1 rshi.2))
  t_e.add (t_p.add t_s)

/-- Certified upper-bound interval for `U_m'(x)` on `(3 / 2, 7 / 4)`. -/
def certDerivUpperI3 (S : CertBumpSpec) : ScaledInterval :=
  let re := certDivRatio (7, 4) S.scaleExc
  let re32 := certDivRatio (3, 2) S.scaleExc
  let rp := certDivRatio (5, 4) S.scalePv
  let rp32 := certDivRatio (3, 2) S.scalePv
  let rs := certDivRatio (3, 2) S.scaleSst
  let t_e := ((fpRat (-2) 1).mul fpScaleN (certFp S.ampExc)).mul fpScaleN
    ((fpExp (-re.1) re.2).mul fpScaleN (fpSinh re32.1 re32.2))
  let t_p := ((fpRat 2 1).mul fpScaleN (certFp S.ampPv)).mul fpScaleN
    ((fpSinh rp.1 rp.2).mul fpScaleN (fpExp (-rp32.1) rp32.2))
  let t_s := ((fpRat 2 1).mul fpScaleN (certFp S.ampSst)).mul fpScaleN
    ((fpSinh rs.1 rs.2).mul fpScaleN (fpExp (-rs.1) rs.2))
  t_e.add (t_p.add t_s)

/-- Certified upper-bound interval for `\exp(x / \sigma_{me}) U_m'(x)` on `(7 / 4, x₀)`. -/
def certDerivUpperI4 (S : CertBumpSpec) : ScaledInterval :=
  let re := certDivRatio (7, 4) S.scaleExc
  let rp := certDivRatio (5, 4) S.scalePv
  let rs := certDivRatio (3, 2) S.scaleSst
  let dp_num : ℤ := (S.scaleExc.2 : ℤ) * S.scalePv.1 - S.scaleExc.1 * (S.scalePv.2 : ℤ)
  let dp_den : ℕ := S.scaleExc.1.natAbs * S.scalePv.1.natAbs
  let ds_num : ℤ := (S.scaleExc.2 : ℤ) * S.scaleSst.1 - S.scaleExc.1 * (S.scaleSst.2 : ℤ)
  let ds_den : ℕ := S.scaleExc.1.natAbs * S.scaleSst.1.natAbs
  let ep_hi := if 0 ≤ dp_num then fpExp (S.x0.1 * dp_num) (S.x0.2 * dp_den)
    else fpExp (7 * dp_num) (4 * dp_den)
  let es_hi := if 0 ≤ ds_num then fpExp (S.x0.1 * ds_num) (S.x0.2 * ds_den)
    else fpExp (7 * ds_num) (4 * ds_den)
  let t_e := ((fpRat (-2) 1).mul fpScaleN (certFp S.ampExc)).mul fpScaleN (fpSinh re.1 re.2)
  let t_p := ((fpRat 2 1).mul fpScaleN (certFp S.ampPv)).mul fpScaleN
    ((fpSinh rp.1 rp.2).mul fpScaleN ep_hi)
  let t_s := ((fpRat 2 1).mul fpScaleN (certFp S.ampSst)).mul fpScaleN
    ((fpSinh rs.1 rs.2).mul fpScaleN es_hi)
  t_e.add (t_p.add t_s)

/-- Certified fixed-point interval enclosing the interface convolution contribution for amplitude
`A`, spatial scale `\sigma`, presynaptic half-width `c`, and postsynaptic half-width `am`. -/
def certConvFp (A : ℤ × ℕ) (σ : ℤ × ℕ) (c am : ℤ × ℕ) : ScaledInterval :=
  let r1 := certDivRatio c σ
  let r2 := certDivRatio am σ
  let pref := (fpRat 2 1).mul fpScaleN ((certFp A).mul fpScaleN (certFp σ))
  if c.1 * (am.2 : ℤ) ≤ am.1 * (c.2 : ℤ) then
    pref.mul fpScaleN ((fpExp (-r2.1) r2.2).mul fpScaleN (fpSinh r1.1 r1.2))
  else
    pref.mul fpScaleN ((fpRat 1 1).sub ((fpExp (-r1.1) r1.2).mul fpScaleN (fpCosh r2.1 r2.2)))

/-- Unfolds `certConvFp`. -/
theorem certConvFp_def (A : ℤ × ℕ) (σ : ℤ × ℕ) (c am : ℤ × ℕ) :
    certConvFp A σ c am =
      let r1 := certDivRatio c σ
      let r2 := certDivRatio am σ
      let pref := (fpRat 2 1).mul fpScaleN ((certFp A).mul fpScaleN (certFp σ))
      if c.1 * (am.2 : ℤ) ≤ am.1 * (c.2 : ℤ) then
        pref.mul fpScaleN ((fpExp (-r2.1) r2.2).mul fpScaleN (fpSinh r1.1 r1.2))
      else
        pref.mul fpScaleN ((fpRat 1 1).sub
          ((fpExp (-r1.1) r1.2).mul fpScaleN (fpCosh r2.1 r2.2))) := by rfl

/-- Certified upper-bound interval for the excitatory tail surplus minus `piecewiseThreshold` beyond
`x₀`. -/
def certTailFp (S : CertBumpSpec) : ScaledInterval :=
  let rx0 := certDivRatio S.x0 S.scaleExc
  let r74 := certDivRatio (7, 4) S.scaleExc
  let exc_x0 := ((fpRat 2 1).mul fpScaleN ((certFp S.ampExc).mul fpScaleN (certFp S.scaleExc))).mul
    fpScaleN ((fpExp (-rx0.1) rx0.2).mul fpScaleN (fpSinh r74.1 r74.2))
  let th := ((certConvFp S.ampExc S.scaleExc (7, 4) S.halfwidth).sub
    (certConvFp S.ampPv S.scalePv (5, 4) S.halfwidth)).sub
    (certConvFp S.ampSst S.scaleSst (3, 2) S.halfwidth)
  exc_x0.sub th

private lemma certBumpSpec_rat_bounds (S : CertBumpSpec)
    (hAe_pos : 0 ≤ S.ampExc.1 ∧ 0 < S.ampExc.2) (hse_pos : 0 < S.scaleExc.1 ∧ 0 < S.scaleExc.2)
    (hAp_pos : 0 ≤ S.ampPv.1 ∧ 0 < S.ampPv.2) (hsp_pos : 0 < S.scalePv.1 ∧ 0 < S.scalePv.2)
    (hAs_pos : 0 ≤ S.ampSst.1 ∧ 0 < S.ampSst.2) (hss_pos : 0 < S.scaleSst.1 ∧ 0 < S.scaleSst.2) :
    0 < certRat S.scaleExc ∧ 0 < certRat S.scalePv ∧ 0 < certRat S.scaleSst ∧
      0 ≤ certRat S.ampExc ∧ 0 ≤ certRat S.ampPv ∧ 0 ≤ certRat S.ampSst :=
  ⟨div_pos (Int.cast_pos.mpr hse_pos.1) (Nat.cast_pos.mpr hse_pos.2),
   div_pos (Int.cast_pos.mpr hsp_pos.1) (Nat.cast_pos.mpr hsp_pos.2),
   div_pos (Int.cast_pos.mpr hss_pos.1) (Nat.cast_pos.mpr hss_pos.2),
   div_nonneg (Int.cast_nonneg hAe_pos.1) (Nat.cast_nonneg _),
   div_nonneg (Int.cast_nonneg hAp_pos.1) (Nat.cast_nonneg _),
   div_nonneg (Int.cast_nonneg hAs_pos.1) (Nat.cast_nonneg _)⟩

private lemma certBumpSpec_deriv_I1 {P : NeuralFieldParams} {m : SubtypePop} (S : CertBumpSpec)
    (hAe_pos : 0 ≤ S.ampExc.1 ∧ 0 < S.ampExc.2) (hse_pos : 0 < S.scaleExc.1 ∧ 0 < S.scaleExc.2)
    (hAp_pos : 0 ≤ S.ampPv.1 ∧ 0 < S.ampPv.2) (hsp_pos : 0 < S.scalePv.1 ∧ 0 < S.scalePv.2)
    (hAs_pos : 0 ≤ S.ampSst.1 ∧ 0 < S.ampSst.2) (hss_pos : 0 < S.scaleSst.1 ∧ 0 < S.scaleSst.2)
    (hEq : P.amp m .exc = certRat S.ampExc ∧ P.scale m .exc = certRat S.scaleExc ∧
      P.amp m .pv = certRat S.ampPv ∧ P.scale m .pv = certRat S.scalePv ∧
      P.amp m .sst = certRat S.ampSst ∧ P.scale m .sst = certRat S.scaleSst)
    (hcert : (certDerivUpperI1 S).hi < 0) :
    ∀ x ∈ Ioo (0 : ℝ) (5 / 4), deriv (stationaryBumpProfile P benchmarkHalfwidths m) x < 0 := by
  intro x hx
  obtain ⟨hse_R, hsp_R, hss_R, hAe_R, hAp_R, hAs_R⟩ :=
    certBumpSpec_rat_bounds S hAe_pos hse_pos hAp_pos hsp_pos hAs_pos hss_pos
  rw [deriv_profile_eq_three_terms, hEq.1, hEq.2.1, hEq.2.2.1, hEq.2.2.2.1, hEq.2.2.2.2.1,
    hEq.2.2.2.2.2]
  rw [deriv_expKernel_pos_of_le hx.1.le (by linarith [hx.2]),
    deriv_expKernel_pos_of_le hx.1.le hx.2.le,
    deriv_expKernel_pos_of_le hx.1.le (by linarith [hx.2])]
  have h_e : -2 * certRat S.ampExc * Real.exp (-(7 / 4 : ℝ) / certRat S.scaleExc) *
      Real.sinh (x / certRat S.scaleExc) ≤
      (-2 * certRat S.ampExc * Real.exp (-(7 / 4 : ℝ) / certRat S.scaleExc) *
        (1 / certRat S.scaleExc)) * x := by
    have hsh : x / certRat S.scaleExc ≤ Real.sinh (x / certRat S.scaleExc) :=
      Real.self_le_sinh_iff.mpr (div_nonneg hx.1.le hse_R.le)
    have hneg : -2 * certRat S.ampExc * Real.exp (-(7 / 4 : ℝ) / certRat S.scaleExc) ≤ 0 := by
      have := Real.exp_pos (-(7 / 4 : ℝ) / certRat S.scaleExc)
      nlinarith
    calc -2 * certRat S.ampExc * Real.exp (-(7 / 4 : ℝ) / certRat S.scaleExc) *
            Real.sinh (x / certRat S.scaleExc)
        ≤ -2 * certRat S.ampExc * Real.exp (-(7 / 4 : ℝ) / certRat S.scaleExc) *
            (x / certRat S.scaleExc) :=
          mul_le_mul_of_nonpos_left hsh hneg
      _ = (-2 * certRat S.ampExc * Real.exp (-(7 / 4 : ℝ) / certRat S.scaleExc) *
            (1 / certRat S.scaleExc)) * x := by
          ring
  have h_p : 2 * certRat S.ampPv * Real.exp (-(5 / 4 : ℝ) / certRat S.scalePv) *
      Real.sinh (x / certRat S.scalePv) ≤
      (2 * certRat S.ampPv * Real.exp (-(5 / 4 : ℝ) / certRat S.scalePv) *
        (Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) * (4 / 5))) * x := by
    have hsh := sinh_le_secant_on (b := (5 / 4 : ℝ) / certRat S.scalePv) (by positivity)
      (div_nonneg hx.1.le hsp_R.le) (div_le_div_of_nonneg_right hx.2.le hsp_R.le)
    have hsh2 : Real.sinh (x / certRat S.scalePv) ≤
        (Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) * (4 / 5)) * x := by
      calc Real.sinh (x / certRat S.scalePv)
          ≤ (Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) / ((5 / 4 : ℝ) / certRat S.scalePv)) *
              (x / certRat S.scalePv) := hsh
        _ = (Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) * (4 / 5)) * x := by
            field_simp
    have hpos : 0 ≤ 2 * certRat S.ampPv * Real.exp (-(5 / 4 : ℝ) / certRat S.scalePv) := by
      have := Real.exp_pos (-(5 / 4 : ℝ) / certRat S.scalePv); positivity
    exact (mul_le_mul_of_nonneg_left hsh2 hpos).trans_eq (by ring)
  have h_s : 2 * certRat S.ampSst * Real.exp (-(3 / 2 : ℝ) / certRat S.scaleSst) *
      Real.sinh (x / certRat S.scaleSst) ≤
      (2 * certRat S.ampSst * Real.exp (-(3 / 2 : ℝ) / certRat S.scaleSst) *
        (Real.sinh ((5 / 4 : ℝ) / certRat S.scaleSst) * (4 / 5))) * x := by
    have hsh := sinh_le_secant_on (b := (5 / 4 : ℝ) / certRat S.scaleSst) (by positivity)
      (div_nonneg hx.1.le hss_R.le) (div_le_div_of_nonneg_right hx.2.le hss_R.le)
    have hsh2 : Real.sinh (x / certRat S.scaleSst) ≤
        (Real.sinh ((5 / 4 : ℝ) / certRat S.scaleSst) * (4 / 5)) * x := by
      calc Real.sinh (x / certRat S.scaleSst)
          ≤ (Real.sinh ((5 / 4 : ℝ) / certRat S.scaleSst) / ((5 / 4 : ℝ) / certRat S.scaleSst)) *
              (x / certRat S.scaleSst) := hsh
        _ = (Real.sinh ((5 / 4 : ℝ) / certRat S.scaleSst) * (4 / 5)) * x := by
            field_simp
    have hpos : 0 ≤ 2 * certRat S.ampSst * Real.exp (-(3 / 2 : ℝ) / certRat S.scaleSst) := by
      have := Real.exp_pos (-(3 / 2 : ℝ) / certRat S.scaleSst); positivity
    exact (mul_le_mul_of_nonneg_left hsh2 hpos).trans_eq (by ring)
  set C : ℝ :=
    (-2 * certRat S.ampExc * Real.exp (-(7 / 4 : ℝ) / certRat S.scaleExc) *
        (1 / certRat S.scaleExc)) +
      (2 * certRat S.ampPv * Real.exp (-(5 / 4 : ℝ) / certRat S.scalePv) *
        (Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) * (4 / 5)) +
      2 * certRat S.ampSst * Real.exp (-(3 / 2 : ℝ) / certRat S.scaleSst) *
        (Real.sinh ((5 / 4 : ℝ) / certRat S.scaleSst) * (4 / 5)))
  have hle_Cx :
      -2 * certRat S.ampExc * Real.exp (-(7 / 4 : ℝ) / certRat S.scaleExc) *
          Real.sinh (x / certRat S.scaleExc) -
        -2 * certRat S.ampPv * Real.exp (-(5 / 4 : ℝ) / certRat S.scalePv) *
          Real.sinh (x / certRat S.scalePv) -
        -2 * certRat S.ampSst * Real.exp (-(3 / 2 : ℝ) / certRat S.scaleSst) *
          Real.sinh (x / certRat S.scaleSst) ≤
      C * x := by
    dsimp [C]; linarith
  have hC_iv : (certDerivUpperI1 S).mem fpScaleN C := by
    set re := certDivRatio (7, 4) S.scaleExc
    set rp := certDivRatio (5, 4) S.scalePv
    set rs := certDivRatio (5, 4) S.scaleSst
    set rsb := certDivRatio (3, 2) S.scaleSst
    have hre_pos : 0 < re.2 := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hse_pos.1.ne')
    have hrp_pos : 0 < rp.2 := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hsp_pos.1.ne')
    have hrs_pos : 0 < rs.2 := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hss_pos.1.ne')
    have hrsb_pos : 0 < rsb.2 := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hss_pos.1.ne')
    have he1 : -(7 / 4 : ℝ) / certRat S.scaleExc = -(re.1 : ℝ) / (re.2 : ℝ) := by
      simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
        certRat_neg_div (7, 4) S.scaleExc hse_pos.1
    have he2 : 1 / certRat S.scaleExc = certRat (S.scaleExc.2, S.scaleExc.1.natAbs) := by
      have hse1 : (S.scaleExc.1.natAbs : ℝ) = (S.scaleExc.1 : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hse_pos.1.le]
      dsimp [certRat]
      push_cast
      rw [hse1, one_div_div]
    have hp1 : -(5 / 4 : ℝ) / certRat S.scalePv = -(rp.1 : ℝ) / (rp.2 : ℝ) := by
      simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
        certRat_neg_div (5, 4) S.scalePv hsp_pos.1
    have hp2 : (5 / 4 : ℝ) / certRat S.scalePv = (rp.1 : ℝ) / (rp.2 : ℝ) := by
      simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
        certRat_div (5, 4) S.scalePv hsp_pos.1
    have hs1 : -(3 / 2 : ℝ) / certRat S.scaleSst = -(rsb.1 : ℝ) / (rsb.2 : ℝ) := by
      simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
        certRat_neg_div (3, 2) S.scaleSst hss_pos.1
    have hs2 : (5 / 4 : ℝ) / certRat S.scaleSst = (rs.1 : ℝ) / (rs.2 : ℝ) := by
      simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
        certRat_div (5, 4) S.scaleSst hss_pos.1
    have hC_rew : C =
        ((-2 : ℝ) * certRat S.ampExc) *
          (Real.exp ((-re.1 : ℝ) / (re.2 : ℝ)) * certRat (S.scaleExc.2, S.scaleExc.1.natAbs)) +
        (((2 : ℝ) * certRat S.ampPv) *
          (Real.exp ((-rp.1 : ℝ) / (rp.2 : ℝ)) * (Real.sinh ((rp.1 : ℝ) / (rp.2 : ℝ)) * (4 / 5))) +
        ((2 : ℝ) * certRat S.ampSst) *
          (Real.exp ((-rsb.1 : ℝ) / (rsb.2 : ℝ)) *
            (Real.sinh ((rs.1 : ℝ) / (rs.2 : ℝ)) * (4 / 5)))) := by
      dsimp [C]
      rw [he1, he2, hp1, hp2, hs1, hs2]
      ring
    rw [hC_rew]
    dsimp [certDerivUpperI1]
    refine ScaledInterval.mem_add
      (ScaledInterval.mem_mul fpScaleN_pos
        (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_neg_two
          (mem_certRat S.ampExc hAe_pos.2))
        (ScaledInterval.mem_mul fpScaleN_pos (mem_fpExp_neg re.1 hre_pos)
          (mem_certRat (S.scaleExc.2, S.scaleExc.1.natAbs)
            (Int.natAbs_pos.mpr hse_pos.1.ne'))))
      (ScaledInterval.mem_add
        (ScaledInterval.mem_mul fpScaleN_pos
          (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_two
            (mem_certRat S.ampPv hAp_pos.2))
          (ScaledInterval.mem_mul fpScaleN_pos (mem_fpExp_neg rp.1 hrp_pos)
            (ScaledInterval.mem_mul fpScaleN_pos (mem_fpSinh rp.1 hrp_pos)
              mem_fpRat_four_fifths)))
        (ScaledInterval.mem_mul fpScaleN_pos
          (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_two
            (mem_certRat S.ampSst hAs_pos.2))
          (ScaledInterval.mem_mul fpScaleN_pos (mem_fpExp_neg rsb.1 hrsb_pos)
            (ScaledInterval.mem_mul fpScaleN_pos (mem_fpSinh rs.1 hrs_pos)
              mem_fpRat_four_fifths))))
  have hC_neg : C < 0 := lt_zero_of_mem_hi_neg hC_iv hcert
  exact lt_of_le_of_lt hle_Cx (mul_neg_of_neg_of_pos hC_neg hx.1)

private lemma certBumpSpec_deriv_I2 {P : NeuralFieldParams} {m : SubtypePop} (S : CertBumpSpec)
    (lo hi : ℤ × ℕ) (hlo_ge : 5 / 4 ≤ certRat lo) (hhi_le : certRat hi ≤ 3 / 2)
    (hlo_pos : 0 < lo.1 ∧ 0 < lo.2) (hhi_pos : 0 < hi.1 ∧ 0 < hi.2)
    (hAe_pos : 0 ≤ S.ampExc.1 ∧ 0 < S.ampExc.2) (hse_pos : 0 < S.scaleExc.1 ∧ 0 < S.scaleExc.2)
    (hAp_pos : 0 ≤ S.ampPv.1 ∧ 0 < S.ampPv.2) (hsp_pos : 0 < S.scalePv.1 ∧ 0 < S.scalePv.2)
    (hAs_pos : 0 ≤ S.ampSst.1 ∧ 0 < S.ampSst.2) (hss_pos : 0 < S.scaleSst.1 ∧ 0 < S.scaleSst.2)
    (hEq : P.amp m .exc = certRat S.ampExc ∧ P.scale m .exc = certRat S.scaleExc ∧
      P.amp m .pv = certRat S.ampPv ∧ P.scale m .pv = certRat S.scalePv ∧
      P.amp m .sst = certRat S.ampSst ∧ P.scale m .sst = certRat S.scaleSst)
    (hcert : (certDerivUpperI2 S lo hi).hi < 0) :
    ∀ x ∈ Ioo (certRat lo) (certRat hi),
      deriv (stationaryBumpProfile P benchmarkHalfwidths m) x < 0 := by
  intro x hx
  obtain ⟨hse_R, hsp_R, hss_R, hAe_R, hAp_R, hAs_R⟩ :=
    certBumpSpec_rat_bounds S hAe_pos hse_pos hAp_pos hsp_pos hAs_pos hss_pos
  have hx0 : 0 ≤ x := by linarith [hx.1, hlo_ge]
  have hx_ge_54 : 5 / 4 ≤ x := hlo_ge.trans hx.1.le
  have hx_le_32 : x ≤ 3 / 2 := hx.2.le.trans hhi_le
  rw [deriv_profile_eq_three_terms, hEq.1, hEq.2.1, hEq.2.2.1, hEq.2.2.2.1, hEq.2.2.2.2.1,
    hEq.2.2.2.2.2]
  rw [deriv_expKernel_pos_of_le hx0 (by linarith),
    deriv_expKernel_pos_of_ge (by norm_num) hx_ge_54,
    deriv_expKernel_pos_of_le hx0 hx_le_32]
  have he_le : -2 * certRat S.ampExc * Real.exp (-(7 / 4 : ℝ) / certRat S.scaleExc) *
      Real.sinh (x / certRat S.scaleExc) ≤
      -2 * certRat S.ampExc * Real.exp (-(7 / 4 : ℝ) / certRat S.scaleExc) *
        Real.sinh (certRat lo / certRat S.scaleExc) := by
    refine mul_le_mul_of_nonpos_left (Real.sinh_le_sinh.mpr
      (div_le_div_of_nonneg_right hx.1.le hse_R.le)) ?_
    have := Real.exp_pos (-(7 / 4 : ℝ) / certRat S.scaleExc); nlinarith
  have hp_le : 2 * certRat S.ampPv * Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) *
      Real.exp (-x / certRat S.scalePv) ≤
      2 * certRat S.ampPv * Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) *
        Real.exp (-certRat lo / certRat S.scalePv) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hx.1.le) hsp_R.le)) ?_
    have := Real.sinh_nonneg_iff.mpr (by positivity : 0 ≤ (5 / 4 : ℝ) / certRat S.scalePv)
    positivity
  have hs_le : 2 * certRat S.ampSst * Real.exp (-(3 / 2 : ℝ) / certRat S.scaleSst) *
      Real.sinh (x / certRat S.scaleSst) ≤
      2 * certRat S.ampSst * Real.exp (-(3 / 2 : ℝ) / certRat S.scaleSst) *
        Real.sinh (certRat hi / certRat S.scaleSst) := by
    refine mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr
      (div_le_div_of_nonneg_right hx.2.le hss_R.le)) ?_
    have := Real.exp_pos (-(3 / 2 : ℝ) / certRat S.scaleSst); positivity
  set B : ℝ :=
    (-2 * certRat S.ampExc) *
      (Real.exp (-(7 / 4 : ℝ) / certRat S.scaleExc) *
        Real.sinh (certRat lo / certRat S.scaleExc)) +
    ((2 * certRat S.ampPv) *
      (Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) * Real.exp (-certRat lo / certRat S.scalePv)) +
    (2 * certRat S.ampSst) *
      (Real.exp (-(3 / 2 : ℝ) / certRat S.scaleSst) * Real.sinh (certRat hi / certRat S.scaleSst)))
  have hle_B :
      -2 * certRat S.ampExc * Real.exp (-(7 / 4 : ℝ) / certRat S.scaleExc) *
          Real.sinh (x / certRat S.scaleExc) -
        -2 * certRat S.ampPv * Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) *
          Real.exp (-x / certRat S.scalePv) -
        -2 * certRat S.ampSst * Real.exp (-(3 / 2 : ℝ) / certRat S.scaleSst) *
          Real.sinh (x / certRat S.scaleSst) ≤ B := by
    dsimp [B]; linarith
  have hB_iv : (certDerivUpperI2 S lo hi).mem fpScaleN B := by
    set re := certDivRatio (7, 4) S.scaleExc
    set relo := certDivRatio lo S.scaleExc
    set rp := certDivRatio (5, 4) S.scalePv
    set rplo := certDivRatio lo S.scalePv
    set rs := certDivRatio (3, 2) S.scaleSst
    set rshi := certDivRatio hi S.scaleSst
    have hre_pos : 0 < re.2 := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hse_pos.1.ne')
    have hrelo_pos : 0 < relo.2 := Nat.mul_pos hlo_pos.2 (Int.natAbs_pos.mpr hse_pos.1.ne')
    have hrp_pos : 0 < rp.2 := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hsp_pos.1.ne')
    have hrplo_pos : 0 < rplo.2 := Nat.mul_pos hlo_pos.2 (Int.natAbs_pos.mpr hsp_pos.1.ne')
    have hrs_pos : 0 < rs.2 := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hss_pos.1.ne')
    have hrshi_pos : 0 < rshi.2 := Nat.mul_pos hhi_pos.2 (Int.natAbs_pos.mpr hss_pos.1.ne')
    have he1 : -(7 / 4 : ℝ) / certRat S.scaleExc = -(re.1 : ℝ) / (re.2 : ℝ) := by
      simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
        certRat_neg_div (7, 4) S.scaleExc hse_pos.1
    have he2 : certRat lo / certRat S.scaleExc = (relo.1 : ℝ) / (relo.2 : ℝ) :=
      certRat_div lo S.scaleExc hse_pos.1
    have hp1 : (5 / 4 : ℝ) / certRat S.scalePv = (rp.1 : ℝ) / (rp.2 : ℝ) := by
      simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
        certRat_div (5, 4) S.scalePv hsp_pos.1
    have hp2 : -certRat lo / certRat S.scalePv = -(rplo.1 : ℝ) / (rplo.2 : ℝ) :=
      certRat_neg_div lo S.scalePv hsp_pos.1
    have hs1 : -(3 / 2 : ℝ) / certRat S.scaleSst = -(rs.1 : ℝ) / (rs.2 : ℝ) := by
      simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
        certRat_neg_div (3, 2) S.scaleSst hss_pos.1
    have hs2 : certRat hi / certRat S.scaleSst = (rshi.1 : ℝ) / (rshi.2 : ℝ) :=
      certRat_div hi S.scaleSst hss_pos.1
    have hB_rew : B =
        ((-2 : ℝ) * certRat S.ampExc) *
          (Real.exp ((-re.1 : ℝ) / (re.2 : ℝ)) * Real.sinh ((relo.1 : ℝ) / (relo.2 : ℝ))) +
        (((2 : ℝ) * certRat S.ampPv) *
          (Real.sinh ((rp.1 : ℝ) / (rp.2 : ℝ)) * Real.exp ((-rplo.1 : ℝ) / (rplo.2 : ℝ))) +
        ((2 : ℝ) * certRat S.ampSst) *
          (Real.exp ((-rs.1 : ℝ) / (rs.2 : ℝ)) * Real.sinh ((rshi.1 : ℝ) / (rshi.2 : ℝ)))) := by
      dsimp [B]; rw [he1, he2, hp1, hp2, hs1, hs2]
    rw [hB_rew]
    dsimp [certDerivUpperI2]
    exact ScaledInterval.mem_add
      (ScaledInterval.mem_mul fpScaleN_pos
        (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_neg_two
          (mem_certRat S.ampExc hAe_pos.2))
        (ScaledInterval.mem_mul fpScaleN_pos (mem_fpExp_neg re.1 hre_pos)
          (mem_fpSinh relo.1 hrelo_pos)))
      (ScaledInterval.mem_add
        (ScaledInterval.mem_mul fpScaleN_pos
          (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_two
            (mem_certRat S.ampPv hAp_pos.2))
          (ScaledInterval.mem_mul fpScaleN_pos (mem_fpSinh rp.1 hrp_pos)
            (mem_fpExp_neg rplo.1 hrplo_pos)))
        (ScaledInterval.mem_mul fpScaleN_pos
          (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_two
            (mem_certRat S.ampSst hAs_pos.2))
          (ScaledInterval.mem_mul fpScaleN_pos (mem_fpExp_neg rs.1 hrs_pos)
            (mem_fpSinh rshi.1 hrshi_pos))))
  exact lt_of_le_of_lt hle_B (lt_zero_of_mem_hi_neg hB_iv hcert)

private lemma certBumpSpec_deriv_I3 {P : NeuralFieldParams} {m : SubtypePop} (S : CertBumpSpec)
    (hAe_pos : 0 ≤ S.ampExc.1 ∧ 0 < S.ampExc.2) (hse_pos : 0 < S.scaleExc.1 ∧ 0 < S.scaleExc.2)
    (hAp_pos : 0 ≤ S.ampPv.1 ∧ 0 < S.ampPv.2) (hsp_pos : 0 < S.scalePv.1 ∧ 0 < S.scalePv.2)
    (hAs_pos : 0 ≤ S.ampSst.1 ∧ 0 < S.ampSst.2) (hss_pos : 0 < S.scaleSst.1 ∧ 0 < S.scaleSst.2)
    (hEq : P.amp m .exc = certRat S.ampExc ∧ P.scale m .exc = certRat S.scaleExc ∧
      P.amp m .pv = certRat S.ampPv ∧ P.scale m .pv = certRat S.scalePv ∧
      P.amp m .sst = certRat S.ampSst ∧ P.scale m .sst = certRat S.scaleSst)
    (hcert : (certDerivUpperI3 S).hi < 0) :
    ∀ x ∈ Ioo (3 / 2 : ℝ) (7 / 4),
      deriv (stationaryBumpProfile P benchmarkHalfwidths m) x < 0 := by
  intro x hx
  obtain ⟨hse_R, hsp_R, hss_R, hAe_R, hAp_R, hAs_R⟩ :=
    certBumpSpec_rat_bounds S hAe_pos hse_pos hAp_pos hsp_pos hAs_pos hss_pos
  have hx0 : 0 ≤ x := by linarith [hx.1]
  rw [deriv_profile_eq_three_terms, hEq.1, hEq.2.1, hEq.2.2.1, hEq.2.2.2.1, hEq.2.2.2.2.1,
    hEq.2.2.2.2.2]
  rw [deriv_expKernel_pos_of_le hx0 hx.2.le,
    deriv_expKernel_pos_of_ge (by norm_num) (by linarith [hx.1]),
    deriv_expKernel_pos_of_ge (by norm_num) hx.1.le]
  have he_le : -2 * certRat S.ampExc * Real.exp (-(7 / 4 : ℝ) / certRat S.scaleExc) *
      Real.sinh (x / certRat S.scaleExc) ≤
      -2 * certRat S.ampExc * Real.exp (-(7 / 4 : ℝ) / certRat S.scaleExc) *
        Real.sinh ((3 / 2 : ℝ) / certRat S.scaleExc) := by
    refine mul_le_mul_of_nonpos_left (Real.sinh_le_sinh.mpr
      (div_le_div_of_nonneg_right hx.1.le hse_R.le)) ?_
    have := Real.exp_pos (-(7 / 4 : ℝ) / certRat S.scaleExc); nlinarith
  have hp_le : 2 * certRat S.ampPv * Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) *
      Real.exp (-x / certRat S.scalePv) ≤
      2 * certRat S.ampPv * Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) *
        Real.exp (-(3 / 2 : ℝ) / certRat S.scalePv) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hx.1.le) hsp_R.le)) ?_
    have := Real.sinh_nonneg_iff.mpr (by positivity : 0 ≤ (5 / 4 : ℝ) / certRat S.scalePv)
    positivity
  have hs_le : 2 * certRat S.ampSst * Real.sinh ((3 / 2 : ℝ) / certRat S.scaleSst) *
      Real.exp (-x / certRat S.scaleSst) ≤
      2 * certRat S.ampSst * Real.sinh ((3 / 2 : ℝ) / certRat S.scaleSst) *
        Real.exp (-(3 / 2 : ℝ) / certRat S.scaleSst) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hx.1.le) hss_R.le)) ?_
    have := Real.sinh_nonneg_iff.mpr (by positivity : 0 ≤ (3 / 2 : ℝ) / certRat S.scaleSst)
    positivity
  set B : ℝ :=
    (-2 * certRat S.ampExc) *
      (Real.exp (-(7 / 4 : ℝ) / certRat S.scaleExc) *
        Real.sinh ((3 / 2 : ℝ) / certRat S.scaleExc)) +
    ((2 * certRat S.ampPv) *
      (Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) * Real.exp (-(3 / 2 : ℝ) / certRat S.scalePv)) +
    (2 * certRat S.ampSst) *
      (Real.sinh ((3 / 2 : ℝ) / certRat S.scaleSst) *
        Real.exp (-(3 / 2 : ℝ) / certRat S.scaleSst)))
  have hle_B :
      -2 * certRat S.ampExc * Real.exp (-(7 / 4 : ℝ) / certRat S.scaleExc) *
          Real.sinh (x / certRat S.scaleExc) -
        -2 * certRat S.ampPv * Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) *
          Real.exp (-x / certRat S.scalePv) -
        -2 * certRat S.ampSst * Real.sinh ((3 / 2 : ℝ) / certRat S.scaleSst) *
          Real.exp (-x / certRat S.scaleSst) ≤ B := by
    dsimp [B]; linarith
  have hB_iv : (certDerivUpperI3 S).mem fpScaleN B := by
    set re := certDivRatio (7, 4) S.scaleExc
    set re32 := certDivRatio (3, 2) S.scaleExc
    set rp := certDivRatio (5, 4) S.scalePv
    set rp32 := certDivRatio (3, 2) S.scalePv
    set rs := certDivRatio (3, 2) S.scaleSst
    have hre_pos : 0 < re.2 := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hse_pos.1.ne')
    have hre32_pos : 0 < re32.2 := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hse_pos.1.ne')
    have hrp_pos : 0 < rp.2 := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hsp_pos.1.ne')
    have hrp32_pos : 0 < rp32.2 := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hsp_pos.1.ne')
    have hrs_pos : 0 < rs.2 := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hss_pos.1.ne')
    have he1 : -(7 / 4 : ℝ) / certRat S.scaleExc = -(re.1 : ℝ) / (re.2 : ℝ) := by
      simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
        certRat_neg_div (7, 4) S.scaleExc hse_pos.1
    have he2 : (3 / 2 : ℝ) / certRat S.scaleExc = (re32.1 : ℝ) / (re32.2 : ℝ) := by
      simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
        certRat_div (3, 2) S.scaleExc hse_pos.1
    have hp1 : (5 / 4 : ℝ) / certRat S.scalePv = (rp.1 : ℝ) / (rp.2 : ℝ) := by
      simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
        certRat_div (5, 4) S.scalePv hsp_pos.1
    have hp2 : -(3 / 2 : ℝ) / certRat S.scalePv = -(rp32.1 : ℝ) / (rp32.2 : ℝ) := by
      simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
        certRat_neg_div (3, 2) S.scalePv hsp_pos.1
    have hs1 : (3 / 2 : ℝ) / certRat S.scaleSst = (rs.1 : ℝ) / (rs.2 : ℝ) := by
      simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
        certRat_div (3, 2) S.scaleSst hss_pos.1
    have hs2 : -(3 / 2 : ℝ) / certRat S.scaleSst = -(rs.1 : ℝ) / (rs.2 : ℝ) := by
      simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
        certRat_neg_div (3, 2) S.scaleSst hss_pos.1
    have hB_rew : B =
        ((-2 : ℝ) * certRat S.ampExc) *
          (Real.exp ((-re.1 : ℝ) / (re.2 : ℝ)) * Real.sinh ((re32.1 : ℝ) / (re32.2 : ℝ))) +
        (((2 : ℝ) * certRat S.ampPv) *
          (Real.sinh ((rp.1 : ℝ) / (rp.2 : ℝ)) * Real.exp ((-rp32.1 : ℝ) / (rp32.2 : ℝ))) +
        ((2 : ℝ) * certRat S.ampSst) *
          (Real.sinh ((rs.1 : ℝ) / (rs.2 : ℝ)) * Real.exp ((-rs.1 : ℝ) / (rs.2 : ℝ)))) := by
      dsimp [B]; rw [he1, he2, hp1, hp2, hs1, hs2]
    rw [hB_rew]
    dsimp [certDerivUpperI3]
    exact ScaledInterval.mem_add
      (ScaledInterval.mem_mul fpScaleN_pos
        (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_neg_two
          (mem_certRat S.ampExc hAe_pos.2))
        (ScaledInterval.mem_mul fpScaleN_pos (mem_fpExp_neg re.1 hre_pos)
          (mem_fpSinh re32.1 hre32_pos)))
      (ScaledInterval.mem_add
        (ScaledInterval.mem_mul fpScaleN_pos
          (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_two
            (mem_certRat S.ampPv hAp_pos.2))
          (ScaledInterval.mem_mul fpScaleN_pos (mem_fpSinh rp.1 hrp_pos)
            (mem_fpExp_neg rp32.1 hrp32_pos)))
        (ScaledInterval.mem_mul fpScaleN_pos
          (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_two
            (mem_certRat S.ampSst hAs_pos.2))
          (ScaledInterval.mem_mul fpScaleN_pos (mem_fpSinh rs.1 hrs_pos)
            (mem_fpExp_neg rs.1 hrs_pos))))
  exact lt_of_le_of_lt hle_B (lt_zero_of_mem_hi_neg hB_iv hcert)

private lemma certBumpSpec_deriv_I4 {P : NeuralFieldParams} {m : SubtypePop} (S : CertBumpSpec)
    (hx0_pos : 0 < S.x0.1 ∧ 0 < S.x0.2)
    (hAe_pos : 0 ≤ S.ampExc.1 ∧ 0 < S.ampExc.2) (hse_pos : 0 < S.scaleExc.1 ∧ 0 < S.scaleExc.2)
    (hAp_pos : 0 ≤ S.ampPv.1 ∧ 0 < S.ampPv.2) (hsp_pos : 0 < S.scalePv.1 ∧ 0 < S.scalePv.2)
    (hAs_pos : 0 ≤ S.ampSst.1 ∧ 0 < S.ampSst.2) (hss_pos : 0 < S.scaleSst.1 ∧ 0 < S.scaleSst.2)
    (hEq : P.amp m .exc = certRat S.ampExc ∧ P.scale m .exc = certRat S.scaleExc ∧
      P.amp m .pv = certRat S.ampPv ∧ P.scale m .pv = certRat S.scalePv ∧
      P.amp m .sst = certRat S.ampSst ∧ P.scale m .sst = certRat S.scaleSst)
    (hcert : (certDerivUpperI4 S).hi < 0) :
    ∀ x ∈ Ioo (7 / 4 : ℝ) (certRat S.x0),
      deriv (stationaryBumpProfile P benchmarkHalfwidths m) x < 0 := by
  intro x hx
  obtain ⟨hse_R, hsp_R, hss_R, hAe_R, hAp_R, hAs_R⟩ :=
    certBumpSpec_rat_bounds S hAe_pos hse_pos hAp_pos hsp_pos hAs_pos hss_pos
  rw [deriv_profile_eq_three_terms, hEq.1, hEq.2.1, hEq.2.2.1, hEq.2.2.2.1, hEq.2.2.2.2.1,
    hEq.2.2.2.2.2]
  rw [deriv_expKernel_pos_of_ge (by norm_num) hx.1.le,
    deriv_expKernel_pos_of_ge (by norm_num) (by linarith [hx.1]),
    deriv_expKernel_pos_of_ge (by norm_num) (by linarith [hx.1])]
  set dp_num : ℤ := (S.scaleExc.2 : ℤ) * S.scalePv.1 - S.scaleExc.1 * (S.scalePv.2 : ℤ)
  set dp_den : ℕ := S.scaleExc.1.natAbs * S.scalePv.1.natAbs
  set ds_num : ℤ := (S.scaleExc.2 : ℤ) * S.scaleSst.1 - S.scaleExc.1 * (S.scaleSst.2 : ℤ)
  set ds_den : ℕ := S.scaleExc.1.natAbs * S.scaleSst.1.natAbs
  have hdp_den : 0 < dp_den :=
    Nat.mul_pos (Int.natAbs_pos.mpr hse_pos.1.ne') (Int.natAbs_pos.mpr hsp_pos.1.ne')
  have hds_den : 0 < ds_den :=
    Nat.mul_pos (Int.natAbs_pos.mpr hse_pos.1.ne') (Int.natAbs_pos.mpr hss_pos.1.ne')
  have hdp_eq : 1 / certRat S.scaleExc - 1 / certRat S.scalePv = (dp_num : ℝ) / (dp_den : ℝ) := by
    have hse1 : (S.scaleExc.1.natAbs : ℝ) = (S.scaleExc.1 : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hse_pos.1.le]
    have hsp1 : (S.scalePv.1.natAbs : ℝ) = (S.scalePv.1 : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hsp_pos.1.le]
    have hse1nz : (S.scaleExc.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hse_pos.1.ne'
    have hsp1nz : (S.scalePv.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hsp_pos.1.ne'
    have hse2nz : (S.scaleExc.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hse_pos.2.ne'
    have hsp2nz : (S.scalePv.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsp_pos.2.ne'
    dsimp [certRat, dp_num, dp_den]
    push_cast
    rw [hse1, hsp1]
    field_simp
  have hds_eq : 1 / certRat S.scaleExc - 1 / certRat S.scaleSst = (ds_num : ℝ) / (ds_den : ℝ) := by
    have hse1 : (S.scaleExc.1.natAbs : ℝ) = (S.scaleExc.1 : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hse_pos.1.le]
    have hss1 : (S.scaleSst.1.natAbs : ℝ) = (S.scaleSst.1 : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hss_pos.1.le]
    have hse1nz : (S.scaleExc.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hse_pos.1.ne'
    have hss1nz : (S.scaleSst.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hss_pos.1.ne'
    have hse2nz : (S.scaleExc.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hse_pos.2.ne'
    have hss2nz : (S.scaleSst.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hss_pos.2.ne'
    dsimp [certRat, ds_num, ds_den]
    push_cast
    rw [hse1, hss1]
    field_simp
  have hexp_mul_pos : 0 < Real.exp (x / certRat S.scaleExc) := Real.exp_pos _
  have hfact_p : Real.exp (x / certRat S.scaleExc) * Real.exp (-x / certRat S.scalePv) =
      Real.exp (x * ((dp_num : ℝ) / (dp_den : ℝ))) := by
    rw [← Real.exp_add, ← hdp_eq]
    congr 1; ring
  have hfact_s : Real.exp (x / certRat S.scaleExc) * Real.exp (-x / certRat S.scaleSst) =
      Real.exp (x * ((ds_num : ℝ) / (ds_den : ℝ))) := by
    rw [← Real.exp_add, ← hds_eq]
    congr 1; ring
  have hfact_e : Real.exp (x / certRat S.scaleExc) * Real.exp (-x / certRat S.scaleExc) = 1 := by
    rw [← Real.exp_add, show x / certRat S.scaleExc + -x / certRat S.scaleExc = 0 by ring,
      Real.exp_zero]
  have hp_bound : Real.exp (x * ((dp_num : ℝ) / (dp_den : ℝ))) ≤
      if 0 ≤ dp_num then Real.exp (((S.x0.1 * dp_num : ℤ) : ℝ) / ((S.x0.2 * dp_den : ℕ) : ℝ))
      else Real.exp (((7 * dp_num : ℤ) : ℝ) / ((4 * dp_den : ℕ) : ℝ)) := by
    split_ifs with hsign
    · refine Real.exp_le_exp.mpr ?_
      rw [show ((S.x0.1 * dp_num : ℤ) : ℝ) / ((S.x0.2 * dp_den : ℕ) : ℝ) =
        certRat S.x0 * ((dp_num : ℝ) / (dp_den : ℝ)) by dsimp [certRat]; push_cast; ring]
      exact mul_le_mul_of_nonneg_right hx.2.le
        (div_nonneg (Int.cast_nonneg hsign) (Nat.cast_nonneg _))
    · push Not at hsign
      refine Real.exp_le_exp.mpr ?_
      rw [show ((7 * dp_num : ℤ) : ℝ) / ((4 * dp_den : ℕ) : ℝ) =
        (7 / 4 : ℝ) * ((dp_num : ℝ) / (dp_den : ℝ)) by push_cast; ring]
      exact mul_le_mul_of_nonpos_right hx.1.le
        (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hsign.le) (Nat.cast_nonneg _))
  have hs_bound : Real.exp (x * ((ds_num : ℝ) / (ds_den : ℝ))) ≤
      if 0 ≤ ds_num then Real.exp (((S.x0.1 * ds_num : ℤ) : ℝ) / ((S.x0.2 * ds_den : ℕ) : ℝ))
      else Real.exp (((7 * ds_num : ℤ) : ℝ) / ((4 * ds_den : ℕ) : ℝ)) := by
    split_ifs with hsign
    · refine Real.exp_le_exp.mpr ?_
      rw [show ((S.x0.1 * ds_num : ℤ) : ℝ) / ((S.x0.2 * ds_den : ℕ) : ℝ) =
        certRat S.x0 * ((ds_num : ℝ) / (ds_den : ℝ)) by dsimp [certRat]; push_cast; ring]
      exact mul_le_mul_of_nonneg_right hx.2.le
        (div_nonneg (Int.cast_nonneg hsign) (Nat.cast_nonneg _))
    · push Not at hsign
      refine Real.exp_le_exp.mpr ?_
      rw [show ((7 * ds_num : ℤ) : ℝ) / ((4 * ds_den : ℕ) : ℝ) =
        (7 / 4 : ℝ) * ((ds_num : ℝ) / (ds_den : ℝ)) by push_cast; ring]
      exact mul_le_mul_of_nonpos_right hx.1.le
        (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hsign.le) (Nat.cast_nonneg _))
  set E_p : ℝ := if 0 ≤ dp_num then
      Real.exp (((S.x0.1 * dp_num : ℤ) : ℝ) / ((S.x0.2 * dp_den : ℕ) : ℝ))
    else Real.exp (((7 * dp_num : ℤ) : ℝ) / ((4 * dp_den : ℕ) : ℝ))
  set E_s : ℝ := if 0 ≤ ds_num then
      Real.exp (((S.x0.1 * ds_num : ℤ) : ℝ) / ((S.x0.2 * ds_den : ℕ) : ℝ))
    else Real.exp (((7 * ds_num : ℤ) : ℝ) / ((4 * ds_den : ℕ) : ℝ))
  set B : ℝ := (-2 * certRat S.ampExc) * Real.sinh ((7 / 4 : ℝ) / certRat S.scaleExc) +
    ((2 * certRat S.ampPv) * (Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) * E_p) +
     (2 * certRat S.ampSst) * (Real.sinh ((3 / 2 : ℝ) / certRat S.scaleSst) * E_s))
  have hmul_le : Real.exp (x / certRat S.scaleExc) *
      (-2 * certRat S.ampExc * Real.sinh ((7 / 4 : ℝ) / certRat S.scaleExc) *
          Real.exp (-x / certRat S.scaleExc) -
        -2 * certRat S.ampPv * Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) *
          Real.exp (-x / certRat S.scalePv) -
        -2 * certRat S.ampSst * Real.sinh ((3 / 2 : ℝ) / certRat S.scaleSst) *
          Real.exp (-x / certRat S.scaleSst)) ≤
      B := by
    have hrew : Real.exp (x / certRat S.scaleExc) *
        (-2 * certRat S.ampExc * Real.sinh ((7 / 4 : ℝ) / certRat S.scaleExc) *
            Real.exp (-x / certRat S.scaleExc) -
          -2 * certRat S.ampPv * Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) *
            Real.exp (-x / certRat S.scalePv) -
          -2 * certRat S.ampSst * Real.sinh ((3 / 2 : ℝ) / certRat S.scaleSst) *
            Real.exp (-x / certRat S.scaleSst)) =
        -2 * certRat S.ampExc * Real.sinh ((7 / 4 : ℝ) / certRat S.scaleExc) +
          (2 * certRat S.ampPv * Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) *
            Real.exp (x * ((dp_num : ℝ) / (dp_den : ℝ))) +
           2 * certRat S.ampSst * Real.sinh ((3 / 2 : ℝ) / certRat S.scaleSst) *
            Real.exp (x * ((ds_num : ℝ) / (ds_den : ℝ)))) := by
      calc _ = (-2 * certRat S.ampExc * Real.sinh ((7 / 4 : ℝ) / certRat S.scaleExc)) *
              (Real.exp (x / certRat S.scaleExc) * Real.exp (-x / certRat S.scaleExc)) +
            (2 * certRat S.ampPv * Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv)) *
              (Real.exp (x / certRat S.scaleExc) * Real.exp (-x / certRat S.scalePv)) +
            (2 * certRat S.ampSst * Real.sinh ((3 / 2 : ℝ) / certRat S.scaleSst)) *
              (Real.exp (x / certRat S.scaleExc) * Real.exp (-x / certRat S.scaleSst)) := by ring
        _ = _ := by rw [hfact_e, hfact_p, hfact_s]; ring
    rw [hrew]
    have hp1 : 0 ≤ 2 * certRat S.ampPv * Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) := by
      have := Real.sinh_nonneg_iff.mpr (by positivity : 0 ≤ (5 / 4 : ℝ) / certRat S.scalePv)
      positivity
    have hs1 : 0 ≤ 2 * certRat S.ampSst * Real.sinh ((3 / 2 : ℝ) / certRat S.scaleSst) := by
      have := Real.sinh_nonneg_iff.mpr (by positivity : 0 ≤ (3 / 2 : ℝ) / certRat S.scaleSst)
      positivity
    have h1 := mul_le_mul_of_nonneg_left hp_bound hp1
    have h2 := mul_le_mul_of_nonneg_left hs_bound hs1
    dsimp [B]; linarith
  have hB_iv : (certDerivUpperI4 S).mem fpScaleN B := by
    set re := certDivRatio (7, 4) S.scaleExc
    set rp := certDivRatio (5, 4) S.scalePv
    set rs := certDivRatio (3, 2) S.scaleSst
    have hre_pos : 0 < re.2 := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hse_pos.1.ne')
    have hrp_pos : 0 < rp.2 := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hsp_pos.1.ne')
    have hrs_pos : 0 < rs.2 := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hss_pos.1.ne')
    have hEp_iv :
        (if 0 ≤ dp_num then fpExp (S.x0.1 * dp_num) (S.x0.2 * dp_den)
         else fpExp (7 * dp_num) (4 * dp_den)).mem fpScaleN E_p := by
      by_cases hsign : 0 ≤ dp_num
      · simp only [E_p, hsign, ↓reduceIte]
        exact mem_fpExp (S.x0.1 * dp_num) (Nat.mul_pos hx0_pos.2 hdp_den)
      · simp only [E_p, hsign, ↓reduceIte]
        exact mem_fpExp (7 * dp_num) (Nat.mul_pos (by decide) hdp_den)
    have hEs_iv :
        (if 0 ≤ ds_num then fpExp (S.x0.1 * ds_num) (S.x0.2 * ds_den)
         else fpExp (7 * ds_num) (4 * ds_den)).mem fpScaleN E_s := by
      by_cases hsign : 0 ≤ ds_num
      · simp only [E_s, hsign, ↓reduceIte]
        exact mem_fpExp (S.x0.1 * ds_num) (Nat.mul_pos hx0_pos.2 hds_den)
      · simp only [E_s, hsign, ↓reduceIte]
        exact mem_fpExp (7 * ds_num) (Nat.mul_pos (by decide) hds_den)
    have hre_eq : (7 / 4 : ℝ) / certRat S.scaleExc = (re.1 : ℝ) / (re.2 : ℝ) := by
      simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
        certRat_div (7, 4) S.scaleExc hse_pos.1
    have hrp_eq : (5 / 4 : ℝ) / certRat S.scalePv = (rp.1 : ℝ) / (rp.2 : ℝ) := by
      simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
        certRat_div (5, 4) S.scalePv hsp_pos.1
    have hrs_eq : (3 / 2 : ℝ) / certRat S.scaleSst = (rs.1 : ℝ) / (rs.2 : ℝ) := by
      simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
        certRat_div (3, 2) S.scaleSst hss_pos.1
    rw [show B = ((-2 : ℝ) * certRat S.ampExc) * Real.sinh ((re.1 : ℝ) / (re.2 : ℝ)) +
        (((2 : ℝ) * certRat S.ampPv) * (Real.sinh ((rp.1 : ℝ) / (rp.2 : ℝ)) * E_p) +
         ((2 : ℝ) * certRat S.ampSst) * (Real.sinh ((rs.1 : ℝ) / (rs.2 : ℝ)) * E_s)) by
      dsimp [B]; rw [hre_eq, hrp_eq, hrs_eq]]
    dsimp [certDerivUpperI4]
    exact ScaledInterval.mem_add
      (ScaledInterval.mem_mul fpScaleN_pos
        (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_neg_two
          (mem_certRat S.ampExc hAe_pos.2))
        (mem_fpSinh re.1 hre_pos))
      (ScaledInterval.mem_add
        (ScaledInterval.mem_mul fpScaleN_pos
          (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_two
            (mem_certRat S.ampPv hAp_pos.2))
          (ScaledInterval.mem_mul fpScaleN_pos (mem_fpSinh rp.1 hrp_pos) hEp_iv))
        (ScaledInterval.mem_mul fpScaleN_pos
          (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_two
            (mem_certRat S.ampSst hAs_pos.2))
          (ScaledInterval.mem_mul fpScaleN_pos (mem_fpSinh rs.1 hrs_pos) hEs_iv)))
  have hB_neg : B < 0 := lt_zero_of_mem_hi_neg hB_iv hcert
  have hprod_neg : Real.exp (x / certRat S.scaleExc) *
      (-2 * certRat S.ampExc * Real.sinh ((7 / 4 : ℝ) / certRat S.scaleExc) *
          Real.exp (-x / certRat S.scaleExc) -
        -2 * certRat S.ampPv * Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) *
          Real.exp (-x / certRat S.scalePv) -
        -2 * certRat S.ampSst * Real.sinh ((3 / 2 : ℝ) / certRat S.scaleSst) *
          Real.exp (-x / certRat S.scaleSst)) <
      0 := lt_of_le_of_lt hmul_le hB_neg
  by_contra hge
  push Not at hge
  have hnonneg : 0 ≤ Real.exp (x / certRat S.scaleExc) *
      (-2 * certRat S.ampExc * Real.sinh ((7 / 4 : ℝ) / certRat S.scaleExc) *
          Real.exp (-x / certRat S.scaleExc) -
        -2 * certRat S.ampPv * Real.sinh ((5 / 4 : ℝ) / certRat S.scalePv) *
          Real.exp (-x / certRat S.scalePv) -
        -2 * certRat S.ampSst * Real.sinh ((3 / 2 : ℝ) / certRat S.scaleSst) *
          Real.exp (-x / certRat S.scaleSst)) :=
    mul_nonneg hexp_mul_pos.le hge
  linarith

private lemma mem_certConv {P : NeuralFieldParams} {m n : SubtypePop}
    (A σ c am : ℤ × ℕ) (hc_pos : 0 ≤ c.1 ∧ 0 < c.2) (ham_pos : 0 ≤ am.1 ∧ 0 < am.2)
    (hA_pos : 0 ≤ A.1 ∧ 0 < A.2) (hσ_pos : 0 < σ.1 ∧ 0 < σ.2)
    (hEq : P.amp m n = certRat A ∧ P.scale m n = certRat σ) :
    (certConvFp A σ c am).mem fpScaleN
      (2 * P.amp m n * P.scale m n *
        (if certRat c ≤ certRat am then
          Real.exp (-certRat am / certRat σ) * Real.sinh (certRat c / certRat σ)
         else
          1 - Real.exp (-certRat c / certRat σ) * Real.cosh (certRat am / certRat σ))) := by
  rw [hEq.1, hEq.2]
  set r1 := certDivRatio c σ
  set r2 := certDivRatio am σ
  have hr1_pos : 0 < r1.2 := Nat.mul_pos hc_pos.2 (Int.natAbs_pos.mpr hσ_pos.1.ne')
  have hr2_pos : 0 < r2.2 := Nat.mul_pos ham_pos.2 (Int.natAbs_pos.mpr hσ_pos.1.ne')
  have hr1_eq : certRat c / certRat σ = (r1.1 : ℝ) / (r1.2 : ℝ) := certRat_div c σ hσ_pos.1
  have hr2_eq : certRat am / certRat σ = (r2.1 : ℝ) / (r2.2 : ℝ) := certRat_div am σ hσ_pos.1
  have hr1_neg : -certRat c / certRat σ = -(r1.1 : ℝ) / (r1.2 : ℝ) :=
    certRat_neg_div c σ hσ_pos.1
  have hr2_neg : -certRat am / certRat σ = -(r2.1 : ℝ) / (r2.2 : ℝ) :=
    certRat_neg_div am σ hσ_pos.1
  have hcmp : (c.1 * (am.2 : ℤ) ≤ am.1 * (c.2 : ℤ)) ↔ certRat c ≤ certRat am := by
    dsimp [certRat]
    have hc2 : (0 : ℝ) < (c.2 : ℝ) := Nat.cast_pos.mpr hc_pos.2
    have ham2 : (0 : ℝ) < (am.2 : ℝ) := Nat.cast_pos.mpr ham_pos.2
    rw [div_le_div_iff₀ hc2 ham2]
    exact_mod_cast Iff.rfl
  dsimp [certConvFp]
  have hpref : ((fpRat 2 1).mul fpScaleN ((certFp A).mul fpScaleN (certFp σ))).mem fpScaleN
      (2 * certRat A * certRat σ) := by
    rw [mul_assoc]
    exact ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_two
      (ScaledInterval.mem_mul fpScaleN_pos (mem_certRat A hA_pos.2) (mem_certRat σ hσ_pos.2))
  by_cases h : c.1 * (am.2 : ℤ) ≤ am.1 * (c.2 : ℤ)
  · have h' : certRat c ≤ certRat am := hcmp.mp h
    rw [ite_eq_left h, ite_eq_left h', hr2_neg, hr1_eq]
    exact ScaledInterval.mem_mul fpScaleN_pos hpref
      (ScaledInterval.mem_mul fpScaleN_pos (mem_fpExp_neg r2.1 hr2_pos)
        (mem_fpSinh r1.1 hr1_pos))
  · have h' : ¬ certRat c ≤ certRat am := fun hle ↦ h (hcmp.mpr hle)
    rw [ite_eq_right h, ite_eq_right h', hr1_neg, hr2_eq]
    exact ScaledInterval.mem_mul fpScaleN_pos hpref
      (ScaledInterval.mem_sub mem_fpRat_one
        (ScaledInterval.mem_mul fpScaleN_pos (mem_fpExp_neg r1.1 hr1_pos)
          (mem_fpCosh r2.1 hr2_pos)))

private lemma certBumpSpec_tail {P : NeuralFieldParams} (m : SubtypePop) (S : CertBumpSpec)
    (ham : benchmarkHalfwidths m = certRat S.halfwidth)
    (hx0_ge : 7 / 4 ≤ certRat S.x0) (hx0_pos : 0 < S.x0.1 ∧ 0 < S.x0.2)
    (ham_pos : 0 ≤ S.halfwidth.1 ∧ 0 < S.halfwidth.2)
    (hAe_pos : 0 ≤ S.ampExc.1 ∧ 0 < S.ampExc.2) (hse_pos : 0 < S.scaleExc.1 ∧ 0 < S.scaleExc.2)
    (hAp_pos : 0 ≤ S.ampPv.1 ∧ 0 < S.ampPv.2) (hsp_pos : 0 < S.scalePv.1 ∧ 0 < S.scalePv.2)
    (hAs_pos : 0 ≤ S.ampSst.1 ∧ 0 < S.ampSst.2) (hss_pos : 0 < S.scaleSst.1 ∧ 0 < S.scaleSst.2)
    (hamp : ∀ r s, 0 ≤ P.amp r s) (hscale : ∀ r s, 0 < P.scale r s)
    (hEq : P.amp m .exc = certRat S.ampExc ∧ P.scale m .exc = certRat S.scaleExc ∧
      P.amp m .pv = certRat S.ampPv ∧ P.scale m .pv = certRat S.scalePv ∧
      P.amp m .sst = certRat S.ampSst ∧ P.scale m .sst = certRat S.scaleSst)
    (hcert : (certTailFp S).hi < 0) :
    ∀ x, certRat S.x0 ≤ x →
      stationaryBumpProfile P benchmarkHalfwidths m x <
        piecewiseThreshold P benchmarkHalfwidths m := by
  intro x hx
  have hle_exc := bump_tail_le_exc_at hamp hscale m hx0_ge hx
  have hth_eq : piecewiseThreshold P benchmarkHalfwidths m =
      stationaryBumpProfile P benchmarkHalfwidths m (benchmarkHalfwidths m) :=
    (stationaryBumpProfile_at_halfwidth_eq_piecewiseThreshold hscale
      benchmarkHalfwidths_nonneg m).symm
  rw [hth_eq, stationaryBumpProfile_eq_three_terms P benchmarkHalfwidths m (benchmarkHalfwidths m)]
  have heval (n : SubtypePop) :
      (∫ y in (-benchmarkHalfwidths n)..benchmarkHalfwidths n,
        expWeightKernel P m n (benchmarkHalfwidths m - y)) =
        2 * P.amp m n * P.scale m n *
          (if benchmarkHalfwidths n ≤ benchmarkHalfwidths m then
            Real.exp (-benchmarkHalfwidths m / P.scale m n) *
              Real.sinh (benchmarkHalfwidths n / P.scale m n)
           else
            1 - Real.exp (-benchmarkHalfwidths n / P.scale m n) *
              Real.cosh (benchmarkHalfwidths m / P.scale m n)) := by
    rw [intervalIntegral_expWeightKernel_eq_expActiveConv (hscale m n)
      (benchmarkHalfwidths_nonneg n) (benchmarkHalfwidths m)]
    by_cases h : benchmarkHalfwidths n ≤ benchmarkHalfwidths m
    · rw [expActiveConv_of_ge (benchmarkHalfwidths_nonneg n) h, ite_eq_left h]; ring
    · have habs : |benchmarkHalfwidths m| < benchmarkHalfwidths n := by
        rwa [abs_of_nonneg (benchmarkHalfwidths_nonneg m), ← not_le]
      rw [expActiveConv_of_abs_lt habs, ite_eq_right h]
  rw [heval .exc, heval .pv, heval .sst, ham]
  set diff : ℝ :=
    2 * P.amp m .exc * P.scale m .exc * Real.exp (-certRat S.x0 / P.scale m .exc) *
      Real.sinh ((7 / 4 : ℝ) / P.scale m .exc) -
    ((2 * P.amp m .exc * P.scale m .exc *
      (if certRat (7, 4) ≤ certRat S.halfwidth then
        Real.exp (-certRat S.halfwidth / P.scale m .exc) *
          Real.sinh (certRat (7, 4) / P.scale m .exc)
       else
        1 - Real.exp (-certRat (7, 4) / P.scale m .exc) *
          Real.cosh (certRat S.halfwidth / P.scale m .exc))) -
     (2 * P.amp m .pv * P.scale m .pv *
      (if certRat (5, 4) ≤ certRat S.halfwidth then
        Real.exp (-certRat S.halfwidth / P.scale m .pv) *
          Real.sinh (certRat (5, 4) / P.scale m .pv)
       else
        1 - Real.exp (-certRat (5, 4) / P.scale m .pv) *
          Real.cosh (certRat S.halfwidth / P.scale m .pv))) -
     (2 * P.amp m .sst * P.scale m .sst *
      (if certRat (3, 2) ≤ certRat S.halfwidth then
        Real.exp (-certRat S.halfwidth / P.scale m .sst) *
          Real.sinh (certRat (3, 2) / P.scale m .sst)
       else
        1 - Real.exp (-certRat (3, 2) / P.scale m .sst) *
          Real.cosh (certRat S.halfwidth / P.scale m .sst))))
  have hdiff_iv : (certTailFp S).mem fpScaleN diff := by
    set rx0 := certDivRatio S.x0 S.scaleExc
    set r74 := certDivRatio (7, 4) S.scaleExc
    have hrx0_pos : 0 < rx0.2 := Nat.mul_pos hx0_pos.2 (Int.natAbs_pos.mpr hse_pos.1.ne')
    have hr74_pos : 0 < r74.2 := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hse_pos.1.ne')
    have hrx0_neg : -certRat S.x0 / certRat S.scaleExc = -(rx0.1 : ℝ) / (rx0.2 : ℝ) :=
      certRat_neg_div S.x0 S.scaleExc hse_pos.1
    have hr74_eq : (7 / 4 : ℝ) / certRat S.scaleExc = (r74.1 : ℝ) / (r74.2 : ℝ) := by
      simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
        certRat_div (7, 4) S.scaleExc hse_pos.1
    have hexc_iv :
        (((fpRat 2 1).mul fpScaleN ((certFp S.ampExc).mul fpScaleN (certFp S.scaleExc))).mul
            fpScaleN ((fpExp (-rx0.1) rx0.2).mul fpScaleN (fpSinh r74.1 r74.2))).mem fpScaleN
          (2 * P.amp m .exc * P.scale m .exc * Real.exp (-certRat S.x0 / P.scale m .exc) *
            Real.sinh ((7 / 4 : ℝ) / P.scale m .exc)) := by
      rw [hEq.1, hEq.2.1, mul_assoc (2 * certRat S.ampExc * certRat S.scaleExc),
        mul_assoc (2 : ℝ) (certRat S.ampExc) (certRat S.scaleExc), hrx0_neg, hr74_eq]
      exact ScaledInterval.mem_mul fpScaleN_pos
        (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_two
          (ScaledInterval.mem_mul fpScaleN_pos (mem_certRat S.ampExc hAe_pos.2)
            (mem_certRat S.scaleExc hse_pos.2)))
        (ScaledInterval.mem_mul fpScaleN_pos (mem_fpExp_neg rx0.1 hrx0_pos)
          (mem_fpSinh r74.1 hr74_pos))
    refine ScaledInterval.mem_sub hexc_iv (ScaledInterval.mem_sub
      (ScaledInterval.mem_sub ?_ ?_) ?_)
    · simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat, hEq.2.1] using
        mem_certConv (P := P) (m := m) (n := .exc)
          S.ampExc S.scaleExc (7, 4) S.halfwidth (by decide) ham_pos hAe_pos hse_pos
          ⟨hEq.1, hEq.2.1⟩
    · simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat, hEq.2.2.2.1] using
        mem_certConv (P := P) (m := m) (n := .pv)
          S.ampPv S.scalePv (5, 4) S.halfwidth (by decide) ham_pos hAp_pos hsp_pos
          ⟨hEq.2.2.1, hEq.2.2.2.1⟩
    · simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat, hEq.2.2.2.2.2] using
        mem_certConv (P := P) (m := m) (n := .sst)
          S.ampSst S.scaleSst (3, 2) S.halfwidth (by decide) ham_pos hAs_pos hss_pos
          ⟨hEq.2.2.2.2.1, hEq.2.2.2.2.2⟩
  have hdiff_neg : diff < 0 := lt_zero_of_mem_hi_neg hdiff_iv hcert
  dsimp [diff] at hdiff_neg
  simp only [benchmarkHalfwidths_exc, benchmarkHalfwidths_pv, benchmarkHalfwidths_sst]
  simp only [certRat, Int.cast_ofNat, Nat.cast_ofNat] at hdiff_neg hle_exc ⊢
  linarith

private lemma certBumpSpec_all_intervals {P : NeuralFieldParams} (m : SubtypePop) (S : CertBumpSpec)
    (ham : benchmarkHalfwidths m = certRat S.halfwidth)
    (hx0_ge : 7 / 4 ≤ certRat S.x0) (hx0_pos : 0 < S.x0.1 ∧ 0 < S.x0.2)
    (ham_pos : 0 ≤ S.halfwidth.1 ∧ 0 < S.halfwidth.2)
    (hAe_pos : 0 ≤ S.ampExc.1 ∧ 0 < S.ampExc.2) (hse_pos : 0 < S.scaleExc.1 ∧ 0 < S.scaleExc.2)
    (hAp_pos : 0 ≤ S.ampPv.1 ∧ 0 < S.ampPv.2) (hsp_pos : 0 < S.scalePv.1 ∧ 0 < S.scalePv.2)
    (hAs_pos : 0 ≤ S.ampSst.1 ∧ 0 < S.ampSst.2) (hss_pos : 0 < S.scaleSst.1 ∧ 0 < S.scaleSst.2)
    (hamp : ∀ r s, 0 ≤ P.amp r s) (hscale : ∀ r s, 0 < P.scale r s)
    (hEq : P.amp m .exc = certRat S.ampExc ∧ P.scale m .exc = certRat S.scaleExc ∧
      P.amp m .pv = certRat S.ampPv ∧ P.scale m .pv = certRat S.scalePv ∧
      P.amp m .sst = certRat S.ampSst ∧ P.scale m .sst = certRat S.scaleSst)
    (hc1 : (certDerivUpperI1 S).hi < 0)
    (hc2a : (certDerivUpperI2 S (5, 4) (11, 8)).hi < 0)
    (hc2b : (certDerivUpperI2 S (11, 8) (3, 2)).hi < 0)
    (hc3 : (certDerivUpperI3 S).hi < 0)
    (hc4 : (certDerivUpperI4 S).hi < 0)
    (hct : (certTailFp S).hi < 0) :
    (∀ x ∈ Ioo (0 : ℝ) (5 / 4), deriv (stationaryBumpProfile P benchmarkHalfwidths m) x < 0) ∧
    (∀ x ∈ Ioo (5 / 4 : ℝ) (11 / 8), deriv (stationaryBumpProfile P benchmarkHalfwidths m) x < 0) ∧
    (∀ x ∈ Ioo (11 / 8 : ℝ) (3 / 2), deriv (stationaryBumpProfile P benchmarkHalfwidths m) x < 0) ∧
    (∀ x ∈ Ioo (3 / 2 : ℝ) (7 / 4), deriv (stationaryBumpProfile P benchmarkHalfwidths m) x < 0) ∧
    (∀ x ∈ Ioo (7 / 4 : ℝ) (certRat S.x0),
      deriv (stationaryBumpProfile P benchmarkHalfwidths m) x < 0) ∧
    (∀ x, certRat S.x0 ≤ x →
      stationaryBumpProfile P benchmarkHalfwidths m x <
        piecewiseThreshold P benchmarkHalfwidths m) :=
  ⟨certBumpSpec_deriv_I1 S hAe_pos hse_pos hAp_pos hsp_pos hAs_pos hss_pos hEq hc1,
   by simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
     certBumpSpec_deriv_I2 S (5, 4) (11, 8) (by norm_num [certRat])
       (by norm_num [certRat]) (by decide) (by decide) hAe_pos hse_pos hAp_pos hsp_pos
       hAs_pos hss_pos hEq hc2a,
   by simpa only [certRat, Int.cast_ofNat, Nat.cast_ofNat] using
     certBumpSpec_deriv_I2 S (11, 8) (3, 2) (by norm_num [certRat])
       (by norm_num [certRat]) (by decide) (by decide) hAe_pos hse_pos hAp_pos hsp_pos
       hAs_pos hss_pos hEq hc2b,
   certBumpSpec_deriv_I3 S hAe_pos hse_pos hAp_pos hsp_pos hAs_pos hss_pos hEq hc3,
   certBumpSpec_deriv_I4 S hx0_pos hAe_pos hse_pos hAp_pos hsp_pos
     hAs_pos hss_pos hEq hc4,
   certBumpSpec_tail m S ham hx0_ge hx0_pos ham_pos hAe_pos hse_pos hAp_pos hsp_pos
     hAs_pos hss_pos hamp hscale hEq hct⟩

/-- Certifies `IsSymmetricLineBump P (piecewiseThreshold P benchmarkHalfwidths) benchmarkHalfwidths
(stationaryBumpProfile P benchmarkHalfwidths)` from computable integer interval bounds across all
three populations (`exc`, `pv`, `sst`). -/
theorem isSymmetricLineBump_of_specs {P : NeuralFieldParams}
    (hamp : ∀ m n, 0 ≤ P.amp m n) (hscale : ∀ m n, 0 < P.scale m n)
    (Se Sp Ss : CertBumpSpec)
    (he_pos : 0 ≤ Se.ampExc.1 ∧ 0 < Se.ampExc.2 ∧ 0 < Se.scaleExc.1 ∧ 0 < Se.scaleExc.2 ∧
      0 ≤ Se.ampPv.1 ∧ 0 < Se.ampPv.2 ∧ 0 < Se.scalePv.1 ∧ 0 < Se.scalePv.2 ∧
      0 ≤ Se.ampSst.1 ∧ 0 < Se.ampSst.2 ∧ 0 < Se.scaleSst.1 ∧ 0 < Se.scaleSst.2 ∧
      0 < Se.x0.1 ∧ 0 < Se.x0.2 ∧ Se.halfwidth = (7, 4))
    (hp_pos : 0 ≤ Sp.ampExc.1 ∧ 0 < Sp.ampExc.2 ∧ 0 < Sp.scaleExc.1 ∧ 0 < Sp.scaleExc.2 ∧
      0 ≤ Sp.ampPv.1 ∧ 0 < Sp.ampPv.2 ∧ 0 < Sp.scalePv.1 ∧ 0 < Sp.scalePv.2 ∧
      0 ≤ Sp.ampSst.1 ∧ 0 < Sp.ampSst.2 ∧ 0 < Sp.scaleSst.1 ∧ 0 < Sp.scaleSst.2 ∧
      0 < Sp.x0.1 ∧ 0 < Sp.x0.2 ∧ Sp.halfwidth = (5, 4))
    (hs_pos : 0 ≤ Ss.ampExc.1 ∧ 0 < Ss.ampExc.2 ∧ 0 < Ss.scaleExc.1 ∧ 0 < Ss.scaleExc.2 ∧
      0 ≤ Ss.ampPv.1 ∧ 0 < Ss.ampPv.2 ∧ 0 < Ss.scalePv.1 ∧ 0 < Ss.scalePv.2 ∧
      0 ≤ Ss.ampSst.1 ∧ 0 < Ss.ampSst.2 ∧ 0 < Ss.scaleSst.1 ∧ 0 < Ss.scaleSst.2 ∧
      0 < Ss.x0.1 ∧ 0 < Ss.x0.2 ∧ Ss.halfwidth = (3, 2))
    (hx0_e : 7 / 4 ≤ certRat Se.x0) (hx0_p : 7 / 4 ≤ certRat Sp.x0)
    (hx0_s : 7 / 4 ≤ certRat Ss.x0)
    (hEqe : P.amp .exc .exc = certRat Se.ampExc ∧ P.scale .exc .exc = certRat Se.scaleExc ∧
      P.amp .exc .pv = certRat Se.ampPv ∧ P.scale .exc .pv = certRat Se.scalePv ∧
      P.amp .exc .sst = certRat Se.ampSst ∧ P.scale .exc .sst = certRat Se.scaleSst)
    (hEqp : P.amp .pv .exc = certRat Sp.ampExc ∧ P.scale .pv .exc = certRat Sp.scaleExc ∧
      P.amp .pv .pv = certRat Sp.ampPv ∧ P.scale .pv .pv = certRat Sp.scalePv ∧
      P.amp .pv .sst = certRat Sp.ampSst ∧ P.scale .pv .sst = certRat Sp.scaleSst)
    (hEqs : P.amp .sst .exc = certRat Ss.ampExc ∧ P.scale .sst .exc = certRat Ss.scaleExc ∧
      P.amp .sst .pv = certRat Ss.ampPv ∧ P.scale .sst .pv = certRat Ss.scalePv ∧
      P.amp .sst .sst = certRat Ss.ampSst ∧ P.scale .sst .sst = certRat Ss.scaleSst)
    (hce : (certDerivUpperI1 Se).hi < 0 ∧ (certDerivUpperI2 Se (5, 4) (11, 8)).hi < 0 ∧
      (certDerivUpperI2 Se (11, 8) (3, 2)).hi < 0 ∧ (certDerivUpperI3 Se).hi < 0 ∧
      (certDerivUpperI4 Se).hi < 0 ∧ (certTailFp Se).hi < 0)
    (hcp : (certDerivUpperI1 Sp).hi < 0 ∧ (certDerivUpperI2 Sp (5, 4) (11, 8)).hi < 0 ∧
      (certDerivUpperI2 Sp (11, 8) (3, 2)).hi < 0 ∧ (certDerivUpperI3 Sp).hi < 0 ∧
      (certDerivUpperI4 Sp).hi < 0 ∧ (certTailFp Sp).hi < 0)
    (hcs : (certDerivUpperI1 Ss).hi < 0 ∧ (certDerivUpperI2 Ss (5, 4) (11, 8)).hi < 0 ∧
      (certDerivUpperI2 Ss (11, 8) (3, 2)).hi < 0 ∧ (certDerivUpperI3 Ss).hi < 0 ∧
      (certDerivUpperI4 Ss).hi < 0 ∧ (certTailFp Ss).hi < 0) :
    IsSymmetricLineBump P (piecewiseThreshold P benchmarkHalfwidths) benchmarkHalfwidths
      (stationaryBumpProfile P benchmarkHalfwidths) := by
  have he := certBumpSpec_all_intervals .exc Se
    (by simp [he_pos.2.2.2.2.2.2.2.2.2.2.2.2.2.2, certRat])
    hx0_e ⟨he_pos.2.2.2.2.2.2.2.2.2.2.2.2.1, he_pos.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    (by rw [he_pos.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; decide)
    ⟨he_pos.1, he_pos.2.1⟩ ⟨he_pos.2.2.1, he_pos.2.2.2.1⟩
    ⟨he_pos.2.2.2.2.1, he_pos.2.2.2.2.2.1⟩ ⟨he_pos.2.2.2.2.2.2.1, he_pos.2.2.2.2.2.2.2.1⟩
    ⟨he_pos.2.2.2.2.2.2.2.2.1, he_pos.2.2.2.2.2.2.2.2.2.1⟩
    ⟨he_pos.2.2.2.2.2.2.2.2.2.2.1, he_pos.2.2.2.2.2.2.2.2.2.2.2.1⟩
    hamp hscale hEqe hce.1 hce.2.1 hce.2.2.1 hce.2.2.2.1 hce.2.2.2.2.1 hce.2.2.2.2.2
  have hp := certBumpSpec_all_intervals .pv Sp
    (by simp [hp_pos.2.2.2.2.2.2.2.2.2.2.2.2.2.2, certRat])
    hx0_p ⟨hp_pos.2.2.2.2.2.2.2.2.2.2.2.2.1, hp_pos.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    (by rw [hp_pos.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; decide)
    ⟨hp_pos.1, hp_pos.2.1⟩ ⟨hp_pos.2.2.1, hp_pos.2.2.2.1⟩
    ⟨hp_pos.2.2.2.2.1, hp_pos.2.2.2.2.2.1⟩ ⟨hp_pos.2.2.2.2.2.2.1, hp_pos.2.2.2.2.2.2.2.1⟩
    ⟨hp_pos.2.2.2.2.2.2.2.2.1, hp_pos.2.2.2.2.2.2.2.2.2.1⟩
    ⟨hp_pos.2.2.2.2.2.2.2.2.2.2.1, hp_pos.2.2.2.2.2.2.2.2.2.2.2.1⟩
    hamp hscale hEqp hcp.1 hcp.2.1 hcp.2.2.1 hcp.2.2.2.1 hcp.2.2.2.2.1 hcp.2.2.2.2.2
  have hs := certBumpSpec_all_intervals .sst Ss
    (by simp [hs_pos.2.2.2.2.2.2.2.2.2.2.2.2.2.2, certRat])
    hx0_s ⟨hs_pos.2.2.2.2.2.2.2.2.2.2.2.2.1, hs_pos.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    (by rw [hs_pos.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; decide)
    ⟨hs_pos.1, hs_pos.2.1⟩ ⟨hs_pos.2.2.1, hs_pos.2.2.2.1⟩
    ⟨hs_pos.2.2.2.2.1, hs_pos.2.2.2.2.2.1⟩ ⟨hs_pos.2.2.2.2.2.2.1, hs_pos.2.2.2.2.2.2.2.1⟩
    ⟨hs_pos.2.2.2.2.2.2.2.2.1, hs_pos.2.2.2.2.2.2.2.2.2.1⟩
    ⟨hs_pos.2.2.2.2.2.2.2.2.2.2.1, hs_pos.2.2.2.2.2.2.2.2.2.2.2.1⟩
    hamp hscale hEqs hcs.1 hcs.2.1 hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2
  let hx0 : SubtypePop → ℝ := fun
    | .exc => certRat Se.x0 | .pv => certRat Sp.x0 | .sst => certRat Ss.x0
  refine symmetricLineBump_of_benchmarkHalfwidths hscale hx0
    (fun m ↦ by cases m <;> [exact hx0_e; exact hx0_p; exact hx0_s])
    (fun m ↦ by cases m <;> [exact he.1; exact hp.1; exact hs.1])
    (fun m ↦ by cases m <;> [exact he.2.1; exact hp.2.1; exact hs.2.1])
    (fun m ↦ by cases m <;> [exact he.2.2.1; exact hp.2.2.1; exact hs.2.2.1])
    (fun m ↦ by cases m <;> [exact he.2.2.2.1; exact hp.2.2.2.1; exact hs.2.2.2.1])
    (fun m ↦ by cases m <;> [exact he.2.2.2.2.1; exact hp.2.2.2.2.1; exact hs.2.2.2.2.1])
    (fun m ↦ by cases m <;> [exact he.2.2.2.2.2; exact hp.2.2.2.2.2; exact hs.2.2.2.2.2])

end Papers.arxiv_2609_13074
