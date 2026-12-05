module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loris Arnold, "Stability of Individually
   Eventually Positive Semigroups on $L^p$-Spaces", arXiv:2608.15038,
   https://arxiv.org/abs/2608.15038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15038.LpVectorIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import TauCeti.Analysis.Semigroups.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Fubini Local-Time-Average Identity and $L^{p'}$ Shift-Slice Operators

This module formalizes the Fubini local-time-average semigroup identity (`\eqref{eqFub}` in
Section 3 of Loris Arnold, *Stability of Individually Eventually Positive Semigroups on
$L^p$-Spaces*, `arXiv:2608.15038`) together with the zero-extension and shifted-slice operators on
$L^{p'}((b, R])$ and their nonnegativity and norm-contraction estimates, proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2608_15038.lpZeroExtend`: zero extension of a class
  $h \in L^q((b, R]; \mathbb{R})$ to $L^q(\mathbb{R}; \mathbb{R})$, preserving nonnegativity and
  $L^q$-norm.
* `Papers.arxiv_2608_15038.lpShiftSlice`: for $u \in \mathbb{R}$ and $a \le a + 1$, the shifted
  slice $h_u(r) = h(u + r)$ in $L^q((a, a + 1]; \mathbb{R})$, preserving nonnegativity and
  satisfying the norm contraction $\|h_u\|_{q} \le \|h\|_{q}$.
* `Papers.arxiv_2608_15038.orbit_weighted_integral_eq_time_average`: for any strongly
  continuous semigroup $S$ on a real Banach space $E$, any $f \in E$, $a \ge 0$, $\tau \ge 0$,
  $R \ge b := a + \tau + 1$, and $h \in L^q((b, R]; \mathbb{R})$ ($1 \le q$),
  $$\int_{(b, R]} h(t) \, S(t) f \, dt =
    \int_{(\tau, R - a]} S(u) \left( \int_{(a, a + 1]} h_u(r) \, S(r) f \, dr \right) du.$$

## Source correspondence

* Section 3, lines 311–342 (`\eqref{eqFub}`): `lpZeroExtend`, `lpZeroExtend_nonneg`,
  `norm_lpZeroExtend`, `lpShiftSlice`, `lpShiftSlice_nonneg`, `norm_lpShiftSlice_le`,
  `orbit_weighted_integral_eq_time_average`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_15038

open TauCeti.Semigroups

/-! ## Zero extension and shifted slices on $L^q$ -/

section ShiftSlice

/-- Zero extension of a class `h : Lp ℝ q (volume.restrict s)` to `Lp ℝ q volume` for a
measurable set `s`. -/
def lpZeroExtend {q : ℝ≥0∞} {s : Set ℝ} (hs : MeasurableSet s)
    (h : Lp ℝ q ((volume : Measure ℝ).restrict s)) : Lp ℝ q (volume : Measure ℝ) :=
  have hmem : MemLp (s.indicator h) q (volume : Measure ℝ) := by
    rw [memLp_indicator_iff_restrict hs.nullMeasurableSet]
    exact Lp.memLp h
  hmem.toLp (s.indicator h)

/-- Almost-everywhere formula for `lpZeroExtend`. -/
theorem coeFn_lpZeroExtend {q : ℝ≥0∞} {s : Set ℝ} (hs : MeasurableSet s)
    (h : Lp ℝ q ((volume : Measure ℝ).restrict s)) :
    ⇑(lpZeroExtend hs h) =ᵐ[volume] s.indicator h :=
  MemLp.coeFn_toLp (by
    rw [memLp_indicator_iff_restrict hs.nullMeasurableSet]
    exact Lp.memLp h)

/-- Zero extension preserves nonnegativity. -/
theorem lpZeroExtend_nonneg {q : ℝ≥0∞} {s : Set ℝ} (hs : MeasurableSet s)
    {h : Lp ℝ q ((volume : Measure ℝ).restrict s)} (hh : 0 ≤ h) :
    0 ≤ lpZeroExtend hs h := by
  rw [← Lp.coeFn_nonneg] at hh ⊢
  have hres : ∀ᵐ t ∂volume, t ∈ s → 0 ≤ h t := (ae_restrict_iff' hs).1 hh
  filter_upwards [coeFn_lpZeroExtend hs h, hres] with t ht ht_mem
  rw [ht]
  by_cases hts : t ∈ s
  · simpa [hts] using ht_mem hts
  · simp [hts]

/-- Zero extension preserves the $L^q$-norm isometrically. -/
theorem norm_lpZeroExtend {q : ℝ≥0∞} {s : Set ℝ} (hs : MeasurableSet s)
    (h : Lp ℝ q ((volume : Measure ℝ).restrict s)) :
    ‖lpZeroExtend hs h‖ = ‖h‖ := by
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (coeFn_lpZeroExtend hs h),
    eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]

/-- Shifted slice $r \mapsto (\mathrm{lpZeroExtend}\,h)(u + r)$ in $L^q((a, a + 1]; \mathbb{R})$
for a function $h \in L^q((b, R]; \mathbb{R})$ and shift $u \in \mathbb{R}$. -/
def lpShiftSlice {q : ℝ≥0∞} {a b R : ℝ} (u : ℝ)
    (h : Lp ℝ q ((volume : Measure ℝ).restrict (Set.Ioc b R))) :
    Lp ℝ q ((volume : Measure ℝ).restrict (Set.Ioc a (a + 1))) :=
  let hExt := lpZeroExtend measurableSet_Ioc h
  have hcomp_mem : MemLp (fun r ↦ hExt (u + r)) q volume := by
    have hmp := measurePreserving_add_left (volume : Measure ℝ) u
    exact (Lp.memLp hExt).comp_measurePreserving hmp
  (hcomp_mem.restrict (Set.Ioc a (a + 1))).toLp (fun r ↦ hExt (u + r))

/-- Almost-everywhere formula for `lpShiftSlice` in terms of `lpZeroExtend`. -/
theorem coeFn_lpShiftSlice {q : ℝ≥0∞} {a b R : ℝ} (u : ℝ)
    (h : Lp ℝ q ((volume : Measure ℝ).restrict (Set.Ioc b R))) :
    ⇑(lpShiftSlice (a := a) u h) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioc a (a + 1))]
      fun r ↦ lpZeroExtend measurableSet_Ioc h (u + r) :=
  MemLp.coeFn_toLp ((Lp.memLp (lpZeroExtend measurableSet_Ioc h)).comp_measurePreserving
    (measurePreserving_add_left (volume : Measure ℝ) u) |>.restrict (Set.Ioc a (a + 1)))

/-- Almost-everywhere formula for `lpShiftSlice` directly as the shifted indicator of `h`. -/
theorem coeFn_lpShiftSlice_indicator {q : ℝ≥0∞} {a b R : ℝ} (u : ℝ)
    (h : Lp ℝ q ((volume : Measure ℝ).restrict (Set.Ioc b R))) :
    ⇑(lpShiftSlice (a := a) u h) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioc a (a + 1))]
      fun r ↦ (Set.Ioc b R).indicator h (u + r) := by
  have hmp := measurePreserving_add_left (volume : Measure ℝ) u
  have hcomp_ae : (fun r ↦ lpZeroExtend measurableSet_Ioc h (u + r)) =ᵐ[volume]
      fun r ↦ (Set.Ioc b R).indicator h (u + r) :=
    hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_lpZeroExtend measurableSet_Ioc h)
  exact (coeFn_lpShiftSlice u h).trans (ae_restrict_of_ae hcomp_ae)

/-- Nonnegativity of `h` implies nonnegativity of every shifted slice `lpShiftSlice u h`. -/
theorem lpShiftSlice_nonneg {q : ℝ≥0∞} {a b R : ℝ} (u : ℝ)
    {h : Lp ℝ q ((volume : Measure ℝ).restrict (Set.Ioc b R))} (hh : 0 ≤ h) :
    0 ≤ lpShiftSlice (a := a) u h := by
  have hExt_nn : 0 ≤ lpZeroExtend measurableSet_Ioc h :=
    lpZeroExtend_nonneg measurableSet_Ioc hh
  rw [← Lp.coeFn_nonneg] at hExt_nn ⊢
  have hmp := measurePreserving_add_left (volume : Measure ℝ) u
  have hcomp_nn : ∀ᵐ r ∂volume, 0 ≤ lpZeroExtend measurableSet_Ioc h (u + r) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hExt_nn] with r hr
    exact hr
  filter_upwards [coeFn_lpShiftSlice u h, ae_restrict_of_ae hcomp_nn] with r hr hpos
  rwa [hr]

/-- Norm contraction bound: every shifted slice satisfies `‖lpShiftSlice u h‖ ≤ ‖h‖`. -/
theorem norm_lpShiftSlice_le {q : ℝ≥0∞} {a b R : ℝ} (u : ℝ)
    (h : Lp ℝ q ((volume : Measure ℝ).restrict (Set.Ioc b R))) :
    ‖lpShiftSlice (a := a) u h‖ ≤ ‖h‖ := by
  let hExt := lpZeroExtend measurableSet_Ioc h
  have hmp := measurePreserving_add_left (volume : Measure ℝ) u
  have heLp_ext : eLpNorm (fun r ↦ hExt (u + r)) q volume = eLpNorm hExt q volume :=
    eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable hExt) hmp
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (coeFn_lpShiftSlice u h)]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top h) ?_
  calc
    eLpNorm (fun r ↦ hExt (u + r)) q (volume.restrict (Set.Ioc a (a + 1)))
      ≤ eLpNorm (fun r ↦ hExt (u + r)) q volume :=
        eLpNorm_restrict_le _ q volume (Set.Ioc a (a + 1))
    _ = eLpNorm hExt q volume := heLp_ext
    _ = eLpNorm h q (volume.restrict (Set.Ioc b R)) := by
        rw [eLpNorm_congr_ae (coeFn_lpZeroExtend measurableSet_Ioc h),
          eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet]

end ShiftSlice

/-! ## Fubini local-time-average identity -/

section FubiniTimeAverage

private lemma stronglyMeasurable_realOperator_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : StronglyContinuousSemigroup E) (f : E) :
    StronglyMeasurable (fun t : ℝ ↦ S.realOperator t f) :=
  (S.continuous_realOperator_apply f).stronglyMeasurable

private lemma integrableOn_smul_realOperator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : StronglyContinuousSemigroup E) (f : E) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {b R : ℝ} (h : Lp ℝ q (volume.restrict (Set.Ioc b R))) :
    IntegrableOn (fun t ↦ h t • S.realOperator t f) (Set.Ioc b R) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (S.continuous_realOperator_apply f).continuousOn (s := Set.Icc b R)
  have hmeas : AEStronglyMeasurable (fun t ↦ S.realOperator t f) (volume.restrict (Set.Ioc b R)) :=
    (stronglyMeasurable_realOperator_apply S f).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂volume.restrict (Set.Ioc b R), ‖S.realOperator t f‖ ≤ C := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun t ht ↦ hC t (Set.Ioc_subset_Icc_self ht)
  have hint_h : Integrable h (volume.restrict (Set.Ioc b R)) :=
    memLp_one_iff_integrable.1 ((Lp.memLp h).mono_exponent Fact.out)
  exact hint_h.smul_bdd C hmeas hbound

/-- **Fubini local-time-average semigroup identity (`\eqref{eqFub}`)**:
For any strongly continuous semigroup $S$ on a real Banach space $E$, any vector $f \in E$,
$a \ge 0$, $\tau \ge 0$, $R \ge b := a + \tau + 1$, and any $h \in L^q((b, R]; \mathbb{R})$ with
$1 \le q$,
$$\int_{(b, R]} h(t) \, S(t) f \, dt =
  \int_{(\tau, R - a]} S(u) \left( \int_{(a, a + 1]} h_u(r) \, S(r) f \, dr \right) du,$$
where $h_u := \mathrm{lpShiftSlice}\, u\, h \in L^q((a, a + 1]; \mathbb{R})$. -/
theorem orbit_weighted_integral_eq_time_average
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : StronglyContinuousSemigroup E) (f : E)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {a τ R : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hR : a + τ + 1 ≤ R)
    (h : Lp ℝ q (volume.restrict (Set.Ioc (a + τ + 1) R))) :
    ∫ t in Set.Ioc (a + τ + 1) R, h t • S.realOperator t f =
      ∫ u in Set.Ioc τ (R - a),
        S.realOperator u
          (∫ r in Set.Ioc a (a + 1), lpShiftSlice (a := a) u h r • S.realOperator r f) := by
  set hExt := lpZeroExtend measurableSet_Ioc h
  have hExt_eq : ⇑hExt =ᵐ[volume] (Set.Ioc (a + τ + 1) R).indicator h :=
    coeFn_lpZeroExtend measurableSet_Ioc h
  have hint_hExt : Integrable hExt volume := by
    have h1 : Integrable (fun t ↦ (Set.Ioc (a + τ + 1) R).indicator h t) volume := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact memLp_one_iff_integrable.1 ((Lp.memLp h).mono_exponent Fact.out)
    exact h1.congr hExt_eq.symm
  have hExt_supp : ∀ᵐ t ∂volume, t ∉ Set.Ioc (a + τ + 1) R → hExt t = 0 := by
    filter_upwards [hExt_eq] with t ht hnot
    rw [ht, Set.indicator_of_notMem hnot]
  have hleft_eq : ∫ t in Set.Ioc (a + τ + 1) R, h t • S.realOperator t f =
      ∫ t, hExt t • S.realOperator t f := by
    have h1 : ∫ t in Set.Ioc (a + τ + 1) R, h t • S.realOperator t f =
        ∫ t, (Set.Ioc (a + τ + 1) R).indicator (fun s ↦ h s • S.realOperator s f) t :=
      (integral_indicator measurableSet_Ioc).symm
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hExt_eq] with t ht
    by_cases htb : t ∈ Set.Ioc (a + τ + 1) R
    · rw [Set.indicator_of_mem htb, ht, Set.indicator_of_mem htb]
    · rw [Set.indicator_of_notMem htb, ht, Set.indicator_of_notMem htb, zero_smul]
  have hprod_int : Integrable
      (fun z : ℝ × ℝ ↦ hExt z.1 • S.realOperator z.1 f)
      (volume.prod (volume.restrict (Set.Ioc a (a + 1)))) := by
    set μ₁ : Measure ℝ := volume.restrict (Set.Ioc a (a + 1))
    have hint_g : Integrable (fun t ↦ hExt t • S.realOperator t f) volume := by
      have h1 : Integrable (fun t ↦
          (Set.Ioc (a + τ + 1) R).indicator (fun s ↦ h s • S.realOperator s f) t) volume := by
        rw [integrable_indicator_iff measurableSet_Ioc]
        exact integrableOn_smul_realOperator S f h
      refine h1.congr ?_
      filter_upwards [hExt_eq] with t ht
      by_cases htb : t ∈ Set.Ioc (a + τ + 1) R
      · rw [Set.indicator_of_mem htb, ht, Set.indicator_of_mem htb]
      · rw [Set.indicator_of_notMem htb, ht, Set.indicator_of_notMem htb, zero_smul]
    have _ : IsFiniteMeasure μ₁ := Real.isFiniteMeasure_restrict_Ioc a (a + 1)
    exact hint_g.comp_fst μ₁
  have hswap := integral_integral_swap (μ := volume)
    (ν := volume.restrict (Set.Ioc a (a + 1)))
    (f := fun t r ↦ hExt t • S.realOperator t f) hprod_int
  have h_inner_const : ∀ t : ℝ,
      ∫ _r in Set.Ioc a (a + 1), hExt t • S.realOperator t f =
        hExt t • S.realOperator t f := by
    intro t
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left, one_smul]
  have hleft_prod : ∫ t, hExt t • S.realOperator t f =
      ∫ r in Set.Ioc a (a + 1), ∫ t, hExt t • S.realOperator t f := by
    calc
      ∫ t, hExt t • S.realOperator t f
        = ∫ t, ∫ _r in Set.Ioc a (a + 1), hExt t • S.realOperator t f := by
            simp_rw [h_inner_const]
      _ = ∫ r in Set.Ioc a (a + 1), ∫ t, hExt t • S.realOperator t f := hswap
  have h_shift_inner : ∀ r ∈ Set.Ioc a (a + 1),
      (∫ t, hExt t • S.realOperator t f) =
        ∫ u in Set.Ioc τ (R - a), hExt (u + r) • S.realOperator (u + r) f := by
    intro r hr
    have hshift : ∫ t, hExt t • S.realOperator t f =
        ∫ u, hExt (u + r) • S.realOperator (u + r) f :=
      (integral_add_right_eq_self (fun u ↦ hExt u • S.realOperator u f) r).symm
    rw [hshift]
    have hvanish : ∀ᵐ u ∂volume, u ∉ Set.Ioc τ (R - a) →
        hExt (u + r) • S.realOperator (u + r) f = 0 := by
      have hmp := measurePreserving_add_right (volume : Measure ℝ) r
      filter_upwards [hmp.quasiMeasurePreserving.ae hExt_supp] with u hu hnot
      have hnot_mem : u + r ∉ Set.Ioc (a + τ + 1) R := by
        intro ⟨hgt, hle⟩
        apply hnot
        exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
      rw [hu hnot_mem, zero_smul]
    have hind_eq : (fun u ↦ hExt (u + r) • S.realOperator (u + r) f) =ᵐ[volume]
        (Set.Ioc τ (R - a)).indicator (fun u ↦ hExt (u + r) • S.realOperator (u + r) f) := by
      filter_upwards [hvanish] with u hu
      by_cases hmem : u ∈ Set.Ioc τ (R - a)
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem, hu hmem]
    rw [integral_congr_ae hind_eq, integral_indicator measurableSet_Ioc]
  have h_set_prod_int : Integrable
      (fun z : ℝ × ℝ ↦ hExt (z.2 + z.1) • S.realOperator (z.2 + z.1) f)
      ((volume.restrict (Set.Ioc a (a + 1))).prod (volume.restrict (Set.Ioc τ (R - a)))) := by
    have hmeas_F : StronglyMeasurable
        (fun z : ℝ × ℝ ↦ hExt (z.2 + z.1) • S.realOperator (z.2 + z.1) f) := by
      have h1 : StronglyMeasurable (fun t : ℝ ↦ hExt t) := Lp.stronglyMeasurable hExt
      have h2 : StronglyMeasurable (fun t : ℝ ↦ S.realOperator t f) :=
        stronglyMeasurable_realOperator_apply S f
      exact (h1.comp_measurable (measurable_snd.add measurable_fst)).smul
        (h2.comp_measurable (measurable_snd.add measurable_fst))
    have hbound : ∃ C, ∀ t ∈ Set.Icc (a + τ + 1) R, ‖S.realOperator t f‖ ≤ C :=
      isCompact_Icc.exists_bound_of_continuousOn
        (S.continuous_realOperator_apply f).continuousOn
    obtain ⟨C, hC⟩ := hbound
    have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC (a + τ + 1) ⟨le_rfl, hR⟩)
    have hint_ae : ∀ᵐ r ∂volume.restrict (Set.Ioc a (a + 1)),
        Integrable (fun u ↦ hExt (u + r) • S.realOperator (u + r) f)
          (volume.restrict (Set.Ioc τ (R - a))) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun r hr ↦ ?_
      have hint_full : Integrable (fun u ↦ hExt (u + r) • S.realOperator (u + r) f) volume := by
        have hmp := measurePreserving_add_right (volume : Measure ℝ) r
        have h_base : Integrable (fun t ↦ hExt t • S.realOperator t f) volume := by
          have h1 : Integrable (fun t ↦
              (Set.Ioc (a + τ + 1) R).indicator (fun s ↦ h s • S.realOperator s f) t) volume := by
            rw [integrable_indicator_iff measurableSet_Ioc]
            exact integrableOn_smul_realOperator S f h
          refine h1.congr ?_
          filter_upwards [hExt_eq] with t ht
          by_cases htb : t ∈ Set.Ioc (a + τ + 1) R
          · rw [Set.indicator_of_mem htb, ht, Set.indicator_of_mem htb]
          · rw [Set.indicator_of_notMem htb, ht, Set.indicator_of_notMem htb, zero_smul]
        exact (hmp.integrable_comp h_base.aestronglyMeasurable).mpr h_base
      exact hint_full.restrict
    have hint_norm : Integrable
        (fun r ↦ ∫ u in Set.Ioc τ (R - a), ‖hExt (u + r) • S.realOperator (u + r) f‖)
        (volume.restrict (Set.Ioc a (a + 1))) := by
      have h_le : ∀ᵐ r ∂volume.restrict (Set.Ioc a (a + 1)),
          ‖∫ u in Set.Ioc τ (R - a), ‖hExt (u + r) • S.realOperator (u + r) f‖‖ ≤
            C * ∫ t, |hExt t| := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun r hr ↦ ?_
        have hnonneg : 0 ≤ ∫ u in Set.Ioc τ (R - a), ‖hExt (u + r) • S.realOperator (u + r) f‖ :=
          integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_of_nonneg hnonneg]
        have hpt : ∀ᵐ u ∂volume.restrict (Set.Ioc τ (R - a)),
            ‖hExt (u + r) • S.realOperator (u + r) f‖ ≤ C * |hExt (u + r)| := by
          have hmp := measurePreserving_add_right (volume : Measure ℝ) r
          have hsupp := ae_restrict_of_ae (s := Set.Ioc τ (R - a))
            (hmp.quasiMeasurePreserving.ae hExt_supp)
          filter_upwards [hsupp] with u hu
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          by_cases hmem : u + r ∈ Set.Ioc (a + τ + 1) R
          · exact mul_le_mul_of_nonneg_right (hC _ (Set.Ioc_subset_Icc_self hmem)) (abs_nonneg _)
          · simp [hu hmem]
        have hint_lhs : Integrable (fun u ↦ ‖hExt (u + r) • S.realOperator (u + r) f‖)
            (volume.restrict (Set.Ioc τ (R - a))) := by
          have h_base : Integrable (fun t ↦ ‖hExt t • S.realOperator t f‖) volume := by
            have h1 : Integrable (fun t ↦
                (Set.Ioc (a + τ + 1) R).indicator (fun s ↦ h s • S.realOperator s f) t) volume := by
              rw [integrable_indicator_iff measurableSet_Ioc]
              exact integrableOn_smul_realOperator S f h
            exact (h1.congr (by
              filter_upwards [hExt_eq] with t ht
              by_cases htb : t ∈ Set.Ioc (a + τ + 1) R
              · rw [Set.indicator_of_mem htb, ht, Set.indicator_of_mem htb]
              · rw [Set.indicator_of_notMem htb, ht, Set.indicator_of_notMem htb, zero_smul])).norm
          exact ((measurePreserving_add_right (volume : Measure ℝ) r).integrable_comp
            h_base.aestronglyMeasurable).mpr h_base |>.restrict
        have hint_rhs : Integrable (fun u ↦ C * |hExt (u + r)|)
            (volume.restrict (Set.Ioc τ (R - a))) := by
          have h_abs : Integrable (fun t ↦ |hExt t|) volume := by
            simpa only [Real.norm_eq_abs] using hint_hExt.norm
          exact (((measurePreserving_add_right (volume : Measure ℝ) r).integrable_comp
            h_abs.aestronglyMeasurable).mpr h_abs).const_mul C |>.restrict
        calc
          ∫ u in Set.Ioc τ (R - a), ‖hExt (u + r) • S.realOperator (u + r) f‖
            ≤ ∫ u in Set.Ioc τ (R - a), C * |hExt (u + r)| :=
              integral_mono_ae hint_lhs hint_rhs hpt
          _ = C * ∫ u in Set.Ioc τ (R - a), |hExt (u + r)| := integral_const_mul _ _
          _ ≤ C * ∫ u, |hExt (u + r)| := by
              refine mul_le_mul_of_nonneg_left ?_ hC_nn
              refine setIntegral_le_integral ?_ (Eventually.of_forall fun _ ↦ abs_nonneg _)
              have h_abs : Integrable (fun t ↦ |hExt t|) volume := by
                simpa only [Real.norm_eq_abs] using hint_hExt.norm
              exact ((measurePreserving_add_right (volume : Measure ℝ) r).integrable_comp
                h_abs.aestronglyMeasurable).mpr h_abs
          _ = C * ∫ t, |hExt t| := by
              congr 1
              exact integral_add_right_eq_self (fun t ↦ |hExt t|) r
      have _ : IsFiniteMeasure (volume.restrict (Set.Ioc a (a + 1))) :=
        Real.isFiniteMeasure_restrict_Ioc a (a + 1)
      have hmeas_norm : AEStronglyMeasurable
          (fun r ↦ ∫ u in Set.Ioc τ (R - a), ‖hExt (u + r) • S.realOperator (u + r) f‖)
          (volume.restrict (Set.Ioc a (a + 1))) := by
        have hmeas_prod : StronglyMeasurable
            (fun z : ℝ × ℝ ↦ ‖hExt (z.2 + z.1) • S.realOperator (z.2 + z.1) f‖) :=
          hmeas_F.norm
        exact hmeas_prod.integral_prod_right.aestronglyMeasurable
      exact Integrable.of_bound hmeas_norm (C * ∫ t, |hExt t|) h_le
    rw [integrable_prod_iff hmeas_F.aestronglyMeasurable]
    exact ⟨hint_ae, hint_norm⟩
  have hswap2 := integral_integral_swap
    (μ := volume.restrict (Set.Ioc a (a + 1)))
    (ν := volume.restrict (Set.Ioc τ (R - a)))
    (f := fun r u ↦ hExt (u + r) • S.realOperator (u + r) f) h_set_prod_int
  have h_outer_lhs : (∫ r in Set.Ioc a (a + 1), ∫ t, hExt t • S.realOperator t f) =
      ∫ r in Set.Ioc a (a + 1),
        ∫ u in Set.Ioc τ (R - a), hExt (u + r) • S.realOperator (u + r) f :=
    setIntegral_congr_fun measurableSet_Ioc h_shift_inner
  have h_rhs_eq : (∫ u in Set.Ioc τ (R - a),
      ∫ r in Set.Ioc a (a + 1), hExt (u + r) • S.realOperator (u + r) f) =
      ∫ u in Set.Ioc τ (R - a),
        S.realOperator u
          (∫ r in Set.Ioc a (a + 1), lpShiftSlice (a := a) u h r • S.realOperator r f) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hu_nn : 0 ≤ u := hτ.trans hu.1.le
    have hcomm : (∫ r in Set.Ioc a (a + 1),
        S.realOperator u (hExt (u + r) • S.realOperator r f)) =
        S.realOperator u (∫ r in Set.Ioc a (a + 1), hExt (u + r) • S.realOperator r f) := by
      have hint_in : Integrable (fun r ↦ hExt (u + r) • S.realOperator r f)
          (volume.restrict (Set.Ioc a (a + 1))) := by
        have hslice := coeFn_lpShiftSlice (a := a) u h
        have hint_slice : Integrable (fun r ↦ lpShiftSlice (a := a) u h r • S.realOperator r f)
            (volume.restrict (Set.Ioc a (a + 1))) := by
          obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
            (S.continuous_realOperator_apply f).continuousOn (s := Set.Icc a (a + 1))
          have hmeas : AEStronglyMeasurable (fun r ↦ S.realOperator r f)
              (volume.restrict (Set.Ioc a (a + 1))) :=
            (stronglyMeasurable_realOperator_apply S f).aestronglyMeasurable
          have hbound : ∀ᵐ r ∂volume.restrict (Set.Ioc a (a + 1)), ‖S.realOperator r f‖ ≤ C := by
            rw [ae_restrict_iff' measurableSet_Ioc]
            exact Eventually.of_forall fun r hr ↦ hC r (Set.Ioc_subset_Icc_self hr)
          have hint_sl : Integrable (lpShiftSlice (a := a) u h)
              (volume.restrict (Set.Ioc a (a + 1))) :=
            memLp_one_iff_integrable.1 ((Lp.memLp _).mono_exponent Fact.out)
          exact hint_sl.smul_bdd C hmeas hbound
        refine hint_slice.congr ?_
        filter_upwards [hslice] with r hr
        rw [hr]
      exact (S.realOperator u).integral_comp_comm hint_in
    have h_inner_eq : (∫ r in Set.Ioc a (a + 1), hExt (u + r) • S.realOperator (u + r) f) =
        ∫ r in Set.Ioc a (a + 1), S.realOperator u (hExt (u + r) • S.realOperator r f) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hr_nn : 0 ≤ r := ha.trans hr.1.le
      rw [map_smul, ← S.realOperator_add_apply u r hu_nn hr_nn f]
    have h_slice_eq : (∫ r in Set.Ioc a (a + 1), hExt (u + r) • S.realOperator r f) =
        ∫ r in Set.Ioc a (a + 1), lpShiftSlice (a := a) u h r • S.realOperator r f := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_lpShiftSlice (a := a) u h] with r hr
      rw [hr]
    rw [h_inner_eq, hcomm, h_slice_eq]
  rw [hleft_eq, hleft_prod, h_outer_lhs, hswap2, h_rhs_eq]

end FubiniTimeAverage

end Papers.arxiv_2608_15038

end
