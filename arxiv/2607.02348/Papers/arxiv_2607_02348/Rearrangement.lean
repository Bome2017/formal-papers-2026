module
/- Source paper attribution (adapted work):
   Authors: Sorina Barza and Martin Lind.
   Title: "Eliminating positive-measure level sets by small Lipschitz perturbations",
   arXiv:2607.02348v1 (https://arxiv.org/abs/2607.02348).
   Copyright © 2026 Sorina Barza, Martin Lind. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 disclaimer of warranties).
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import TauCeti.MeasureTheory.Function.DecreasingRearrangement

/-!
# Non-Increasing Rearrangements on Compact Intervals and Zero-Measure Level Sets

For a compact interval `I = [a, b] ⊆ ℝ` and a real-valued function `f`, the non-increasing
rearrangement on `I` is defined for `t > 0` by

`f*(t) = inf {y > 0 : volume {x ∈ [a, b] | |f x| > y} < t}`.

This module formalizes this real-valued interval rearrangement alongside the `ℝ≥0∞`-valued
decreasing rearrangement `MeasureTheory.Measure.decreasingRearrangement` on `[a, b]` (both via
measure restriction `volume.restrict (Set.Icc a b)` and via subtype pullback
`Measure.comap Subtype.val volume` for `C(Set.Icc a b, ℝ)`), and proves in Lean with standard
axioms that `f*` is strictly decreasing on the measure range of `[a, b]` if and only if every level
set `{x ∈ [a, b] | f x = y}` (`y ∈ ℝ`) has Lebesgue measure zero.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2607_02348`:

* `intervalRearrangement`: the real-valued non-increasing rearrangement of `f : ℝ → ℝ` on
  `Set.Icc a b`, defined by
  `sInf {y : ℝ | 0 < y ∧ volume {x ∈ Set.Icc a b | y < |f x|} < ENNReal.ofReal t}`.
* `intervalRearrangement_def`, `intervalRearrangement_nonneg`, `intervalRearrangement_of_nonpos`,
  `intervalRearrangement_zero`, `intervalRearrangement_eq_zero_of_gt`, `intervalRearrangement_abs`,
  `intervalRearrangement_neg`, `intervalRearrangement_congr_ae`: definitional, nonnegativity,
  boundary, symmetry, and almost-everywhere congruence properties.
* `nonempty_setOf_volume_abs_gt_lt`: for an a.e.-measurable function `f` on `[a, b]` and `0 < t`,
  the superlevel threshold set defining `intervalRearrangement a b f t` is nonempty.
* `antitoneOn_intervalRearrangement`: `intervalRearrangement a b f` is antitone on `Set.Ioi 0`
  for a.e.-measurable `f`.
* `strictAntiOn_decreasingRearrangement_Icc_iff`, `strictAntiOn_decreasingRearrangement_Ioo_iff`:
  for `a < b` and a.e.-measurable `f` on `[a, b]`,
  `(volume.restrict (Set.Icc a b)).decreasingRearrangement (‖f ·‖ₑ)` is strictly decreasing on
  `Set.Icc 0 (b - a)` (equivalently on `Set.Ioo 0 (b - a)`) if and only if every level set
  `{x ∈ Set.Icc a b | f x = y}` has Lebesgue measure zero.
* `strictAntiOn_intervalRearrangement_Ioc_iff`, `strictAntiOn_intervalRearrangement_Ioo_iff`: for
  `a < b` and a.e.-measurable `f` on `[a, b]`, `intervalRearrangement a b f` is strictly decreasing
  on `Set.Ioc 0 (b - a)` (equivalently on `Set.Ioo 0 (b - a)`) if and only if every level set
  `{x ∈ Set.Icc a b | f x = y}` has Lebesgue measure zero.
* `strictAntiOn_comap_decreasingRearrangement_Icc_iff`,
  `strictAntiOn_comap_decreasingRearrangement_Ioo_iff`: specialization to continuous functions
  `f : C(Set.Icc a b, ℝ)` equipped with `Measure.comap Subtype.val volume`.
* `intervalRearrangement_id_of_mem_Ioc`, `intervalRearrangement_const_of_mem_Ioc`,
  `strictAntiOn_intervalRearrangement_id`, `not_strictAntiOn_intervalRearrangement_const`: explicit
  evaluations and concrete positive/negative strict-monotonicity benchmarks on `[0, 1]`.

## Source correspondence

* Section 1 (`arXiv:2607.02348v1`, lines 62–69): the non-increasing rearrangement formula on
  `I = [a, b]` (`intervalRearrangement`) and the motivational equivalence between strict decrease
  of `f*` and vanishing Lebesgue measure of all level sets `{x ∈ I | f x = y}`
  (`strictAntiOn_decreasingRearrangement_Icc_iff`,
  `strictAntiOn_decreasingRearrangement_Ioo_iff`,
  `strictAntiOn_intervalRearrangement_Ioc_iff`,
  `strictAntiOn_intervalRearrangement_Ioo_iff`, and
  `strictAntiOn_comap_decreasingRearrangement_Icc_iff`). Since `f*(t) = 0` for all `t > b - a`
  (`intervalRearrangement_eq_zero_of_gt`), strict decrease is formulated on `[0, b - a]`,
  `(0, b - a]`, and `(0, b - a)` for non-degenerate intervals `a < b` and a.e.-measurable
  functions.
-/

@[expose] public section

namespace Papers.arxiv_2607_02348

open Filter Set MeasureTheory
open scoped ENNReal Topology

/-! ### Private measure-theoretic helpers on `Set.Icc a b` -/

private lemma restrict_Icc_setOf (a b : ℝ) (p : ℝ → Prop) :
    (volume.restrict (Icc a b)) {x | p x} = volume {x ∈ Icc a b | p x} := by
  rw [Measure.restrict_apply' measurableSet_Icc]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, and_comm]

private lemma bddBelow_setOf_pos_and (p : ℝ → Prop) :
    BddBelow {y : ℝ | 0 < y ∧ p y} :=
  ⟨0, fun _ hy ↦ hy.1.le⟩

private lemma setOf_ofReal_lt_enorm_eq {r : ℝ} (hr : 0 ≤ r) (f : ℝ → ℝ) :
    {x : ℝ | ENNReal.ofReal r < ‖f x‖ₑ} = {x : ℝ | r < |f x|} := by
  ext x
  simp only [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr]

private lemma nullMeasurableSet_abs_gt {a b : ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc a b))) (y : ℝ) :
    NullMeasurableSet {x | y < |f x|} (volume.restrict (Icc a b)) :=
  (continuous_abs.measurable.comp_aemeasurable hf).nullMeasurableSet_preimage measurableSet_Ioi

private lemma nullMeasurableSet_abs_eq {a b : ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc a b))) (y : ℝ) :
    NullMeasurableSet {x | |f x| = y} (volume.restrict (Icc a b)) :=
  (continuous_abs.measurable.comp_aemeasurable hf).nullMeasurableSet_preimage
    (measurableSet_singleton y)

private lemma volume_abs_eq_zero_of_forall_level_zero {a b : ℝ} {f : ℝ → ℝ}
    (hlevel : ∀ y : ℝ, volume {x ∈ Icc a b | f x = y} = 0) (r : ℝ) :
    (volume.restrict (Icc a b)) {x | |f x| = r} = 0 := by
  rw [restrict_Icc_setOf]
  have hsub : {x ∈ Icc a b | |f x| = r} ⊆
      {x ∈ Icc a b | f x = r} ∪ {x ∈ Icc a b | f x = -r} := fun x hx ↦ by
    simp only [mem_ofPred_eq, mem_union] at hx ⊢
    rcases abs_cases (f x) with ⟨hfx, _⟩ | ⟨hfx, _⟩
    · exact Or.inl ⟨hx.1, hfx.symm.trans hx.2⟩
    · exact Or.inr ⟨hx.1, by linarith [hx.2]⟩
  exact measure_mono_null hsub (measure_union_null (hlevel r) (hlevel (-r)))

private lemma measure_abs_ge_le_abs_gt {a b : ℝ} {f : ℝ → ℝ}
    (hlevel : ∀ y : ℝ, volume {x ∈ Icc a b | f x = y} = 0) (r : ℝ) :
    (volume.restrict (Icc a b)) {x | r ≤ |f x|} ≤
      (volume.restrict (Icc a b)) {x | r < |f x|} := by
  let μ := volume.restrict (Icc a b)
  have hsub : {x : ℝ | r ≤ |f x|} ⊆ {x : ℝ | r < |f x|} ∪ {x : ℝ | |f x| = r} := fun x hx ↦ by
    simp only [mem_ofPred_eq, mem_union, le_iff_lt_or_eq, eq_comm] at hx ⊢
    exact hx
  calc μ {x | r ≤ |f x|} ≤ μ {x | r < |f x|} + μ {x | |f x| = r} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = μ {x | r < |f x|} := by
        rw [volume_abs_eq_zero_of_forall_level_zero hlevel r, add_zero]

private lemma volume_pos_abs_eq_of_level_zero {a b : ℝ} {f : ℝ → ℝ}
    (h0 : volume {x ∈ Icc a b | f x = 0} = 0) :
    (volume.restrict (Icc a b)) {x | 0 < |f x|} = ENNReal.ofReal (b - a) := by
  let μ := volume.restrict (Icc a b)
  have huniv : μ univ = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
  have hcov : (univ : Set ℝ) = {x | f x = 0} ∪ {x | 0 < |f x|} := by
    ext x
    simp only [mem_univ, mem_union, mem_ofPred_eq, abs_pos, true_iff]
    exact eq_or_ne (f x) 0
  have hz : μ {x | f x = 0} = 0 := by
    rwa [restrict_Icc_setOf]
  apply le_antisymm
  · exact (measure_mono (subset_univ _)).trans_eq huniv
  · calc ENNReal.ofReal (b - a) = μ ({x | f x = 0} ∪ {x | 0 < |f x|}) := by
          rw [← hcov, huniv]
      _ ≤ μ {x | f x = 0} + μ {x | 0 < |f x|} := measure_union_le _ _
      _ = μ {x | 0 < |f x|} := by rw [hz, zero_add]

private lemma measure_abs_ge_eq_iInf {a b : ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc a b))) {r : ℝ} (hr : 0 < r) :
    (volume.restrict (Icc a b)) {x | r ≤ |f x|} =
      ⨅ n : ℕ, (volume.restrict (Icc a b)) {x | r - r / ((n : ℝ) + 2) < |f x|} := by
  let μ := volume.restrict (Icc a b)
  let seq : ℕ → Set ℝ := fun n ↦ {x | r - r / ((n : ℝ) + 2) < |f x|}
  have hanti : Antitone seq := by
    intro m n hmn x hx
    simp only [seq, mem_ofPred_eq] at hx ⊢
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hle : r / ((n : ℝ) + 2) ≤ r / ((m : ℝ) + 2) :=
      div_le_div_of_nonneg_left hr.le hm2 (by exact_mod_cast Nat.add_le_add_right hmn 2)
    linarith
  have hmeas : ∀ n, NullMeasurableSet (seq n) μ :=
    fun n ↦ nullMeasurableSet_abs_gt hf _
  have hfin : ∃ n, μ (seq n) ≠ ∞ := ⟨0, measure_ne_top μ _⟩
  have hinter : (⋂ n, seq n) = {x | r ≤ |f x|} := by
    ext x
    simp only [seq, mem_iInter, mem_ofPred_eq]
    constructor
    · intro hx
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - |f x|))
      have hpos : 0 < r - |f x| := sub_pos.2 hlt
      have hn2 : r / (r - |f x|) < (n : ℝ) + 2 := by linarith
      have hdiv : r / ((n : ℝ) + 2) < r - |f x| := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hpos).1 hn2
        linarith
      linarith [hx n]
    · intro hx n
      have hpos : 0 < r / ((n : ℝ) + 2) := by positivity
      linarith
  rw [← hinter, hanti.measure_iInter hmeas hfin]

private lemma measure_abs_gt_eq_iSup {a b : ℝ} (f : ℝ → ℝ) (r : ℝ) :
    (volume.restrict (Icc a b)) {x | r < |f x|} =
      ⨆ n : ℕ, (volume.restrict (Icc a b)) {x | r + 1 / ((n : ℝ) + 1) < |f x|} := by
  let seq : ℕ → Set ℝ := fun n ↦ {x | r + 1 / ((n : ℝ) + 1) < |f x|}
  have hmono : Monotone seq := by
    intro m n hmn x hx
    simp only [seq, mem_ofPred_eq] at hx ⊢
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_one hm1 (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have hunion : (⋃ n, seq n) = {x | r < |f x|} := by
    ext x
    simp only [seq, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (|f x| - r))
      refine ⟨n, ?_⟩
      have hpos : 0 < |f x| - r := sub_pos.2 hx
      have hn1 : 1 / (|f x| - r) < (n : ℝ) + 1 := by linarith
      have hdiv : 1 / ((n : ℝ) + 1) < |f x| - r := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hpos).1 hn1
        linarith
      linarith
  rw [← hunion, hmono.measure_iUnion]

/-! ### Real-valued non-increasing rearrangement on `[a, b]` -/

/-- The real-valued **non-increasing rearrangement** of `f : ℝ → ℝ` on the compact interval
`[a, b]`, defined by `f*(t) = inf {y > 0 : volume {x ∈ [a, b] | |f x| > y} < t}`. -/
noncomputable def intervalRearrangement (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf {y : ℝ | 0 < y ∧ volume {x ∈ Icc a b | y < |f x|} < ENNReal.ofReal t}

theorem intervalRearrangement_def (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    intervalRearrangement a b f t =
      sInf {y : ℝ | 0 < y ∧ volume {x ∈ Icc a b | y < |f x|} < ENNReal.ofReal t} :=
  rfl

/-- The real-valued interval rearrangement is everywhere nonnegative. -/
theorem intervalRearrangement_nonneg (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    0 ≤ intervalRearrangement a b f t :=
  Real.sInf_nonneg fun _ hy ↦ hy.1.le

/-- At nonpositive arguments, `intervalRearrangement` takes the empty-set infimum value `0`. -/
theorem intervalRearrangement_of_nonpos {a b t : ℝ} (ht : t ≤ 0) (f : ℝ → ℝ) :
    intervalRearrangement a b f t = 0 := by
  have hempty : {y : ℝ | 0 < y ∧ volume {x ∈ Icc a b | y < |f x|} < ENNReal.ofReal t} = ∅ := by
    ext y
    simp [ENNReal.ofReal_of_nonpos ht]
  rw [intervalRearrangement_def, hempty, Real.sInf_empty]

@[simp, grind =]
theorem intervalRearrangement_zero (a b : ℝ) (f : ℝ → ℝ) :
    intervalRearrangement a b f 0 = 0 :=
  intervalRearrangement_of_nonpos le_rfl f

@[simp]
theorem intervalRearrangement_abs (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    intervalRearrangement a b (fun x ↦ |f x|) t = intervalRearrangement a b f t := by
  simp only [intervalRearrangement_def, abs_abs]

@[simp, grind =]
theorem intervalRearrangement_neg (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    intervalRearrangement a b (-f) t = intervalRearrangement a b f t := by
  simp only [intervalRearrangement_def, Pi.neg_apply, abs_neg]

/-- Almost-everywhere equal functions on `[a, b]` have identical interval rearrangements. -/
theorem intervalRearrangement_congr_ae {a b : ℝ} {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Icc a b)] g) :
    intervalRearrangement a b f = intervalRearrangement a b g := by
  ext t
  rw [intervalRearrangement_def, intervalRearrangement_def]
  congr 1
  ext y
  simp only [mem_ofPred_eq, ← restrict_Icc_setOf]
  have hmeas : (volume.restrict (Icc a b)) {x | y < |f x|} =
      (volume.restrict (Icc a b)) {x | y < |g x|} :=
    measure_congr (hfg.mono fun x hx ↦ by simp only [mem_ofPred_eq, hx])
  rw [hmeas]

/-- For an a.e.-measurable real-valued function `f` on `[a, b]` and `t > 0`, the superlevel
threshold set `{y : ℝ | 0 < y ∧ volume {x ∈ [a, b] | y < |f x|} < ENNReal.ofReal t}` is nonempty,
so `sInf` never evaluates at the empty set on `(0, ∞)`. -/
theorem nonempty_setOf_volume_abs_gt_lt {a b : ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc a b))) {t : ℝ} (ht : 0 < t) :
    {y : ℝ | 0 < y ∧ volume {x ∈ Icc a b | y < |f x|} < ENNReal.ofReal t}.Nonempty := by
  let μ := volume.restrict (Icc a b)
  let seq : ℕ → Set ℝ := fun n ↦ {x | (n : ℝ) + 1 < |f x|}
  have hanti : Antitone seq := by
    intro m n hmn x hx
    simp only [seq, mem_ofPred_eq] at hx ⊢
    have hle : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn
    linarith
  have hmeas : ∀ n, NullMeasurableSet (seq n) μ :=
    fun n ↦ nullMeasurableSet_abs_gt hf _
  have hfin : ∃ n, μ (seq n) ≠ ∞ := ⟨0, measure_ne_top μ _⟩
  have hinter : (⋂ n, seq n) = ∅ := by
    ext x
    simp only [seq, mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_gt |f x|
    exact ⟨n, by linarith⟩
  have hiInf : (⨅ n, μ (seq n)) < ENNReal.ofReal t := by
    rw [← hanti.measure_iInter hmeas hfin, hinter, measure_empty]
    exact ENNReal.ofReal_pos.2 ht
  obtain ⟨n, hn⟩ := iInf_lt_iff.1 hiInf
  rw [restrict_Icc_setOf] at hn
  exact ⟨(n : ℝ) + 1, by positivity, hn⟩

/-- For an a.e.-measurable function `f` on `[a, b]`, `intervalRearrangement a b f` is antitone on
`(0, ∞)`. -/
theorem antitoneOn_intervalRearrangement {a b : ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc a b))) :
    AntitoneOn (intervalRearrangement a b f) (Ioi 0) := by
  intro s₁ hs₁ s₂ _ hs
  refine csInf_le_csInf (bddBelow_setOf_pos_and _)
    (nonempty_setOf_volume_abs_gt_lt hf hs₁) fun y hy ↦ ?_
  exact ⟨hy.1, hy.2.trans_le (ENNReal.ofReal_le_ofReal hs)⟩

/-- Beyond the length `b - a` of `[a, b]`, `intervalRearrangement a b f` vanishes identically. -/
theorem intervalRearrangement_eq_zero_of_gt {a b t : ℝ} (hab : a ≤ b) (ht : b - a < t)
    (f : ℝ → ℝ) :
    intervalRearrangement a b f t = 0 := by
  have ht_pos : 0 < t := (sub_nonneg.2 hab).trans_lt ht
  have hset : {y : ℝ | 0 < y ∧ volume {x ∈ Icc a b | y < |f x|} < ENNReal.ofReal t} = Ioi 0 := by
    ext y
    simp only [mem_ofPred_eq, mem_Ioi, and_iff_left_iff_imp]
    intro _
    calc volume {x ∈ Icc a b | y < |f x|}
        ≤ volume (Icc a b) := measure_mono fun _ hx ↦ hx.1
      _ = ENNReal.ofReal (b - a) := Real.volume_Icc
      _ < ENNReal.ofReal t := (ENNReal.ofReal_lt_ofReal_iff ht_pos).2 ht
  rw [intervalRearrangement_def, hset, csInf_Ioi]

/-! ### Characterization of strictly decreasing rearrangements via level sets -/

private lemma decreasingRearrangement_enorm_ne_top_of_pos {a b : ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc a b))) {t : ℝ} (ht : 0 < t) :
    (volume.restrict (Icc a b)).decreasingRearrangement (‖f ·‖ₑ) t ≠ ∞ := by
  obtain ⟨y, hy_pos, hy_lt⟩ := nonempty_setOf_volume_abs_gt_lt hf ht
  have hle : (volume.restrict (Icc a b)).decreasingRearrangement (‖f ·‖ₑ) t ≤ ENNReal.ofReal y := by
    rw [Measure.decreasingRearrangement_le_iff, setOf_ofReal_lt_enorm_eq hy_pos.le,
      restrict_Icc_setOf]
    exact hy_lt.le
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

private lemma plateau_at_s_of_measure_bounds {a b r t₁ t₂ s : ℝ} {f : ℝ → ℝ}
    (hr : 0 ≤ r) (ht₁ : 0 ≤ t₁) (hs₁ : t₁ < s) (hs₂ : s < t₂)
    (hm₁ : (volume.restrict (Icc a b)) {x | r < |f x|} = ENNReal.ofReal t₁)
    (hm₂ : (volume.restrict (Icc a b)) {x | r ≤ |f x|} = ENNReal.ofReal t₂) :
    (volume.restrict (Icc a b)).decreasingRearrangement (‖f ·‖ₑ) s = ENNReal.ofReal r ∧
      intervalRearrangement a b f s = r := by
  let μ := volume.restrict (Icc a b)
  have hs_pos : 0 < s := ht₁.trans_lt hs₁
  have ht₂_pos : 0 < t₂ := hs_pos.trans hs₂
  constructor
  · apply le_antisymm
    · rw [Measure.decreasingRearrangement_le_iff, setOf_ofReal_lt_enorm_eq hr, hm₁]
      exact ENNReal.ofReal_le_ofReal hs₁.le
    · refine le_of_forall_lt fun c hc ↦ ?_
      rw [Measure.lt_decreasingRearrangement_iff]
      have hsub : {x : ℝ | r ≤ |f x|} ⊆ {x : ℝ | c < ‖f x‖ₑ} := fun x hx ↦ by
        simp only [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs] at hx ⊢
        exact hc.trans_le (ENNReal.ofReal_le_ofReal hx)
      calc ENNReal.ofReal s < ENNReal.ofReal t₂ := (ENNReal.ofReal_lt_ofReal_iff ht₂_pos).2 hs₂
        _ = μ {x | r ≤ |f x|} := hm₂.symm
        _ ≤ μ {x | c < ‖f x‖ₑ} := measure_mono hsub
  · apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      refine csInf_le (bddBelow_setOf_pos_and _) ⟨by linarith, ?_⟩
      rw [← restrict_Icc_setOf]
      calc μ {x | r + ε < |f x|} ≤ μ {x | r < |f x|} :=
            measure_mono fun x hx ↦ by
              simp only [mem_ofPred_eq] at hx ⊢
              linarith
        _ = ENNReal.ofReal t₁ := hm₁
        _ < ENNReal.ofReal s := (ENNReal.ofReal_lt_ofReal_iff hs_pos).2 hs₁
    · have hmem : r + 1 ∈
          {y : ℝ | 0 < y ∧ volume {x ∈ Icc a b | y < |f x|} < ENNReal.ofReal s} := by
        refine ⟨by linarith, ?_⟩
        rw [← restrict_Icc_setOf]
        calc μ {x | r + 1 < |f x|} ≤ μ {x | r < |f x|} :=
              measure_mono fun x hx ↦ by
                simp only [mem_ofPred_eq] at hx ⊢
                linarith
          _ = ENNReal.ofReal t₁ := hm₁
          _ < ENNReal.ofReal s := (ENNReal.ofReal_lt_ofReal_iff hs_pos).2 hs₁
      refine le_csInf ⟨r + 1, hmem⟩ fun y hy ↦ ?_
      by_contra hlt
      push Not at hlt
      have hsub : {x : ℝ | r ≤ |f x|} ⊆ {x : ℝ | y < |f x|} := fun x hx ↦ by
        simp only [mem_ofPred_eq] at hx ⊢
        exact hlt.trans_le hx
      have hge : ENNReal.ofReal t₂ ≤ volume {x ∈ Icc a b | y < |f x|} := by
        rw [← restrict_Icc_setOf, ← hm₂]
        exact measure_mono hsub
      exact (hy.2.trans ((ENNReal.ofReal_lt_ofReal_iff ht₂_pos).2 hs₂)).not_ge hge

private lemma exists_Ioo_plateau_of_volume_level_ne_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc a b))) {y₀ : ℝ}
    (hy₀ : volume {x ∈ Icc a b | f x = y₀} ≠ 0) :
    ∃ s₁ ∈ Ioo 0 (b - a), ∃ s₂ ∈ Ioo 0 (b - a), s₁ < s₂ ∧
      (volume.restrict (Icc a b)).decreasingRearrangement (‖f ·‖ₑ) s₁ = ENNReal.ofReal |y₀| ∧
      (volume.restrict (Icc a b)).decreasingRearrangement (‖f ·‖ₑ) s₂ = ENNReal.ofReal |y₀| ∧
      intervalRearrangement a b f s₁ = |y₀| ∧
      intervalRearrangement a b f s₂ = |y₀| := by
  let μ := volume.restrict (Icc a b)
  let r := |y₀|
  have hr : 0 ≤ r := abs_nonneg y₀
  have hpos_r : μ {x | |f x| = r} ≠ 0 := by
    intro hz
    rw [restrict_Icc_setOf] at hz
    refine hy₀ (measure_mono_null (fun x hx ↦ ?_) hz)
    simp only [mem_ofPred_eq] at hx ⊢
    exact ⟨hx.1, congrArg abs hx.2⟩
  let m₁ := μ {x | r < |f x|}
  let m₂ := μ {x | r ≤ |f x|}
  have hm₁_top : m₁ ≠ ∞ := measure_ne_top μ _
  have hm₂_top : m₂ ≠ ∞ := measure_ne_top μ _
  have hunion : {x : ℝ | r ≤ |f x|} = {x : ℝ | r < |f x|} ∪ {x : ℝ | |f x| = r} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, le_iff_lt_or_eq, eq_comm]
  have hdisj : Disjoint {x : ℝ | r < |f x|} {x : ℝ | |f x| = r} :=
    Set.disjoint_left.2 fun _ hx₁ hx₂ ↦ hx₁.ne' hx₂
  have hm₂_eq : m₂ = m₁ + μ {x | |f x| = r} := by
    dsimp [m₁, m₂]
    rw [hunion, measure_union₀ (nullMeasurableSet_abs_eq hf r) hdisj.aedisjoint]
  have hm₁₂ : m₁ < m₂ := by
    rw [hm₂_eq]
    exact ENNReal.lt_add_right hm₁_top hpos_r
  have hm₂_le : m₂ ≤ ENNReal.ofReal (b - a) := by
    calc m₂ ≤ μ univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal (b - a) := by rw [Measure.restrict_apply_univ, Real.volume_Icc]
  let t₁ := m₁.toReal
  let t₂ := m₂.toReal
  have ht₁_nonneg : 0 ≤ t₁ := ENNReal.toReal_nonneg
  have ht₁_eq : m₁ = ENNReal.ofReal t₁ := (ENNReal.ofReal_toReal hm₁_top).symm
  have ht₂_eq : m₂ = ENNReal.ofReal t₂ := (ENNReal.ofReal_toReal hm₂_top).symm
  have ht₁₂ : t₁ < t₂ := (ENNReal.toReal_lt_toReal hm₁_top hm₂_top).2 hm₁₂
  have ht₂_le : t₂ ≤ b - a := by
    rw [ht₂_eq] at hm₂_le
    exact (ENNReal.ofReal_le_ofReal_iff (sub_pos.2 hab).le).1 hm₂_le
  set s₁ := (2 * t₁ + t₂) / 3 with hs₁_def
  set s₂ := (t₁ + 2 * t₂) / 3 with hs₂_def
  obtain ⟨hd₁, hi₁⟩ := plateau_at_s_of_measure_bounds hr ht₁_nonneg
    (s := s₁) (by linarith) (by linarith) ht₁_eq ht₂_eq
  obtain ⟨hd₂, hi₂⟩ := plateau_at_s_of_measure_bounds hr ht₁_nonneg
    (s := s₂) (by linarith) (by linarith) ht₁_eq ht₂_eq
  exact ⟨s₁, ⟨by linarith, by linarith⟩, s₂, ⟨by linarith, by linarith⟩,
    by linarith, hd₁, hd₂, hi₁, hi₂⟩

/-- On a non-degenerate compact interval `[a, b]` (`a < b`), the decreasing rearrangement of an
a.e.-measurable function `f : ℝ → ℝ` is strictly decreasing on `[0, b - a]` if and only if every
level set `{x ∈ [a, b] | f x = y}` has Lebesgue measure zero. -/
theorem strictAntiOn_decreasingRearrangement_Icc_iff {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc a b))) :
    StrictAntiOn ((volume.restrict (Icc a b)).decreasingRearrangement (‖f ·‖ₑ))
      (Icc 0 (b - a)) ↔
      ∀ y : ℝ, volume {x ∈ Icc a b | f x = y} = 0 := by
  let μ := volume.restrict (Icc a b)
  constructor
  · intro hstrict y₀
    by_contra hy₀
    obtain ⟨s₁, hs₁, s₂, hs₂, hlt, hd₁, hd₂, _, _⟩ :=
      exists_Ioo_plateau_of_volume_level_ne_zero hab hf hy₀
    have hgt := hstrict (Ioo_subset_Icc_self hs₁) (Ioo_subset_Icc_self hs₂) hlt
    exact hgt.ne (hd₂.trans hd₁.symm)
  · intro hlevel s₁ hs₁ s₂ hs₂ hlt
    have hs₂_pos : 0 < s₂ := hs₁.1.trans_lt hlt
    have hs₁_lt : s₁ < b - a := hlt.trans_le hs₂.2
    have hle := μ.antitone_decreasingRearrangement (‖f ·‖ₑ) hlt.le
    rcases hle.lt_or_eq with hstrict | heq
    · exact hstrict
    · exfalso
      let c := μ.decreasingRearrangement (‖f ·‖ₑ) s₂
      have hc_top : c ≠ ∞ := decreasingRearrangement_enorm_ne_top_of_pos hf hs₂_pos
      rcases eq_or_ne c 0 with hc0 | hc0
      · have hs₁_zero : μ.decreasingRearrangement (‖f ·‖ₑ) s₁ ≤ 0 := by
          dsimp [c] at hc0
          exact (heq.symm.trans hc0).le
        rw [Measure.decreasingRearrangement_le_iff] at hs₁_zero
        have hset0 : {x : ℝ | (0 : ℝ≥0∞) < ‖f x‖ₑ} = {x : ℝ | 0 < |f x|} := by
          ext x
          simp
        rw [hset0, volume_pos_abs_eq_of_level_zero (hlevel 0)] at hs₁_zero
        have hba_le : b - a ≤ s₁ :=
          (ENNReal.ofReal_le_ofReal_iff hs₁.1).1 hs₁_zero
        linarith
      · let r := c.toReal
        have hr_pos : 0 < r := ENNReal.toReal_pos hc0 hc_top
        have hcr : ENNReal.ofReal r = c := ENNReal.ofReal_toReal hc_top
        have hgt_le : μ {x | r < |f x|} ≤ ENNReal.ofReal s₁ := by
          rw [← setOf_ofReal_lt_enorm_eq hr_pos.le, hcr, ← Measure.decreasingRearrangement_le_iff]
          exact heq.symm.le
        have hge_lb : ENNReal.ofReal s₂ ≤ μ {x | r ≤ |f x|} := by
          rw [measure_abs_ge_eq_iInf hf hr_pos]
          refine le_iInf fun n ↦ ?_
          have hrn_nonneg : 0 ≤ r - r / ((n : ℝ) + 2) := by
            have : r / ((n : ℝ) + 2) ≤ r :=
              div_le_self hr_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
            linarith
          have hrn_lt : ENNReal.ofReal (r - r / ((n : ℝ) + 2)) < c := by
            rw [← hcr, ENNReal.ofReal_lt_ofReal_iff hr_pos]
            have : 0 < r / ((n : ℝ) + 2) := by positivity
            linarith
          have hlt_dr : ENNReal.ofReal (r - r / ((n : ℝ) + 2)) <
              μ.decreasingRearrangement (‖f ·‖ₑ) s₂ := hrn_lt
          rw [Measure.lt_decreasingRearrangement_iff,
            setOf_ofReal_lt_enorm_eq hrn_nonneg] at hlt_dr
          exact hlt_dr.le
        have hs₂_le : ENNReal.ofReal s₂ ≤ ENNReal.ofReal s₁ :=
          hge_lb.trans ((measure_abs_ge_le_abs_gt hlevel r).trans hgt_le)
        exact ((ENNReal.ofReal_lt_ofReal_iff hs₂_pos).2 hlt).not_ge hs₂_le

/-- On a non-degenerate compact interval `[a, b]` (`a < b`), the decreasing rearrangement of an
a.e.-measurable function `f : ℝ → ℝ` is strictly decreasing on the open interval `(0, b - a)` if
and only if every level set `{x ∈ [a, b] | f x = y}` has Lebesgue measure zero. -/
theorem strictAntiOn_decreasingRearrangement_Ioo_iff {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc a b))) :
    StrictAntiOn ((volume.restrict (Icc a b)).decreasingRearrangement (‖f ·‖ₑ))
      (Ioo 0 (b - a)) ↔
      ∀ y : ℝ, volume {x ∈ Icc a b | f x = y} = 0 := by
  constructor
  · intro hstrict y₀
    by_contra hy₀
    obtain ⟨s₁, hs₁, s₂, hs₂, hlt, hd₁, hd₂, _, _⟩ :=
      exists_Ioo_plateau_of_volume_level_ne_zero hab hf hy₀
    exact (hstrict hs₁ hs₂ hlt).ne (hd₂.trans hd₁.symm)
  · intro hlevel
    exact (strictAntiOn_decreasingRearrangement_Icc_iff hab hf).2 hlevel |>.mono
      Ioo_subset_Icc_self

/-- On a non-degenerate compact interval `[a, b]` (`a < b`), the real-valued interval rearrangement
`intervalRearrangement a b f` of an a.e.-measurable function `f : ℝ → ℝ` is strictly decreasing on
`(0, b - a]` if and only if every level set `{x ∈ [a, b] | f x = y}` has Lebesgue measure zero. -/
theorem strictAntiOn_intervalRearrangement_Ioc_iff {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc a b))) :
    StrictAntiOn (intervalRearrangement a b f) (Ioc 0 (b - a)) ↔
      ∀ y : ℝ, volume {x ∈ Icc a b | f x = y} = 0 := by
  let μ := volume.restrict (Icc a b)
  constructor
  · intro hstrict y₀
    by_contra hy₀
    obtain ⟨s₁, hs₁, s₂, hs₂, hlt, _, _, hi₁, hi₂⟩ :=
      exists_Ioo_plateau_of_volume_level_ne_zero hab hf hy₀
    have hgt := hstrict (Ioo_subset_Ioc_self hs₁) (Ioo_subset_Ioc_self hs₂) hlt
    exact hgt.ne (hi₂.trans hi₁.symm)
  · intro hlevel s₁ hs₁ s₂ hs₂ hlt
    have hs₁_lt : s₁ < b - a := hlt.trans_le hs₂.2
    have hle := antitoneOn_intervalRearrangement hf hs₁.1 hs₂.1 hlt.le
    rcases hle.lt_or_eq with hstrict | heq
    · exact hstrict
    · exfalso
      let r := intervalRearrangement a b f s₂
      have hr_nonneg : 0 ≤ r := intervalRearrangement_nonneg a b f s₂
      have hgt_le : μ {x | r < |f x|} ≤ ENNReal.ofReal s₁ := by
        rw [measure_abs_gt_eq_iSup]
        refine iSup_le fun n ↦ ?_
        have hlt_inf : intervalRearrangement a b f s₁ < r + 1 / ((n : ℝ) + 1) := by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith [heq.symm]
        obtain ⟨y, hy_mem, hy_lt⟩ :=
          (csInf_lt_iff (bddBelow_setOf_pos_and _)
            (nonempty_setOf_volume_abs_gt_lt hf hs₁.1)).1 hlt_inf
        have hsub : {x : ℝ | r + 1 / ((n : ℝ) + 1) < |f x|} ⊆ {x : ℝ | y < |f x|} := fun x hx ↦ by
          simp only [mem_ofPred_eq] at hx ⊢
          exact hy_lt.trans hx
        exact (measure_mono hsub).trans ((restrict_Icc_setOf a b _).trans_lt hy_mem.2).le
      rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
      · rw [← hr0, volume_pos_abs_eq_of_level_zero (hlevel 0)] at hgt_le
        have hba_le : b - a ≤ s₁ := (ENNReal.ofReal_le_ofReal_iff hs₁.1.le).1 hgt_le
        linarith
      · have hge_lb : ENNReal.ofReal s₂ ≤ μ {x | r ≤ |f x|} := by
          rw [measure_abs_ge_eq_iInf hf hr_pos]
          refine le_iInf fun n ↦ ?_
          let zn := r - r / ((n : ℝ) + 2)
          have hzn_pos : 0 < zn := by
            have hlt_div : r / ((n : ℝ) + 2) < r :=
              div_lt_self hr_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
            linarith
          have hzn_lt : zn < intervalRearrangement a b f s₂ := by
            have : 0 < r / ((n : ℝ) + 2) := by positivity
            change zn < r
            linarith
          have hnot_mem : zn ∉
              {y : ℝ | 0 < y ∧ volume {x ∈ Icc a b | y < |f x|} < ENNReal.ofReal s₂} :=
            fun hmem ↦ (csInf_le (bddBelow_setOf_pos_and _) hmem).not_gt hzn_lt
          simp only [mem_ofPred_eq, hzn_pos, true_and, not_lt, ← restrict_Icc_setOf] at hnot_mem
          exact hnot_mem
        have hs₂_le : ENNReal.ofReal s₂ ≤ ENNReal.ofReal s₁ :=
          hge_lb.trans ((measure_abs_ge_le_abs_gt hlevel r).trans hgt_le)
        exact ((ENNReal.ofReal_lt_ofReal_iff hs₂.1).2 hlt).not_ge hs₂_le

/-- On a non-degenerate compact interval `[a, b]` (`a < b`), the real-valued interval rearrangement
`intervalRearrangement a b f` of an a.e.-measurable function `f : ℝ → ℝ` is strictly decreasing on
the open interval `(0, b - a)` if and only if every level set `{x ∈ [a, b] | f x = y}` has Lebesgue
measure zero. -/
theorem strictAntiOn_intervalRearrangement_Ioo_iff {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc a b))) :
    StrictAntiOn (intervalRearrangement a b f) (Ioo 0 (b - a)) ↔
      ∀ y : ℝ, volume {x ∈ Icc a b | f x = y} = 0 := by
  constructor
  · intro hstrict y₀
    by_contra hy₀
    obtain ⟨s₁, hs₁, s₂, hs₂, hlt, _, _, hi₁, hi₂⟩ :=
      exists_Ioo_plateau_of_volume_level_ne_zero hab hf hy₀
    exact (hstrict hs₁ hs₂ hlt).ne (hi₂.trans hi₁.symm)
  · intro hlevel
    exact (strictAntiOn_intervalRearrangement_Ioc_iff hab hf).2 hlevel |>.mono
      Ioo_subset_Ioc_self

/-! ### Specialization to continuous functions `C(Set.Icc a b, ℝ)` -/

private lemma comap_decreasingRearrangement_eq_restrict_extend {a b : ℝ}
    (f : C(Icc a b, ℝ)) :
    (Measure.comap Subtype.val (volume : Measure ℝ)).decreasingRearrangement (‖f ·‖ₑ) =
      (volume.restrict (Icc a b)).decreasingRearrangement
        (‖Function.extend Subtype.val f 0 ·‖ₑ) := by
  ext s
  refine eq_of_forall_lt_iff fun c ↦ ?_
  rw [Measure.lt_decreasingRearrangement_iff, Measure.lt_decreasingRearrangement_iff,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, restrict_Icc_setOf]
  have hset : Subtype.val '' {y : Icc a b | c < ‖f y‖ₑ} =
      {x ∈ Icc a b | c < ‖Function.extend Subtype.val f 0 x‖ₑ} := by
    ext x
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨z, hz⟩, hfz, rfl⟩
      exact ⟨hz, by simpa [Subtype.coe_injective.extend_apply f 0 ⟨z, hz⟩] using hfz⟩
    · rintro ⟨hx, hgx⟩
      exact ⟨⟨x, hx⟩, by simpa [Subtype.coe_injective.extend_apply f 0 ⟨x, hx⟩] using hgx, rfl⟩
  rw [hset]

private lemma measurable_extend_continuousMap_Icc {a b : ℝ} (f : C(Icc a b, ℝ)) :
    Measurable (Function.extend Subtype.val f 0) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurable_extend
    f.continuous.measurable measurable_const

private lemma image_coe_level_eq_setOf_extend {a b : ℝ} (f : C(Icc a b, ℝ)) (y : ℝ) :
    Subtype.val '' {x : Icc a b | f x = y} =
      {x ∈ Icc a b | Function.extend Subtype.val f 0 x = y} := by
  ext x
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨z, hz⟩, hfz, rfl⟩
    exact ⟨hz, (Subtype.coe_injective.extend_apply f 0 ⟨z, hz⟩).trans hfz⟩
  · rintro ⟨hx, hgx⟩
    exact ⟨⟨x, hx⟩, (Subtype.coe_injective.extend_apply f 0 ⟨x, hx⟩).symm.trans hgx, rfl⟩

/-- For a continuous function `f : C(Set.Icc a b, ℝ)` on a non-degenerate compact interval `a < b`,
the decreasing rearrangement with respect to `Measure.comap Subtype.val volume` is strictly
decreasing on `[0, b - a]` if and only if every level set `{x : Set.Icc a b | f x = y}` has
Lebesgue measure zero in `ℝ`. -/
theorem strictAntiOn_comap_decreasingRearrangement_Icc_iff {a b : ℝ} (hab : a < b)
    (f : C(Icc a b, ℝ)) :
    StrictAntiOn
      ((Measure.comap Subtype.val (volume : Measure ℝ)).decreasingRearrangement (‖f ·‖ₑ))
      (Icc 0 (b - a)) ↔
      ∀ y : ℝ, volume (Subtype.val '' {x : Icc a b | f x = y}) = 0 := by
  rw [comap_decreasingRearrangement_eq_restrict_extend f,
    strictAntiOn_decreasingRearrangement_Icc_iff hab
      (measurable_extend_continuousMap_Icc f).aemeasurable]
  simp only [image_coe_level_eq_setOf_extend]

/-- Open-interval companion to `strictAntiOn_comap_decreasingRearrangement_Icc_iff` on
`(0, b - a)`. -/
theorem strictAntiOn_comap_decreasingRearrangement_Ioo_iff {a b : ℝ} (hab : a < b)
    (f : C(Icc a b, ℝ)) :
    StrictAntiOn
      ((Measure.comap Subtype.val (volume : Measure ℝ)).decreasingRearrangement (‖f ·‖ₑ))
      (Ioo 0 (b - a)) ↔
      ∀ y : ℝ, volume (Subtype.val '' {x : Icc a b | f x = y}) = 0 := by
  rw [comap_decreasingRearrangement_eq_restrict_extend f,
    strictAntiOn_decreasingRearrangement_Ioo_iff hab
      (measurable_extend_continuousMap_Icc f).aemeasurable]
  simp only [image_coe_level_eq_setOf_extend]

/-! ### Explicit evaluations and concrete benchmarks on `[0, 1]` -/

/-- For a constant function `x ↦ c` on `[a, b]` and `t ∈ (0, b - a]`, the interval rearrangement
equals `|c|`. -/
theorem intervalRearrangement_const_of_mem_Ioc {a b t : ℝ} (ht : t ∈ Ioc 0 (b - a)) (c : ℝ) :
    intervalRearrangement a b (fun _ ↦ c) t = |c| := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [intervalRearrangement_def, abs_zero]
    have hset : {y : ℝ | 0 < y ∧ volume {x ∈ Icc a b | y < 0} < ENNReal.ofReal t} = Ioi 0 := by
      ext y
      simp only [mem_ofPred_eq, mem_Ioi, and_iff_left_iff_imp]
      intro hy
      have hempty : {x ∈ Icc a b | y < 0} = ∅ := by
        ext x
        simp [not_lt.2 hy.le]
      rw [hempty, measure_empty]
      exact ENNReal.ofReal_pos.2 ht.1
    rw [hset, csInf_Ioi]
  · have hc_pos : 0 < |c| := abs_pos.2 hc
    have hset :
        {y : ℝ | 0 < y ∧ volume {x ∈ Icc a b | y < |c|} < ENNReal.ofReal t} = Ici |c| := by
      ext y
      simp only [mem_ofPred_eq, mem_Ici]
      constructor
      · rintro ⟨_, hlt⟩
        by_contra hlt_c
        push Not at hlt_c
        have hIcc : {x ∈ Icc a b | y < |c|} = Icc a b := by
          ext x
          simp [hlt_c]
        rw [hIcc, Real.volume_Icc] at hlt
        exact (ENNReal.ofReal_le_ofReal ht.2).not_gt hlt
      · intro hge
        have hempty : {x ∈ Icc a b | y < |c|} = ∅ := by
          ext x
          simp [not_lt.2 hge]
        refine ⟨hc_pos.trans_le hge, ?_⟩
        rw [hempty, measure_empty]
        exact ENNReal.ofReal_pos.2 ht.1
    rw [intervalRearrangement_def, hset, csInf_Ici]

/-- On `[0, 1]`, the interval rearrangement of `id` at `t ∈ (0, 1]` equals `1 - t`. -/
theorem intervalRearrangement_id_of_mem_Ioc {t : ℝ} (ht : t ∈ Ioc 0 1) :
    intervalRearrangement 0 1 id t = 1 - t := by
  simp only [intervalRearrangement_def, id_eq]
  have hIoc_of : ∀ y : ℝ, 0 < y → {x ∈ Icc (0 : ℝ) 1 | y < |x|} = Ioc y 1 := fun y hy_pos ↦ by
    ext x
    simp only [mem_ofPred_eq, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hyx⟩
      rw [abs_of_nonneg hx0] at hyx
      exact ⟨hyx, hx1⟩
    · rintro ⟨hyx, hx1⟩
      have hx0 : 0 ≤ x := (hy_pos.trans hyx).le
      exact ⟨⟨hx0, hx1⟩, by rwa [abs_of_nonneg hx0]⟩
  have hset :
      {y : ℝ | 0 < y ∧ volume {x ∈ Icc (0 : ℝ) 1 | y < |x|} < ENNReal.ofReal t} =
        Ioi (1 - t) := by
    ext y
    simp only [mem_ofPred_eq, mem_Ioi]
    constructor
    · rintro ⟨hy_pos, hvol⟩
      by_cases hy1 : 1 ≤ y
      · linarith [ht.1]
      · push Not at hy1
        rw [hIoc_of y hy_pos, Real.volume_Ioc, ENNReal.ofReal_lt_ofReal_iff ht.1] at hvol
        linarith
    · intro hyt
      have hy_pos : 0 < y := by linarith [ht.2]
      refine ⟨hy_pos, ?_⟩
      rw [hIoc_of y hy_pos, Real.volume_Ioc]
      by_cases hy1 : 1 ≤ y
      · rw [ENNReal.ofReal_of_nonpos (by linarith)]
        exact ENNReal.ofReal_pos.2 ht.1
      · push Not at hy1
        rw [ENNReal.ofReal_lt_ofReal_iff ht.1]
        linarith
  rw [hset, csInf_Ioi]

/-- Concrete positive benchmark: on `[0, 1]`, the identity map has strictly decreasing interval
rearrangement on `(0, 1]`. -/
theorem strictAntiOn_intervalRearrangement_id :
    StrictAntiOn (intervalRearrangement 0 1 id) (Ioc 0 1) := by
  have hiff := strictAntiOn_intervalRearrangement_Ioc_iff (a := 0) (b := 1) zero_lt_one
    measurable_id.aemeasurable
  rw [sub_zero] at hiff
  rw [hiff]
  intro y
  refine measure_mono_null (s := {x ∈ Icc (0 : ℝ) 1 | id x = y}) (t := {y})
    (fun x hx ↦ hx.2) Real.volume_singleton

/-- Concrete negative benchmark: on `[0, 1]`, no constant function has strictly decreasing interval
rearrangement on `(0, 1)`. -/
theorem not_strictAntiOn_intervalRearrangement_const (c : ℝ) :
    ¬ StrictAntiOn (intervalRearrangement 0 1 (fun _ ↦ c)) (Ioo 0 1) := by
  have hiff := strictAntiOn_intervalRearrangement_Ioo_iff (a := 0) (b := 1) (f := fun _ ↦ c)
    zero_lt_one measurable_const.aemeasurable
  rw [sub_zero] at hiff
  rw [hiff]
  push Not
  refine ⟨c, ?_⟩
  have hset : {x ∈ Icc (0 : ℝ) 1 | c = c} = Icc 0 1 := by
    ext x
    simp
  rw [hset, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  exact one_ne_zero

end Papers.arxiv_2607_02348
