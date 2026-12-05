module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae-Hwan Choi, Ildoo Kim, "Well-Posedness
   for Cauchy Problems with Singular Time-Measurable Pseudo-Differential Operators in
   Quasi-decreasing Weighted $\mathrm{L}_2$-Spaces", arXiv:2608.19717 (v1),
   https://arxiv.org/abs/2608.19717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.TestSpace.MixedDensity

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Quasi-Decreasing Temporal Weights for `arXiv:2608.19717v1`

Defines quasi-decreasing weights on `(0, T)` (`Assumption \ref{weight as}`), establishes uniform
positive lower bounds on initial subintervals `(0, t)`, upper bounds on interior compact
subintervals `(a, t)`, shifted inequalities `w(t) ≤ N_w w(t - s)`, the universal bound `1 ≤ N_w`
for `0 < T`, and concrete power and oscillating weight witnesses.

## Main declarations

* `Papers.«arxiv-2608.19717».IsQuasiDecreasingWeight`: quasi-decreasing weight predicate on
  `(0, T)`.
* `Papers.«arxiv-2608.19717».IsQuasiDecreasingWeight.exists_ae_ge_on_Ioo`: uniform positive lower
  bound on `(0, t)` for `t ∈ (0, T)`.
* `Papers.«arxiv-2608.19717».IsQuasiDecreasingWeight.exists_ae_le_on_Ioo`: uniform upper bound on
  `(a, t)` for `0 < a` and `t ∈ (0, T)`.
* `Papers.«arxiv-2608.19717».IsQuasiDecreasingWeight.ae_le_mul_sub`: shifted bound
  `w(t) ≤ N_w w(t - s)` a.e. on `0 < s < t < T'`.
* `Papers.«arxiv-2608.19717».IsQuasiDecreasingWeight.one_le`: `1 ≤ N_w` whenever `0 < T`.
* `Papers.«arxiv-2608.19717».isQuasiDecreasingWeight_rpow_of_nonpos`: non-increasing power weights
  `t ↦ t ^ α` (`α ≤ 0`).
* `Papers.«arxiv-2608.19717».isQuasiDecreasingWeight_oscillating_rpow`: oscillating non-monotone
  quasi-decreasing weights `t ↦ (2 + sin (1 / t)) * t ^ α` (`α ≤ 0`, `N_w = 3`).

## Source correspondence

* `main.tex` (`arXiv:2608.19717v1`):
  * `\label{weight as}`: `IsQuasiDecreasingWeight` and derived properties.
  * Section 3 weight examples (`main.tex` lines 726–755): `isQuasiDecreasingWeight_rpow_of_nonpos`,
    `isQuasiDecreasingWeight_oscillating_rpow`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_19717

section QuasiDecreasingWeight

/-- A real function `w` on `(0, T)` is a **quasi-decreasing weight** with constant `Nw > 0` if it
is measurable and strictly positive a.e. on `(0, T)` and satisfies `w t / w s ≤ Nw` for a.e.
`0 < s < t < T`. -/
@[expose]
def IsQuasiDecreasingWeight (T : ℝ≥0∞) (w : ℝ → ℝ) (Nw : ℝ) : Prop :=
  0 < Nw ∧
  AEMeasurable w (volume.restrict (IooENN T)) ∧
  (∀ᵐ t ∂volume.restrict (IooENN T), 0 < w t) ∧
  ∀ᵐ p ∂(volume.restrict (IooENN T)).prod (volume.restrict (IooENN T)),
    p.1 < p.2 → w p.2 / w p.1 ≤ Nw

/-- Definitional unfolding of `IsQuasiDecreasingWeight`. -/
theorem isQuasiDecreasingWeight_def (T : ℝ≥0∞) (w : ℝ → ℝ) (Nw : ℝ) :
    IsQuasiDecreasingWeight T w Nw =
      (0 < Nw ∧
        AEMeasurable w (volume.restrict (IooENN T)) ∧
        (∀ᵐ t ∂volume.restrict (IooENN T), 0 < w t) ∧
        ∀ᵐ p ∂(volume.restrict (IooENN T)).prod (volume.restrict (IooENN T)),
          p.1 < p.2 → w p.2 / w p.1 ≤ Nw) := rfl

namespace IsQuasiDecreasingWeight

variable {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ}

/-- The quasi-decreasing constant `Nw` is positive. -/
theorem pos (hw : IsQuasiDecreasingWeight T w Nw) : 0 < Nw := hw.1

/-- `w` is a.e. measurable on `(0, T)`. -/
theorem aemeasurable (hw : IsQuasiDecreasingWeight T w Nw) :
    AEMeasurable w (volume.restrict (IooENN T)) := hw.2.1

/-- `w` is a.e. strongly measurable on `(0, T)`. -/
theorem aestronglyMeasurable (hw : IsQuasiDecreasingWeight T w Nw) :
    AEStronglyMeasurable w (volume.restrict (IooENN T)) := hw.2.1.aestronglyMeasurable

/-- `w` is strictly positive a.e. on `(0, T)`. -/
theorem ae_pos (hw : IsQuasiDecreasingWeight T w Nw) :
    ∀ᵐ t ∂volume.restrict (IooENN T), 0 < w t := hw.2.2.1

/-- Product-a.e. ratio bound `w t / w s ≤ Nw` for `0 < s < t < T`. -/
theorem ae_div_le (hw : IsQuasiDecreasingWeight T w Nw) :
    ∀ᵐ p ∂(volume.restrict (IooENN T)).prod (volume.restrict (IooENN T)),
      p.1 < p.2 → w p.2 / w p.1 ≤ Nw := hw.2.2.2

/-- Product-a.e. multiplicative bound `w t ≤ Nw * w s` for `0 < s < t < T`. -/
theorem ae_le_mul (hw : IsQuasiDecreasingWeight T w Nw) :
    ∀ᵐ p ∂(volume.restrict (IooENN T)).prod (volume.restrict (IooENN T)),
      p.1 < p.2 → w p.2 ≤ Nw * w p.1 := by
  have hfst : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (IooENN T)).prod (volume.restrict (IooENN T)),
      0 < w p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (IooENN T))
      (ν := volume.restrict (IooENN T))).ae hw.ae_pos
  filter_upwards [hw.ae_div_le, hfst] with p hp hpos hlt
  exact (div_le_iff₀ hpos).mp (hp hlt)

/-- Pointwise constructor for `IsQuasiDecreasingWeight` from `w t / w s ≤ Nw` on `(0, T)`. -/
theorem of_forall_div_le (hNw : 0 < Nw) (hm : AEMeasurable w (volume.restrict (IooENN T)))
    (hpos : ∀ t ∈ IooENN T, 0 < w t)
    (hdiv : ∀ s ∈ IooENN T, ∀ t ∈ IooENN T, s < t → w t / w s ≤ Nw) :
    IsQuasiDecreasingWeight T w Nw := by
  refine ⟨hNw, hm, (ae_restrict_mem (measurableSet_IooENN T)).mono hpos, ?_⟩
  let μT := volume.restrict (IooENN T)
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := μT) (ν := μT)).ae
    (ae_restrict_mem (measurableSet_IooENN T))
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := μT) (ν := μT)).ae
    (ae_restrict_mem (measurableSet_IooENN T))
  filter_upwards [hfst, hsnd] with p hp1 hp2 hlt
  exact hdiv p.1 hp1 p.2 hp2 hlt

/-- Any positive a.e.-measurable function that is antitone on `(0, T)` is quasi-decreasing with
constant `1`. -/
theorem of_antitoneOn (hm : AEMeasurable w (volume.restrict (IooENN T)))
    (hpos : ∀ᵐ t ∂volume.restrict (IooENN T), 0 < w t) (hant : AntitoneOn w (IooENN T)) :
    IsQuasiDecreasingWeight T w 1 := by
  refine ⟨one_pos, hm, hpos, ?_⟩
  let μT := volume.restrict (IooENN T)
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := μT) (ν := μT)).ae
    ((ae_restrict_mem (measurableSet_IooENN T)).and hpos)
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := μT) (ν := μT)).ae
    (ae_restrict_mem (measurableSet_IooENN T))
  filter_upwards [hfst, hsnd] with p ⟨hp1, hwp1⟩ hp2 hlt
  exact (div_le_one hwp1).mpr (hant hp1 hp2 hlt.le)

/-- Restriction of a quasi-decreasing weight to a shorter horizon `T₁ ≤ T₂`. -/
theorem mono_time {T₁ T₂ : ℝ≥0∞} (hT : T₁ ≤ T₂) (hw : IsQuasiDecreasingWeight T₂ w Nw) :
    IsQuasiDecreasingWeight T₁ w Nw := by
  have hμ : volume.restrict (IooENN T₁) ≤ volume.restrict (IooENN T₂) :=
    Measure.restrict_mono (IooENN_mono hT) le_rfl
  exact ⟨hw.pos, hw.aemeasurable.mono_measure hμ, ae_mono hμ hw.ae_pos,
    ae_mono (Measure.prod_mono hμ hμ) hw.ae_div_le⟩

/-- **Uniform positive lower bound on compact initial subintervals**: for every `t ∈ (0, T)`, there
exists `c > 0` such that `c ≤ w s` for a.e. `s ∈ (0, t)`. -/
theorem exists_ae_ge_on_Ioo (hw : IsQuasiDecreasingWeight T w Nw) {t : ℝ} (ht : t ∈ IooENN T) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ s ∂volume.restrict (Ioo 0 t), c ≤ w s := by
  obtain ⟨T', _, hT'T⟩ := exists_gt_IooENN (lt_trans (ENNReal.ofReal_pos.mpr ht.1) ht.2)
  let b : ℝ := if t < T' then T' else if T = ⊤ then t + 1 else (t + T.toReal) / 2
  have htb : t < b := by
    dsimp only [b]
    split_ifs with h1 h2
    · exact h1
    · linarith
    · have hT_pos : 0 < T.toReal := ENNReal.toReal_pos
        ((ENNReal.ofReal_pos.mpr ht.1).trans ht.2).ne' h2
      have hlt : t < T.toReal := by
        have h2' : ENNReal.ofReal t < ENNReal.ofReal T.toReal := by
          simpa [ENNReal.ofReal_toReal h2] using ht.2
        exact (ENNReal.ofReal_lt_ofReal_iff hT_pos).mp h2'
      linarith
  have hbT : ENNReal.ofReal b < T := by
    dsimp only [b]
    split_ifs with h1 h2
    · exact hT'T
    · rw [h2]; exact ENNReal.ofReal_lt_top
    · have hT_pos : 0 < T.toReal := ENNReal.toReal_pos
        ((ENNReal.ofReal_pos.mpr ht.1).trans ht.2).ne' h2
      have hlt : t < T.toReal := by
        have h2' : ENNReal.ofReal t < ENNReal.ofReal T.toReal := by
          simpa [ENNReal.ofReal_toReal h2] using ht.2
        exact (ENNReal.ofReal_lt_ofReal_iff hT_pos).mp h2'
      calc ENNReal.ofReal ((t + T.toReal) / 2) < ENNReal.ofReal T.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr (by linarith)
        _ = T := ENNReal.ofReal_toReal h2
  let μT := volume.restrict (IooENN T)
  have hswap : ∀ᵐ τ ∂μT, ∀ᵐ s ∂μT, s < τ → w τ ≤ Nw * w s :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μT) (ν := μT)).quasiMeasurePreserving.ae hw.ae_le_mul)
  have hsub_tb : Ioo t b ⊆ IooENN T := fun τ hτ ↦
    ⟨ht.1.trans hτ.1, ((ENNReal.ofReal_lt_ofReal_iff (ht.1.trans hτ.1 |>.trans hτ.2)).mpr
      hτ.2).trans hbT⟩
  have hpos_tb : (volume.restrict (IooENN T)) (Ioo t b) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub_tb,
      Real.volume_Ioo, ENNReal.ofReal_ne_zero_iff]
    linarith
  have hnot_empty : (Ioo t b ∩ {τ | 0 < w τ ∧ ∀ᵐ s ∂μT, s < τ → w τ ≤ Nw * w s}).Nonempty := by
    have hae : ∀ᵐ τ ∂μT.restrict (Ioo t b),
        τ ∈ Ioo t b ∧ 0 < w τ ∧ ∀ᵐ s ∂μT, s < τ → w τ ≤ Nw * w s :=
      ((ae_restrict_mem measurableSet_Ioo).and
        (ae_restrict_of_ae (hw.ae_pos.and hswap))).mono fun τ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩
    have : NeZero (μT.restrict (Ioo t b)) := ⟨by
      intro h0
      have h0' := congrArg (· Set.univ) h0
      rw [Measure.restrict_apply_univ] at h0'
      exact hpos_tb h0'⟩
    obtain ⟨τ, hτ⟩ := hae.exists
    exact ⟨τ, hτ.1, hτ.2⟩
  obtain ⟨τ, hτ_mem, hτ_pos, hτ_ae⟩ := hnot_empty
  refine ⟨w τ / Nw, div_pos hτ_pos hw.pos, ?_⟩
  have hmono : volume.restrict (Ioo 0 t) ≤ μT :=
    Measure.restrict_mono (Ioo_subset_IooENN ht.2.le) le_rfl
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hmono hτ_ae] with s hs hs_le
  exact (div_le_iff₀ hw.pos).mpr ((mul_comm (w s) Nw).symm ▸ hs_le (hs.2.trans hτ_mem.1))

/-- **Uniform upper bound on compact interior subintervals**: for `0 < a` and `t ∈ (0, T)`, there
exists `C > 0` such that `w s ≤ C` for a.e. `s ∈ (a, t)`. -/
theorem exists_ae_le_on_Ioo (hw : IsQuasiDecreasingWeight T w Nw) {a t : ℝ}
    (ha : 0 < a) (ht : t ∈ IooENN T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ s ∂volume.restrict (Ioo a t), w s ≤ C := by
  let μT := volume.restrict (IooENN T)
  rcases le_or_gt t a with hta | hat
  · refine ⟨1, one_pos, ?_⟩
    simp [Ioo_eq_empty_of_le hta]
  have hsub_a : Ioo 0 a ⊆ IooENN T :=
    fun s (hs : s ∈ Ioo 0 a) ↦ ⟨hs.1, ((ENNReal.ofReal_lt_ofReal_iff (hs.1.trans
      (hs.2.trans hat))).mpr (hs.2.trans hat)).trans ht.2⟩
  have hpos_a : μT (Ioo 0 a) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub_a,
      Real.volume_Ioo, ENNReal.ofReal_ne_zero_iff]
    linarith
  have : NeZero (μT.restrict (Ioo 0 a)) := ⟨by
    intro h0
    have h0' := congrArg (· Set.univ) h0
    rw [Measure.restrict_apply_univ] at h0'
    exact hpos_a h0'⟩
  have hae : ∀ᵐ s₀ ∂μT.restrict (Ioo 0 a),
      s₀ ∈ Ioo 0 a ∧ 0 < w s₀ ∧ ∀ᵐ s ∂μT, s₀ < s → w s ≤ Nw * w s₀ :=
    ((ae_restrict_mem measurableSet_Ioo).and
      (ae_restrict_of_ae (hw.ae_pos.and (Measure.ae_ae_of_ae_prod hw.ae_le_mul)))).mono
      fun s₀ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩
  obtain ⟨s₀, hs₀_mem, hs₀_pos, hs₀_ae⟩ := hae.exists
  refine ⟨Nw * w s₀, mul_pos hw.pos hs₀_pos, ?_⟩
  have hmono : volume.restrict (Ioo a t) ≤ μT :=
    Measure.restrict_mono (fun x (hx : x ∈ Ioo a t) ↦ mem_IooENN.mpr ⟨ha.trans hx.1,
      ((ENNReal.ofReal_lt_ofReal_iff (ha.trans hx.1 |>.trans hx.2)).mpr hx.2).trans ht.2⟩) le_rfl
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hmono hs₀_ae] with s hs hs_le
  exact hs_le (hs₀_mem.2.trans hs.1)

/-- **Shifted quasi-decreasing inequality**: for `T' ∈ (0, T)`, `w t ≤ Nw * w (t - s)` holds
simultaneously for almost every `(t, s)` with `0 < s < t < T'`, as well as slicewise. -/
theorem ae_le_mul_sub (hw : IsQuasiDecreasingWeight T w Nw) {T' : ℝ} (hT' : T' ∈ IooENN T) :
    (∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioo 0 T')).prod (volume.restrict (Ioo 0 T')),
      p.2 < p.1 → w p.1 ≤ Nw * w (p.1 - p.2)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T'),
      ∀ᵐ s ∂volume.restrict (Ioo 0 t), w t ≤ Nw * w (t - s)) := by
  let μT' := volume.restrict (Ioo 0 T')
  have hsub : Ioo 0 T' ⊆ IooENN T := Ioo_subset_IooENN hT'.2.le
  have hle_prod : μT'.prod μT' ≤ (volume.restrict (IooENN T)).prod (volume.restrict (IooENN T)) :=
    Measure.prod_mono (Measure.restrict_mono hsub le_rfl) (Measure.restrict_mono hsub le_rfl)
  have hae_T' : ∀ᵐ p : ℝ × ℝ ∂μT'.prod μT', p.1 < p.2 → w p.2 ≤ Nw * w p.1 :=
    ae_mono hle_prod hw.ae_le_mul
  have hprod_eq : μT'.prod μT' = (volume.prod volume).restrict (Ioo 0 T' ×ˢ Ioo 0 T') :=
    Measure.prod_restrict (Ioo 0 T') (Ioo 0 T')
  have hae_vol : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      p ∈ Ioo 0 T' ×ˢ Ioo 0 T' → p.1 < p.2 → w p.2 ≤ Nw * w p.1 := by
    have hr := hae_T'
    rw [hprod_eq] at hr
    exact (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).mp hr
  have hneg : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, -p.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have hadd : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.2 + p.1))
      (volume.prod volume) (volume.prod volume) :=
    MeasureTheory.measurePreserving_prod_add_right volume volume
  have hφ : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.1))
      (volume.prod volume) (volume.prod volume) := by
    have heq : (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.1)) =
        Prod.swap ∘ (fun p : ℝ × ℝ ↦ (p.1, p.2 + p.1)) ∘ (fun p : ℝ × ℝ ↦ (p.1, -p.2)) := by
      ext ⟨x, y⟩ <;> simp [sub_eq_add_neg, add_comm]
    rw [heq]
    exact Measure.measurePreserving_swap.comp (hadd.comp hneg)
  have hpart1 : ∀ᵐ p : ℝ × ℝ ∂μT'.prod μT', p.2 < p.1 → w p.1 ≤ Nw * w (p.1 - p.2) := by
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo),
      ae_restrict_of_ae (hφ.quasiMeasurePreserving.ae hae_vol)] with p hp himp hlt
    have hmem : (p.1 - p.2, p.1) ∈ Ioo 0 T' ×ˢ Ioo 0 T' :=
      ⟨⟨sub_pos.mpr hlt, (sub_lt_self p.1 hp.2.1).trans hp.1.2⟩, hp.1⟩
    exact himp hmem (sub_lt_self p.1 hp.2.1)
  refine ⟨hpart1, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    Measure.ae_ae_of_ae_prod hpart1] with t ht ht_ae
  have hsub_t : Ioo 0 t ⊆ Ioo 0 T' := Ioo_subset_Ioo_right ht.2.le
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_mono (Measure.restrict_mono hsub_t le_rfl) ht_ae] with s hs hs_le
  exact hs_le hs.2

/-- For any positive horizon `0 < T`, a quasi-decreasing weight satisfies `1 ≤ Nw`. -/
theorem one_le (hT : 0 < T) (hw : IsQuasiDecreasingWeight T w Nw) : 1 ≤ Nw := by
  by_contra hlt
  have hNw_lt : Nw < 1 := lt_of_not_ge hlt
  obtain ⟨T', hT'_pos, hT'T⟩ := exists_gt_IooENN hT
  let μT' := volume.restrict (Ioo 0 T')
  have hμT'_le : μT' ≤ volume.restrict (IooENN T) :=
    Measure.restrict_mono (Ioo_subset_IooENN hT'T.le) le_rfl
  let w₀ : ℝ → ℝ := hw.aemeasurable.mk w
  have hw₀_meas : Measurable w₀ := hw.aemeasurable.measurable_mk
  have hw_eq : w =ᵐ[μT'] w₀ := ae_mono hμT'_le hw.aemeasurable.ae_eq_mk
  have hw₀_pos : ∀ᵐ t ∂μT', 0 < w₀ t := by
    filter_upwards [hw_eq, ae_mono hμT'_le hw.ae_pos] with t h1 h2; rwa [← h1]
  let r : ℝ := (1 + Nw⁻¹) / 2
  have h1_lt_inv : 1 < Nw⁻¹ := one_lt_inv₀ hw.pos |>.mpr hNw_lt
  have hr_gt : 1 < r := by dsimp [r]; linarith
  have hNwr_lt : Nw * r < 1 := by
    have hr_lt : r < Nw⁻¹ := by dsimp [r]; linarith
    calc Nw * r < Nw * Nw⁻¹ := mul_lt_mul_of_pos_left hr_lt hw.pos
      _ = 1 := mul_inv_cancel₀ hw.pos.ne'
  let A : ℤ → Set ℝ := fun n ↦ Ioo 0 T' ∩ {t : ℝ | r ^ n ≤ w₀ t ∧ w₀ t < r ^ (n + 1)}
  have hA_meas : ∀ n : ℤ, MeasurableSet (A n) := fun n ↦
    measurableSet_Ioo.inter ((measurableSet_le measurable_const hw₀_meas).inter
      (measurableSet_lt hw₀_meas measurable_const))
  have hcov : ∀ᵐ t ∂μT', t ∈ ⋃ n : ℤ, A n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hw₀_pos] with t ht ht_pos
    let n : ℤ := ⌊Real.log (w₀ t) / Real.log r⌋
    refine mem_iUnion.mpr ⟨n, ht, ?_, ?_⟩
    · have hlog_pos : 0 < Real.log r := Real.log_pos hr_gt
      have hfloor : (n : ℝ) ≤ Real.log (w₀ t) / Real.log r := Int.floor_le _
      have hmul := (le_div_iff₀ hlog_pos).mp hfloor
      have hzpow : r ^ n = Real.exp ((n : ℝ) * Real.log r) := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos (zero_lt_one.trans hr_gt), mul_comm]
      rw [hzpow, ← Real.exp_log ht_pos]
      exact Real.exp_le_exp.mpr hmul
    · have hlog_pos : 0 < Real.log r := Real.log_pos hr_gt
      have hceil : Real.log (w₀ t) / Real.log r < (n : ℝ) + 1 := Int.lt_floor_add_one _
      have hmul := (div_lt_iff₀ hlog_pos).mp hceil
      have hzpow : r ^ (n + 1) = Real.exp (((n : ℝ) + 1) * Real.log r) := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos (zero_lt_one.trans hr_gt), mul_comm]
        push_cast; rfl
      rw [hzpow, ← Real.exp_log ht_pos]
      exact Real.exp_lt_exp.mpr hmul
  have hex_pos : ∃ n : ℤ, volume (A n) ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hUnion0 : volume (⋃ n : ℤ, A n) = 0 := measure_iUnion_null hzero
    have hμ_uni : μT' Set.univ = 0 := by
      have hcomp : μT' (⋃ n : ℤ, A n)ᶜ = 0 := ae_iff.mp hcov
      have hsub0 : μT' (⋃ n : ℤ, A n) = 0 := by
        rw [Measure.restrict_apply (MeasurableSet.iUnion hA_meas)]
        exact measure_mono_null inter_subset_left hUnion0
      have hsum : μT' (⋃ n : ℤ, A n) + μT' (⋃ n : ℤ, A n)ᶜ = μT' Set.univ :=
        measure_add_measure_compl (MeasurableSet.iUnion hA_meas)
      rw [hsub0, hcomp, zero_add] at hsum
      exact hsum.symm
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hμ_uni
    exact not_lt_of_ge hμ_uni hT'_pos
  obtain ⟨n, hn_ne⟩ := hex_pos
  let μA := volume.restrict (A n)
  have hA_fin : volume (A n) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have : IsFiniteMeasure μA := isFiniteMeasure_restrict.mpr hA_fin.ne
  have hdiag : (μA.prod μA) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    refine (Measure.measure_prod_null
      (measurableSet_eq_fun measurable_fst measurable_snd)).mpr ?_
    refine .of_forall fun x ↦ ?_
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
    dsimp only
    rw [hpre, Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left (Real.volume_singleton (a := x))
  have hpos_lt : (μA.prod μA) {p : ℝ × ℝ | p.1 < p.2} ≠ 0 := by
    intro hlt0
    have hgt0 : (μA.prod μA) {p : ℝ × ℝ | p.2 < p.1} = 0 := by
      have hswap := (Measure.measurePreserving_swap (μ := μA) (ν := μA)).measure_preimage_emb
        MeasurableEquiv.prodComm.measurableEmbedding {p : ℝ × ℝ | p.1 < p.2}
      have hpre : Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 < p.2} = {p : ℝ × ℝ | p.2 < p.1} := rfl
      rw [← hpre, hswap]
      exact hlt0
    have huniv : (Set.univ : Set (ℝ × ℝ)) =
        {p : ℝ × ℝ | p.1 < p.2} ∪ ({p : ℝ × ℝ | p.1 = p.2} ∪ {p : ℝ × ℝ | p.2 < p.1}) := by
      ext p; simp [lt_trichotomy]
    have hprod0 : (μA.prod μA) Set.univ = 0 := by
      rw [huniv]
      exact measure_mono_null le_rfl (measure_union_null hlt0 (measure_union_null hdiag hgt0))
    rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      mul_self_eq_zero] at hprod0
    exact hn_ne hprod0
  have hμA_le : μA ≤ volume.restrict (IooENN T) :=
    (Measure.restrict_mono inter_subset_left le_rfl).trans hμT'_le
  have hae_le : ∀ᵐ p : ℝ × ℝ ∂(μA.prod μA), w p.2 ≤ Nw * w p.1 →
      p.1 ∈ A n ∧ p.2 ∈ A n ∧ w₀ p.1 = w p.1 ∧ w₀ p.2 = w p.2 := by
    have hmem := (Measure.quasiMeasurePreserving_fst (μ := μA) (ν := μA)).ae
      (ae_restrict_mem (hA_meas n))
    have hmem2 := (Measure.quasiMeasurePreserving_snd (μ := μA) (ν := μA)).ae
      (ae_restrict_mem (hA_meas n))
    have heq1 := (Measure.quasiMeasurePreserving_fst (μ := μA) (ν := μA)).ae
      (ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hw_eq.symm)
    have heq2 := (Measure.quasiMeasurePreserving_snd (μ := μA) (ν := μA)).ae
      (ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hw_eq.symm)
    filter_upwards [hmem, hmem2, heq1, heq2] with p h1 h2 h3 h4 _
    exact ⟨h1, h2, h3, h4⟩
  have hex_good : ∃ p : ℝ × ℝ, p.1 < p.2 ∧ w p.2 ≤ Nw * w p.1 ∧
      p.1 ∈ A n ∧ p.2 ∈ A n ∧ w₀ p.1 = w p.1 ∧ w₀ p.2 = w p.2 := by
    have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μA.prod μA), p.1 < p.2 → w p.2 ≤ Nw * w p.1 :=
      ae_mono (Measure.prod_mono hμA_le hμA_le) hw.ae_le_mul
    have hcomb : ∀ᵐ p : ℝ × ℝ ∂(μA.prod μA), p.1 < p.2 →
        p.1 < p.2 ∧ w p.2 ≤ Nw * w p.1 ∧ p.1 ∈ A n ∧ p.2 ∈ A n ∧
          w₀ p.1 = w p.1 ∧ w₀ p.2 = w p.2 :=
      (hae_prod.and hae_le).mono fun p ⟨h1, h2⟩ hlt ↦ ⟨hlt, h1 hlt, h2 (h1 hlt)⟩
    rw [ae_iff] at hcomb
    by_contra hnot
    push Not at hnot
    have hsub_null : {p : ℝ × ℝ | p.1 < p.2} ⊆ {p : ℝ × ℝ | ¬ (p.1 < p.2 → p.1 < p.2 ∧
        w p.2 ≤ Nw * w p.1 ∧ p.1 ∈ A n ∧ p.2 ∈ A n ∧ w₀ p.1 = w p.1 ∧ w₀ p.2 = w p.2)} := by
      intro p hlt hc
      have hres := hc hlt
      exact hnot p hlt hres.2.1 hres.2.2.1 hres.2.2.2.1 hres.2.2.2.2.1 hres.2.2.2.2.2
    exact hpos_lt (measure_mono_null hsub_null hcomb)
  obtain ⟨p, _, hle_w, hp1, hp2, hweq1, hweq2⟩ := hex_good
  have hrpos : 0 < r ^ n := zpow_pos (zero_lt_one.trans hr_gt) n
  have h1 : r ^ n ≤ w p.2 := hweq2 ▸ hp2.2.1
  have h2 : w p.1 < r ^ (n + 1) := hweq1 ▸ hp1.2.2
  have h3 : r ^ (n + 1) = r * r ^ n := by
    rw [zpow_add_one₀ (zero_lt_one.trans hr_gt).ne', mul_comm]
  have hbad : r ^ n < r ^ n := calc
    r ^ n ≤ w p.2 := h1
    _ ≤ Nw * w p.1 := hle_w
    _ < Nw * r ^ (n + 1) := mul_lt_mul_of_pos_left h2 hw.pos
    _ = (Nw * r) * r ^ n := by rw [h3]; ring
    _ < 1 * r ^ n := mul_lt_mul_of_pos_right hNwr_lt hrpos
    _ = r ^ n := one_mul _
  exact lt_irrefl _ hbad

end IsQuasiDecreasingWeight

/-- Non-positive power weights `t ↦ t ^ r` (`r ≤ 0`) are quasi-decreasing on `(0, T)` with
constant `1`. -/
theorem isQuasiDecreasingWeight_rpow_of_nonpos (T : ℝ≥0∞) {r : ℝ} (hr : r ≤ 0) :
    IsQuasiDecreasingWeight T (fun t : ℝ ↦ t ^ r) 1 := by
  refine IsQuasiDecreasingWeight.of_antitoneOn ?_ ?_ ?_
  · exact (measurable_id.pow_const r).aemeasurable
  · exact (ae_restrict_mem (measurableSet_IooENN T)).mono fun t ht ↦ Real.rpow_pos_of_pos ht.1 r
  · intro s hs t ht hst
    exact Real.rpow_le_rpow_of_nonpos hs.1 hst hr

/-- Oscillating non-monotone quasi-decreasing weight `t ↦ (2 + sin (t⁻¹)) * t ^ r` (`r ≤ 0`,
constant `3`). -/
theorem isQuasiDecreasingWeight_oscillating_rpow (T : ℝ≥0∞) {r : ℝ} (hr : r ≤ 0) :
    IsQuasiDecreasingWeight T (fun t : ℝ ↦ (2 + Real.sin t⁻¹) * t ^ r) 3 := by
  refine IsQuasiDecreasingWeight.of_forall_div_le (by norm_num) ?_ ?_ ?_
  · exact (((measurable_const.add (Real.continuous_sin.measurable.comp measurable_inv)).mul
      (measurable_id.pow_const r))).aemeasurable
  · intro t ht
    have hsin : 0 < 2 + Real.sin t⁻¹ := by linarith [Real.neg_one_le_sin t⁻¹]
    exact mul_pos hsin (Real.rpow_pos_of_pos ht.1 r)
  · intro s hs t ht hst
    have hs_sin : 1 ≤ 2 + Real.sin s⁻¹ := by linarith [Real.neg_one_le_sin s⁻¹]
    have ht_sin : 2 + Real.sin t⁻¹ ≤ 3 := by linarith [Real.sin_le_one t⁻¹]
    have hs_pos : 0 < (2 + Real.sin s⁻¹) * s ^ r :=
      mul_pos (by linarith) (Real.rpow_pos_of_pos hs.1 r)
    rw [div_le_iff₀ hs_pos]
    have hpow : t ^ r ≤ s ^ r := Real.rpow_le_rpow_of_nonpos hs.1 hst.le hr
    calc (2 + Real.sin t⁻¹) * t ^ r ≤ 3 * t ^ r :=
          mul_le_mul_of_nonneg_right ht_sin (Real.rpow_nonneg ht.1.le r)
      _ ≤ 3 * (1 * s ^ r) := by linarith [hpow]
      _ ≤ 3 * ((2 + Real.sin s⁻¹) * s ^ r) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hs_sin (Real.rpow_nonneg hs.1.le r)) (by norm_num)

end QuasiDecreasingWeight

end Papers.arxiv_2608_19717
