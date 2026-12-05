module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Ansari, "Couplings with prescribed
   maxima: A short proof of the quasi-copula characterization", arXiv:2610.30642,
   https://arxiv.org/abs/2610.30642. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Multivariate.Measure
public import Papers.arxiv_2610_30642.MaximumCoupling

import PaperLib.Probability.Copula.Multivariate.Calculus
import PaperLib.Probability.WeakConvergence.SkorokhodRepresentation

/-!
# Copula Track Extension and Finite Interpolation

This module formalizes Section 4 (Corollary 3, ) and the finite
interpolation remark in Section 5 of Jonathan Ansari, *Couplings with prescribed maxima: A short
proof of the quasi-copula characterization*, `arXiv:2610.30642`.

## Main declarations

* `Papers.arxiv_2610_30642.IsTrack`: predicate characterizing a continuous, coordinatewise
  nondecreasing track `t ↦ (F₁(t), …, F_d(t))` in `[0, 1]^d` connecting `0` to `1`.
* `Papers.arxiv_2610_30642.extendUnitCdf`: canonical extension of a continuous monotone function
  `[0, 1] → [0, 1]` to a real cumulative distribution function on `ℝ` (`0` below `0`,
  `1` above `1`).
* `Papers.arxiv_2610_30642.exists_copula_eq_on_track`: Corollary 3,
  constructing a `d`-copula `C` satisfying `C(F₁(t), …, F_d(t)) = G(t)` for all `t ∈ [0, 1]`
  whenever `G(t) ≤ F_i(t)` and `G(t) - G(s) ≤ ∑_{i=1}^d (F_i(t) - F_i(s))` for `0 ≤ s ≤ t ≤ 1`.
* `Papers.arxiv_2610_30642.finite_interpolation_copula_iff`: Remark in Section 5 characterizing
  when prescribed values `q_0, …, q_m` along an ordered chain `0 = u^(0) ≤ ⋯ ≤ u^(m) = 1` are
  realized by a `d`-copula `C`.

## Source correspondence

* Section 4, Corollary 3 in
  `Quasi_Copulas.tex`:
  `Papers.arxiv_2610_30642.IsTrack`, `Papers.arxiv_2610_30642.extendUnitCdf`,
  `Papers.arxiv_2610_30642.exists_copula_eq_on_track`.
* Section 5, Remark in `Quasi_Copulas.tex`:
  `Papers.arxiv_2610_30642.finite_interpolation_copula_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2610_30642

/-- A **track** in `[0, 1]^d` is a continuous, coordinatewise nondecreasing map
`t ↦ (F₁(t), …, F_d(t))` from `unitInterval` to `Fin d → unitInterval` satisfying
`F_i(0) = 0` and `F_i(1) = 1` for every coordinate `i : Fin d`. -/
def IsTrack {d : ℕ} (F : Fin d → unitInterval → unitInterval) : Prop :=
  (∀ i, Continuous (F i)) ∧
    (∀ i, Monotone (F i)) ∧
    (∀ i, F i 0 = 0) ∧
    (∀ i, F i 1 = 1)

/-- Pointwise characterization of `IsTrack`. -/
@[simp]
theorem isTrack_iff {d : ℕ} {F : Fin d → unitInterval → unitInterval} :
    IsTrack F ↔
      (∀ i, Continuous (F i)) ∧
      (∀ i, Monotone (F i)) ∧
      (∀ i, F i 0 = 0) ∧
      (∀ i, F i 1 = 1) := Iff.rfl

/-- Canonical extension of `f : unitInterval → unitInterval` to `ℝ` by `0` below `0` and `1`
above `1` via `Set.projIcc 0 1 zero_le_one`. -/
def extendUnitCdf (f : unitInterval → unitInterval) (x : ℝ) : ℝ :=
  f (Set.projIcc 0 1 zero_le_one x)

/-- Definitional unfolding of `extendUnitCdf`. -/
theorem extendUnitCdf_def (f : unitInterval → unitInterval) (x : ℝ) :
    extendUnitCdf f x = f (Set.projIcc 0 1 zero_le_one x) := (rfl)

/-- On `t : unitInterval`, `extendUnitCdf f (t : ℝ)` equals `(f t : ℝ)`. -/
@[simp]
theorem extendUnitCdf_coe (f : unitInterval → unitInterval) (t : unitInterval) :
    extendUnitCdf f (t : ℝ) = f t := by
  simp only [extendUnitCdf_def, Set.projIcc_of_mem zero_le_one t.prop, Subtype.coe_eta]

/-- For `x ≤ 0`, `extendUnitCdf f x = f 0`. -/
theorem extendUnitCdf_of_le_zero (f : unitInterval → unitInterval) {x : ℝ} (hx : x ≤ 0) :
    extendUnitCdf f x = f 0 := by
  simp only [extendUnitCdf_def, Set.projIcc_of_le_left zero_le_one hx]; rfl

/-- For `1 ≤ x`, `extendUnitCdf f x = f 1`. -/
theorem extendUnitCdf_of_one_le (f : unitInterval → unitInterval) {x : ℝ} (hx : 1 ≤ x) :
    extendUnitCdf f x = f 1 := by
  simp only [extendUnitCdf_def, Set.projIcc_of_right_le zero_le_one hx]; rfl

/-- Extending a continuous, nondecreasing map `f : unitInterval → unitInterval` with `f 0 = 0` and
`f 1 = 1` by `0` below `0` and `1` above `1` yields a real cumulative distribution function. -/
theorem isCdf_extendUnitCdf {f : unitInterval → unitInterval}
    (hf_cont : Continuous f) (hf_mono : Monotone f) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    IsCdf (extendUnitCdf f) where
  monotone _ _ hxy :=
    Subtype.coe_le_coe.mpr (hf_mono (Set.monotone_projIcc zero_le_one hxy))
  continuousWithinAt_Ici x :=
    (continuous_subtype_val.comp
      (hf_cont.comp continuous_projIcc)).continuousAt.continuousWithinAt
  tendsto_atBot := tendsto_const_nhds.congr' <| eventually_atBot.mpr
    ⟨0, fun x hx ↦ by rw [extendUnitCdf_of_le_zero f hx, hf0]; rfl⟩
  tendsto_atTop := tendsto_const_nhds.congr' <| eventually_atTop.mpr
    ⟨1, fun x hx ↦ by rw [extendUnitCdf_of_one_le f hx, hf1]; rfl⟩

section Helpers

private lemma map_extendUnitCdf_eq_unitUniformMeasure {f : unitInterval → unitInterval}
    (hf_cont : Continuous f) (hf_mono : Monotone f) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    (isCdf_extendUnitCdf hf_cont hf_mono hf0 hf1).toStieltjesFunction.measure.map
      (extendUnitCdf f) = unitUniformMeasure := by
  let hf := isCdf_extendUnitCdf hf_cont hf_mono hf0 hf1
  let μ : Measure ℝ := hf.toStieltjesFunction.measure
  let φ : ℝ → ℝ := extendUnitCdf f
  have hφ_cont : Continuous φ :=
    continuous_subtype_val.comp (hf_cont.comp continuous_projIcc)
  have hφ_meas : Measurable φ := hφ_cont.measurable
  have hμ_prob : IsProbabilityMeasure μ := hf.isProbabilityMeasure_measure
  have hmap_prob : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
  refine Measure.ext_of_Iic (μ.map φ) unitUniformMeasure fun r ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal]
  congr 1
  rw [map_measureReal_apply hφ_meas measurableSet_Iic]
  have hunif_val : unitUniformMeasure.real (Set.Iic r) =
      volume.real (Set.Iic r ∩ Set.Icc (0 : ℝ) 1) := by
    rw [unitUniformMeasure_def, measureReal_restrict_apply measurableSet_Iic]
  rcases lt_or_ge r 0 with hr0 | hr0
  · have hemp : φ ⁻¹' Set.Iic r = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le, φ,
        extendUnitCdf_def]
      exact hr0.trans_le (unitInterval.nonneg _)
    have hinter : Set.Iic r ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro hxr hx0; linarith
    rw [hemp, hunif_val, hinter, measureReal_empty, measureReal_empty]
  · rcases le_or_gt 1 r with hr1 | hr1
    · have huniv : φ ⁻¹' Set.Iic r = Set.univ := by
        ext x; simp only [mem_preimage, mem_Iic, mem_univ, iff_true, φ, extendUnitCdf_def]
        exact (unitInterval.le_one _).trans hr1
      have hinter : Set.Iic r ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 :=
        Set.inter_eq_right.mpr fun x hx ↦ hx.2.trans hr1
      rw [huniv, hunif_val, hinter, probReal_univ, Real.volume_real_Icc_of_le zero_le_one, sub_zero]
    · let u : unitInterval := ⟨r, hr0, hr1.le⟩
      let S : Set unitInterval := {s : unitInterval | f s ≤ u}
      have hS_ne : S.Nonempty := ⟨0, by simp [S, hf0, u]⟩
      have hS_bdd : BddAbove S := ⟨1, fun s _ ↦ unitInterval.le_one _⟩
      have hS_closed : IsClosed S := isClosed_le hf_cont continuous_const
      let t₀ : unitInterval := sSup S
      have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have ht₀_lt_one : t₀ < 1 := by
        refine lt_of_le_of_ne (unitInterval.le_one _) fun h1 ↦ ?_
        have hle : (1 : ℝ) ≤ r := by
          have := Subtype.coe_le_coe.mpr ht₀_mem
          rw [h1, hf1] at this
          exact this
        linarith
      have hft₀ : f t₀ = u := by
        refine le_antisymm ht₀_mem (le_of_not_gt fun hlt ↦ ?_)
        have hu_mem : u ∈ Set.Icc (f t₀) (f 1) := ⟨hlt.le, by rw [hf1]; exact unitInterval.le_one _⟩
        obtain ⟨s, hs_mem, hfs⟩ :=
          intermediate_value_Icc ht₀_lt_one.le hf_cont.continuousOn hu_mem
        have hsS : s ∈ S := le_of_eq hfs
        have hs_le : s ≤ t₀ := le_csSup hS_bdd hsS
        have hts : t₀ < s := lt_of_le_of_ne hs_mem.1 fun heq ↦ hlt.ne (heq ▸ hfs)
        exact not_lt_of_ge hs_le hts
      have hpre : φ ⁻¹' Set.Iic r = Set.Iic (t₀ : ℝ) := by
        ext x
        simp only [mem_preimage, mem_Iic, φ, extendUnitCdf_def]
        constructor
        · intro hxr
          by_contra hnot
          push Not at hnot
          have hproj_gt : t₀ < Set.projIcc 0 1 zero_le_one x := by
            rw [← Subtype.coe_lt_coe, Set.coe_projIcc]
            rcases le_or_gt x 1 with hx1 | hx1
            · rw [min_eq_right hx1, max_eq_right (t₀.prop.1.trans hnot.le)]
              exact hnot
            · rw [min_eq_left hx1.le, max_eq_right zero_le_one]
              exact ht₀_lt_one
          have hnotS : Set.projIcc 0 1 zero_le_one x ∉ S :=
            fun hmem ↦ not_lt_of_ge (le_csSup hS_bdd hmem) hproj_gt
          exact hnotS (Subtype.coe_le_coe.mp hxr)
        · intro hxt
          have hproj_le : Set.projIcc 0 1 zero_le_one x ≤ t₀ := by
            calc Set.projIcc 0 1 zero_le_one x
                ≤ Set.projIcc 0 1 zero_le_one (t₀ : ℝ) := Set.monotone_projIcc zero_le_one hxt
              _ = t₀ := by simp [Set.projIcc_of_mem zero_le_one t₀.prop]
          calc (f (Set.projIcc 0 1 zero_le_one x) : ℝ)
              ≤ (f t₀ : ℝ) := Subtype.coe_le_coe.mpr (hf_mono hproj_le)
            _ = r := by rw [hft₀]
      have hinter : Set.Iic r ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) r := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨hxr, hx0, _⟩ ↦ ⟨hx0, hxr⟩, fun ⟨hx0, hxr⟩ ↦ ⟨hxr, hx0, hxr.trans hr1.le⟩⟩
      rw [hpre, ← cdf_eq_real, hf.cdf_measure, extendUnitCdf_coe, hft₀, hunif_val, hinter,
        Real.volume_real_Icc_of_le hr0, sub_zero]

private def pwLinear (m : ℕ) (y : Fin (m + 1) → ℝ) (t : ℝ) : ℝ :=
  y 0 + ∑ l : Fin m, (y l.succ - y l.castSucc) * max 0 (min 1 (t * m - l))

private lemma continuous_pwLinear (m : ℕ) (y : Fin (m + 1) → ℝ) : Continuous (pwLinear m y) := by
  unfold pwLinear
  refine continuous_const.add ?_
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (continuous_const.mul (continuous_const.max (continuous_const.min
      ((continuous_id.mul continuous_const).sub continuous_const)))).add ih

private lemma pwLinear_eq_sum_range (m : ℕ) (w : Fin (m + 1) → ℝ) (t : ℝ) :
    pwLinear m w t = w 0 + ∑ l ∈ Finset.range m,
      if hl : l < m then
        (w ⟨l + 1, Nat.succ_lt_succ hl⟩ - w ⟨l, Nat.lt_succ_of_lt hl⟩) *
          max 0 (min 1 (t * m - l))
      else 0 := by
  unfold pwLinear
  congr 1
  let term : ℕ → ℝ := fun l ↦
    if hl : l < m then
      (w ⟨l + 1, Nat.succ_lt_succ hl⟩ - w ⟨l, Nat.lt_succ_of_lt hl⟩) *
        max 0 (min 1 (t * m - l))
    else 0
  have hterm : ∀ l : Fin m,
      (w l.succ - w l.castSucc) * max 0 (min 1 (t * m - l)) = term l.val := by
    intro l; simp only [term, l.isLt, ↓reduceDIte]; rfl
  simp_rw [hterm]
  exact Fin.sum_univ_eq_sum_range term m

private lemma monotone_pwLinear (m : ℕ) {y : Fin (m + 1) → ℝ}
    (hy : ∀ l : Fin m, 0 ≤ y l.succ - y l.castSucc) : Monotone (pwLinear m y) := by
  intro s t hst
  unfold pwLinear
  refine add_le_add le_rfl (Finset.sum_le_sum fun l _ ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_ (hy l)
  exact max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right
    (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg m)) _))

private lemma pwLinear_grid (m : ℕ) (hm : 1 ≤ m) (y : Fin (m + 1) → ℝ)
    {j : ℕ} (hj : j ≤ m) :
    pwLinear m y ((j : ℝ) / m) = y ⟨j, Nat.lt_succ_of_le hj⟩ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hdiv : ((j : ℝ) / m) * m = j := div_mul_cancel₀ _ hm_pos.ne'
  rw [pwLinear_eq_sum_range]
  have hsplit : Finset.range m = Finset.range j ∪ Finset.Ico j m := by
    ext a; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range j) (Finset.Ico j m) :=
    Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at ha1 ha2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hpart2 : ∑ k ∈ Finset.Ico j m,
      (if hk : k < m then
        (y ⟨k + 1, Nat.succ_lt_succ hk⟩ - y ⟨k, Nat.lt_succ_of_lt hk⟩) *
          max 0 (min 1 (((j : ℝ) / m) * m - k)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases Finset.mem_Ico.mp hk with ⟨hjk, hkm⟩
    simp only [hkm, ↓reduceDIte, hdiv]
    have hle0 : (j : ℝ) - k ≤ 0 := sub_nonpos.mpr ((Nat.cast_le (α := ℝ)).mpr hjk)
    rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0, mul_zero]
  rw [hpart2, add_zero]
  have htel : ∑ k ∈ Finset.range j,
      (if hk : k < m then
        (y ⟨k + 1, Nat.succ_lt_succ hk⟩ - y ⟨k, Nat.lt_succ_of_lt hk⟩) *
          max 0 (min 1 (((j : ℝ) / m) * m - k)) else 0) =
      ∑ k ∈ Finset.range j,
        (y ⟨min (k + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ -
          y ⟨min k m, Nat.lt_succ_of_le (min_le_right _ _)⟩) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k < j := Finset.mem_range.mp hk
    have hkm : k < m := lt_of_lt_of_le hkj hj
    simp only [hkm, ↓reduceDIte, hdiv]
    have hge1 : (1 : ℝ) ≤ (j : ℝ) - k := by
      have : ((k + 1 : ℕ) : ℝ) ≤ j := (Nat.cast_le (α := ℝ)).mpr hkj
      push_cast at this; linarith
    rw [min_eq_left hge1, max_eq_right zero_le_one, mul_one]
    congr 2 <;> ext <;> simp [Nat.min_eq_left (Nat.succ_le_of_lt hkm), Nat.min_eq_left hkm.le]
  rw [htel, Finset.sum_range_sub (fun k ↦ y ⟨min k m, Nat.lt_succ_of_le (min_le_right _ _)⟩) j]
  have hmin_j : (⟨min j m, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m + 1)) =
      ⟨j, Nat.lt_succ_of_le hj⟩ := by ext; exact Nat.min_eq_left hj
  have hmin_0 : (⟨min 0 m, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m + 1)) = 0 := by
    ext; simp
  rw [hmin_j, hmin_0, add_sub_cancel]

private lemma pwLinear_le_pwLinear {m : ℕ} (hm : 1 ≤ m) {y z : Fin (m + 1) → ℝ}
    (hyz : ∀ k : Fin (m + 1), y k ≤ z k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pwLinear m y t ≤ pwLinear m z t := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let k : ℕ := min ⌊t * m⌋₊ (m - 1)
  have hk_lt : k < m := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (by omega) zero_lt_one)
  have hk_le_tm : (k : ℝ) ≤ t * m := by
    have h1 : k ≤ ⌊t * m⌋₊ := min_le_left _ _
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (mul_nonneg ht0 hm_pos.le))
  have htm_le_succ : t * m ≤ (k : ℝ) + 1 := by
    rcases le_total ⌊t * m⌋₊ (m - 1) with hle | hge
    · have hk_eq : k = ⌊t * m⌋₊ := min_eq_left hle
      rw [hk_eq]
      exact (Nat.lt_floor_add_one (t * m)).le
    · have hk_eq : k = m - 1 := min_eq_right hge
      rw [hk_eq, Nat.cast_sub hm, Nat.cast_one, sub_add_cancel]
      exact mul_le_of_le_one_left hm_pos.le ht1
  let α : ℝ := t * m - k
  have hα0 : 0 ≤ α := sub_nonneg.mpr hk_le_tm
  have hα1 : α ≤ 1 := by dsimp [α]; linarith
  have heval : ∀ w : Fin (m + 1) → ℝ,
      pwLinear m w t = (1 - α) * w ⟨k, Nat.lt_succ_of_lt hk_lt⟩ +
        α * w ⟨k + 1, Nat.succ_lt_succ hk_lt⟩ := by
    intro w
    rw [pwLinear_eq_sum_range]
    have hsplit : Finset.range m = Finset.range k ∪ insert k (Finset.Ico (k + 1) m) := by
      ext a; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range k) (insert k (Finset.Ico (k + 1) m)) :=
      Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at ha1 ha2; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (fun h ↦ by
      simp only [Finset.mem_Ico] at h; omega)]
    have h1 : ∑ l ∈ Finset.range k,
        (if hl : l < m then
          (w ⟨l + 1, Nat.succ_lt_succ hl⟩ - w ⟨l, Nat.lt_succ_of_lt hl⟩) *
            max 0 (min 1 (t * m - l)) else 0) =
        ∑ l ∈ Finset.range k,
          (w ⟨min (l + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ -
            w ⟨min l m, Nat.lt_succ_of_le (min_le_right _ _)⟩) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlk : l < k := Finset.mem_range.mp hl
      have hlm : l < m := lt_trans hlk hk_lt
      simp only [hlm, ↓reduceDIte]
      have hge1 : (1 : ℝ) ≤ t * m - l := by
        have : ((l + 1 : ℕ) : ℝ) ≤ k := (Nat.cast_le (α := ℝ)).mpr hlk
        push_cast at this; linarith
      rw [min_eq_left hge1, max_eq_right zero_le_one, mul_one]
      congr 2 <;> ext <;> simp [Nat.min_eq_left (Nat.succ_le_of_lt hlm), Nat.min_eq_left hlm.le]
    rw [h1, Finset.sum_range_sub (fun l ↦ w ⟨min l m, Nat.lt_succ_of_le (min_le_right _ _)⟩) k]
    have hmin_k : (⟨min k m, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m + 1)) =
        ⟨k, Nat.lt_succ_of_lt hk_lt⟩ := by ext; exact Nat.min_eq_left hk_lt.le
    have hmin_0 : (⟨min 0 m, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m + 1)) = 0 := by
      ext; simp
    rw [hmin_k, hmin_0]
    have hmid : (if hl : k < m then
        (w ⟨k + 1, Nat.succ_lt_succ hl⟩ - w ⟨k, Nat.lt_succ_of_lt hl⟩) *
          max 0 (min 1 (t * m - k)) else 0) =
        (w ⟨k + 1, Nat.succ_lt_succ hk_lt⟩ - w ⟨k, Nat.lt_succ_of_lt hk_lt⟩) * α := by
      simp only [hk_lt, ↓reduceDIte]
      change (w _ - w _) * max 0 (min 1 α) = _
      rw [min_eq_right hα1, max_eq_right hα0]
    have h2 : ∑ l ∈ Finset.Ico (k + 1) m,
        (if hl : l < m then
          (w ⟨l + 1, Nat.succ_lt_succ hl⟩ - w ⟨l, Nat.lt_succ_of_lt hl⟩) *
            max 0 (min 1 (t * m - l)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rcases Finset.mem_Ico.mp hl with ⟨hkl, hlm⟩
      simp only [hlm, ↓reduceDIte]
      have hle0 : t * m - l ≤ 0 := by
        have : ((k + 1 : ℕ) : ℝ) ≤ l := (Nat.cast_le (α := ℝ)).mpr hkl
        push_cast at this; linarith
      rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0, mul_zero]
    rw [hmid, h2, add_zero]
    ring
  rw [heval y, heval z]
  exact add_le_add (mul_le_mul_of_nonneg_left (hyz _) (sub_nonneg.mpr hα1))
    (mul_le_mul_of_nonneg_left (hyz _) hα0)

end Helpers

/-- **Corollary 3 (Copulas with prescribed values along a track)**: for `d ≥ 2`, a track
`F = (F₁, …, F_d)`, and a continuous nondecreasing function `G : [0, 1] → [0, 1]` with `G(0) = 0`
and `G(1) = 1` satisfying `G(t) ≤ F_i(t)` for all `i, t` and
`G(t) - G(s) ≤ ∑_{i=1}^d (F_i(t) - F_i(s))` for all `0 ≤ s ≤ t ≤ 1`, there exists a `d`-copula
`C` such that `C(F₁(t), …, F_d(t)) = G(t)` for all `t ∈ [0, 1]`. -/
theorem exists_copula_eq_on_track {d : ℕ} (hd : 2 ≤ d)
    {F : Fin d → unitInterval → unitInterval} (hF : IsTrack F)
    {G : unitInterval → unitInterval} (hG_cont : Continuous G) (hG_mono : Monotone G)
    (hG0 : G 0 = 0) (hG1 : G 1 = 1)
    (hGF : ∀ (i : Fin d) (t : unitInterval), G t ≤ F i t)
    (hinc : ∀ ⦃s t : unitInterval⦄, s ≤ t →
      (G t : ℝ) - G s ≤ ∑ i : Fin d, ((F i t : ℝ) - F i s)) :
    ∃ C : MultivariateCopula d, ∀ t : unitInterval, C (fun i ↦ F i t) = G t := by
  rcases hF with ⟨hF_cont, hF_mono, hF0, hF1⟩
  have hF_cdf : ∀ i, IsCdf (extendUnitCdf (F i)) :=
    fun i ↦ isCdf_extendUnitCdf (hF_cont i) (hF_mono i) (hF0 i) (hF1 i)
  have hG_cdf : IsCdf (extendUnitCdf G) :=
    isCdf_extendUnitCdf hG_cont hG_mono hG0 hG1
  have hGF_ext : ∀ (i : Fin d) (x : ℝ), extendUnitCdf G x ≤ extendUnitCdf (F i) x :=
    fun i x ↦ Subtype.coe_le_coe.mpr (hGF i (Set.projIcc 0 1 zero_le_one x))
  have hdom : hG_cdf.toStieltjesFunction.measure ≤
      Finset.univ.sum fun i ↦ (hF_cdf i).toStieltjesFunction.measure := by
    refine (measure_le_sum_iff_forall_lt_increment_le hF_cdf hG_cdf).mpr fun x y hxy ↦ ?_
    exact hinc (Set.monotone_projIcc zero_le_one hxy.le)
  obtain ⟨Ω, _, P, _, X, hX_meas, hX_law, hmax_law⟩ :=
    couplings_with_prescribed_maximum hd hF_cdf hG_cdf |>.mpr ⟨hGF_ext, hdom⟩
  have hFi_meas : ∀ i, Measurable (extendUnitCdf (F i)) :=
    fun i ↦ (hF_cdf i).monotone.measurable
  let U : Ω → Fin d → ℝ := fun ω i ↦ extendUnitCdf (F i) (X i ω)
  have hU_meas : Measurable U := measurable_pi_iff.mpr fun i ↦ (hFi_meas i).comp (hX_meas i)
  let π : Measure (Fin d → ℝ) := P.map U
  have hπ_prob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff hU_meas.aemeasurable).mpr inferInstance
  have hπ_mar : ∀ i : Fin d, π.map (fun u ↦ u i) = unitUniformMeasure := by
    intro i
    rw [Measure.map_map (measurable_pi_apply i) hU_meas]
    have hcomp : (fun u : Fin d → ℝ ↦ u i) ∘ U = (extendUnitCdf (F i)) ∘ (X i) := rfl
    rw [hcomp, ← Measure.map_map (hFi_meas i) (hX_meas i), hX_law i]
    exact map_extendUnitCdf_eq_unitUniformMeasure (hF_cont i) (hF_mono i) (hF0 i) (hF1 i)
  have hπ_null : ∀ i : Fin d, NullSingletonClass (π.map (fun u ↦ u i)) := fun i ↦
    ⟨fun x ↦ by rw [hπ_mar i]; exact measure_singleton x⟩
  let C : MultivariateCopula d := multivariateSklarCopula π
  refine ⟨C, fun t ↦ ?_⟩
  have hC_eval : C (fun i ↦ F i t) = P.real {ω | ∀ i, extendUnitCdf (F i) (X i ω) ≤ F i t} := by
    rw [multivariateSklarCopula_apply]
    have hmeas_set : MeasurableSet
        {u : Fin d → ℝ | ∀ i, cdfUnit (π.map (fun y ↦ y i)) (u i) ≤ F i t} := by
      have heq : {u : Fin d → ℝ | ∀ i, cdfUnit (π.map (fun y ↦ y i)) (u i) ≤ F i t} =
          ⋂ i : Fin d, {u : Fin d → ℝ | cdf (π.map (fun y ↦ y i)) (u i) ≤ (F i t : ℝ)} := by
        ext u; simp only [mem_iInter, mem_ofPred_eq]
        exact forall_congr' fun i ↦ by rw [← Subtype.coe_le_coe, coe_cdfUnit]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_le ((monotone_cdf _).measurable.comp (measurable_pi_apply i)) measurable_const
    rw [map_measureReal_apply hU_meas hmeas_set]
    congr 1
    ext ω
    simp only [mem_preimage, mem_ofPred_eq]
    refine forall_congr' fun i ↦ ?_
    rw [← Subtype.coe_le_coe, hπ_mar i, coe_cdfUnit, cdf_eq_real, unitUniformMeasure_def,
      measureReal_restrict_apply measurableSet_Iic]
    have hinter : Set.Iic (U ω i) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (U ω i) := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨hx1, hx0, _⟩ ↦ ⟨hx0, hx1⟩,
        fun ⟨hx0, hx1⟩ ↦ ⟨hx1, hx0, hx1.trans (unitInterval.le_one _)⟩⟩
    have hU0 : (0 : ℝ) ≤ U ω i := unitInterval.nonneg _
    rw [hinter, Real.volume_real_Icc_of_le hU0, sub_zero]
  have hae_coord : ∀ i : Fin d,
      ({ω | X i ω ≤ (t : ℝ)} : Set Ω) =ᵐ[P] {ω | extendUnitCdf (F i) (X i ω) ≤ F i t} := by
    intro i
    let A : Set Ω := {ω | X i ω ≤ (t : ℝ)}
    let B : Set Ω := {ω | extendUnitCdf (F i) (X i ω) ≤ F i t}
    have hsub : A ⊆ B := fun ω hω ↦ by
      calc extendUnitCdf (F i) (X i ω)
          ≤ extendUnitCdf (F i) (t : ℝ) := (hF_cdf i).monotone hω
        _ = F i t := extendUnitCdf_coe (F i) t
    have hA_meas : MeasurableSet A := measurableSet_le (hX_meas i) measurable_const
    have hB_meas : MeasurableSet B :=
      measurableSet_le ((hFi_meas i).comp (hX_meas i)) measurable_const
    have hA_val : P.real A = F i t := by
      have : IsProbabilityMeasure (hF_cdf i).toStieltjesFunction.measure :=
        (hF_cdf i).isProbabilityMeasure_measure
      have hA_pre : A = (X i) ⁻¹' Set.Iic (t : ℝ) := rfl
      rw [hA_pre, ← map_measureReal_apply (hX_meas i) measurableSet_Iic, hX_law i,
        ← cdf_eq_real, (hF_cdf i).cdf_measure, extendUnitCdf_coe]
    have hB_val : P.real B = F i t := by
      have hB_pre : B = U ⁻¹' {u : Fin d → ℝ | u i ≤ (F i t : ℝ)} := rfl
      have hset_i : {u : Fin d → ℝ | u i ≤ (F i t : ℝ)} =
          (fun u : Fin d → ℝ ↦ u i) ⁻¹' Set.Iic (F i t : ℝ) := rfl
      have hset_i_meas : MeasurableSet {u : Fin d → ℝ | u i ≤ (F i t : ℝ)} :=
        measurableSet_Iic.preimage (measurable_pi_apply i)
      rw [hB_pre, ← map_measureReal_apply hU_meas hset_i_meas,
        hset_i, ← map_measureReal_apply (measurable_pi_apply i) measurableSet_Iic, hπ_mar i]
      have hinter : Set.Iic (F i t : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (F i t : ℝ) := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨hx1, hx0, _⟩ ↦ ⟨hx0, hx1⟩,
          fun ⟨hx0, hx1⟩ ↦ ⟨hx1, hx0, hx1.trans (unitInterval.le_one _)⟩⟩
      rw [unitUniformMeasure_def, measureReal_restrict_apply measurableSet_Iic, hinter,
        Real.volume_real_Icc_of_le (unitInterval.nonneg _), sub_zero]
    have hdiff0 : P.real (B \ A) = 0 := by
      rw [measureReal_sdiff hsub hA_meas, hB_val, hA_val, sub_self]
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp ((measureReal_eq_zero_iff).mp hdiff0)]
      with ω hω
    exact ⟨fun hA ↦ hsub hA, fun hB ↦ by_contra fun hnotA ↦ hω ⟨hB, hnotA⟩⟩
  have hae_all : ({ω | ∀ i, X i ω ≤ (t : ℝ)} : Set Ω) =ᵐ[P]
      {ω | ∀ i, extendUnitCdf (F i) (X i ω) ≤ F i t} := by
    have hall : ∀ᵐ ω ∂P, ∀ i : Fin d,
        (ω ∈ ({ω | X i ω ≤ (t : ℝ)} : Set Ω)) ↔
          (ω ∈ ({ω | extendUnitCdf (F i) (X i ω) ≤ F i t} : Set Ω)) :=
      ae_all_iff.mpr fun i ↦ Filter.eventuallyEqSet_iff.mp (hae_coord i)
    filter_upwards [hall] with ω hω
    exact forall_congr' fun i ↦ hω i
  have hmax_set : {ω | ∀ i : Fin d, X i ω ≤ (t : ℝ)} =
      (fun ω ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun i ↦ X i ω) ⁻¹'
        Set.Iic (t : ℝ) := by
    ext ω; simp [Finset.sup'_le_iff]
  have hsup_meas : Measurable (fun ω ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun i ↦ X i ω) := by
    have hsub_meas : ∀ (s : Finset (Fin d)) (hs : s.Nonempty),
        Measurable (fun ω ↦ s.sup' hs fun i ↦ X i ω) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | @insert a s ha ih =>
        intro _
        rcases s.eq_empty_or_nonempty with rfl | hs
        · simpa using hX_meas a
        · have heq : (fun ω ↦ (insert a s).sup' (Finset.insert_nonempty a s) fun i ↦ X i ω) =
              fun ω ↦ max (X a ω) (s.sup' hs fun i ↦ X i ω) := by
            ext ω; exact Finset.sup'_insert hs _
          rw [heq]
          exact (hX_meas a).max (ih hs)
    exact hsub_meas Finset.univ _
  have : IsProbabilityMeasure hG_cdf.toStieltjesFunction.measure :=
    hG_cdf.isProbabilityMeasure_measure
  rw [hC_eval, ← measureReal_congr hae_all, hmax_set,
    ← map_measureReal_apply hsup_meas measurableSet_Iic, hmax_law,
    ← cdf_eq_real, hG_cdf.cdf_measure, extendUnitCdf_coe]

/-- **Section 5 Remark (Finite interpolation by `d`-copulas)**: for `d ≥ 1` (`[NeZero d]`),
an ordered chain `0 = u^(0) ≤ ⋯ ≤ u^(m) = 1` in `[0, 1]^d`, and real values `q_0, …, q_m` with
`q_0 = 0` and `q_m = 1`, there exists a `d`-copula `C` with `C(u^(k)) = q_k` for all `k` if and
only if `q_k ≤ min_i u_i^(k)` for all `k` and
`0 ≤ q_{ℓ+1} - q_ℓ ≤ ∑_{i=1}^d (u_i^(ℓ+1) - u_i^(ℓ))` for all `ℓ`. -/
theorem finite_interpolation_copula_iff {d m : ℕ} [NeZero d]
    (u : Fin (m + 1) → Fin d → unitInterval) (hu0 : u 0 = 0) (hum : u (Fin.last m) = 1)
    (hu_mono : Monotone u) (q : Fin (m + 1) → ℝ) (hq0 : q 0 = 0) (hqm : q (Fin.last m) = 1) :
    (∃ C : MultivariateCopula d, ∀ k : Fin (m + 1), C (u k) = q k) ↔
      ((∀ (k : Fin (m + 1)) (i : Fin d), q k ≤ u k i) ∧
        (∀ l : Fin m, 0 ≤ q l.succ - q l.castSucc ∧
          q l.succ - q l.castSucc ≤
            ∑ i : Fin d, ((u l.succ i : ℝ) - u l.castSucc i))) := by
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    have h01 : (0 : Fin d → unitInterval) = 1 := hu0.symm.trans hum
    have hcoord := congrFun h01 i₀
    exact zero_ne_one (congrArg Subtype.val hcoord)
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨fun k i ↦ ?_, fun l ↦ ⟨?_, ?_⟩⟩
    · rw [← hC k]; exact C.le_apply (u k) i
    · rw [← hC l.succ, ← hC l.castSucc, sub_nonneg]
      exact C.mono (hu_mono (Fin.castSucc_le_succ l))
    · rw [← hC l.succ, ← hC l.castSucc]
      have hlip := (le_abs_self _).trans (C.abs_sub_le (u l.castSucc) (u l.succ))
      refine hlip.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      exact abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr
        (hu_mono (Fin.castSucc_le_succ l) i)))
  · rintro ⟨hqu, hq_inc⟩
    have hq_nonneg : ∀ k : Fin (m + 1), 0 ≤ q k := by
      intro ⟨k, hk⟩
      induction k with
      | zero => exact hq0.ge
      | succ k ih =>
        have hk_lt : k < m := Nat.lt_of_succ_lt_succ hk
        have hstep : 0 ≤ q ⟨k + 1, hk⟩ - q ⟨k, Nat.lt_of_succ_lt hk⟩ := (hq_inc ⟨k, hk_lt⟩).1
        have hih := ih (Nat.lt_of_succ_lt hk)
        linarith
    have hq_le_one : ∀ k : Fin (m + 1), q k ≤ 1 := fun k ↦
      (hqu k i₀).trans (unitInterval.le_one _)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos d)) with hd1 | hd2
    · refine ⟨MultivariateCopula.indep d, fun k ↦ ?_⟩
      have huniv : (Finset.univ : Finset (Fin d)) = {i₀} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext; have := i.isLt; have := i₀.isLt; omega
      have hprod : MultivariateCopula.indep d (u k) = u k i₀ := by
        simp [MultivariateCopula.indep_apply, huniv]
      rw [hprod]
      refine le_antisymm ?_ (hqu k i₀)
      have htele : ∀ g : Fin (m + 1) → ℝ,
          (∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ k.val ≤ l.val),
            (g l.succ - g l.castSucc)) = g (Fin.last m) - g k := by
        intro g
        rw [Finset.sum_filter]
        let term : ℕ → ℝ := fun j ↦
          if hj : j < m then
            if k.val ≤ j then g ⟨j + 1, Nat.succ_lt_succ hj⟩ - g ⟨j, Nat.lt_succ_of_lt hj⟩
            else 0
          else 0
        have hterm : ∀ l : Fin m,
            (if k.val ≤ l.val then g l.succ - g l.castSucc else 0) = term l.val := by
          intro l; simp only [term, l.isLt, ↓reduceDIte]; rfl
        simp_rw [hterm]
        rw [Fin.sum_univ_eq_sum_range term m]
        have hsplit : Finset.range m = Finset.range k.val ∪ Finset.Ico k.val m := by
          ext a; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          have := Nat.le_of_lt_succ k.isLt; omega
        have hdisj : Disjoint (Finset.range k.val) (Finset.Ico k.val m) :=
          Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by
            simp only [Finset.mem_range, Finset.mem_Ico] at ha1 ha2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have h0 : ∑ j ∈ Finset.range k.val, term j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            dsimp only [term]
            split_ifs with h1 h2
            · linarith [Finset.mem_range.mp hj]
            · rfl
            · rfl
        rw [h0, zero_add]
        have h1 : ∑ j ∈ Finset.Ico k.val m, term j =
            ∑ j ∈ Finset.Ico k.val m,
              (g ⟨min (j + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ -
                g ⟨min j m, Nat.lt_succ_of_le (min_le_right _ _)⟩) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rcases Finset.mem_Ico.mp hj with ⟨hkj, hjm⟩
          dsimp only [term]
          simp only [hjm, ↓reduceDIte, hkj, ↓reduceIte]
          congr 2 <;> ext <;>
            simp [Nat.min_eq_left (Nat.succ_le_of_lt hjm), Nat.min_eq_left hjm.le]
        rw [h1, Finset.sum_Ico_sub (fun j ↦ g ⟨min j m,
            Nat.lt_succ_of_le (min_le_right _ _)⟩) (Nat.le_of_lt_succ k.isLt)]
        have hm_idx : (⟨min m m, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m + 1)) =
            Fin.last m := by ext; simp
        have hk_idx : (⟨min k.val m, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m + 1)) = k := by
          ext; exact Nat.min_eq_left (Nat.le_of_lt_succ k.isLt)
        rw [hm_idx, hk_idx]
      have hsum_rem : ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ k.val ≤ l.val),
          (q l.succ - q l.castSucc) ≤
          ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ k.val ≤ l.val),
            ∑ i : Fin d, ((u l.succ i : ℝ) - u l.castSucc i) :=
        Finset.sum_le_sum fun l _ ↦ (hq_inc l).2
      simp_rw [huniv, Finset.sum_singleton] at hsum_rem
      rw [htele q, htele (fun j ↦ (u j i₀ : ℝ)), hqm, hum, Pi.one_apply, Set.Icc.coe_one]
        at hsum_rem
      linarith
    · let f_raw : Fin d → ℝ → ℝ := fun i t ↦ pwLinear m (fun k ↦ (u k i : ℝ)) t
      let g_raw : ℝ → ℝ := pwLinear m q
      have hf_mono : ∀ i, Monotone (f_raw i) := fun i ↦
        monotone_pwLinear m fun l ↦
          sub_nonneg.mpr (Subtype.coe_le_coe.mpr (hu_mono (Fin.castSucc_le_succ l) i))
      have hg_mono : Monotone g_raw := monotone_pwLinear m fun l ↦ (hq_inc l).1
      have hf0 : ∀ i, f_raw i 0 = 0 := fun i ↦ by
        have h := pwLinear_grid m hm (fun k ↦ (u k i : ℝ)) (Nat.zero_le m)
        simpa [f_raw, hu0] using h
      have hf1 : ∀ i, f_raw i 1 = 1 := fun i ↦ by
        have h := pwLinear_grid m hm (fun k ↦ (u k i : ℝ)) le_rfl
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        rw [div_self hm_pos.ne'] at h
        change f_raw i 1 = (u (Fin.last m) i : ℝ) at h
        rw [h, hum, Pi.one_apply, Set.Icc.coe_one]
      have hg0 : g_raw 0 = 0 := by
        have h := pwLinear_grid m hm q (Nat.zero_le m)
        simpa [g_raw, hq0] using h
      have hg1 : g_raw 1 = 1 := by
        have h := pwLinear_grid m hm q le_rfl
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        rw [div_self hm_pos.ne'] at h
        change g_raw 1 = q (Fin.last m) at h
        rw [h, hqm]
      let F : Fin d → unitInterval → unitInterval := fun i t ↦
        ⟨f_raw i t,
          by rw [← hf0 i]; exact hf_mono i t.prop.1,
          by rw [← hf1 i]; exact hf_mono i t.prop.2⟩
      let G : unitInterval → unitInterval := fun t ↦
        ⟨g_raw t,
          by rw [← hg0]; exact hg_mono t.prop.1,
          by rw [← hg1]; exact hg_mono t.prop.2⟩
      have hF_track : IsTrack F :=
        ⟨fun i ↦ Continuous.subtype_mk ((continuous_pwLinear m _).comp continuous_subtype_val) _,
          fun i s t hst ↦ Subtype.coe_le_coe.mpr (hf_mono i hst),
          fun i ↦ Subtype.ext (hf0 i),
          fun i ↦ Subtype.ext (hf1 i)⟩
      have hG_cont : Continuous G :=
        Continuous.subtype_mk ((continuous_pwLinear m _).comp continuous_subtype_val) _
      have hG_mono : Monotone G := fun s t hst ↦ Subtype.coe_le_coe.mpr (hg_mono hst)
      have hG0 : G 0 = 0 := Subtype.ext hg0
      have hG1 : G 1 = 1 := Subtype.ext hg1
      have hGF : ∀ (i : Fin d) (t : unitInterval), G t ≤ F i t := fun i t ↦
        Subtype.coe_le_coe.mpr (pwLinear_le_pwLinear hm (fun k ↦ hqu k i) t.prop.1 t.prop.2)
      have hinc : ∀ ⦃s t : unitInterval⦄, s ≤ t →
          (G t : ℝ) - G s ≤ ∑ i : Fin d, ((F i t : ℝ) - F i s) := by
        intro s t hst
        change g_raw t - g_raw s ≤ ∑ i : Fin d, (f_raw i t - f_raw i s)
        let φ : Fin m → ℝ → ℝ := fun l x ↦ max 0 (min 1 ((x : ℝ) * m - l))
        have hφ_mono : ∀ l : Fin m, Monotone (φ l) := fun l a b hab ↦
          max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right
            (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg m)) _))
        have hdiff_formula : ∀ w : Fin (m + 1) → ℝ,
            pwLinear m w t - pwLinear m w s =
              ∑ l : Fin m, (w l.succ - w l.castSucc) * (φ l t - φ l s) := by
          intro w
          change (w 0 + ∑ l : Fin m, (w l.succ - w l.castSucc) * φ l t) -
            (w 0 + ∑ l : Fin m, (w l.succ - w l.castSucc) * φ l s) = _
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ by dsimp only [φ]; ring
        have hdiff_f : ∀ i : Fin d, f_raw i t - f_raw i s =
            ∑ l : Fin m, ((u l.succ i : ℝ) - u l.castSucc i) * (φ l t - φ l s) :=
          fun i ↦ hdiff_formula (fun k ↦ (u k i : ℝ))
        rw [hdiff_formula q]
        simp_rw [hdiff_f]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hq_inc l).2 (sub_nonneg.mpr (hφ_mono l hst))
      obtain ⟨C, hC⟩ := exists_copula_eq_on_track hd2 hF_track hG_cont hG_mono hG0 hG1 hGF hinc
      refine ⟨C, fun k ↦ ?_⟩
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hk_le : k.val ≤ m := Nat.le_of_lt_succ k.isLt
      let tk : unitInterval := ⟨(k.val : ℝ) / m,
        div_nonneg (Nat.cast_nonneg _) hm_pos.le,
        div_le_one_of_le₀ ((Nat.cast_le (α := ℝ)).mpr hk_le) hm_pos.le⟩
      have hF_tk : (fun i ↦ F i tk) = u k := by
        ext i
        change f_raw i ((k.val : ℝ) / m) = (u k i : ℝ)
        simpa [f_raw] using pwLinear_grid m hm (fun j ↦ (u j i : ℝ)) hk_le
      have hG_tk : (G tk : ℝ) = q k := by
        change g_raw ((k.val : ℝ) / m) = q k
        simpa [g_raw] using pwLinear_grid m hm q hk_le
      rw [← hF_tk, hC tk, hG_tk]

end Papers.arxiv_2610_30642
