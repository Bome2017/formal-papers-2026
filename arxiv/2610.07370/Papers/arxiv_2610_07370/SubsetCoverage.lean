module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roee Gross, Yitzchak Grunbaum, Matteo
   Bertuzzo, Eitan Yaakobi, Alberto Ravagnani, "Optimal Codes for the Coverage Depth Problem and
   the Performance of Random Codes", arXiv:2610.07370 (v1), https://arxiv.org/abs/2610.07370.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2610_07370.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subset Coverage Process, Gruica Spanning Formula, and Partial Coupon Collector

Unifies the subset coverage Markov process on finite `ι` for monotone `P : Finset ι → Prop`:
stopping and residual expected times, closed-form superset sum, Gruica's spanning formula,
distinct-count tail law, conditional expectation given `D_P`, and partial coupon collector.
-/

public section
noncomputable section
namespace Papers.arxiv_2610_07370

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset

section SubsetStoppingTime

/-- Residual subset stopping time from `S`: least `t ≥ 0` with `P (S ∪ prefix)`, or `⊤`. -/
def subsetStoppingTime {ι : Type*} (P : Finset ι → Prop) (S : Finset ι) (J : ℕ → ι) : ℕ∞ :=
  let : DecidableEq ι := Classical.decEq ι
  sInf ((Nat.cast : ℕ → ℕ∞) '' {t : ℕ | P (S ∪ Finset.image J (Finset.range t))})

/-- Definitional unfolding of `subsetStoppingTime`. -/
theorem subsetStoppingTime_def {ι : Type*} [DecidableEq ι] (P : Finset ι → Prop) (S : Finset ι)
    (J : ℕ → ι) : subsetStoppingTime P S J = sInf ((Nat.cast : ℕ → ℕ∞) ''
      {t : ℕ | P (S ∪ Finset.image J (Finset.range t))}) := by
  unfold subsetStoppingTime; dsimp only; convert rfl

/-- If `S` already satisfies `P`, then `subsetStoppingTime P S J = 0`. -/
theorem subsetStoppingTime_eq_zero_of {ι : Type*} {P : Finset ι → Prop} {S : Finset ι}
    (hS : P S) (J : ℕ → ι) : subsetStoppingTime P S J = 0 := by
  classical exact le_antisymm (subsetStoppingTime_def P S J ▸ sInf_le ⟨0, by simpa, rfl⟩) bot_le

/-- If `¬ P S`, then `subsetStoppingTime P S J` is strictly positive. -/
theorem zero_lt_subsetStoppingTime_of {ι : Type*} {P : Finset ι → Prop} {S : Finset ι}
    (hS : ¬ P S) (J : ℕ → ι) : (0 : ℕ∞) < subsetStoppingTime P S J := by
  classical
  refine lt_of_lt_of_le zero_lt_one (subsetStoppingTime_def P S J ▸ le_sInf fun
    | _, ⟨0, ht, rfl⟩ => absurd (by simpa using ht) hS
    | _, ⟨_ + 1, _, rfl⟩ => WithTop.coe_le_coe.mpr (Nat.succ_pos _))

private lemma union_image_headTail_symm {ι : Type*} [DecidableEq ι] (S : Finset ι) (j : ι)
    (J : ℕ → ι) (t : ℕ) :
    S ∪ Finset.image ((headTailEquiv ι).symm (j, J)) (Finset.range (t + 1)) =
      insert j S ∪ Finset.image J (Finset.range t) := by
  ext x; simp only [mem_union, mem_image, mem_range, mem_insert]; constructor
  · rintro (hx | ⟨_ | k, hn, rfl⟩)
    exacts [Or.inl (Or.inr hx), Or.inl (Or.inl (by simp)),
      Or.inr ⟨k, Nat.lt_of_succ_lt_succ hn, by simp⟩]
  · rintro ((rfl | hx) | ⟨k, hk, rfl⟩)
    exacts [Or.inr ⟨0, Nat.succ_pos t, by simp⟩, Or.inl hx,
      Or.inr ⟨k + 1, Nat.succ_lt_succ hk, by simp⟩]

/-- One-step Markov recursion for `subsetStoppingTime` starting from `S` with `¬ P S`. -/
theorem subsetStoppingTime_cons {ι : Type*} [DecidableEq ι] {P : Finset ι → Prop} {S : Finset ι}
    (hS : ¬ P S) (j : ι) (J : ℕ → ι) :
    subsetStoppingTime P S ((headTailEquiv ι).symm (j, J)) =
      1 + subsetStoppingTime P (insert j S) J := by
  rw [subsetStoppingTime_def, subsetStoppingTime_def]; refine le_antisymm ?_ (le_sInf ?_)
  · rw [ENat.add_sInf]; refine le_iInf₂ ?_; rintro _ ⟨t, ht, rfl⟩
    exact le_trans (sInf_le ⟨t + 1, show P _
      from (union_image_headTail_symm S j J t).symm ▸ ht, rfl⟩) (by simp [add_comm])
  · rintro _ ⟨_ | t, ht, rfl⟩; · exact absurd (by simpa using ht) hS
    rw [Nat.add_comm t 1, Nat.cast_add, Nat.cast_one]
    exact add_le_add le_rfl
      (sInf_le ⟨t, show P _ from union_image_headTail_symm S j J t ▸ ht, rfl⟩)

/-- Positive-time variant of `subsetStoppingTime`: least `t ≥ 1` whose prefix satisfies `P`. -/
def subsetStoppingTime_one {ι : Type*} (P : Finset ι → Prop) (J : ℕ → ι) : ℕ∞ :=
  let : DecidableEq ι := Classical.decEq ι
  sInf ((Nat.cast : ℕ → ℕ∞) '' {t : ℕ | 1 ≤ t ∧ P (Finset.image J (Finset.range t))})

/-- Definitional unfolding of `subsetStoppingTime_one`. -/
theorem subsetStoppingTime_one_def {ι : Type*} [DecidableEq ι] (P : Finset ι → Prop) (J : ℕ → ι) :
    subsetStoppingTime_one P J = sInf ((Nat.cast : ℕ → ℕ∞) ''
      {t : ℕ | 1 ≤ t ∧ P (Finset.image J (Finset.range t))}) := by
  unfold subsetStoppingTime_one; dsimp only; convert rfl

/-- Every `subsetStoppingTime_one` value is at least `1`. -/
theorem one_le_subsetStoppingTime_one {ι : Type*} (P : Finset ι → Prop) (J : ℕ → ι) :
    1 ≤ subsetStoppingTime_one P J := by
  classical
  exact subsetStoppingTime_one_def P J ▸
    le_sInf fun _ ⟨_, ⟨ht, _⟩, h⟩ ↦ h ▸ WithTop.coe_le_coe.mpr ht

/-- When `¬ P ∅`, `subsetStoppingTime_one` agrees with `subsetStoppingTime P ∅`. -/
theorem subsetStoppingTime_one_eq_subsetStoppingTime {ι : Type*} {P : Finset ι → Prop}
    (h0 : ¬ P ∅) (J : ℕ → ι) :
    subsetStoppingTime_one P J = subsetStoppingTime P ∅ J := by
  classical
  rw [subsetStoppingTime_one_def, subsetStoppingTime_def]; congr 2; ext t
  simp only [Set.mem_ofPred_eq, empty_union]; refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rcases t with _ | t <;> [exact absurd (by simpa using h) h0; exact Nat.succ_pos t]

/-- Coverage stopping time of column draws from `G` equals `subsetStoppingTime_one`. -/
theorem coverageStoppingTime_col_eq_subsetStoppingTime_one {F ρ ι : Type*} [Field F]
    (G : Matrix ρ ι F) (J : ℕ → ι) :
    coverageStoppingTime F (G.col ∘ J) =
      subsetStoppingTime_one (fun S ↦ Submodule.span F (G.col '' (S : Set ι)) = ⊤) J := by
  classical
  rw [coverageStoppingTime_def, subsetStoppingTime_one_def]; congr 2; ext t
  simp only [Set.mem_ofPred_eq]
  rw [show Set.range (fun i : Fin t ↦ (G.col ∘ J) i) =
      G.col '' ((Finset.image J (Finset.range t) : Finset ι) : Set ι) by
    ext x; simp only [Set.mem_range, Function.comp_apply, Set.mem_image, Finset.mem_coe,
      Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨J i, ⟨i, i.2, rfl⟩, hi⟩, fun ⟨_, ⟨k, hk, rfl⟩, hx⟩ ↦ ⟨⟨k, hk⟩, hx⟩⟩]

end SubsetStoppingTime

section MeasureAndExpectedTime

private lemma measurable_headTail_to {ι : Type*} [MeasurableSpace ι] :
    Measurable (headTailEquiv ι) := by
  rw [show ⇑(headTailEquiv ι) = fun ω ↦ (ω 0, fun n ↦ ω (n + 1)) from funext headTailEquiv_apply]
  exact (measurable_pi_apply 0).prodMk (Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1))

private lemma measurable_headTail_symm' {ι : Type*} [MeasurableSpace ι] :
    Measurable (headTailEquiv ι).symm := Measurable.of_eval fun
  | 0 => by rw [show (fun p : ι × (ℕ → ι) ↦ (headTailEquiv ι).symm p 0) = Prod.fst from
      funext fun p ↦ headTailEquiv_symm_zero p.1 p.2]; exact measurable_fst
  | k + 1 => by
    rw [show (fun p : ι × (ℕ → ι) ↦ (headTailEquiv ι).symm p (k + 1)) =
      (fun ω ↦ ω k) ∘ Prod.snd from funext fun p ↦ headTailEquiv_symm_succ p.1 p.2 k]
    exact (measurable_pi_apply k).comp measurable_snd

private lemma lintegral_headTail_uniform {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : (ℕ → ι) → ℝ≥0∞) (hf : let : MeasurableSpace ι := ⊤; Measurable f) :
    (let : MeasurableSpace ι := ⊤
    ∫⁻ J, f J ∂(Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype ι).toMeasure)) =
      (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ j : ι, (let : MeasurableSpace ι := ⊤
        ∫⁻ J, f ((headTailEquiv ι).symm (j, J))
          ∂(Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype ι).toMeasure)) := by
  let : MeasurableSpace ι := ⊤; let : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  dsimp only at hf ⊢
  set P : PMF ι := PMF.uniformFintype ι; set μ := Measure.infinitePi fun _ : ℕ ↦ P.toMeasure
  have h1 : ∫⁻ J, f J ∂μ = ∫⁻ J, (f ∘ (headTailEquiv ι).symm) (headTailEquiv ι J) ∂μ :=
    lintegral_congr fun J ↦ congrArg f ((headTailEquiv ι).symm_apply_apply J).symm
  rw [h1, ← lintegral_map (hf.comp measurable_headTail_symm') measurable_headTail_to,
    (measurePreserving_headTail P).map_eq, lintegral_prod _
      (hf.comp measurable_headTail_symm').aemeasurable, lintegral_fintype]
  simp only [P, Function.comp_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply]
  rw [← sum_mul, mul_comm]

private lemma measure_headTail_uniform {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Set (ℕ → ι)) (hA : let : MeasurableSpace ι := ⊤; MeasurableSet A) :
    (let : MeasurableSpace ι := ⊤
    (Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype ι).toMeasure) A) =
      (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ j : ι, (let : MeasurableSpace ι := ⊤
        (Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype ι).toMeasure)
          {J | (headTailEquiv ι).symm (j, J) ∈ A}) := by
  let : MeasurableSpace ι := ⊤; dsimp only at hA ⊢
  have hL := lintegral_headTail_uniform (A.indicator 1) (measurable_const.indicator hA)
  dsimp only at hL; rw [← lintegral_indicator_one hA, hL]; congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  have hpre : MeasurableSet {J : ℕ → ι | (headTailEquiv ι).symm (j, J) ∈ A} :=
    (measurable_headTail_symm'.comp (measurable_const.prodMk measurable_id)) hA
  rw [← lintegral_indicator_one hpre]; exact lintegral_congr fun J ↦ rfl

/-- Expected waiting time `E[T_P(S)]` under i.i.d. uniform sampling on `ι`. -/
def subsetExpectedTime {ι : Type*} [Fintype ι] [Nonempty ι] (P : Finset ι → Prop)
    (S : Finset ι) : ℝ :=
  (let : MeasurableSpace ι := ⊤; ∫⁻ J, (subsetStoppingTime P S J).toENNReal
    ∂(Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype ι).toMeasure)).toReal

/-- Definitional unfolding of `subsetExpectedTime`. -/
theorem subsetExpectedTime_def {ι : Type*} [Fintype ι] [Nonempty ι] (P : Finset ι → Prop)
    (S : Finset ι) : subsetExpectedTime P S = (let : MeasurableSpace ι := ⊤;
      ∫⁻ J, (subsetStoppingTime P S J).toENNReal ∂(Measure.infinitePi fun _ : ℕ ↦
        (PMF.uniformFintype ι).toMeasure)).toReal := by unfold subsetExpectedTime; rfl

/-- `subsetExpectedTime` is nonnegative. -/
theorem subsetExpectedTime_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (P : Finset ι → Prop)
    (S : Finset ι) : 0 ≤ subsetExpectedTime P S := by
  rw [subsetExpectedTime_def]; exact ENNReal.toReal_nonneg

/-- If `P S` holds, then `subsetExpectedTime P S = 0`. -/
theorem subsetExpectedTime_eq_zero_of {ι : Type*} [Fintype ι] [Nonempty ι] {P : Finset ι → Prop}
    {S : Finset ι} (hS : P S) : subsetExpectedTime P S = 0 := by
  rw [subsetExpectedTime_def]; simp [subsetStoppingTime_eq_zero_of hS]

/-- For finite `ι`, `{J | (t : ℕ∞) < subsetStoppingTime P S J}` is measurable. -/
theorem measurableSet_lt_subsetStoppingTime {ι : Type*} [Finite ι] (P : Finset ι → Prop)
    (S : Finset ι) (t : ℕ) :
    let : MeasurableSpace ι := ⊤
    MeasurableSet {J : ℕ → ι | (t : ℕ∞) < subsetStoppingTime P S J} := by
  classical
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩; dsimp only
  let B : Set (Fin t → ι) := {v | ∀ s : Fin (t + 1),
    ¬ P (S ∪ Finset.image v (Finset.univ.filter fun i : Fin t ↦ (i : ℕ) < s))}
  suffices h : {J : ℕ → ι | (t : ℕ∞) < subsetStoppingTime P S J} =
      (fun J (i : Fin t) ↦ J i) ⁻¹' B from
    h ▸ (Measurable.of_eval fun i : Fin t ↦ measurable_pi_apply i.1)
      (Set.toFinite B).measurableSet
  ext J; simp only [Set.mem_ofPred_eq, Set.mem_preimage, B]
  have himg (s : ℕ) (hst : s ≤ t) : Finset.image J (Finset.range s) =
      Finset.image (fun i : Fin t ↦ J i) (Finset.univ.filter fun i : Fin t ↦ (i : ℕ) < s) := by
    ext x; simp only [mem_image, mem_range, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, lt_of_lt_of_le hk hst⟩, hk, h⟩, fun ⟨i, h⟩ ↦ ⟨i, h⟩⟩
  rw [subsetStoppingTime_def]; refine ⟨fun hlt s hs ↦ ?_, fun hall ↦ ?_⟩
  · exact (not_le.mpr (lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp s.2)) hlt))
      (sInf_le ⟨s.1, show P (S ∪ Finset.image J (Finset.range s.1)) from
        (himg s.1 (Nat.lt_succ_iff.mp s.2)).symm ▸ hs, rfl⟩)
  · refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr t.lt_succ_self) (le_sInf fun _ ⟨s, hs, h⟩ ↦ ?_)
    subst h; refine WithTop.coe_le_coe.mpr ?_; by_contra! hst
    exact hall ⟨s, Nat.lt_succ_of_le (Nat.le_of_lt_succ hst)⟩
      (himg s (Nat.le_of_lt_succ hst) ▸ hs)

/-- For finite `ι`, `subsetStoppingTime P S` is measurable. -/
theorem measurable_subsetStoppingTime {ι : Type*} [Finite ι] (P : Finset ι → Prop)
    (S : Finset ι) :
    let : MeasurableSpace ι := ⊤; Measurable (subsetStoppingTime P S) := by
  let : MeasurableSpace ι := ⊤; dsimp only
  have hlt := measurableSet_lt_subsetStoppingTime P S
  refine measurable_to_countable' fun x ↦ ?_; rcases eq_or_ne x ⊤ with rfl | hx
  · convert MeasurableSet.iInter hlt using 1
    ext J; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h t ↦ h.symm ▸ WithTop.coe_lt_top t, fun hall ↦ by_contra fun hne ↦
      let ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne; absurd (hm ▸ hall m) (lt_irrefl _)⟩
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hx; rcases n with _ | m
  · convert (hlt 0).compl using 1; ext J; simp
  convert (hlt m).diff (hlt (m + 1)) using 1
  ext J; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
    not_lt]; cases subsetStoppingTime P S J
  · exact iff_of_false WithTop.top_ne_coe fun h ↦ WithTop.top_ne_coe (top_unique h.2).symm
  · simp only [Nat.cast_inj, Nat.cast_lt, Nat.cast_le]; omega

/-- For finite `ι`, `fun J ↦ (subsetStoppingTime P S J).toENNReal` is measurable. -/
theorem measurable_toENNReal_subsetStoppingTime {ι : Type*} [Finite ι] (P : Finset ι → Prop)
    (S : Finset ι) :
    let : MeasurableSpace ι := ⊤
    Measurable (fun J : ℕ → ι ↦ (subsetStoppingTime P S J).toENNReal) :=
  let : MeasurableSpace ι := ⊤; Measurable.of_discrete.comp (measurable_subsetStoppingTime P S)

private lemma meas_lt_subsetStoppingTime_succ {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {P : Finset ι → Prop} {S : Finset ι} (hS : ¬ P S) (t : ℕ) :
    (let : MeasurableSpace ι := ⊤
    (Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype ι).toMeasure)
      {J : ℕ → ι | ((t + 1 : ℕ) : ℕ∞) < subsetStoppingTime P S J}) =
      (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ j : ι, (let : MeasurableSpace ι := ⊤
        (Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype ι).toMeasure)
          {J : ℕ → ι | (t : ℕ∞) < subsetStoppingTime P (insert j S) J}) := by
  let : MeasurableSpace ι := ⊤; dsimp only
  rw [measure_headTail_uniform _ (measurableSet_lt_subsetStoppingTime P S (t + 1))]
  congr 1; refine sum_congr rfl fun j _ ↦ congrArg _ ?_
  ext J; simp only [Set.mem_ofPred_eq, subsetStoppingTime_cons hS, Nat.cast_add, Nat.cast_one]
  rw [add_comm (1 : ℕ∞), ENat.add_lt_add_iff_right ENat.one_ne_top]

/-- When `P Finset.univ` holds, `subsetStoppingTime P S` has finite `ENNReal` integral. -/
theorem lintegral_subsetStoppingTime_ne_top {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Finset ι → Prop} (huniv : P Finset.univ) (S : Finset ι) :
    (let : MeasurableSpace ι := ⊤; ∫⁻ J, (subsetStoppingTime P S J).toENNReal
      ∂(Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype ι).toMeasure)) ≠ ⊤ := by
  classical
  let : MeasurableSpace ι := ⊤; dsimp only; let n := Fintype.card ι
  set μ := Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype ι).toMeasure
  let ev (M : Finset ι) (t : ℕ) := {J : ℕ → ι | (t : ℕ∞) < subsetStoppingTime P M J}
  let L (M : Finset ι) := ∫⁻ J, (subsetStoppingTime P M J).toENNReal ∂μ
  suffices h : ∀ d : ℕ, ∀ U : Finset ι, n - U.card = d → L U ≠ ⊤ from h (n - S.card) S rfl
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
  intro U hd; by_cases hU : P U; · simp [L, subsetStoppingTime_eq_zero_of hU]
  have hUcard : U.card < n := (Finset.card_lt_iff_ne_univ U).mpr fun h ↦ hU (h ▸ huniv)
  have hih (j) (hj : j ∉ U) : L (insert j U) ≠ ⊤ :=
    have := card_insert_of_notMem hj; ih _ (by omega) _ rfl
  let out := (Finset.univ : Finset ι) \ U; let pU : ℝ := (U.card : ℝ) / (n : ℝ)
  let A (M : Finset ι) (t : ℕ) := (μ (ev M t)).toReal
  let F (M : Finset ι) (N : ℕ) := ∑ t ∈ range N, A M t
  have hA_succ (t) : A U (t + 1) = pU * A U t + ∑ j ∈ out, (n : ℝ)⁻¹ * A (insert j U) t := by
    dsimp [A, pU]; rw [meas_lt_subsetStoppingTime_succ hU t, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _,
      ← sum_add_sum_compl U (fun j ↦ (μ (ev (insert j U) t)).toReal), mul_add,
      sum_congr rfl fun j hj ↦ by rw [insert_eq_of_mem hj]]
    simp only [sum_const, nsmul_eq_mul, Finset.compl_eq_univ_sdiff, mul_sum]; dsimp [out, n]; ring
  have hF_step (N) : F U (N + 1) = 1 + pU * F U N + ∑ j ∈ out, (n : ℝ)⁻¹ * F (insert j U) N := by
    have h0 : A U 0 = 1 := by simp [A, show ev U 0 = Set.univ from
      Set.eq_univ_iff_forall.mpr (zero_lt_subsetStoppingTime_of hU)]
    dsimp [F]; rw [sum_range_succ', h0]; simp_rw [hA_succ, sum_add_distrib]
    rw [← mul_sum, sum_comm]; simp_rw [← mul_sum]; ring
  have hF_le (j) (hj : j ∉ U) (N) : F (insert j U) N ≤ (L (insert j U)).toReal := by
    dsimp only [F, A]; rw [← ENNReal.toReal_sum fun t _ ↦ measure_ne_top μ _]
    exact ENNReal.toReal_mono (hih j hj) ((sum_le_tsum (range N)).trans_eq
      (lintegral_eq_tsum_meas_lt μ _ (measurableSet_lt_subsetStoppingTime P (insert j U))).symm)
  let C := (1 - pU)⁻¹ * (1 + ∑ j ∈ out, (n : ℝ)⁻¹ * (L (insert j U)).toReal)
  have hF_bdd (N : ℕ) : F U N ≤ C := by
    have hpU : pU < 1 := (div_lt_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
      (Nat.cast_lt.mpr hUcard)
    have h2 : F U N ≤ F U (N + 1) := by
      dsimp [F]; rw [sum_range_succ]; exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    have h3 : ∑ j ∈ out, (n : ℝ)⁻¹ * F (insert j U) N ≤
        ∑ j ∈ out, (n : ℝ)⁻¹ * (L (insert j U)).toReal := sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (hF_le j (mem_sdiff.mp hj).2 N) (by positivity)
    dsimp only [C]; rw [le_inv_mul_iff₀ (sub_pos.mpr hpU)]
    linarith [hF_step N, sub_mul 1 pU (F U N)]
  dsimp only [L]; rw [lintegral_eq_tsum_meas_lt μ _ (measurableSet_lt_subsetStoppingTime P U),
    ENNReal.tsum_eq_iSup_nat]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (iSup_le fun N ↦ ?_)
  rw [← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr fun t _ ↦ measure_ne_top μ _),
    ENNReal.toReal_sum fun t _ ↦ measure_ne_top μ _]; exact ENNReal.ofReal_le_ofReal (hF_bdd N)

private lemma ae_subsetStoppingTime_ne_top {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Finset ι → Prop} (huniv : P Finset.univ) (S : Finset ι) :
    (let : MeasurableSpace ι := ⊤
    ∀ᵐ J ∂(Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype ι).toMeasure),
      subsetStoppingTime P S J ≠ ⊤) := by
  let : MeasurableSpace ι := ⊤; dsimp only
  filter_upwards [ae_lt_top (measurable_toENNReal_subsetStoppingTime P S)
    (lintegral_subsetStoppingTime_ne_top huniv S)] with J hJ htop
  rw [htop, ENat.toENNReal_top] at hJ; exact lt_irrefl ⊤ hJ

private lemma subsetStoppingTime_spec {ι : Type*} [DecidableEq ι] {P : Finset ι → Prop}
    {S : Finset ι} {J : ℕ → ι} {m : ℕ} (hm : subsetStoppingTime P S J = (m : ℕ∞)) :
    P (S ∪ Finset.image J (Finset.range m)) ∧
      ∀ k < m, ¬ P (S ∪ Finset.image J (Finset.range k)) := by
  classical
  have hex : ∃ t : ℕ, P (S ∪ Finset.image J (Finset.range t)) := by_contra fun hne ↦ by
    have htop := subsetStoppingTime_def P S J ▸ hm
    rw [show ((Nat.cast : ℕ → ℕ∞) '' {t : ℕ | P (S ∪ Finset.image J (Finset.range t))}) = ∅ by
      ext x; exact ⟨fun ⟨t, ht, _⟩ ↦ hne ⟨t, ht⟩, False.elim⟩, sInf_empty] at htop
    exact WithTop.top_ne_coe htop
  have hle1 : subsetStoppingTime P S J ≤ (Nat.find hex : ℕ∞) :=
    subsetStoppingTime_def P S J ▸ sInf_le ⟨Nat.find hex, Nat.find_spec hex, rfl⟩
  have hle2 : (Nat.find hex : ℕ∞) ≤ subsetStoppingTime P S J := subsetStoppingTime_def P S J ▸
    le_sInf fun _ ⟨t, ht, h⟩ ↦ h ▸ WithTop.coe_le_coe.mpr (Nat.find_min' hex ht)
  have hnat : m = Nat.find hex := WithTop.coe_injective (hm.symm.trans (le_antisymm hle1 hle2))
  exact ⟨hnat ▸ Nat.find_spec hex, fun k hk ↦ Nat.find_min hex (hnat ▸ hk)⟩

/-- Coverage depth of uniform columns of `G` equals `subsetExpectedTime` from `∅`. -/
theorem coverageDepth_map_col_eq_subsetExpectedTime {F ρ ι : Type*} [Field F] [Fintype ι]
    [Nonempty ι] [Nontrivial (ρ → F)] (G : Matrix ρ ι F) :
    coverageDepth F ((PMF.uniformFintype ι).map G.col) =
      subsetExpectedTime (fun S : Finset ι ↦ Submodule.span F (G.col '' (S : Set ι)) = ⊤) ∅ := by
  classical
  let : MeasurableSpace ι := ⊤; let : MeasurableSpace (ρ → F) := ⊤
  let : MeasurableSingletonClass (ρ → F) := ⟨fun _ ↦ trivial⟩
  set P : PMF ι := PMF.uniformFintype ι; set μ := Measure.infinitePi fun _ : ℕ ↦ P.toMeasure
  let φ : (ℕ → ι) → (ℕ → (ρ → F)) := fun J ↦ G.col ∘ J
  have hg : Measurable G.col := fun _ _ ↦ trivial
  have hφ : Measurable φ := Measurable.of_eval fun n ↦ hg.comp (measurable_pi_apply n)
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ (P.map G.col).toMeasure) = μ.map φ := by
    simp_rw [(PMF.toMeasure_map G.col P hg).symm]
    exact (Measure.infinitePi_map_pi (fun _ : ℕ ↦ P.toMeasure) fun _ ↦ hg).symm
  let S₀ : Set (ℕ → (ρ → F)) := Set.pi Set.univ fun _ : ℕ ↦ Set.range G.col
  have hS₀ : MeasurableSet S₀ := MeasurableSet.univ_pi fun _ ↦ trivial
  have hS₀c : (μ.map φ) S₀ᶜ = 0 := by
    rw [Measure.map_apply hφ hS₀.compl]; simp [show φ ⁻¹' S₀ᶜ = ∅ from by ext J; simp [S₀, φ]]
  let A (t : ℕ) : Set (ℕ → (ρ → F)) := S₀ ∩ {ω | (t : ℕ∞) < coverageStoppingTime F ω}
  have hA (t : ℕ) : MeasurableSet (A t) := by
    let B : Set (Fin t → (ρ → F)) :=
      {v | (∀ i, v i ∈ Set.range G.col) ∧ Submodule.span F (Set.range v) ≠ ⊤}
    have hB : B.Finite := (Set.Finite.pi' fun _ : Fin t ↦ Set.finite_range G.col).subset
      fun _ hv i ↦ hv.1 i
    rw [show A t = S₀ ∩ (fun ω (i : Fin t) ↦ ω i) ⁻¹' B by
      ext ω; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, B,
        coverageStoppingTime_eq_subspaceStoppingTime_bot, subspaceStoppingTime_def]
      refine ⟨fun ⟨hω, hlt⟩ ↦ ⟨hω, fun i ↦ hω i trivial, fun hsp ↦ (not_le.mpr hlt)
        (sInf_le ⟨t, by simpa using hsp, rfl⟩)⟩, fun ⟨hω, _, hne⟩ ↦ ⟨hω, ?_⟩⟩
      refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr t.lt_succ_self)
        (le_sInf fun _ ⟨s, hs, h⟩ ↦ h ▸ WithTop.coe_le_coe.mpr ?_)
      by_contra! hsm; apply hne; dsimp only [Set.mem_ofPred_eq] at hs; rw [bot_sup_eq] at hs
      refine top_unique (hs ▸ Submodule.span_mono ?_)
      rintro _ ⟨i, rfl⟩; exact ⟨Fin.castLE (Nat.le_of_lt_succ hsm) i, rfl⟩]
    exact hS₀.inter ((Measurable.of_eval fun i : Fin t ↦ measurable_pi_apply i.1)
      hB.measurableSet)
  let g : (ℕ → (ρ → F)) → ℝ≥0∞ := fun ω ↦ ⨆ N : ℕ, ∑ t ∈ range N, (A t).indicator 1 ω
  have hg_meas : Measurable g :=
    Measurable.iSup fun N ↦ Finset.measurable_sum _ fun t _ ↦ measurable_const.indicator (hA t)
  have hg_ae : (fun ω ↦ (coverageStoppingTime F ω).toENNReal) =ᵐ[μ.map φ] g := by
    refine ae_iff.mpr (measure_mono_null (fun ω hω ↦ by_contra fun hmem ↦ hω ?_) hS₀c)
    dsimp [g]; rw [enat_toENNReal_eq_tsum_lt, ENNReal.tsum_eq_iSup_nat]; congr 1; ext N
    exact sum_congr rfl fun t _ ↦ by
      by_cases ht : (t : ℕ∞) < coverageStoppingTime F ω <;> simp [A, not_not.mp hmem, ht]
  rw [coverageDepth_def, subsetExpectedTime_def]; dsimp only
  rw [hmap, lintegral_map' (hg_meas.aemeasurable.congr hg_ae.symm) hφ.aemeasurable]; congr 1
  refine lintegral_congr fun J ↦ ?_
  rw [show φ J = G.col ∘ J from rfl, coverageStoppingTime_col_eq_subsetStoppingTime_one G J,
    subsetStoppingTime_one_eq_subsetStoppingTime (by simp) J]

end MeasureAndExpectedTime

section MarkovAndClosedForm

private lemma sum_insert_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Finset ι) (f : Finset ι → ℝ) :
    ∑ j : ι, f (insert j U) = (U.card : ℝ) * f U + ∑ j ∈ Finset.univ \ U, f (insert j U) := by
  rw [← sum_add_sum_compl U (fun j ↦ f (insert j U))]; congr 1
  rw [sum_congr rfl fun j hj ↦ by rw [insert_eq_of_mem hj]]; simp

/-- One-step Markov recurrence for `subsetExpectedTime` from `S` with `¬ P S`. -/
theorem subsetExpectedTime_recurrence {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {P : Finset ι → Prop} (huniv : P Finset.univ) {S : Finset ι} (hS : ¬ P S) :
    subsetExpectedTime P S = (Fintype.card ι : ℝ) / ((Fintype.card ι - S.card : ℕ) : ℝ) +
      ((Fintype.card ι - S.card : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ Finset.univ \ S, subsetExpectedTime P (insert j S) := by
  let : MeasurableSpace ι := ⊤; let n := Fintype.card ι
  set μ := Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype ι).toMeasure
  have hne (U : Finset ι) : ∫⁻ J, (subsetStoppingTime P U J).toENNReal ∂μ ≠ ⊤ :=
    lintegral_subsetStoppingTime_ne_top huniv U
  have hrec : ∫⁻ J, (subsetStoppingTime P S J).toENNReal ∂μ = (n : ℝ≥0∞)⁻¹ *
      ∑ j : ι, (1 + ∫⁻ J, (subsetStoppingTime P (insert j S) J).toENNReal ∂μ) := by
    rw [lintegral_headTail_uniform _ (measurable_toENNReal_subsetStoppingTime P S)]
    refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
    have hcons : (fun J ↦ (subsetStoppingTime P S ((headTailEquiv ι).symm (j, J))).toENNReal) =
        fun J ↦ 1 + (subsetStoppingTime P (insert j S) J).toENNReal := by
      ext J; rw [subsetStoppingTime_cons hS]
      cases subsetStoppingTime P (insert j S) J <;> simp [ENat.toENNReal_add]
    rw [hcons, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  have hreal := congrArg ENNReal.toReal hrec
  rw [← subsetExpectedTime_def, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hne _⟩] at hreal
  have hterm (j : ι) : (1 + ∫⁻ J, (subsetStoppingTime P (insert j S) J).toENNReal ∂μ).toReal =
      1 + subsetExpectedTime P (insert j S) := by
    rw [ENNReal.toReal_add ENNReal.one_ne_top (hne _), ENNReal.toReal_one]
    rw [← subsetExpectedTime_def]
  simp_rw [hterm, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    sum_insert_split] at hreal
  have hScard : S.card < n := (Finset.card_lt_iff_ne_univ S).mpr fun h ↦ hS (h ▸ huniv)
  dsimp only [n] at hreal hScard ⊢
  field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero,
    Nat.cast_ne_zero.mpr (by omega : Fintype.card ι - S.card ≠ 0)] at hreal ⊢
  rw [Nat.cast_sub hScard.le]; linarith

private lemma mul_choose_sub_self_real (n s : ℕ) (hs : s < n) :
    (n : ℝ) * (((n - 1).choose s : ℕ) : ℝ) = ((n - s : ℕ) : ℝ) * (n.choose s : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have h2 := Nat.add_one_mul_choose_eq m (m - s)
  rw [show (m - s) + 1 = m + 1 - s by omega, Nat.choose_symm (by omega : s ≤ m),
    Nat.choose_symm (by omega : s ≤ m + 1)] at h2
  exact_mod_cast show (m + 1) * m.choose s = (m + 1 - s) * (m + 1).choose s by linarith

private lemma mul_choose_pred_real (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (m : ℝ) * (((m - 1).choose (r - 1) : ℕ) : ℝ) = (r : ℝ) * (m.choose r : ℝ) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm; obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact_mod_cast show (m' + 1) * m'.choose r' = (r' + 1) * (m' + 1).choose (r' + 1) by
    simpa [mul_comm] using Nat.add_one_mul_choose_eq m' r'

private lemma sum_sdiff_insert_filter {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Finset ι)
    (Q : Finset ι → Prop) [DecidablePred Q] (f : Finset ι → ℝ) :
    ∑ j ∈ Finset.univ \ U, ∑ T ∈ Finset.univ.filter (fun T ↦ insert j U ⊆ T ∧ Q T), f T =
      ∑ T ∈ Finset.univ.filter (fun T ↦ U ⊆ T ∧ Q T), ((T \ U).card : ℝ) * f T := by
  simp_rw [sum_filter]; rw [sum_comm]; refine sum_congr rfl fun T _ ↦ ?_
  by_cases hTU : U ⊆ T ∧ Q T
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hTU h, ← sum_filter, show
      (Finset.univ \ U).filter (fun j ↦ insert j U ⊆ T ∧ Q T) = T \ U by
        ext j; simp only [mem_filter, mem_sdiff, mem_univ, true_and, hTU.2, and_true,
          insert_subset_iff]
        exact ⟨fun ⟨hjU, hjT, _⟩ ↦ ⟨hjT, hjU⟩, fun ⟨hjT, hjU⟩ ↦ ⟨hjU, hjT, hTU.1⟩⟩,
      sum_const, nsmul_eq_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTU]
    exact sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun ⟨hjT, hQT⟩ ↦
      absurd ⟨(subset_insert j U).trans hjT, hQT⟩ hTU

/-- Closed-form expression for `subsetExpectedTime P S` as a sum over non-satisfying supersets. -/
theorem subsetExpectedTime_eq_sum {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {P : Finset ι → Prop} [DecidablePred P] (huniv : P Finset.univ)
    (hmono : ∀ ⦃A B : Finset ι⦄, A ⊆ B → P A → P B) (S : Finset ι) :
    subsetExpectedTime P S =
      ∑ T ∈ Finset.univ.filter (fun T ↦ S ⊆ T ∧ ¬ P T),
        (Fintype.card ι : ℝ) / (((Fintype.card ι - T.card : ℕ) : ℝ) *
          (((Fintype.card ι - S.card).choose (T.card - S.card) : ℕ) : ℝ)) := by
  let n := Fintype.card ι
  suffices h : ∀ d : ℕ, ∀ U : Finset ι, n - U.card = d → subsetExpectedTime P U =
      ∑ T ∈ Finset.univ.filter (fun T ↦ U ⊆ T ∧ ¬ P T), (n : ℝ) / (((n - T.card : ℕ) : ℝ) *
        (((n - U.card).choose (T.card - U.card) : ℕ) : ℝ)) from h (n - S.card) S rfl
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
  intro U hd; by_cases hU : P U
  · rw [subsetExpectedTime_eq_zero_of hU, Finset.filter_eq_empty_iff.mpr
      fun T _ ⟨hUT, hPT⟩ ↦ hPT (hmono hUT hU), sum_empty]
  have hUcard : U.card < n := (Finset.card_lt_iff_ne_univ U).mpr fun h ↦ hU (h ▸ huniv)
  rw [subsetExpectedTime_recurrence huniv hU]
  let f (T : Finset ι) : ℝ := (n : ℝ) / (((n - T.card : ℕ) : ℝ) *
    (((n - (U.card + 1)).choose (T.card - (U.card + 1)) : ℕ) : ℝ))
  have hih (j) (hj : j ∈ Finset.univ \ U) : subsetExpectedTime P (insert j U) =
      ∑ T ∈ Finset.univ.filter (fun T ↦ insert j U ⊆ T ∧ ¬ P T), f T :=
    have hcard : (insert j U).card = U.card + 1 := card_insert_of_notMem (mem_sdiff.mp hj).2
    by simpa [f, hcard] using ih (n - (insert j U).card) (by omega) (insert j U) rfl
  rw [sum_congr rfl hih, sum_sdiff_insert_filter U (fun T ↦ ¬ P T) f]
  have hUmem : U ∈ Finset.univ.filter (fun T ↦ U ⊆ T ∧ ¬ P T) :=
    mem_filter.mpr ⟨mem_univ U, Subset.rfl, hU⟩
  conv_lhs => rw [← add_sum_erase _ _ hUmem]
  conv_rhs => rw [← add_sum_erase _ _ hUmem]
  rw [show ((U \ U).card : ℝ) * f U = 0 by simp, zero_add, show (n : ℝ) /
      (((n - U.card : ℕ) : ℝ) * (((n - U.card).choose (U.card - U.card) : ℕ) : ℝ)) =
      (n : ℝ) / ((n - U.card : ℕ) : ℝ) by simp, mul_sum]
  congr 1; refine sum_congr rfl fun T hT ↦ ?_
  rcases mem_erase.mp hT with ⟨hTne, hTmem⟩; rcases (mem_filter.mp hTmem).2 with ⟨hUT, hPT⟩
  have hTcard_lt : T.card < n := (Finset.card_lt_iff_ne_univ T).mpr fun h ↦ hPT (h ▸ huniv)
  have hUT_lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hUT, hTne.symm⟩)
  have hchooseR := mul_choose_pred_real (n - U.card) (T.card - U.card) (by omega) (by omega)
  rw [show (n - U.card) - 1 = n - (U.card + 1) by omega,
    show (T.card - U.card) - 1 = T.card - (U.card + 1) by omega] at hchooseR
  dsimp only [f]; rw [card_sdiff_of_subset hUT]; dsimp only [n] at hchooseR ⊢
  field_simp [Nat.cast_ne_zero.mpr (by omega : Fintype.card ι - U.card ≠ 0),
    Nat.cast_ne_zero.mpr (by omega : Fintype.card ι - T.card ≠ 0),
    Nat.cast_ne_zero.mpr
      (Nat.choose_pos (by omega : T.card - U.card ≤ Fintype.card ι - U.card)).ne',
    Nat.cast_ne_zero.mpr
      (Nat.choose_pos (by omega : T.card - (U.card + 1) ≤ Fintype.card ι - (U.card + 1))).ne']
  exact hchooseR.symm

/-- Closed form for `subsetExpectedTime P ∅` over sizes `s < n` not satisfying `P`. -/
theorem subsetExpectedTime_empty_eq_sum_range {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Finset ι → Prop} [DecidablePred P] (huniv : P Finset.univ)
    (hmono : ∀ ⦃A B : Finset ι⦄, A ⊆ B → P A → P B) :
    subsetExpectedTime P ∅ = ∑ s ∈ Finset.range (Fintype.card ι),
      ((Finset.univ.filter fun T : Finset ι ↦ T.card = s ∧ ¬ P T).card : ℝ) /
        (((Fintype.card ι - 1).choose s : ℕ) : ℝ) := by
  classical
  let n := Fintype.card ι
  rw [subsetExpectedTime_eq_sum huniv hmono ∅]; simp only [empty_subset, true_and, card_empty,
    tsub_zero, ← sum_fiberwise_of_maps_to (s := Finset.univ.filter fun T : Finset ι ↦ ¬ P T)
      (t := range n) (g := Finset.card) fun T hT ↦ mem_range.mpr
      ((Finset.card_lt_iff_ne_univ T).mpr fun h ↦ (mem_filter.mp hT).2 (h ▸ huniv))]
  refine sum_congr rfl fun s hs ↦ ?_; have hsn : s < n := mem_range.mp hs
  rw [show (Finset.univ.filter fun T : Finset ι ↦ ¬ P T).filter (fun T ↦ T.card = s) =
      Finset.univ.filter fun T : Finset ι ↦ T.card = s ∧ ¬ P T by
    ext T; simp only [mem_filter, mem_univ, true_and]; exact and_comm,
    sum_congr rfl fun T hT ↦ by rw [(mem_filter.mp hT).2.1], sum_const, nsmul_eq_mul]
  have hrel := mul_choose_sub_self_real n s hsn; dsimp only [n] at hrel hsn ⊢
  field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hsn.le).ne',
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : s ≤ Fintype.card ι - 1)).ne',
    Nat.cast_ne_zero.mpr (by omega : Fintype.card ι - s ≠ 0)]; nlinarith [hrel]

/-- Gruica et al. spanning-subset formula: `subsetExpectedTime P ∅` expressed as `n * H_n` minus
the normalized count of `s`-subsets satisfying `P`. -/
theorem subsetExpectedTime_empty_eq_sub {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Finset ι → Prop} [DecidablePred P] (huniv : P Finset.univ)
    (hmono : ∀ ⦃A B : Finset ι⦄, A ⊆ B → P A → P B) :
    subsetExpectedTime P ∅ = (Fintype.card ι : ℝ) * (harmonic (Fintype.card ι) : ℝ) -
      ∑ s ∈ Finset.range (Fintype.card ι),
        ((Finset.univ.filter fun T : Finset ι ↦ T.card = s ∧ P T).card : ℝ) /
          (((Fintype.card ι - 1).choose s : ℕ) : ℝ) := by
  let n := Fintype.card ι; rw [subsetExpectedTime_empty_eq_sum_range huniv hmono]
  have hterm (s : ℕ) (hs : s ∈ range n) :
      ((Finset.univ.filter fun T : Finset ι ↦ T.card = s ∧ ¬ P T).card : ℝ) /
          (((n - 1).choose s : ℕ) : ℝ) = (n : ℝ) / ((n - s : ℕ) : ℝ) -
        ((Finset.univ.filter fun T : Finset ι ↦ T.card = s ∧ P T).card : ℝ) /
          (((n - 1).choose s : ℕ) : ℝ) := by
    have hsn : s < n := mem_range.mp hs
    have hsplit : (Finset.univ.filter fun T : Finset ι ↦ T.card = s ∧ P T).card +
        (Finset.univ.filter fun T : Finset ι ↦ T.card = s ∧ ¬ P T).card = n.choose s := by
      rw [← show (Finset.univ.filter fun T : Finset ι ↦ T.card = s).card = n.choose s by simp [n]]
      simp_rw [card_filter]; rw [← sum_add_distrib]; exact sum_congr rfl fun T _ ↦ by
        by_cases hT : T.card = s <;> by_cases hPT : P T <;> simp [hT, hPT]
    have hsplitR : ((Finset.univ.filter fun T : Finset ι ↦ T.card = s ∧ P T).card : ℝ) +
        ((Finset.univ.filter fun T : Finset ι ↦ T.card = s ∧ ¬ P T).card : ℝ) =
        (n.choose s : ℝ) := by exact_mod_cast hsplit
    have hrel := mul_choose_sub_self_real n s hsn; dsimp only [n] at hrel hsplitR ⊢
    field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : s ≤ Fintype.card ι - 1)).ne',
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : s ≤ Fintype.card ι)).ne',
      Nat.cast_ne_zero.mpr (by omega : Fintype.card ι - s ≠ 0)]
    linear_combination -hrel + ((Fintype.card ι - s : ℕ) : ℝ) * hsplitR
  rw [sum_congr rfl hterm, sum_sub_distrib, harmonic, Rat.cast_sum, mul_sum]; congr 1
  dsimp only [n]; push_cast
  rw [← sum_range_reflect (fun i : ℕ ↦ (Fintype.card ι : ℝ) * ((i : ℝ) + 1)⁻¹) (Fintype.card ι)]
  refine sum_congr rfl fun s hs ↦ ?_; have hsn : s < Fintype.card ι := mem_range.mp hs
  rw [div_eq_mul_inv, show ((Fintype.card ι - 1 - s : ℕ) : ℝ) + 1 = ((Fintype.card ι - s : ℕ) : ℝ)
    from by exact_mod_cast (by omega : Fintype.card ι - 1 - s + 1 = Fintype.card ι - s)]

end MarkovAndClosedForm

section DistinctCountAndPartialCouponCollector

/-- Distinct elements observed (including `S`) by `subsetStoppingTime P S J`. -/
def stoppingDistinctCount {ι : Type*} (P : Finset ι → Prop) (S : Finset ι) (J : ℕ → ι) : ℕ :=
  let : DecidableEq ι := Classical.decEq ι
  (S ∪ Finset.image J (Finset.range (subsetStoppingTime P S J).toNat)).card

/-- Definitional unfolding of `stoppingDistinctCount`. -/
theorem stoppingDistinctCount_def {ι : Type*} [DecidableEq ι] (P : Finset ι → Prop)
    (S : Finset ι) (J : ℕ → ι) : stoppingDistinctCount P S J =
      (S ∪ Finset.image J (Finset.range (subsetStoppingTime P S J).toNat)).card := by
  unfold stoppingDistinctCount; dsimp only; congr 1; ext x; simp

/-- When `P S` holds, `stoppingDistinctCount P S J = S.card`. -/
theorem stoppingDistinctCount_eq_card_of {ι : Type*} {P : Finset ι → Prop} {S : Finset ι}
    (hS : P S) (J : ℕ → ι) : stoppingDistinctCount P S J = S.card := by
  classical rw [stoppingDistinctCount_def, subsetStoppingTime_eq_zero_of hS]; simp

/-- `S.card ≤ stoppingDistinctCount P S J`. -/
theorem card_le_stoppingDistinctCount {ι : Type*} (P : Finset ι → Prop) (S : Finset ι)
    (J : ℕ → ι) : S.card ≤ stoppingDistinctCount P S J := by
  classical rw [stoppingDistinctCount_def]; exact Finset.card_le_card subset_union_left

/-- `stoppingDistinctCount P S J ≤ Fintype.card ι`. -/
theorem stoppingDistinctCount_le_card {ι : Type*} [Fintype ι] (P : Finset ι → Prop)
    (S : Finset ι) (J : ℕ → ι) : stoppingDistinctCount P S J ≤ Fintype.card ι := by
  classical rw [stoppingDistinctCount_def]; exact Finset.card_le_univ _

private lemma card_lt_stoppingDistinctCount_of {ι : Type*} {P : Finset ι → Prop} {S : Finset ι}
    (hS : ¬ P S) {J : ℕ → ι} (hfin : subsetStoppingTime P S J ≠ ⊤) :
    S.card < stoppingDistinctCount P S J := by
  classical
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [stoppingDistinctCount_def, ← hm, ENat.toNat_natCast]
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨subset_union_left, fun h ↦ hS (h ▸ (subsetStoppingTime_spec hm.symm).1)⟩)

/-- For finite `ι`, `stoppingDistinctCount P S` is measurable. -/
theorem measurable_stoppingDistinctCount {ι : Type*} [Finite ι] (P : Finset ι → Prop)
    (S : Finset ι) :
    let : MeasurableSpace ι := ⊤; Measurable (stoppingDistinctCount P S) := by
  classical
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  dsimp only; refine measurable_to_countable' fun d ↦ ?_
  rw [show stoppingDistinctCount P S ⁻¹' {d} = ({J | subsetStoppingTime P S J = ⊤} ∩
      {J | S.card = d}) ∪ ⋃ m : ℕ, ({J | subsetStoppingTime P S J = (m : ℕ∞)} ∩
        {J | (S ∪ Finset.image J (Finset.range m)).card = d}) by
    ext J; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iUnion]
    cases hT : subsetStoppingTime P S J <;> simp [stoppingDistinctCount_def, hT]]
  have hmT := measurable_subsetStoppingTime P S
  refine MeasurableSet.union ((hmT (measurableSet_singleton ⊤)).inter
    (if h : S.card = d then by simp [h] else by simp [h])) (MeasurableSet.iUnion fun m ↦
      (hmT (measurableSet_singleton (m : ℕ∞))).inter ?_)
  let B : Set (Fin m → ι) := {v | (S ∪ Finset.image v Finset.univ).card = d}
  rw [show {J : ℕ → ι | (S ∪ Finset.image J (Finset.range m)).card = d} =
      (fun J (i : Fin m) ↦ J i) ⁻¹' B by
    ext J; simp only [Set.mem_ofPred_eq, Set.mem_preimage, B]
    rw [show Finset.image J (Finset.range m) = Finset.image (fun i : Fin m ↦ J i) Finset.univ by
      ext x; simp only [mem_image, mem_range, mem_univ, true_and]
      exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, hk⟩, h⟩, fun ⟨i, h⟩ ↦ ⟨i, i.2, h⟩⟩]]
  exact (Measurable.of_eval fun i : Fin m ↦ measurable_pi_apply i.1)
    (Set.toFinite B).measurableSet

/-- For finite `ι`, `{J | t < stoppingDistinctCount P S J}` is measurable. -/
theorem measurableSet_lt_stoppingDistinctCount {ι : Type*} [Finite ι] (P : Finset ι → Prop)
    (S : Finset ι) (t : ℕ) :
    let : MeasurableSpace ι := ⊤; MeasurableSet {J : ℕ → ι | t < stoppingDistinctCount P S J} :=
  let : MeasurableSpace ι := ⊤; (measurable_stoppingDistinctCount P S) (measurableSet_Ioi)

/-- For finite `ι`, `{J | stoppingDistinctCount P S J = d}` is measurable. -/
theorem measurableSet_stoppingDistinctCount_eq {ι : Type*} [Finite ι] (P : Finset ι → Prop)
    (S : Finset ι) (d : ℕ) :
    let : MeasurableSpace ι := ⊤; MeasurableSet {J : ℕ → ι | stoppingDistinctCount P S J = d} :=
  let : MeasurableSpace ι := ⊤; (measurable_stoppingDistinctCount P S) (measurableSet_singleton d)

private lemma stoppingDistinctCount_cons_of_ne_top {ι : Type*} [DecidableEq ι]
    {P : Finset ι → Prop} {S : Finset ι} (hS : ¬ P S) (j : ι) {J : ℕ → ι}
    (hfin : subsetStoppingTime P (insert j S) J ≠ ⊤) :
    stoppingDistinctCount P S ((headTailEquiv ι).symm (j, J)) =
      stoppingDistinctCount P (insert j S) J := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [stoppingDistinctCount_def, stoppingDistinctCount_def, subsetStoppingTime_cons hS, ← hm,
    ← Nat.cast_one, ← Nat.cast_add, add_comm 1 m, ENat.toNat_natCast, ENat.toNat_natCast,
    union_image_headTail_symm]

private lemma meas_subsetStoppingTime_eq_top {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Finset ι → Prop} (huniv : P Finset.univ) (U : Finset ι) :
    (let : MeasurableSpace ι := ⊤; (Measure.infinitePi fun _ : ℕ ↦
      (PMF.uniformFintype ι).toMeasure) {J : ℕ → ι | subsetStoppingTime P U J = ⊤}) = 0 := by
  let : MeasurableSpace ι := ⊤; dsimp only
  simpa only [not_ne_iff] using ae_iff.mp (ae_subsetStoppingTime_ne_top huniv U)

/-- Tail probability that strictly more than `t` distinct indices are needed for `P`. -/
theorem prob_stoppingDistinctCount_gt {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {P : Finset ι → Prop} [DecidablePred P] (huniv : P Finset.univ)
    (hmono : ∀ ⦃A B : Finset ι⦄, A ⊆ B → P A → P B) {S : Finset ι} {t : ℕ}
    (hSt : S.card ≤ t) (ht : t ≤ Fintype.card ι) :
    (let : MeasurableSpace ι := ⊤
    (Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype ι).toMeasure)
      {J : ℕ → ι | t < stoppingDistinctCount P S J}).toReal =
      ((Finset.univ.filter fun T : Finset ι ↦ S ⊆ T ∧ T.card = t ∧ ¬ P T).card : ℝ) /
        (((Fintype.card ι - S.card).choose (t - S.card) : ℕ) : ℝ) := by
  let : MeasurableSpace ι := ⊤; dsimp only; let n := Fintype.card ι
  set μ := Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype ι).toMeasure
  have hPU_zero (U : Finset ι) (hUt : U.card ≤ t) (hU : P U) :
      (μ {J | t < stoppingDistinctCount P U J}).toReal =
        ((Finset.univ.filter fun T ↦ U ⊆ T ∧ T.card = t ∧ ¬ P T).card : ℝ) /
          (((n - U.card).choose (t - U.card) : ℕ) : ℝ) := by
    rw [show {J | t < stoppingDistinctCount P U J} = ∅ from by
        ext J; simp [(stoppingDistinctCount_eq_card_of hU J).symm ▸ hUt],
      Finset.filter_eq_empty_iff.mpr fun T _ ⟨hUT, _, hPT⟩ ↦ hPT (hmono hUT hU)]; simp
  suffices h : ∀ d : ℕ, ∀ U : Finset ι, U.card ≤ t → t - U.card = d →
      (μ {J | t < stoppingDistinctCount P U J}).toReal =
        ((Finset.univ.filter fun T ↦ U ⊆ T ∧ T.card = t ∧ ¬ P T).card : ℝ) /
          (((n - U.card).choose (t - U.card) : ℕ) : ℝ) from h (t - S.card) S hSt rfl
  intro d; induction d with
  | zero =>
    intro U hUt hd; by_cases hU : P U; · exact hPU_zero U hUt hU
    have heq : U.card = t := by omega
    have hfull : μ {J | t < stoppingDistinctCount P U J} = 1 :=
      (prob_compl_eq_zero_iff (measurableSet_lt_stoppingDistinctCount P U t)).mp
        (measure_mono_null (fun J hJ ↦ by_contra fun hfin ↦ hJ (heq ▸
          card_lt_stoppingDistinctCount_of hU hfin)) (meas_subsetStoppingTime_eq_top huniv U))
    rw [heq, tsub_self, Nat.choose_zero_right, Nat.cast_one, div_one, hfull,
      show Finset.univ.filter (fun T ↦ U ⊆ T ∧ T.card = t ∧ ¬ P T) = {U} by
        ext T; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun ⟨hUT, hT, _⟩ ↦ (eq_of_subset_of_card_le hUT (by omega)).symm,
          fun h ↦ by subst h; exact ⟨Subset.rfl, heq, hU⟩⟩]; simp
  | succ k ih =>
    intro U hUt hd; by_cases hU : P U; · exact hPU_zero U hUt hU
    have ⟨hUlt, hUcard⟩ : U.card < t ∧ U.card < n := by omega
    have hrec : μ {J | t < stoppingDistinctCount P U J} =
        (n : ℝ≥0∞)⁻¹ * ∑ j : ι, μ {J | t < stoppingDistinctCount P (insert j U) J} := by
      rw [measure_headTail_uniform _ (measurableSet_lt_stoppingDistinctCount P U t)]
      refine congrArg _ (sum_congr rfl fun j _ ↦ measure_congr ?_)
      filter_upwards [ae_subsetStoppingTime_ne_top huniv (insert j U)] with J hfin
      simp only [stoppingDistinctCount_cons_of_ne_top hU j hfin]
    have hreal := congrArg ENNReal.toReal hrec
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _,
      sum_insert_split U fun M ↦ (μ {J | t < stoppingDistinctCount P M J}).toReal] at hreal
    have hih (j) (hj : j ∈ Finset.univ \ U) :
        (μ {J | t < stoppingDistinctCount P (insert j U) J}).toReal =
          ((Finset.univ.filter fun T ↦ insert j U ⊆ T ∧ T.card = t ∧ ¬ P T).card : ℝ) /
            (((n - (U.card + 1)).choose (t - (U.card + 1)) : ℕ) : ℝ) := by
      have hcard : (insert j U).card = U.card + 1 := card_insert_of_notMem (mem_sdiff.mp hj).2
      simpa [hcard] using ih (insert j U) (by omega) (by omega)
    have hswap : ∑ j ∈ Finset.univ \ U,
        ((Finset.univ.filter fun T ↦ insert j U ⊆ T ∧ T.card = t ∧ ¬ P T).card : ℝ) =
        ((t - U.card : ℕ) : ℝ) *
          ((Finset.univ.filter fun T ↦ U ⊆ T ∧ T.card = t ∧ ¬ P T).card : ℝ) := by
      have h1 := sum_sdiff_insert_filter U (fun T ↦ T.card = t ∧ ¬ P T) (fun _ ↦ (1 : ℝ))
      simp only [mul_one, sum_const, nsmul_eq_mul] at h1
      rw [h1, mul_comm, ← nsmul_eq_mul, ← sum_const]; refine sum_congr rfl fun T hT ↦ ?_
      rcases (mem_filter.mp hT).2 with ⟨hUT, hTc, _⟩; rw [card_sdiff_of_subset hUT, hTc]
    rw [sum_congr rfl hih, ← sum_div, hswap] at hreal
    have hchooseR := mul_choose_pred_real (n - U.card) (t - U.card) (by omega) (by omega)
    rw [Nat.cast_sub hUcard.le, show (n - U.card) - 1 = n - (U.card + 1) by omega,
      show (t - U.card) - 1 = t - (U.card + 1) by omega] at hchooseR
    dsimp only [n] at hreal hchooseR ⊢
    field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero,
      Nat.cast_ne_zero.mpr
        (Nat.choose_pos (by omega : t - U.card ≤ Fintype.card ι - U.card)).ne',
      Nat.cast_ne_zero.mpr
        (Nat.choose_pos (by omega : t - (U.card + 1) ≤ Fintype.card ι - (U.card + 1))).ne']
      at hreal ⊢
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : t - U.card ≠ 0))
    linear_combination hreal - (μ {J | t < stoppingDistinctCount P U J}).toReal * hchooseR

/-- Corollary of `prob_stoppingDistinctCount_gt` starting from `S = ∅`. -/
theorem prob_stoppingDistinctCount_gt_empty {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Finset ι → Prop} [DecidablePred P] (huniv : P Finset.univ)
    (hmono : ∀ ⦃A B : Finset ι⦄, A ⊆ B → P A → P B) {t : ℕ} (ht : t ≤ Fintype.card ι) :
    (let : MeasurableSpace ι := ⊤; (Measure.infinitePi fun _ : ℕ ↦
      (PMF.uniformFintype ι).toMeasure) {J : ℕ → ι | t < stoppingDistinctCount P ∅ J}).toReal =
      ((Finset.univ.filter fun T : Finset ι ↦ T.card = t ∧ ¬ P T).card : ℝ) /
        (((Fintype.card ι).choose t : ℕ) : ℝ) := by
  classical simpa using prob_stoppingDistinctCount_gt huniv hmono (S := ∅) (Nat.zero_le t) ht

/-- Conditional expectation: `E[T_P(S); D_P(S) = d] = P(D_P(S)=d) n (H_{n-|S|} - H_{n-d})`. -/
theorem lintegral_cond_stoppingDistinctCount {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Finset ι → Prop} (huniv : P Finset.univ) (S : Finset ι) {d : ℕ} (hSd : S.card ≤ d)
    (hd : d ≤ Fintype.card ι) :
    (let : MeasurableSpace ι := ⊤; ∫⁻ J in {J : ℕ → ι | stoppingDistinctCount P S J = d},
      (subsetStoppingTime P S J).toENNReal ∂(Measure.infinitePi fun _ : ℕ ↦
        (PMF.uniformFintype ι).toMeasure)).toReal =
      (let : MeasurableSpace ι := ⊤
      (Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype ι).toMeasure)
        {J : ℕ → ι | stoppingDistinctCount P S J = d}).toReal *
        ((Fintype.card ι : ℝ) * ((harmonic (Fintype.card ι - S.card) : ℝ) -
          (harmonic (Fintype.card ι - d) : ℝ))) := by
  classical
  let : MeasurableSpace ι := ⊤; dsimp only; let n := Fintype.card ι
  set μ := Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype ι).toMeasure
  let ev (M : Finset ι) : Set (ℕ → ι) := {J | stoppingDistinctCount P M J = d}
  let p (M : Finset ι) : ℝ := (μ (ev M)).toReal
  let E (M : Finset ι) : ℝ := (∫⁻ J in ev M, (subsetStoppingTime P M J).toENNReal ∂μ).toReal
  have hE_ne_top (M : Finset ι) : ∫⁻ J in ev M, (subsetStoppingTime P M J).toENNReal ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top (lintegral_subsetStoppingTime_ne_top huniv M)
      (setLIntegral_le_lintegral _ _)
  suffices h : ∀ k : ℕ, ∀ U : Finset ι, U.card ≤ d → d - U.card = k →
      E U = p U * ((n : ℝ) * ((harmonic (n - U.card) : ℝ) - (harmonic (n - d) : ℝ))) from
    h (d - S.card) S hSd rfl
  intro k; induction k with
  | zero =>
    intro U hUd hk; have heq : U.card = d := by omega
    rw [heq, sub_self, mul_zero, mul_zero]; by_cases hU : P U
    · simp [E, subsetStoppingTime_eq_zero_of hU]
    · dsimp only [E]; rw [setLIntegral_measure_zero (ev U) _ (measure_mono_null (fun J hJ ↦
        by_contra fun hfin ↦ absurd (card_lt_stoppingDistinctCount_of hU hfin)
          (by dsimp only [ev, Set.mem_ofPred_eq] at hJ; omega))
        (meas_subsetStoppingTime_eq_top huniv U)), ENNReal.toReal_zero]
  | succ m ih =>
    intro U hUd hk; have ⟨hU_lt_d, hU_lt_n⟩ : U.card < d ∧ U.card < n := by omega
    by_cases hU : P U
    · simp [E, p, show ev U = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun J
        (hJ : stoppingDistinctCount P U J = d) ↦
        by have := stoppingDistinctCount_eq_card_of hU J; omega]
    have hp_rec : μ (ev U) = (n : ℝ≥0∞)⁻¹ * ∑ j : ι, μ (ev (insert j U)) := by
      rw [measure_headTail_uniform _ (measurableSet_stoppingDistinctCount_eq P U d)]
      refine congrArg _ (sum_congr rfl fun j _ ↦ measure_congr ?_)
      filter_upwards [ae_subsetStoppingTime_ne_top huniv (insert j U)] with J hfin
      simp only [ev, Set.mem_ofPred_eq, stoppingDistinctCount_cons_of_ne_top hU j hfin]
    have hE_rec : ∫⁻ J in ev U, (subsetStoppingTime P U J).toENNReal ∂μ =
        (n : ℝ≥0∞)⁻¹ * ∑ j : ι, (μ (ev (insert j U)) +
          ∫⁻ J in ev (insert j U), (subsetStoppingTime P (insert j U) J).toENNReal ∂μ) := by
      rw [← lintegral_indicator (measurableSet_stoppingDistinctCount_eq P U d),
        lintegral_headTail_uniform _ ((measurable_toENNReal_subsetStoppingTime P U).indicator
          (measurableSet_stoppingDistinctCount_eq P U d))]
      congr 1; refine sum_congr rfl fun j _ ↦ ?_
      have hae : (fun J ↦ (ev U).indicator (fun x ↦ (subsetStoppingTime P U x).toENNReal)
            ((headTailEquiv ι).symm (j, J))) =ᵐ[μ] (ev (insert j U)).indicator
            (fun x ↦ 1 + (subsetStoppingTime P (insert j U) x).toENNReal) := by
        filter_upwards [ae_subsetStoppingTime_ne_top huniv (insert j U)] with J hfin
        simp only [Set.indicator_apply, ev, Set.mem_ofPred_eq,
          stoppingDistinctCount_cons_of_ne_top hU j hfin, subsetStoppingTime_cons hU]
        split_ifs <;>
          [cases subsetStoppingTime P (insert j U) J <;> simp [ENat.toENNReal_add]; rfl]
      rw [lintegral_congr_ae hae, lintegral_indicator (measurableSet_stoppingDistinctCount_eq P
        (insert j U) d), lintegral_add_left measurable_const, lintegral_const,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, one_mul]
    have hp_real := congrArg ENNReal.toReal hp_rec
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _] at hp_real
    have hE_real := congrArg ENNReal.toReal hE_rec
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum fun _ _ ↦ ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, hE_ne_top _⟩]
      at hE_real
    have hih (j) (hj : j ∈ Finset.univ \ U) : E (insert j U) = p (insert j U) *
        ((n : ℝ) * ((harmonic (n - (U.card + 1)) : ℝ) - (harmonic (n - d) : ℝ))) := by
      have hcard : (insert j U).card = U.card + 1 := card_insert_of_notMem (mem_sdiff.mp hj).2
      simpa [hcard] using ih (insert j U) (by omega) (by omega)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hp_sum : ∑ j : ι, p (insert j U) = (n : ℝ) * p U := by
      dsimp only [p] at hp_real ⊢; field_simp [hn0] at hp_real ⊢; linarith
    have hp_out : ∑ j ∈ Finset.univ \ U, p (insert j U) = ((n - U.card : ℕ) : ℝ) * p U := by
      have hp_split := sum_insert_split U p
      rw [hp_sum] at hp_split; rw [Nat.cast_sub hU_lt_n.le]; linarith
    have hE_out : ∑ j ∈ Finset.univ \ U, E (insert j U) = ((n - U.card : ℕ) : ℝ) * p U *
        ((n : ℝ) * ((harmonic (n - (U.card + 1)) : ℝ) - (harmonic (n - d) : ℝ))) := by
      rw [sum_congr rfl hih, ← sum_mul, hp_out]
    simp_rw [ENNReal.toReal_add (measure_ne_top μ _) (hE_ne_top _), sum_add_distrib] at hE_real
    rw [show ∑ j : ι, (μ (ev (insert j U))).toReal = (n : ℝ) * p U from hp_sum,
      sum_insert_split U E, hE_out] at hE_real
    have hharm : (harmonic (n - U.card) : ℝ) =
        (harmonic (n - (U.card + 1)) : ℝ) + ((n - U.card : ℕ) : ℝ)⁻¹ := by
      rw [show n - U.card = (n - (U.card + 1)) + 1 by omega, harmonic_succ]; push_cast
      rw [show ((n - (U.card + 1) : ℕ) : ℝ) + 1 = ((n - U.card : ℕ) : ℝ) by
        exact_mod_cast (by omega : n - (U.card + 1) + 1 = n - U.card)]
    dsimp only [E, p] at hE_real ⊢; rw [hharm]
    field_simp [hn0, Nat.cast_ne_zero.mpr (by omega : n - U.card ≠ 0)] at hE_real ⊢
    rw [Nat.cast_sub hU_lt_n.le] at hE_real ⊢; linarith

/-- Partial coupon collector: expected time for `d ≤ n` distinct draws is `n (H_n - H_{n-d})`. -/
theorem partialCouponCollector_expectation {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (hd : d ≤ Fintype.card ι) :
    subsetExpectedTime (fun T : Finset ι ↦ d ≤ T.card) ∅ = (Fintype.card ι : ℝ) *
      ((harmonic (Fintype.card ι) : ℝ) - (harmonic (Fintype.card ι - d) : ℝ)) := by
  classical
  let : MeasurableSpace ι := ⊤
  set μ := Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype ι).toMeasure
  let P : Finset ι → Prop := fun T ↦ d ≤ T.card
  have huniv : P Finset.univ := by simpa [P] using hd
  have hfull_ae : ∀ᵐ J ∂μ, stoppingDistinctCount P ∅ J = d := by
    filter_upwards [ae_subsetStoppingTime_ne_top huniv ∅] with J hfin
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
    have hspec := subsetStoppingTime_spec hm.symm
    rw [stoppingDistinctCount_def, ← hm, ENat.toNat_natCast, empty_union]
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [WithTop.coe_injective (hm.trans (subsetStoppingTime_eq_zero_of (by simp [P]) J))]
    · rcases m with _ | k
      · exact absurd (by simpa [P] using hspec.1) (by omega)
      · have h1 := hspec.1; have h2 := hspec.2 k k.lt_succ_self
        rw [Finset.range_add_one, Finset.image_insert]
        simp only [P, empty_union, Finset.range_add_one, Finset.image_insert] at h1 h2
        have := card_insert_le (J k) (Finset.image J (Finset.range k)); omega
  have hprob : μ {J | stoppingDistinctCount P ∅ J = d} = 1 := (prob_compl_eq_zero_iff
    (measurableSet_stoppingDistinctCount_eq P ∅ d)).mp (ae_iff.mp hfull_ae)
  have hint_eq : ∫⁻ J in {J | stoppingDistinctCount P ∅ J = d},
      (subsetStoppingTime P ∅ J).toENNReal ∂μ = ∫⁻ J, (subsetStoppingTime P ∅ J).toENNReal ∂μ :=
    (lintegral_indicator (measurableSet_stoppingDistinctCount_eq P ∅ d) _).symm.trans
      (lintegral_congr_ae (by filter_upwards [hfull_ae] with J hJ; simp [hJ]))
  have hcond := lintegral_cond_stoppingDistinctCount huniv ∅ (Nat.zero_le d) hd
  rw [hint_eq, hprob] at hcond; simpa [subsetExpectedTime_def] using hcond

end DistinctCountAndPartialCouponCollector

end Papers.arxiv_2610_07370
