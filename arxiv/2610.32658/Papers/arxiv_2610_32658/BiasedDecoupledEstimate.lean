module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Tesio, "How much do increasing
   events occur disjointly?", arXiv:2610.32658, https://arxiv.org/abs/2610.32658. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32658.FourierIdentities

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Biased Decoupled Estimate and Rare Pivotality Bounds

This module formalizes the biased linear tail bound, the biased Talagrand rare-pivotality
lemma, the biased decoupled estimate, and the existence of a good coordinate for the harmonic
error term from `abkt.tex` (`arXiv:2610.32658`). All results are
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.32658».rarePivotSet`, `Papers.«arxiv-2610.32658».rarePivotSet_def`,
  `Papers.«arxiv-2610.32658».mem_rarePivotSet`.
- `Papers.«arxiv-2610.32658».biased_linear_tail`.
- `Papers.«arxiv-2610.32658».biased_rare_talagrand`.
- `Papers.«arxiv-2610.32658».rare_biased_decoupled`.
- `Papers.«arxiv-2610.32658».exists_coord_harmonic_error_le`.

## Source correspondence

- `abkt.tex` (`arXiv:2610.32658`):
  `lem:biased-rare-talagrand`, `thm:rare-biased-decoupled`, `eq:biased-linear-tail`,
  and the coordinate-selection step `eq:chosen-coordinate`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_32658

open MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal

/-! ### Private analytic and finite-measure helpers -/

section PrivateHelpers

private lemma measurableSet_boolFun {ι : Type*} [Finite ι] (A : Set (ι → Bool)) :
    MeasurableSet A := by rw [measurableSpace_pi_bool_eq_top]; trivial

private lemma integral_fintype_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) :
    ∫ x, f x ∂μ = ∑ x : Ω, μ.real {x} * f x := by
  rw [integral_countable Integrable.of_finite, tsum_fintype]; simp [smul_eq_mul]

private lemma measureReal_setOf_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (P : Ω → Prop) [DecidablePred P] :
    μ.real {x | P x} = ∑ x : Ω, μ.real {x} * (if P x then (1 : ℝ) else 0) := by
  rw [← integral_indicator_one (Set.Countable.measurableSet (Set.to_countable _)),
    integral_fintype_eq_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : P x <;> simp [hx]

private lemma integral_mul_sq_le_sq_mul_sq {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (f g : Ω → ℝ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [integral_fintype_eq_sum, integral_fintype_eq_sum, integral_fintype_eq_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
    (fun x ↦ Real.sqrt (μ.real {x}) * f x) (fun x ↦ Real.sqrt (μ.real {x}) * g x)
  have h1 : ∑ x : Ω, (Real.sqrt (μ.real {x}) * f x) * (Real.sqrt (μ.real {x}) * g x) =
      ∑ x : Ω, μ.real {x} * (f x * g x) := Finset.sum_congr rfl fun x _ ↦ by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt measureReal_nonneg]
  have h2 : ∑ x : Ω, (Real.sqrt (μ.real {x}) * f x) ^ 2 = ∑ x : Ω, μ.real {x} * f x ^ 2 :=
    Finset.sum_congr rfl fun x _ ↦ by rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
  have h3 : ∑ x : Ω, (Real.sqrt (μ.real {x}) * g x) ^ 2 = ∑ x : Ω, μ.real {x} * g x ^ 2 :=
    Finset.sum_congr rfl fun x _ ↦ by rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
  rwa [h1, h2, h3] at hcs

private lemma sq_integral_le_integral_sq {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  simpa using integral_mul_sq_le_sq_mul_sq μ f (fun _ ↦ 1)

private lemma intervalIntegral_exp_neg_div_le {c a b : ℝ} (hc : 0 < c) :
    ∫ t in a..b, Real.exp (-t / c) ≤ c * Real.exp (-a / c) := by
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x ↦ -c * Real.exp (-x / c)) (Real.exp (-t / c)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun x ↦ -x / c) (-c⁻¹) t := by
      simpa [neg_div, div_eq_mul_inv] using (hasDerivAt_id t).neg.div_const c
    refine ((Real.hasDerivAt_exp (-t / c)).comp t hlin |>.const_mul (-c)).congr_deriv ?_
    field_simp [hc.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_neg.div_const c)).intervalIntegrable a b)]
  linarith [mul_nonneg hc.le (Real.exp_pos (-b / c)).le]

private lemma intervalIntegrable_ite_of_measurable {f : ℝ → Prop} [DecidablePred f]
    (hf : MeasurableSet {t | f t}) (c a b : ℝ) :
    IntervalIntegrable (fun t ↦ if f t then c else 0) volume a b := by
  refine (intervalIntegrable_const (c := |c|)).mono_fun'
    (Measurable.ite hf measurable_const measurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs]; split_ifs
  · exact le_rfl
  · simp

private lemma integrable_sum {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) {g : α → Ω → ℝ} (hg : ∀ a ∈ s, Integrable (g a) μ) :
    Integrable (fun x ↦ ∑ a ∈ s, g a x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma integral_sum {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) {g : α → Ω → ℝ} (hg : ∀ a ∈ s, Integrable (g a) μ) :
    ∫ x, ∑ a ∈ s, g a x ∂μ = ∑ a ∈ s, ∫ x, g a x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_sum s fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]

private lemma layer_cake_sq_indicator {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) {a M : ℝ} (ha : 0 < a) (haM : a ^ 2 ≤ M) (hXM : ∀ u : Ω, X u ^ 2 ≤ M) :
    ∫ u, (if a < |X u| then X u ^ 2 else 0) ∂μ =
      a ^ 2 * μ.real {u | a < |X u|} +
        ∫ t in (a ^ 2)..M, μ.real {u | Real.sqrt t ≤ |X u|} := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hpt (u : Ω) : (if a < |X u| then X u ^ 2 else 0) =
      (if a < |X u| then a ^ 2 else 0) +
        ∫ t in (a ^ 2)..M, if Real.sqrt t ≤ |X u| then (1 : ℝ) else 0 := by
    have hms : MeasurableSet {t : ℝ | Real.sqrt t ≤ |X u|} :=
      measurableSet_le Real.continuous_sqrt.measurable measurable_const
    have hzero (a' : ℝ) (ha'0 : 0 ≤ a') (ha'M : a' ≤ M) (hXa' : X u ^ 2 ≤ a') :
        ∫ t in a'..M, (if Real.sqrt t ≤ |X u| then (1 : ℝ) else 0) = 0 := by
      rw [intervalIntegral.integral_congr_Ioo_of_le ha'M (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_]
      · simp
      · refine ite_eq_right_iff.mpr fun hle ↦ False.elim ?_
        have hsq : t ≤ X u ^ 2 := by
          calc t = Real.sqrt t ^ 2 := (Real.sq_sqrt (ha'0.trans ht.1.le)).symm
            _ ≤ |X u| ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg t]) hle
            _ = X u ^ 2 := sq_abs (X u)
        linarith [ht.1]
    by_cases hu : a < |X u|
    · have hlt : a ^ 2 < X u ^ 2 := by
        simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg (X u)]) hu
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_ite_of_measurable hms 1 (a ^ 2) (X u ^ 2))
        (intervalIntegrable_ite_of_measurable hms 1 (X u ^ 2) M)
      have h1 : ∫ t in (a ^ 2)..(X u ^ 2), (if Real.sqrt t ≤ |X u| then (1 : ℝ) else 0) =
          X u ^ 2 - a ^ 2 := by
        rw [intervalIntegral.integral_congr_Ioo_of_le hlt.le (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ ?_]
        · simp
        · exact ite_eq_left_iff.mpr fun hnot ↦ False.elim <| hnot <|
            (Real.sqrt_le_sqrt ht.2.le).trans_eq (Real.sqrt_sq_eq_abs _)
      have h2 := hzero (X u ^ 2) (sq_nonneg _) (hXM u) le_rfl
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hu h), ← hsplit, h1, h2]
      ring
    · have hle : X u ^ 2 ≤ a ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (X u)]) (not_lt.mp hu)
      have h0 := hzero (a ^ 2) (sq_nonneg _) haM hle
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hu), h0, add_zero]
  rw [integral_fintype_eq_sum]
  simp_rw [hpt, mul_add, Finset.sum_add_distrib]
  have hfirst : ∑ u : Ω, μ.real {u} * (if a < |X u| then a ^ 2 else 0) =
      a ^ 2 * μ.real {u | a < |X u|} := by
    rw [measureReal_setOf_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : a < |X u| <;> simp [hu, mul_comm]
  have hsecond : ∑ u : Ω, μ.real {u} *
        ∫ t in (a ^ 2)..M, (if Real.sqrt t ≤ |X u| then (1 : ℝ) else 0) =
      ∫ t in (a ^ 2)..M, μ.real {u | Real.sqrt t ≤ |X u|} := by
    have hint : ∀ u ∈ (Finset.univ : Finset Ω), IntervalIntegrable
        (fun t ↦ μ.real {u} * (if Real.sqrt t ≤ |X u| then (1 : ℝ) else 0)) volume (a ^ 2) M :=
      fun u _ ↦ (intervalIntegrable_ite_of_measurable
        (measurableSet_le Real.continuous_sqrt.measurable measurable_const)
        1 (a ^ 2) M).smul (μ.real {u})
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum hint]
    exact intervalIntegral.integral_congr fun t _ ↦
      (measureReal_setOf_eq_sum μ (fun u ↦ Real.sqrt t ≤ |X u|)).symm
  rw [hfirst, hsecond]

private lemma setIntegral_eq_zero_of_coordInf_eq_zero {ι : Type*} (p : unitInterval)
    (A : Set (ι → Bool)) (k i : ι) (hk : coordInf p A k = 0) :
    ∫ x in sensitiveSet A k, rademacherBias (p : ℝ) i x ∂(bernoulliHomMeasure ι p) = 0 := by
  have h0 : (bernoulliHomMeasure ι p) (sensitiveSet A k) = 0 := by
    rwa [coordInf_def, measureReal_eq_zero_iff (measure_ne_top _ _)] at hk
  rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure]

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  rw [← Finset.union_sdiff_self_eq_union,
    Finset.sum_union (Finset.disjoint_left.mpr fun _ hx hxt ↦ (Finset.mem_sdiff.mp hxt).2 hx)]
  have hle : ∑ x ∈ t \ s, f x ≤ ∑ x ∈ t, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ hf _
  linarith

end PrivateHelpers

/-! ### Rare pivotality set and biased linear tail bound -/

section RarePivotAndTail

/-- The set of coordinates $k \in J$ whose pivotality harmonic correlation along `Is` exceeds
$s\,\mathrm{Inf}_k(A)$. -/
noncomputable def rarePivotSet {ι : Type*} (p : unitInterval) (Is J : Finset ι)
    (A : Set (ι → Bool)) (s : ℝ) : Finset ι := by
  classical
  exact J.filter fun k ↦
    s * coordInf p A k <
      Real.sqrt (∑ i ∈ Is,
        (∫ x in sensitiveSet A k, rademacherBias (p : ℝ) i x
          ∂(bernoulliHomMeasure ι p)) ^ 2)

/-- Definitional expansion of `rarePivotSet`. -/
theorem rarePivotSet_def {ι : Type*} (p : unitInterval) (Is J : Finset ι)
    (A : Set (ι → Bool)) (s : ℝ) :
    rarePivotSet p Is J A s =
      @Finset.filter ι
        (fun k ↦ s * coordInf p A k <
          Real.sqrt (∑ i ∈ Is,
            (∫ x in sensitiveSet A k, rademacherBias (p : ℝ) i x
              ∂(bernoulliHomMeasure ι p)) ^ 2))
        (Classical.decPred _) J := by rfl

/-- Membership characterization of `rarePivotSet`. -/
@[simp, grind =]
theorem mem_rarePivotSet {ι : Type*} {p : unitInterval} {Is J : Finset ι}
    {A : Set (ι → Bool)} {s : ℝ} {k : ι} :
    k ∈ rarePivotSet p Is J A s ↔
      k ∈ J ∧
        s * coordInf p A k <
          Real.sqrt (∑ i ∈ Is,
            (∫ x in sensitiveSet A k, rademacherBias (p : ℝ) i x
              ∂(bernoulliHomMeasure ι p)) ^ 2) := by
  classical simp [rarePivotSet_def]

private lemma hasSubgaussianMGF_rademacherBias {ι : Type*} (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (i : ι) :
    HasSubgaussianMGF (rademacherBias (p : ℝ) i) (Real.toNNReal (kkHyperconst p))
      (bernoulliHomMeasure ι p) := by
  let φ : Bool → ℝ := fun b ↦ if b then (1 : ℝ) else 0
  have hmap : (bernoulliHomMeasure ι p).map (fun x : ι → Bool ↦ φ (x i)) =
      bernoulliMeasure (1 : ℝ) 0 p := by
    rw [show (fun x : ι → Bool ↦ φ (x i)) = φ ∘ (fun x : ι → Bool ↦ x i) from rfl,
      ← Measure.map_map (measurable_of_countable φ) (measurable_pi_apply i),
      bernoulliHomMeasure_def, map_eval_bernoulliProdMeasure,
      map_bernoulliMeasure' true false (measurable_of_countable φ) p]
    simp [φ]
  have hbase : HasSubgaussianMGF (fun x : ι → Bool ↦ φ (x i) - (p : ℝ))
      (Real.toNNReal (2 * kearnsSaulConst p)) (bernoulliHomMeasure ι p) :=
    (hmap ▸ hasSubgaussianMGF_sub_bernoulliMeasure hp0 hp1).of_map
      ((measurable_of_countable φ).comp (measurable_pi_apply i)).aemeasurable
  have hscaled := hbase.const_mul (Real.sqrt ((p : ℝ) * (1 - (p : ℝ))))⁻¹
  have hfun : (fun x : ι → Bool ↦
      (Real.sqrt ((p : ℝ) * (1 - (p : ℝ))))⁻¹ * (φ (x i) - (p : ℝ))) =
      rademacherBias (p : ℝ) i := by
    ext x; rw [rademacherBias_def, div_eq_inv_mul]
  have hscaled' : HasSubgaussianMGF (rademacherBias (p : ℝ) i)
      (NNReal.mk ((Real.sqrt ((p : ℝ) * (1 - (p : ℝ))))⁻¹ ^ 2) (sq_nonneg _) *
        Real.toNNReal (2 * kearnsSaulConst p)) (bernoulliHomMeasure ι p) := hfun ▸ hscaled
  have hparam :
      NNReal.mk ((Real.sqrt ((p : ℝ) * (1 - (p : ℝ))))⁻¹ ^ 2) (sq_nonneg _) *
        Real.toNNReal (2 * kearnsSaulConst p) = Real.toNNReal (kkHyperconst p) := by
    have hpq : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
    have hks : 0 ≤ 2 * kearnsSaulConst p :=
      mul_nonneg two_pos.le (kearnsSaulConst_pos ⟨hp0, hp1⟩).le
    rw [← NNReal.coe_inj, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hks,
      Real.coe_toNNReal _ (kkHyperconst_pos ⟨hp0, hp1⟩).le, inv_pow, Real.sq_sqrt hpq.le,
      kkHyperconst_def, div_eq_inv_mul, mul_comm]
  rwa [hparam] at hscaled'

/-- Degree-one Keller–Kindler large-deviation tail estimate for linear combinations of
standardized biased Bernoulli coordinates `rademacherBias`. -/
theorem biased_linear_tail {ι : Type*} (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (S : Finset ι) (c : ι → ℝ)
    (hc : ∑ i ∈ S, c i ^ 2 = 1) {t : ℝ}
    (ht : Real.sqrt (2 * kkHyperconst p * Real.exp 1) ≤ t) :
    (bernoulliHomMeasure ι p).real {x | t ≤ |∑ i ∈ S, c i * rademacherBias (p : ℝ) i x|} ≤
      Real.exp (-t ^ 2 / (2 * kkHyperconst p * Real.exp 1)) := by
  let μ := bernoulliHomMeasure ι p
  let G : (ι → Bool) → ℝ := fun x ↦ ∑ i ∈ S, c i * rademacherBias (p : ℝ) i x
  have hind : iIndepFun (fun i x ↦ c i * rademacherBias (p : ℝ) i x) μ :=
    (iIndepFun_rademacherBias p).comp (fun i y ↦ c i * y) (fun _ ↦ measurable_const_mul _)
  have hsubG_raw := HasSubgaussianMGF.sum_of_iIndepFun hind (s := S)
    (c := fun i ↦ NNReal.mk (c i ^ 2) (sq_nonneg (c i)) * Real.toNNReal (kkHyperconst p))
    fun i _ ↦ (hasSubgaussianMGF_rademacherBias p hp0 hp1 i).const_mul (c i)
  have hkk : 0 < kkHyperconst p := kkHyperconst_pos ⟨hp0, hp1⟩
  have hparam :
      ∑ i ∈ S, (NNReal.mk (c i ^ 2) (sq_nonneg (c i)) * Real.toNNReal (kkHyperconst p)) =
        Real.toNNReal (kkHyperconst p) := by
    rw [← NNReal.coe_inj, NNReal.coe_sum]
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hkk.le]
    rw [← Finset.sum_mul, hc, one_mul]
  have hsubG : HasSubgaussianMGF G (Real.toNNReal (kkHyperconst p)) μ := hparam ▸ hsubG_raw
  have ht0 : 0 ≤ t := (Real.sqrt_nonneg _).trans ht
  have hpos_tail := hsubG.measure_ge_le ht0
  have hneg_tail := hsubG.neg.measure_ge_le ht0
  rw [Real.coe_toNNReal _ hkk.le] at hpos_tail hneg_tail
  have hsub : {x : ι → Bool | t ≤ |G x|} ⊆ {x | t ≤ G x} ∪ {x | t ≤ (-G) x} := fun x hx ↦ by
    rcases le_abs.mp (show t ≤ |G x| from hx) with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa using h)
  have hunion : μ.real {x | t ≤ |G x|} ≤ 2 * Real.exp (-t ^ 2 / (2 * kkHyperconst p)) := by
    calc μ.real {x | t ≤ |G x|}
        ≤ μ.real ({x | t ≤ G x} ∪ {x | t ≤ (-G) x}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ μ.real {x | t ≤ G x} + μ.real {x | t ≤ (-G) x} := measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-t ^ 2 / (2 * kkHyperconst p)) := by linarith
  have he_le : Real.exp 1 ≤ t ^ 2 / (2 * kkHyperconst p) := by
    have hsq : 2 * kkHyperconst p * Real.exp 1 ≤ t ^ 2 := by
      have hs0 := Real.sqrt_nonneg (2 * kkHyperconst p * Real.exp 1)
      calc 2 * kkHyperconst p * Real.exp 1
          = Real.sqrt (2 * kkHyperconst p * Real.exp 1) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ t ^ 2 := sq_le_sq' (by linarith) ht
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  let u : ℝ := t ^ 2 / (2 * kkHyperconst p)
  have hlog2_lt : Real.log 2 < u * (1 - (Real.exp 1)⁻¹) := by
    have h1_sub : 0 < 1 - (Real.exp 1)⁻¹ :=
      sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith [Real.exp_one_gt_two]))
    have hlog2 : Real.log 2 < 1 := by
      calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log two_pos Real.exp_one_gt_two
        _ = 1 := Real.log_exp 1
    have hexp_mul : 1 < Real.exp 1 * (1 - (Real.exp 1)⁻¹) := by
      have hne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hsub : Real.exp 1 * (1 - (Real.exp 1)⁻¹) = Real.exp 1 - 1 := by field_simp [hne]
      linarith [Real.exp_one_gt_two]
    exact hlog2.trans (hexp_mul.trans_le (mul_le_mul_of_nonneg_right he_le h1_sub.le))
  have hexp_step : 2 * Real.exp (-u) ≤ Real.exp (-u / Real.exp 1) := by
    calc 2 * Real.exp (-u)
        = Real.exp (Real.log 2) * Real.exp (-u) := by rw [Real.exp_log two_pos]
      _ = Real.exp (Real.log 2 - u) := by rw [← Real.exp_add, sub_eq_add_neg]
      _ ≤ Real.exp (-u / Real.exp 1) := by
          rw [Real.exp_le_exp]
          have hlin : Real.log 2 - u ≤ -(u * (Real.exp 1)⁻¹) := by linarith
          simpa [div_eq_mul_inv, neg_mul] using hlin
  calc μ.real {x | t ≤ |G x|}
      ≤ 2 * Real.exp (-u) := by simpa only [u, neg_div] using hunion
    _ ≤ Real.exp (-u / Real.exp 1) := hexp_step
    _ = Real.exp (-t ^ 2 / (2 * kkHyperconst p * Real.exp 1)) := by
        congr 1; simp only [u]; ring

end RarePivotAndTail

/-! ### Biased Talagrand rare-pivotality lemma -/

section RareTalagrand

private lemma splitSet_symm_le_of_snd_le {ι : Type*} (S : Set ι) (u : S → Bool)
    {v v' : (Sᶜ : Set ι) → Bool} (hvv' : v ≤ v') :
    (splitSetMeasurableEquiv S).symm (u, v) ≤ (splitSetMeasurableEquiv S).symm (u, v') := by
  intro i
  by_cases hi : i ∈ S
  · rw [splitSetMeasurableEquiv_symm_apply_of_mem S (u, v) hi,
      splitSetMeasurableEquiv_symm_apply_of_mem S (u, v') hi]
  · rw [splitSetMeasurableEquiv_symm_apply_of_notMem S (u, v) hi,
      splitSetMeasurableEquiv_symm_apply_of_notMem S (u, v') hi]
    exact hvv' ⟨i, hi⟩

private lemma setCoord_splitSet_symm {ι : Type*} (S : Set ι) (u : S → Bool)
    (v : (Sᶜ : Set ι) → Bool) (k' : (Sᶜ : Set ι)) (b : Bool) :
    setCoord ((splitSetMeasurableEquiv S).symm (u, v)) (k' : ι) b =
      (splitSetMeasurableEquiv S).symm (u, setCoord v k' b) := by
  ext i
  by_cases hi : i ∈ S
  · have hne : i ≠ (k' : ι) := fun h ↦ k'.2 (by simpa [h] using hi)
    rw [setCoord_of_ne _ b hne, splitSetMeasurableEquiv_symm_apply_of_mem S (u, v) hi,
      splitSetMeasurableEquiv_symm_apply_of_mem S (u, setCoord v k' b) hi]
  · rw [splitSetMeasurableEquiv_symm_apply_of_notMem S (u, setCoord v k' b) hi]
    dsimp only
    by_cases hik : i = (k' : ι)
    · have hksub : (⟨i, hi⟩ : (Sᶜ : Set ι)) = k' := Subtype.ext hik
      rw [hksub, setCoord_same]
      conv_lhs => rw [hik]
      rw [setCoord_same]
    · have hne' : (⟨i, hi⟩ : (Sᶜ : Set ι)) ≠ k' := fun h ↦ hik (congrArg Subtype.val h)
      rw [setCoord_of_ne _ b hik, splitSetMeasurableEquiv_symm_apply_of_notMem S (u, v) hi]
      dsimp only
      rw [setCoord_of_ne v b hne']

/-- Biased Talagrand rare-pivotality bound (`lem:biased-rare-talagrand`). -/
theorem biased_rare_talagrand {ι : Type*} [Finite ι] (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {Is J : Finset ι} (hIJ : Disjoint Is J)
    {A : Set (ι → Bool)} (hA : IsUpperSet A) {s : ℝ} (hs : 0 < s) :
    (p : ℝ) * (1 - (p : ℝ)) * ∑ k ∈ rarePivotSet p Is J A s, coordInf p A k ^ 2 ≤
      Real.exp 1 * (bernoulliHomMeasure ι p).real A *
        Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let S : Set ι := (Is : Set ι)
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (Sᶜ : Set ι) := Fintype.ofFinite (Sᶜ : Set ι)
  let e := splitSetMeasurableEquiv S
  let μ := bernoulliHomMeasure ι p
  let μI := bernoulliHomMeasure S p
  let μIc := bernoulliHomMeasure (Sᶜ : Set ι) p
  have mp : MeasurePreserving e μ (μI.prod μIc) := by
    simpa only [μ, μI, μIc, bernoulliHomMeasure_def] using
      measurePreserving_splitSetMeasurableEquiv (fun _ : ι ↦ p) S
  let A_u : (S → Bool) → Set ((Sᶜ : Set ι) → Bool) := fun u ↦ {v | e.symm (u, v) ∈ A}
  have hAu (u : S → Bool) : IsUpperSet (A_u u) := fun v v' hle hv ↦
    hA (splitSet_symm_le_of_snd_le S u hle) hv
  have hsens_eq (u : S → Bool) (v : (Sᶜ : Set ι) → Bool) (k' : (Sᶜ : Set ι)) :
      e.symm (u, v) ∈ sensitiveSet A (k' : ι) ↔ v ∈ sensitiveSet (A_u u) k' := by
    simp only [mem_sensitiveSet, A_u, Set.mem_ofPred_eq]
    dsimp only [e]; simp_rw [setCoord_splitSet_symm]
  have hint_prod (f : (ι → Bool) → ℝ) :
      ∫ u, (∫ v, f (e.symm (u, v)) ∂μIc) ∂μI = ∫ x, f x ∂μ :=
    (integral_prod (fun z ↦ f (e.symm z)) Integrable.of_finite).symm.trans
      (mp.symm.integral_comp' f)
  let h : (Sᶜ : Set ι) → (S → Bool) → ℝ := fun k' u ↦ coordInf p (A_u u) k'
  have hint_A : ∫ u, μIc.real (A_u u) ∂μI = μ.real A := by
    calc ∫ u, μIc.real (A_u u) ∂μI
        = ∫ u, (∫ v, A.indicator (1 : (ι → Bool) → ℝ) (e.symm (u, v)) ∂μIc) ∂μI := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
          dsimp only; rw [← integral_indicator_one (measurableSet_boolFun _)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
          by_cases hv : e.symm (u, v) ∈ A <;> simp [A_u, hv]
      _ = ∫ x, A.indicator (1 : (ι → Bool) → ℝ) x ∂μ := hint_prod _
      _ = μ.real A := integral_indicator_one (measurableSet_boolFun A)
  have hint_hk (k' : (Sᶜ : Set ι)) : ∫ u, h k' u ∂μI = coordInf p A (k' : ι) := by
    calc ∫ u, h k' u ∂μI
        = ∫ u, (∫ v, (sensitiveSet A (k' : ι)).indicator (1 : (ι → Bool) → ℝ)
            (e.symm (u, v)) ∂μIc) ∂μI := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
          dsimp only [h]; rw [coordInf_def, ← integral_indicator_one (measurableSet_boolFun _)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
          by_cases hv : v ∈ sensitiveSet (A_u u) k'
          · simp [hv, (hsens_eq u v k').mpr hv]
          · simp [hv, mt (hsens_eq u v k').mp hv]
      _ = ∫ x, (sensitiveSet A (k' : ι)).indicator (1 : (ι → Bool) → ℝ) x ∂μ := hint_prod _
      _ = coordInf p A (k' : ι) := by
          rw [integral_indicator_one (measurableSet_boolFun _), coordInf_def]
  have hint_r_hk (k' : (Sᶜ : Set ι)) {i : ι} (hi : i ∈ S) :
      ∫ x in sensitiveSet A (k' : ι), rademacherBias (p : ℝ) i x ∂μ =
        ∫ u, rademacherBias (p : ℝ) ⟨i, hi⟩ u * h k' u ∂μI := by
    have hrad (u : S → Bool) (v : (Sᶜ : Set ι) → Bool) :
        rademacherBias (p : ℝ) i (e.symm (u, v)) = rademacherBias (p : ℝ) ⟨i, hi⟩ u := by
      dsimp only [e]
      rw [rademacherBias_def, rademacherBias_def,
        splitSetMeasurableEquiv_symm_apply_of_mem S _ hi]
    calc ∫ x in sensitiveSet A (k' : ι), rademacherBias (p : ℝ) i x ∂μ
        = ∫ x, (sensitiveSet A (k' : ι)).indicator (rademacherBias (p : ℝ) i) x ∂μ :=
          (integral_indicator (measurableSet_boolFun _)).symm
      _ = ∫ u, (∫ v, (sensitiveSet A (k' : ι)).indicator (rademacherBias (p : ℝ) i)
            (e.symm (u, v)) ∂μIc) ∂μI := (hint_prod _).symm
      _ = ∫ u, rademacherBias (p : ℝ) ⟨i, hi⟩ u * h k' u ∂μI := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
          dsimp only [h]
          rw [coordInf_def, ← integral_indicator_one (measurableSet_boolFun _),
            ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
          by_cases hv : v ∈ sensitiveSet (A_u u) k'
          · simp [hv, (hsens_eq u v k').mpr hv, hrad u v]
          · simp [hv, mt (hsens_eq u v k').mp hv]
  have hpq : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  have hsum_hk_sq : (p : ℝ) * (1 - (p : ℝ)) *
      ∑ k ∈ J.attach, ∫ u, h ⟨k.1, Finset.disjoint_right.mp hIJ k.2⟩ u ^ 2 ∂μI ≤ μ.real A := by
    have hpt_u (u : S → Bool) : (p : ℝ) * (1 - (p : ℝ)) *
        ∑ k ∈ J.attach, h ⟨k.1, Finset.disjoint_right.mp hIJ k.2⟩ u ^ 2 ≤ μIc.real (A_u u) := by
      let f_inj : {x // x ∈ J} → (Sᶜ : Set ι) := fun k ↦ ⟨k.1, Finset.disjoint_right.mp hIJ k.2⟩
      have hinj : Function.Injective f_inj := fun a b hab ↦
        Subtype.ext (congrArg (fun x : (Sᶜ : Set ι) ↦ x.1) hab)
      have hsub_sum : ∑ k ∈ J.attach, h (f_inj k) u ^ 2 ≤
          ∑ k' : (Sᶜ : Set ι), coordInf p (A_u u) k' ^ 2 := by
        rw [← Finset.sum_image (f := fun k' ↦ coordInf p (A_u u) k' ^ 2)
          fun a _ b _ hab ↦ hinj hab]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      exact (mul_le_mul_of_nonneg_left hsub_sum hpq.le).trans
        (pq_mul_sum_sq_coordInf_le p (hAu u))
    have hint_le := integral_mono (μ := μI) Integrable.of_finite Integrable.of_finite hpt_u
    rwa [integral_const_mul, integral_sum _ (fun _ _ ↦ Integrable.of_finite), hint_A] at hint_le
  let H : ι → ℝ := fun k ↦
    if hkJ : k ∈ J then ∫ u, h ⟨k, Finset.disjoint_right.mp hIJ hkJ⟩ u ^ 2 ∂μI else 0
  have hL_le_J : (p : ℝ) * (1 - (p : ℝ)) * ∑ k ∈ rarePivotSet p Is J A s, H k ≤ μ.real A := by
    have hJ_le : (p : ℝ) * (1 - (p : ℝ)) * ∑ k ∈ J, H k ≤ μ.real A := by
      rw [← Finset.sum_attach (s := J) (f := H)]
      have h2 : ∑ k ∈ J.attach, H k.1 =
          ∑ k ∈ J.attach, ∫ u, h ⟨k.1, Finset.disjoint_right.mp hIJ k.2⟩ u ^ 2 ∂μI :=
        Finset.sum_congr rfl fun k _ ↦ by simp [H, k.2]
      exact h2 ▸ hsum_hk_sq
    have hsub_sum : ∑ k ∈ rarePivotSet p Is J A s, H k ≤ ∑ k ∈ J, H k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦ by
        by_cases hkJ : k ∈ J <;> simp only [H, hkJ, ↓reduceDIte, le_rfl]
        exact integral_nonneg fun _ ↦ sq_nonneg _
    exact (mul_le_mul_of_nonneg_left hsub_sum hpq.le).trans hJ_le
  have hkk : 0 < kkHyperconst p := kkHyperconst_pos ⟨hp0, hp1⟩
  by_cases hs_large : 2 * Real.sqrt (2 * kkHyperconst p * Real.exp 1) ≤ s
  · have hterm_le (k : ι) (hkL : k ∈ rarePivotSet p Is J A s) :
        coordInf p A k ^ 2 ≤
          2 * Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1)) * H k := by
      obtain ⟨hkJ, hlt_N⟩ := mem_rarePivotSet.mp hkL
      let k' : (Sᶜ : Set ι) := ⟨k, Finset.disjoint_right.mp hIJ hkJ⟩
      let N : ℝ := Real.sqrt (∑ i ∈ Is,
        (∫ x in sensitiveSet A k, rademacherBias (p : ℝ) i x ∂μ) ^ 2)
      have hN_pos : 0 < N := (mul_nonneg hs.le (coordInf_nonneg p A k)).trans_lt hlt_N
      let c' : S → ℝ := fun i' ↦
        (∫ x in sensitiveSet A k, rademacherBias (p : ℝ) i'.1 x ∂μ) / N
      have hsum_I_eq (f : ι → ℝ) : (∑ i' : S, f i'.1) = ∑ i ∈ Is, f i :=
        Finset.sum_bij (fun i' _ ↦ i'.1) (fun i' _ ↦ i'.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      have hc' : ∑ i' : S, c' i' ^ 2 = 1 := by
        have hsum_I : ∑ i' : S,
            (∫ x in sensitiveSet A k, rademacherBias (p : ℝ) i'.1 x ∂μ) ^ 2 = N ^ 2 := by
          rw [hsum_I_eq (fun i ↦ (∫ x in sensitiveSet A k, rademacherBias (p : ℝ) i x ∂μ) ^ 2),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp only [c', div_pow, ← Finset.sum_div, hsum_I]
        exact div_self (pow_ne_zero 2 hN_pos.ne')
      let G : (S → Bool) → ℝ := fun u ↦ ∑ i' : S, c' i' * rademacherBias (p : ℝ) i' u
      have hEGh : ∫ u, G u * h k' u ∂μI = N := by
        have hsum_eq : (fun u ↦ G u * h k' u) =
            fun u ↦ ∑ i' : S, c' i' * (rademacherBias (p : ℝ) i' u * h k' u) := by
          ext u; simp only [G, Finset.sum_mul]; exact Finset.sum_congr rfl fun i' _ ↦ by ring
        rw [hsum_eq, integral_sum _ (fun _ _ ↦ Integrable.of_finite)]
        have hterm : ∑ i' : S, ∫ u, c' i' * (rademacherBias (p : ℝ) i' u * h k' u) ∂μI =
            ∑ i' : S, (∫ x in sensitiveSet A k, rademacherBias (p : ℝ) i'.1 x ∂μ) ^ 2 / N :=
          Finset.sum_congr rfl fun i' _ ↦ by
            rw [integral_const_mul, ← hint_r_hk k' i'.2]; simp only [c']; ring
        have hN_sq :
            ∑ i ∈ Is, (∫ x in sensitiveSet A k, rademacherBias (p : ℝ) i x ∂μ) ^ 2 = N ^ 2 :=
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
        rw [hterm, ← Finset.sum_div,
          hsum_I_eq (fun i ↦ (∫ x in sensitiveSet A k, rademacherBias (p : ℝ) i x ∂μ) ^ 2),
          hN_sq, sq, mul_div_cancel_right₀ _ hN_pos.ne']
      have hEG_abs : s * coordInf p A k < ∫ u, |G u| * h k' u ∂μI := by
        refine (show s * coordInf p A k < N from hlt_N).trans_le ?_
        rw [← hEGh]
        exact integral_mono Integrable.of_finite Integrable.of_finite fun u ↦
          mul_le_mul_of_nonneg_right (le_abs_self (G u)) (coordInf_nonneg p (A_u u) k')
      have hlow : ∫ u, (if |G u| ≤ s / 2 then |G u| * h k' u else 0) ∂μI ≤
          (s / 2) * coordInf p A k := by
        have hmono : ∫ u, (if |G u| ≤ s / 2 then |G u| * h k' u else 0) ∂μI ≤
            ∫ u, (s / 2) * h k' u ∂μI := by
          refine integral_mono Integrable.of_finite Integrable.of_finite fun u ↦ ?_
          by_cases hu : |G u| ≤ s / 2
          · simp only [hu, ↓reduceIte]
            exact mul_le_mul_of_nonneg_right hu (coordInf_nonneg p (A_u u) k')
          · simp only [hu, ↓reduceIte]
            exact mul_nonneg (by positivity) (coordInf_nonneg p (A_u u) k')
        rwa [integral_const_mul, hint_hk k'] at hmono
      have hhigh : (s / 2) * coordInf p A k ≤
          ∫ u, (if s / 2 < |G u| then |G u| else 0) * h k' u ∂μI := by
        have hsplit : (fun u ↦ |G u| * h k' u) =
            fun u ↦ (if |G u| ≤ s / 2 then |G u| * h k' u else 0) +
              (if s / 2 < |G u| then |G u| else 0) * h k' u := by
          ext u; by_cases hu : |G u| ≤ s / 2 <;> simp [hu, not_lt.mpr, lt_of_not_ge]
        have hadd := hsplit ▸ hEG_abs
        rw [integral_add Integrable.of_finite Integrable.of_finite] at hadd
        linarith
      have hcs : (s / 2 * coordInf p A k) ^ 2 ≤
          (∫ u, (if s / 2 < |G u| then G u ^ 2 else 0) ∂μI) * ∫ u, h k' u ^ 2 ∂μI := by
        have hsq_le : (s / 2 * coordInf p A k) ^ 2 ≤
            (∫ u, (if s / 2 < |G u| then |G u| else 0) * h k' u ∂μI) ^ 2 :=
          sq_le_sq' (by linarith [mul_nonneg (by positivity : 0 ≤ s / 2) (coordInf_nonneg p A k)])
            hhigh
        have hcs' := integral_mul_sq_le_sq_mul_sq μI
          (fun u ↦ if s / 2 < |G u| then |G u| else 0) (fun u ↦ h k' u)
        have hsq_fn : (fun u ↦ (if s / 2 < |G u| then |G u| else 0) ^ 2) =
            fun u ↦ if s / 2 < |G u| then G u ^ 2 else 0 := by
          ext u; by_cases hu : s / 2 < |G u| <;> simp [hu, sq_abs]
        exact hsq_le.trans (hsq_fn ▸ hcs')
      let M : ℝ := max ((s / 2) ^ 2) (∑ u : S → Bool, G u ^ 2)
      have haM : (s / 2) ^ 2 ≤ M := le_max_left _ _
      have hGM (u : S → Bool) : G u ^ 2 ≤ M :=
        (Finset.single_le_sum (fun v _ ↦ sq_nonneg (G v)) (Finset.mem_univ u)).trans
          (le_max_right _ _)
      have hcake := layer_cake_sq_indicator μI G (by positivity : 0 < s / 2) haM hGM
      have ht_half : Real.sqrt (2 * kkHyperconst p * Real.exp 1) ≤ s / 2 := by linarith
      have hBe : 2 * kkHyperconst p * Real.exp 1 ≤ (s / 2) ^ 2 := by
        have h0 := Real.sqrt_nonneg (2 * kkHyperconst p * Real.exp 1)
        calc 2 * kkHyperconst p * Real.exp 1
            = Real.sqrt (2 * kkHyperconst p * Real.exp 1) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
          _ ≤ (s / 2) ^ 2 := sq_le_sq' (by linarith) ht_half
      have htail0 : μI.real {u | s / 2 < |G u|} ≤
          Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1)) := by
        have hsub : {u : S → Bool | s / 2 < |G u|} ⊆ {u | s / 2 ≤ |G u|} :=
          fun _ (h : s / 2 < |G _|) ↦ le_of_lt h
        calc μI.real {u | s / 2 < |G u|}
            ≤ μI.real {u | s / 2 ≤ |G u|} := measureReal_mono hsub (measure_ne_top _ _)
          _ ≤ Real.exp (-(s / 2) ^ 2 / (2 * kkHyperconst p * Real.exp 1)) :=
              biased_linear_tail p hp0 hp1 Finset.univ c' hc' ht_half
          _ = Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1)) := by congr 1; ring
      have htail_int : ∫ t in ((s / 2) ^ 2)..M, μI.real {u | Real.sqrt t ≤ |G u|} ≤
          (2 * kkHyperconst p * Real.exp 1) *
            Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1)) := by
        have hint1 : IntervalIntegrable (fun t ↦ μI.real {u | Real.sqrt t ≤ |G u|})
            volume ((s / 2) ^ 2) M := by
          have heq : (fun t ↦ μI.real {u | Real.sqrt t ≤ |G u|}) = ∑ u : S → Bool,
              μI.real {u} • (fun t ↦ if Real.sqrt t ≤ |G u| then (1 : ℝ) else 0) := by
            ext t; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            exact measureReal_setOf_eq_sum μI (fun u ↦ Real.sqrt t ≤ |G u|)
          rw [heq]
          exact IntervalIntegrable.sum Finset.univ fun u _ ↦ (intervalIntegrable_ite_of_measurable
            (measurableSet_le Real.continuous_sqrt.measurable measurable_const) 1 _ _).smul _
        have hint2 : IntervalIntegrable
            (fun t ↦ Real.exp (-t / (2 * kkHyperconst p * Real.exp 1))) volume ((s / 2) ^ 2) M :=
          (Real.continuous_exp.comp (continuous_neg.div_const _)).intervalIntegrable _ _
        have hmono := intervalIntegral.integral_mono_on_of_le_Ioo haM hint1 hint2 fun t ht ↦ by
          have hsqrt_t : Real.sqrt (2 * kkHyperconst p * Real.exp 1) ≤ Real.sqrt t :=
            Real.sqrt_le_sqrt (hBe.trans ht.1.le)
          calc μI.real {u | Real.sqrt t ≤ |G u|}
              ≤ Real.exp (-(Real.sqrt t) ^ 2 / (2 * kkHyperconst p * Real.exp 1)) :=
                biased_linear_tail p hp0 hp1 Finset.univ c' hc' hsqrt_t
            _ = Real.exp (-t / (2 * kkHyperconst p * Real.exp 1)) := by
                rw [Real.sq_sqrt (le_trans (sq_nonneg _) ht.1.le)]
        have hle := intervalIntegral_exp_neg_div_le (c := 2 * kkHyperconst p * Real.exp 1)
          (a := (s / 2) ^ 2) (b := M) (by positivity)
        refine hmono.trans (hle.trans_eq ?_); congr 2; ring
      have hG_bd : ∫ u, (if s / 2 < |G u| then G u ^ 2 else 0) ∂μI ≤
          (s ^ 2 / 2) * Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1)) := by
        have hBe4 : 2 * kkHyperconst p * Real.exp 1 ≤ s ^ 2 / 4 := by linarith
        calc ∫ u, (if s / 2 < |G u| then G u ^ 2 else 0) ∂μI
            = (s / 2) ^ 2 * μI.real {u | s / 2 < |G u|} +
                ∫ t in ((s / 2) ^ 2)..M, μI.real {u | Real.sqrt t ≤ |G u|} := hcake
          _ ≤ (s / 2) ^ 2 * Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1)) +
                (2 * kkHyperconst p * Real.exp 1) *
                  Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1)) :=
              add_le_add (mul_le_mul_of_nonneg_left htail0 (sq_nonneg _)) htail_int
          _ = ((s ^ 2 / 4) + 2 * kkHyperconst p * Real.exp 1) *
                Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1)) := by ring
          _ ≤ (s ^ 2 / 2) * Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      have hh2_nn : 0 ≤ ∫ u, h k' u ^ 2 ∂μI := integral_nonneg fun _ ↦ sq_nonneg _
      have hs4 : 0 < s ^ 2 / 4 := by positivity
      have hprod : (s ^ 2 / 4) * coordInf p A k ^ 2 ≤
          ((s ^ 2 / 2) * Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1))) *
            ∫ u, h k' u ^ 2 ∂μI := by
        have h1 : (s / 2 * coordInf p A k) ^ 2 = (s ^ 2 / 4) * coordInf p A k ^ 2 := by ring
        exact h1 ▸ hcs.trans (mul_le_mul_of_nonneg_right hG_bd hh2_nn)
      rw [← le_div_iff₀' hs4] at hprod
      refine hprod.trans_eq ?_
      simp only [H, hkJ, ↓reduceDIte, k']
      field_simp [hs.ne']; norm_num; ring
    have hsum_L : (p : ℝ) * (1 - (p : ℝ)) *
        ∑ k ∈ rarePivotSet p Is J A s, coordInf p A k ^ 2 ≤
        2 * Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1)) * μ.real A := by
      calc (p : ℝ) * (1 - (p : ℝ)) * ∑ k ∈ rarePivotSet p Is J A s, coordInf p A k ^ 2
          = ∑ k ∈ rarePivotSet p Is J A s, (p : ℝ) * (1 - (p : ℝ)) * coordInf p A k ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ ∑ k ∈ rarePivotSet p Is J A s, (p : ℝ) * (1 - (p : ℝ)) *
              (2 * Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1)) * H k) :=
            Finset.sum_le_sum fun k hkL ↦ mul_le_mul_of_nonneg_left (hterm_le k hkL) hpq.le
        _ = 2 * Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1)) *
              ((p : ℝ) * (1 - (p : ℝ)) * ∑ k ∈ rarePivotSet p Is J A s, H k) := by
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ 2 * Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1)) * μ.real A :=
            mul_le_mul_of_nonneg_left hL_le_J (by positivity)
    calc (p : ℝ) * (1 - (p : ℝ)) * ∑ k ∈ rarePivotSet p Is J A s, coordInf p A k ^ 2
        ≤ 2 * Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1)) * μ.real A := hsum_L
      _ ≤ Real.exp 1 * μ.real A * Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1)) := by
          have hmul := mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le
            (mul_nonneg (Real.exp_pos (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1))).le
              (measureReal_nonneg : 0 ≤ μ.real A))
          linarith
  · have hs_lt : s < 2 * Real.sqrt (2 * kkHyperconst p * Real.exp 1) := lt_of_not_ge hs_large
    have hs_sq : s ^ 2 ≤ 8 * kkHyperconst p * Real.exp 1 := by
      have h1 : s ^ 2 < (2 * Real.sqrt (2 * kkHyperconst p * Real.exp 1)) ^ 2 :=
        sq_lt_sq' (by linarith) hs_lt
      have h2 : (2 * Real.sqrt (2 * kkHyperconst p * Real.exp 1)) ^ 2 =
          8 * kkHyperconst p * Real.exp 1 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      linarith
    have hexp_ge : 1 ≤ Real.exp 1 * Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1)) := by
      have hdiv : -1 ≤ -s ^ 2 / (8 * kkHyperconst p * Real.exp 1) := by
        rwa [neg_div, neg_le_neg_iff, div_le_one (by positivity)]
      calc (1 : ℝ) = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add]; simp
        _ ≤ Real.exp 1 * Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv) (Real.exp_pos 1).le
    have hjensen_sum : (p : ℝ) * (1 - (p : ℝ)) *
        ∑ k ∈ rarePivotSet p Is J A s, coordInf p A k ^ 2 ≤ μ.real A := by
      calc (p : ℝ) * (1 - (p : ℝ)) * ∑ k ∈ rarePivotSet p Is J A s, coordInf p A k ^ 2
          ≤ (p : ℝ) * (1 - (p : ℝ)) * ∑ k ∈ rarePivotSet p Is J A s, H k := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hkL ↦ ?_) hpq.le
            have hkJ := (mem_rarePivotSet.mp hkL).1
            simp only [H, hkJ, ↓reduceDIte]
            rw [← hint_hk ⟨k, Finset.disjoint_right.mp hIJ hkJ⟩]
            exact sq_integral_le_integral_sq μI _
        _ ≤ μ.real A := hL_le_J
    calc (p : ℝ) * (1 - (p : ℝ)) * ∑ k ∈ rarePivotSet p Is J A s, coordInf p A k ^ 2
        ≤ μ.real A := hjensen_sum
      _ = 1 * μ.real A := (one_mul _).symm
      _ ≤ (Real.exp 1 * Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1))) * μ.real A :=
          mul_le_mul_of_nonneg_right hexp_ge measureReal_nonneg
      _ = Real.exp 1 * μ.real A * Real.exp (-s ^ 2 / (8 * kkHyperconst p * Real.exp 1)) := by ring

end RareTalagrand

/-! ### Biased decoupled estimate and coordinate selection -/

section DecoupledEstimate

private lemma rare_fixed_partition {ι : Type*} [Finite ι] (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {U V : Finset ι} (hUV : Disjoint U V)
    {A B : Set (ι → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    ∑ j ∈ V, ∑ i ∈ U,
      |(∫ x in sensitiveSet A j, rademacherBias (p : ℝ) i x ∂(bernoulliHomMeasure ι p)) *
       (∫ x in sensitiveSet B j, rademacherBias (p : ℝ) i x ∂(bernoulliHomMeasure ι p))| ≤
      16 * Real.exp 1 * kkHyperconst p * (∑ j ∈ V, coordInf p A j * coordInf p B j) *
        Real.log (2 * Real.exp (3 / 2) *
          Real.sqrt ((bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B) /
          ((p : ℝ) * (1 - (p : ℝ)) * (∑ j ∈ V, coordInf p A j * coordInf p B j))) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let μ := bernoulliHomMeasure ι p
  let β : ι → ι → Set (ι → Bool) → ℝ := fun k i E ↦
    ∫ x in sensitiveSet E k, rademacherBias (p : ℝ) i x ∂μ
  let a : ι → ℝ := fun j ↦ ∑ i ∈ U, |β j i A * β j i B|
  let w : ι → ℝ := fun j ↦ coordInf p A j * coordInf p B j
  let I_V : ℝ := ∑ j ∈ V, w j
  have ha_zero_of_w_zero (j : ι) (hj : w j = 0) : a j = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases mul_eq_zero.mp hj with h0 | h0
    · dsimp only [β]; rw [setIntegral_eq_zero_of_coordInf_eq_zero p A j i h0, zero_mul, abs_zero]
    · dsimp only [β]; rw [setIntegral_eq_zero_of_coordInf_eq_zero p B j i h0, mul_zero, abs_zero]
  by_cases hIV : I_V = 0
  · have hw0 : ∀ j ∈ V, w j = 0 := fun j hj ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        mul_nonneg (coordInf_nonneg p A _) (coordInf_nonneg p B _)).mp hIV j hj
    have hlhs : ∑ j ∈ V, a j = 0 := Finset.sum_eq_zero fun j hj ↦ ha_zero_of_w_zero j (hw0 j hj)
    change ∑ j ∈ V, a j ≤ _ * I_V * Real.log (_ / (_ * I_V))
    rw [hlhs, hIV, mul_zero, zero_mul]
  have hIV_pos : 0 < I_V := lt_of_le_of_ne
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (coordInf_nonneg p A j) (coordInf_nonneg p B j))
    (Ne.symm hIV)
  let R : ℝ := Real.sqrt (μ.real A * μ.real B)
  have hpq : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  have hpq_IV_le_R : (p : ℝ) * (1 - (p : ℝ)) * I_V ≤ R := by
    have hle : I_V ≤ totalInfProduct p A B := by
      rw [totalInfProduct_def]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦
        mul_nonneg (coordInf_nonneg p A _) (coordInf_nonneg p B _)
    exact (mul_le_mul_of_nonneg_left hle hpq.le).trans
      (pq_mul_totalInfProduct_le_sqrt_mul p hA hB)
  have hR_pos : 0 < R := (mul_pos hpq hIV_pos).trans_le hpq_IV_le_R
  have hkk : 0 < kkHyperconst p := kkHyperconst_pos ⟨hp0, hp1⟩
  have hexp_half : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
    rw [← Real.sqrt_sq (Real.exp_pos (1 / 2)).le, sq, ← Real.exp_add]; norm_num
  have hexp_32 : Real.sqrt (Real.exp 1) * Real.exp 1 = Real.exp (3 / 2) := by
    rw [hexp_half, ← Real.exp_add]; norm_num
  have hsqrt_e_gt1 : 1 < 2 * Real.sqrt (Real.exp 1) := by
    have h1 : (1 : ℝ) ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
    linarith [hexp_half]
  let t₀ : ℝ := 16 * kkHyperconst p * Real.exp 1 *
    Real.log (2 * Real.sqrt (Real.exp 1) * R / ((p : ℝ) * (1 - (p : ℝ)) * I_V))
  have harg_gt1 : 1 < 2 * Real.sqrt (Real.exp 1) * R / ((p : ℝ) * (1 - (p : ℝ)) * I_V) := by
    rw [one_lt_div (mul_pos hpq hIV_pos)]
    calc (p : ℝ) * (1 - (p : ℝ)) * I_V ≤ R := hpq_IV_le_R
      _ < (2 * Real.sqrt (Real.exp 1)) * R := by nlinarith
  have ht₀_pos : 0 < t₀ := mul_pos (by positivity) (Real.log_pos harg_gt1)
  let T_max : ℝ := t₀ + (∑ j ∈ V, a j / w j) + 1
  have hT_lt (j : ι) (hj : j ∈ V) : a j / w j < T_max := by
    have hnn : a j / w j ≤ ∑ k ∈ V, a k / w k := Finset.single_le_sum
      (fun k _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (mul_nonneg (coordInf_nonneg p A k) (coordInf_nonneg p B k))) hj
    linarith
  have ht₀_lt_T : t₀ < T_max := by
    have hnn : 0 ≤ ∑ j ∈ V, a j / w j := Finset.sum_nonneg fun j _ ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (mul_nonneg (coordInf_nonneg p A j) (coordInf_nonneg p B j))
    linarith
  have ha_int (j : ι) (hj : j ∈ V) :
      a j = ∫ t in (0 : ℝ)..T_max, (if t * w j < a j then w j else 0) := by
    by_cases hwj : w j = 0
    · simp [ha_zero_of_w_zero j hwj, hwj]
    · have hwj_pos : 0 < w j := lt_of_le_of_ne
        (mul_nonneg (coordInf_nonneg p A j) (coordInf_nonneg p B j)) (Ne.symm hwj)
      let r : ℝ := a j / w j
      have hr0 : 0 ≤ r := div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hwj_pos.le
      have hms : MeasurableSet {t : ℝ | t * w j < a j} :=
        measurableSet_lt (measurable_id'.mul_const (w j)) measurable_const
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_ite_of_measurable hms (w j) 0 r)
        (intervalIntegrable_ite_of_measurable hms (w j) r T_max)
      have h1 : ∫ t in (0 : ℝ)..r, (if t * w j < a j then w j else 0) = a j := by
        rw [intervalIntegral.integral_congr_Ioo_of_le hr0 (g := fun _ ↦ w j) fun t ht ↦
          ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ((lt_div_iff₀ hwj_pos).mp ht.2))]
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, r]
        exact div_mul_cancel₀ (a j) hwj_pos.ne'
      have h2 : ∫ t in r..T_max, (if t * w j < a j then w j else 0) = 0 := by
        rw [intervalIntegral.integral_congr_Ioo_of_le (hT_lt j hj).le (g := fun _ ↦ (0 : ℝ))
          fun t ht ↦ ite_eq_right_iff.mpr fun hlt ↦ by
            have := (lt_div_iff₀ hwj_pos).mpr hlt; linarith [ht.1]]
        simp
      rw [← hsplit, h1, h2, add_zero]
  have hlhs_int : ∑ j ∈ V, a j =
      ∫ t in (0 : ℝ)..T_max, ∑ j ∈ V, (if t * w j < a j then w j else 0) := by
    have hint : ∀ j ∈ V,
        IntervalIntegrable (fun t ↦ if t * w j < a j then w j else 0) volume 0 T_max :=
      fun j _ ↦ intervalIntegrable_ite_of_measurable
        (measurableSet_lt (measurable_id'.mul_const (w j)) measurable_const) (w j) 0 T_max
    rw [Finset.sum_congr rfl ha_int, ← intervalIntegral.integral_finsetSum hint]
  have hsum_int_able : IntervalIntegrable
      (fun t ↦ ∑ j ∈ V, if t * w j < a j then w j else 0) volume 0 T_max := by
    have heq : (fun t ↦ ∑ j ∈ V, if t * w j < a j then w j else 0) =
        ∑ j ∈ V, (fun t ↦ if t * w j < a j then w j else 0) := by ext t; simp
    rw [heq]
    exact IntervalIntegrable.sum V fun j _ ↦ intervalIntegrable_ite_of_measurable
      (measurableSet_lt (measurable_id'.mul_const (w j)) measurable_const) (w j) 0 T_max
  have hmem_t0 : t₀ ∈ Set.uIcc 0 T_max := Set.Icc_subset_uIcc ⟨ht₀_pos.le, ht₀_lt_T.le⟩
  have hsplit_t0 := intervalIntegral.integral_add_adjacent_intervals
    (hsum_int_able.mono_set (Set.uIcc_subset_uIcc_left hmem_t0))
    (hsum_int_able.mono_set (Set.uIcc_subset_uIcc_right hmem_t0))
  have hpart1 : ∫ t in (0 : ℝ)..t₀, (∑ j ∈ V, if t * w j < a j then w j else 0) ≤ t₀ * I_V := by
    have hle := intervalIntegral.integral_mono_on ht₀_pos.le
      (hsum_int_able.mono_set (Set.uIcc_subset_uIcc_left hmem_t0))
      (intervalIntegrable_const (c := I_V)) fun t _ ↦ Finset.sum_le_sum fun j _ ↦ by
        by_cases h : t * w j < a j <;> simp only [h, ↓reduceIte, le_rfl]
        exact mul_nonneg (coordInf_nonneg p A j) (coordInf_nonneg p B j)
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  have htail_integrand {t : ℝ} (ht : 0 < t) :
      (∑ j ∈ V, if t * w j < a j then w j else 0) ≤
        (2 * Real.sqrt (Real.exp 1) * R / ((p : ℝ) * (1 - (p : ℝ)))) *
          Real.exp (-t / (16 * kkHyperconst p * Real.exp 1)) := by
    let Lt := V.filter fun j ↦ t * w j < a j
    let LA := rarePivotSet p U V A (Real.sqrt t)
    let LB := rarePivotSet p U V B (Real.sqrt t)
    have hfilt : ∑ j ∈ V, (if t * w j < a j then w j else 0) = ∑ j ∈ Lt, w j := by
      rw [← Finset.sum_filter]
    have hcov : Lt ⊆ LA ∪ LB := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rcases hj with ⟨hjV, htw⟩
      by_contra hnot
      rw [Finset.mem_union, not_or] at hnot
      have hsq_bd (E : Set (ι → Bool)) (hnotE : j ∉ rarePivotSet p U V E (Real.sqrt t)) :
          ∑ i ∈ U, β j i E ^ 2 ≤ t * coordInf p E j ^ 2 := by
        have hle : Real.sqrt (∑ i ∈ U, β j i E ^ 2) ≤ Real.sqrt t * coordInf p E j :=
          not_lt.mp fun h ↦ hnotE (mem_rarePivotSet.mpr ⟨hjV, h⟩)
        calc ∑ i ∈ U, β j i E ^ 2
            = Real.sqrt (∑ i ∈ U, β j i E ^ 2) ^ 2 :=
              (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
          _ ≤ (Real.sqrt t * coordInf p E j) ^ 2 :=
              sq_le_sq' (by linarith [Real.sqrt_nonneg (∑ i ∈ U, β j i E ^ 2)]) hle
          _ = t * coordInf p E j ^ 2 := by rw [mul_pow, Real.sq_sqrt ht.le]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq U (fun i ↦ |β j i A|) (fun i ↦ |β j i B|)
      have ha_sq : a j ^ 2 ≤ (t * coordInf p A j ^ 2) * (t * coordInf p B j ^ 2) := by
        have habs : (∑ i ∈ U, |β j i A| * |β j i B|) = a j :=
          Finset.sum_congr rfl fun i _ ↦ (abs_mul _ _).symm
        have hsqa : ∑ i ∈ U, |β j i A| ^ 2 = ∑ i ∈ U, β j i A ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ sq_abs _
        have hsqb : ∑ i ∈ U, |β j i B| ^ 2 = ∑ i ∈ U, β j i B ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ sq_abs _
        rw [habs, hsqa, hsqb] at hcs
        exact hcs.trans (mul_le_mul (hsq_bd A hnot.1) (hsq_bd B hnot.2)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg ht.le (sq_nonneg _)))
      have htw_sq : (t * coordInf p A j ^ 2) * (t * coordInf p B j ^ 2) = (t * w j) ^ 2 := by
        simp only [w]; ring
      have hw_nn : 0 ≤ t * w j :=
        mul_nonneg ht.le (mul_nonneg (coordInf_nonneg p A j) (coordInf_nonneg p B j))
      have hlt_sq : (t * w j) ^ 2 < a j ^ 2 := sq_lt_sq' (by linarith) htw
      linarith
    have hpiece (E F : Set (ι → Bool)) (hE : IsUpperSet E) (hF : IsUpperSet F) :
        (p : ℝ) * (1 - (p : ℝ)) * ∑ j ∈ rarePivotSet p U V E (Real.sqrt t),
          coordInf p E j * coordInf p F j ≤
          Real.sqrt (Real.exp 1) * Real.sqrt (μ.real E * μ.real F) *
            Real.exp (-t / (16 * kkHyperconst p * Real.exp 1)) := by
      let LE := rarePivotSet p U V E (Real.sqrt t)
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq LE (coordInf p E) (coordInf p F)
      have hE_bd := biased_rare_talagrand p hp0 hp1 hUV hE (Real.sqrt_pos.mpr ht)
      have hF_bd : (p : ℝ) * (1 - (p : ℝ)) * ∑ j ∈ LE, coordInf p F j ^ 2 ≤ μ.real F :=
        (mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _) hpq.le).trans
          (pq_mul_sum_sq_coordInf_le p hF)
      have hexp2 : Real.exp (-t / (16 * kkHyperconst p * Real.exp 1)) ^ 2 =
          Real.exp (-(Real.sqrt t) ^ 2 / (8 * kkHyperconst p * Real.exp 1)) := by
        rw [sq, ← Real.exp_add, Real.sq_sqrt ht.le]; congr 1; ring
      rw [mul_pow]
      calc ((p : ℝ) * (1 - (p : ℝ))) ^ 2 * (∑ j ∈ LE, coordInf p E j * coordInf p F j) ^ 2
          ≤ ((p : ℝ) * (1 - (p : ℝ))) ^ 2 *
              ((∑ j ∈ LE, coordInf p E j ^ 2) * (∑ j ∈ LE, coordInf p F j ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = ((p : ℝ) * (1 - (p : ℝ)) * ∑ j ∈ LE, coordInf p E j ^ 2) *
              ((p : ℝ) * (1 - (p : ℝ)) * ∑ j ∈ LE, coordInf p F j ^ 2) := by ring
        _ ≤ (Real.exp 1 * μ.real E *
              Real.exp (-(Real.sqrt t) ^ 2 / (8 * kkHyperconst p * Real.exp 1))) * μ.real F :=
            mul_le_mul hE_bd hF_bd (by positivity) (by positivity)
        _ = (Real.sqrt (Real.exp 1) * Real.sqrt (μ.real E * μ.real F) *
              Real.exp (-t / (16 * kkHyperconst p * Real.exp 1))) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Real.exp_pos 1).le,
              Real.sq_sqrt (mul_nonneg measureReal_nonneg measureReal_nonneg), hexp2]; ring
    have hA_piece : (p : ℝ) * (1 - (p : ℝ)) * ∑ j ∈ LA, w j ≤
        Real.sqrt (Real.exp 1) * R * Real.exp (-t / (16 * kkHyperconst p * Real.exp 1)) :=
      hpiece A B hA hB
    have hB_piece : (p : ℝ) * (1 - (p : ℝ)) * ∑ j ∈ LB, w j ≤
        Real.sqrt (Real.exp 1) * R * Real.exp (-t / (16 * kkHyperconst p * Real.exp 1)) := by
      have h := hpiece B A hB hA
      have hB_comm : ∑ j ∈ LB, coordInf p B j * coordInf p A j = ∑ j ∈ LB, w j :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rwa [hB_comm, mul_comm (μ.real B)] at h
    have hsum_union : ∑ j ∈ Lt, w j ≤ ∑ j ∈ LA, w j + ∑ j ∈ LB, w j :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦
        mul_nonneg (coordInf_nonneg p A _) (coordInf_nonneg p B _)).trans
        (sum_union_le_of_nonneg LA LB fun _ ↦
          mul_nonneg (coordInf_nonneg p A _) (coordInf_nonneg p B _))
    have hpq_Lt : (p : ℝ) * (1 - (p : ℝ)) * ∑ j ∈ Lt, w j ≤
        2 * Real.sqrt (Real.exp 1) * R * Real.exp (-t / (16 * kkHyperconst p * Real.exp 1)) := by
      calc (p : ℝ) * (1 - (p : ℝ)) * ∑ j ∈ Lt, w j
          ≤ (p : ℝ) * (1 - (p : ℝ)) * (∑ j ∈ LA, w j + ∑ j ∈ LB, w j) :=
            mul_le_mul_of_nonneg_left hsum_union hpq.le
        _ = (p : ℝ) * (1 - (p : ℝ)) * ∑ j ∈ LA, w j +
              (p : ℝ) * (1 - (p : ℝ)) * ∑ j ∈ LB, w j := by ring
        _ ≤ 2 * Real.sqrt (Real.exp 1) * R *
              Real.exp (-t / (16 * kkHyperconst p * Real.exp 1)) := by
            linarith [hA_piece, hB_piece]
    rw [← hfilt, ← le_div_iff₀' hpq] at hpq_Lt
    refine hpq_Lt.trans_eq ?_; ring
  have hpart2 : ∫ t in t₀..T_max, (∑ j ∈ V, if t * w j < a j then w j else 0) ≤
      16 * kkHyperconst p * Real.exp 1 * I_V := by
    let C := 2 * Real.sqrt (Real.exp 1) * R / ((p : ℝ) * (1 - (p : ℝ)))
    have hint_rhs : IntervalIntegrable
        (fun t ↦ C * Real.exp (-t / (16 * kkHyperconst p * Real.exp 1))) volume t₀ T_max :=
      ((Real.continuous_exp.comp (continuous_neg.div_const _)).const_mul C).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo ht₀_lt_T.le
      (hsum_int_able.mono_set (Set.uIcc_subset_uIcc_right hmem_t0))
      hint_rhs fun t ht ↦ htail_integrand (ht₀_pos.trans ht.1)
    have hexp_int : ∫ t in t₀..T_max, C * Real.exp (-t / (16 * kkHyperconst p * Real.exp 1)) ≤
        C * (16 * kkHyperconst p * Real.exp 1 *
          Real.exp (-t₀ / (16 * kkHyperconst p * Real.exp 1))) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral_exp_neg_div_le (by positivity)) (by positivity)
    have hexp_t0 : Real.exp (-t₀ / (16 * kkHyperconst p * Real.exp 1)) =
        (p : ℝ) * (1 - (p : ℝ)) * I_V / (2 * Real.sqrt (Real.exp 1) * R) := by
      have harg_pos : 0 < 2 * Real.sqrt (Real.exp 1) * R / ((p : ℝ) * (1 - (p : ℝ)) * I_V) :=
        by positivity
      have hpow_eq : -t₀ / (16 * kkHyperconst p * Real.exp 1) =
          -Real.log (2 * Real.sqrt (Real.exp 1) * R / ((p : ℝ) * (1 - (p : ℝ)) * I_V)) := by
        simp only [t₀]; field_simp [hkk.ne', (Real.exp_pos 1).ne']
      rw [hpow_eq, Real.exp_neg, Real.exp_log harg_pos, inv_div]
    refine hmono.trans (hexp_int.trans_eq ?_)
    rw [hexp_t0]; simp only [C]
    field_simp [hpq.ne', hR_pos.ne', (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne']
  calc ∑ j ∈ V, ∑ i ∈ U, |β j i A * β j i B|
      = ∫ t in (0 : ℝ)..T_max, ∑ j ∈ V, (if t * w j < a j then w j else 0) := hlhs_int
    _ = (∫ t in (0 : ℝ)..t₀, ∑ j ∈ V, (if t * w j < a j then w j else 0)) +
          ∫ t in t₀..T_max, ∑ j ∈ V, (if t * w j < a j then w j else 0) := hsplit_t0.symm
    _ ≤ t₀ * I_V + 16 * kkHyperconst p * Real.exp 1 * I_V := add_le_add hpart1 hpart2
    _ = 16 * Real.exp 1 * kkHyperconst p * I_V *
          (Real.log (2 * Real.sqrt (Real.exp 1) * R / ((p : ℝ) * (1 - (p : ℝ)) * I_V)) + 1) := by
        simp only [t₀]; ring
    _ = 16 * Real.exp 1 * kkHyperconst p * I_V *
          Real.log (2 * Real.exp (3 / 2) * R / ((p : ℝ) * (1 - (p : ℝ)) * I_V)) := by
        congr 1
        have hpos_arg : 0 < 2 * Real.sqrt (Real.exp 1) * R / ((p : ℝ) * (1 - (p : ℝ)) * I_V) :=
          by positivity
        rw [show 2 * Real.exp (3 / 2) * R / ((p : ℝ) * (1 - (p : ℝ)) * I_V) =
            (2 * Real.sqrt (Real.exp 1) * R / ((p : ℝ) * (1 - (p : ℝ)) * I_V)) *
              Real.exp 1 by rw [← hexp_32]; ring,
          Real.log_mul hpos_arg.ne' (Real.exp_pos 1).ne', Real.log_exp]

/-- Biased decoupled estimate (`thm:rare-biased-decoupled`): for increasing events $A, B$,
the sum of absolute off-diagonal harmonic correlations is bounded by
$32 e B(p)\,\mathcal{I}(A,B)\,\log\!\bigl(\frac{4 e^{3/2}\sqrt{\mu_p(A)\mu_p(B)}}%
{p(1-p)\mathcal{I}(A,B)}\bigr)$. -/
theorem rare_biased_decoupled {ι : Type*} [Fintype ι] [DecidableEq ι] (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    ∑ k : ι, ∑ i ∈ Finset.univ.erase k,
      |(∫ x in sensitiveSet A k, rademacherBias (p : ℝ) i x ∂(bernoulliHomMeasure ι p)) *
       (∫ x in sensitiveSet B k, rademacherBias (p : ℝ) i x ∂(bernoulliHomMeasure ι p))| ≤
      32 * Real.exp 1 * kkHyperconst p * totalInfProduct p A B *
        Real.log (4 * Real.exp (3 / 2) *
          Real.sqrt ((bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B) /
          ((p : ℝ) * (1 - (p : ℝ)) * totalInfProduct p A B)) := by
  classical
  let μ := bernoulliHomMeasure ι p
  let β : ι → ι → Set (ι → Bool) → ℝ := fun k i E ↦
    ∫ x in sensitiveSet E k, rademacherBias (p : ℝ) i x ∂μ
  by_cases hI : totalInfProduct p A B = 0
  · rw [totalInfProduct_def] at hI
    have hw0 : ∀ k : ι, coordInf p A k * coordInf p B k = 0 := fun k ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        mul_nonneg (coordInf_nonneg p A _) (coordInf_nonneg p B _)).mp hI k (Finset.mem_univ k)
    have hlhs : ∑ k : ι, ∑ i ∈ Finset.univ.erase k, |β k i A * β k i B| = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      rcases mul_eq_zero.mp (hw0 k) with h0 | h0
      · dsimp only [β]
        rw [setIntegral_eq_zero_of_coordInf_eq_zero p A k i h0, zero_mul, abs_zero]
      · dsimp only [β]
        rw [setIntegral_eq_zero_of_coordInf_eq_zero p B k i h0, mul_zero, abs_zero]
    rw [← totalInfProduct_def] at hI
    rw [hI, mul_zero, zero_mul]
    exact hlhs.le
  have hI_pos : 0 < totalInfProduct p A B :=
    lt_of_le_of_ne (totalInfProduct_nonneg p A B) (Ne.symm hI)
  let R : ℝ := Real.sqrt (μ.real A * μ.real B)
  have hpq : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  have hR_pos : 0 < R :=
    (mul_pos hpq hI_pos).trans_le (pq_mul_totalInfProduct_le_sqrt_mul p hA hB)
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μh := bernoulliHomMeasure ι half
  let V : (ι → Bool) → Finset ι := fun S ↦ Finset.univ.filter fun j : ι ↦ S j = true
  let U : (ι → Bool) → Finset ι := fun S ↦ Finset.univ.filter fun j : ι ↦ S j = false
  have hdisj (S : ι → Bool) : Disjoint (U S) (V S) := by
    rw [Finset.disjoint_left]
    intro j hjU hjV
    rw [Finset.mem_filter] at hjU hjV
    exact Bool.false_ne_true (hjU.2.symm.trans hjV.2)
  let IV : (ι → Bool) → ℝ := fun S ↦ ∑ j ∈ V S, coordInf p A j * coordInf p B j
  let C : ℝ := 2 * Real.exp (3 / 2) * R / ((p : ℝ) * (1 - (p : ℝ)))
  have hC_pos : 0 < C := by positivity
  have hlog_negMulLog (x : ℝ) (hx : 0 ≤ x) :
      x * Real.log (C / x) = C * Real.negMulLog (x / C) := by
    rcases hx.eq_or_lt with rfl | hx_pos
    · simp
    · rw [Real.negMulLog, Real.log_div hx_pos.ne' hC_pos.ne', Real.log_div hC_pos.ne' hx_pos.ne']
      field_simp [hC_pos.ne']; ring
  have hS_bd (S : ι → Bool) :
      ∑ j ∈ V S, ∑ i ∈ U S, |β j i A * β j i B| ≤
        16 * Real.exp 1 * kkHyperconst p * C * Real.negMulLog (IV S / C) := by
    have hIV_nn : 0 ≤ IV S :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (coordInf_nonneg p A j) (coordInf_nonneg p B j)
    have hfix := rare_fixed_partition p hp0 hp1 (hdisj S) hA hB
    have hdiv : 2 * Real.exp (3 / 2) * R / ((p : ℝ) * (1 - (p : ℝ)) * IV S) = C / IV S := by
      simp only [C]; rw [div_div]
    rw [hdiv, mul_assoc (16 * Real.exp 1 * kkHyperconst p) (IV S),
      hlog_negMulLog (IV S) hIV_nn] at hfix
    linarith [show 16 * Real.exp 1 * kkHyperconst p * (C * Real.negMulLog (IV S / C)) =
        16 * Real.exp 1 * kkHyperconst p * C * Real.negMulLog (IV S / C) by ring]
  have hw_nn : ∀ S ∈ (Finset.univ : Finset (ι → Bool)), 0 ≤ μh.real {S} :=
    fun _ _ ↦ measureReal_nonneg
  have hw_sum : ∑ S : ι → Bool, μh.real {S} = 1 := by
    calc ∑ S : ι → Bool, μh.real {S}
        = ∫ _, (1 : ℝ) ∂μh := by rw [integral_fintype_eq_sum]; simp
      _ = 1 := by simp
  have hjensen := Real.concaveOn_negMulLog.le_map_sum (p := fun S ↦ IV S / C) hw_nn hw_sum
    fun S _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (coordInf_nonneg p A _) (coordInf_nonneg p B _)) hC_pos.le
  simp only [smul_eq_mul] at hjensen
  have havg_IV : ∑ S : ι → Bool, μh.real {S} * IV S = (1 / 2 : ℝ) * totalInfProduct p A B := by
    have hstep1 : ∑ S : ι → Bool, μh.real {S} * IV S =
        ∑ k : ι, (∑ S : ι → Bool, μh.real {S} * (if S k = true then (1 : ℝ) else 0)) *
          (coordInf p A k * coordInf p B k) := by
      simp only [IV, V, Finset.sum_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun S _ ↦ by by_cases hk : S k = true <;> simp [hk]
    have hprob (k : ι) :
        ∑ S : ι → Bool, μh.real {S} * (if S k = true then (1 : ℝ) else 0) = 1 / 2 := by
      rw [← measureReal_setOf_eq_sum μh (fun S : ι → Bool ↦ S k = true)]
      dsimp only [μh]; rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]
    simp_rw [hprob, ← Finset.mul_sum, ← totalInfProduct_def] at hstep1
    exact hstep1
  have havg_lhs : ∑ S : ι → Bool, μh.real {S} * (∑ j ∈ V S, ∑ i ∈ U S, |β j i A * β j i B|) =
      (1 / 4 : ℝ) * ∑ k : ι, ∑ i ∈ Finset.univ.erase k, |β k i A * β k i B| := by
    have hind : iIndepFun (fun k (S : ι → Bool) ↦ S k) μh := by
      dsimp only [μh]; rw [bernoulliHomMeasure_def]
      exact iIndepFun_eval_bernoulliProdMeasure (fun _ ↦ half)
    have hprob2 (k i : ι) (hki : k ≠ i) :
        ∑ S : ι → Bool, μh.real {S} * (if S k = true ∧ S i = false then (1 : ℝ) else 0) =
          1 / 4 := by
      rw [← measureReal_setOf_eq_sum μh (fun S : ι → Bool ↦ S k = true ∧ S i = false)]
      change μh.real ((fun S ↦ S k) ⁻¹' {true} ∩ (fun S ↦ S i) ⁻¹' {false}) = 1 / 4
      rw [measureReal_def,
        (hind.indepFun hki).measure_inter_preimage_eq_mul _ _
          (measurableSet_singleton true) (measurableSet_singleton false),
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
      have h1 : μh.real {S : ι → Bool | S k = true} = 1 / 2 := by
        dsimp only [μh]; rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]
      have h2 : μh.real {S : ι → Bool | S i = false} = 1 / 2 := by
        dsimp only [μh]; rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_false]
        norm_num [half]
      change μh.real {S : ι → Bool | S k = true} * μh.real {S : ι → Bool | S i = false} = 1 / 4
      rw [h1, h2]; norm_num
    have hrewrite (S : ι → Bool) :
        ∑ j ∈ V S, ∑ i ∈ U S, |β j i A * β j i B| =
          ∑ k : ι, ∑ i ∈ Finset.univ.erase k,
            (if S k = true ∧ S i = false then |β k i A * β k i B| else 0) := by
      simp only [V, U, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : S k = true
      · simp only [hk, ↓reduceIte, true_and]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]; simp [hk]
      · simp [Bool.eq_false_iff.mpr hk]
    simp_rw [hrewrite, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hki : k ≠ i := (Finset.ne_of_mem_erase hi).symm
    have hfactor : ∑ y : ι → Bool,
          μh.real {y} * (if y k = true ∧ y i = false then |β k i A * β k i B| else 0) =
        (∑ y : ι → Bool, μh.real {y} * (if y k = true ∧ y i = false then (1 : ℝ) else 0)) *
          |β k i A * β k i B| := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ ↦ by
        by_cases hy : y k = true ∧ y i = false <;> simp [hy]
    rw [hfactor, hprob2 k i hki]
  have hkk : 0 < kkHyperconst p := kkHyperconst_pos ⟨hp0, hp1⟩
  have hpref_nn : 0 ≤ 16 * Real.exp 1 * kkHyperconst p * C := by positivity
  have havg_bd : (1 / 4 : ℝ) * ∑ k : ι, ∑ i ∈ Finset.univ.erase k, |β k i A * β k i B| ≤
      16 * Real.exp 1 * kkHyperconst p * C *
        Real.negMulLog (((1 / 2 : ℝ) * totalInfProduct p A B) / C) := by
    calc (1 / 4 : ℝ) * ∑ k : ι, ∑ i ∈ Finset.univ.erase k, |β k i A * β k i B|
        = ∑ S : ι → Bool, μh.real {S} * (∑ j ∈ V S, ∑ i ∈ U S, |β j i A * β j i B|) :=
          havg_lhs.symm
      _ ≤ ∑ S : ι → Bool, μh.real {S} *
            (16 * Real.exp 1 * kkHyperconst p * C * Real.negMulLog (IV S / C)) :=
          Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left (hS_bd S) measureReal_nonneg
      _ = 16 * Real.exp 1 * kkHyperconst p * C *
            ∑ S : ι → Bool, μh.real {S} * Real.negMulLog (IV S / C) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ ↦ by ring
      _ ≤ 16 * Real.exp 1 * kkHyperconst p * C *
            Real.negMulLog (∑ S : ι → Bool, μh.real {S} * (IV S / C)) :=
          mul_le_mul_of_nonneg_left hjensen hpref_nn
      _ = 16 * Real.exp 1 * kkHyperconst p * C *
            Real.negMulLog (((1 / 2 : ℝ) * totalInfProduct p A B) / C) := by
          congr 2; simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, havg_IV]; norm_num
  have hrhs_eq :
      16 * Real.exp 1 * kkHyperconst p * C *
          Real.negMulLog (((1 / 2 : ℝ) * totalInfProduct p A B) / C) =
        8 * Real.exp 1 * kkHyperconst p * totalInfProduct p A B *
          Real.log (4 * Real.exp (3 / 2) * R /
            ((p : ℝ) * (1 - (p : ℝ)) * totalInfProduct p A B)) := by
    have hmul_eq : C * Real.negMulLog (((1 / 2 : ℝ) * totalInfProduct p A B) / C) =
        ((1 / 2 : ℝ) * totalInfProduct p A B) *
          Real.log (C / ((1 / 2 : ℝ) * totalInfProduct p A B)) :=
      (hlog_negMulLog ((1 / 2 : ℝ) * totalInfProduct p A B) (by positivity)).symm
    have hC_div : C / ((1 / 2 : ℝ) * totalInfProduct p A B) =
        4 * Real.exp (3 / 2) * R / ((p : ℝ) * (1 - (p : ℝ)) * totalInfProduct p A B) := by
      simp only [C]; field_simp [hpq.ne', hI_pos.ne']; ring
    rw [mul_assoc (16 * Real.exp 1 * kkHyperconst p) C, hmul_eq, hC_div]; ring
  rw [hrhs_eq] at havg_bd; dsimp only [β] at havg_bd; linarith

/-- Pigeonhole selection of a coordinate whose off-diagonal harmonic error satisfies the
pointwise decoupled bound (`eq:chosen-coordinate`). -/
theorem exists_coord_harmonic_error_le {ι : Type*} [Fintype ι] [DecidableEq ι] (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) (hI : 0 < totalInfProduct p A B) :
    ∃ k : ι,
      |∑ i ∈ Finset.univ.erase k,
        (∫ x in sensitiveSet A k, rademacherBias (p : ℝ) i x ∂(bernoulliHomMeasure ι p)) *
        (∫ x in sensitiveSet B k, rademacherBias (p : ℝ) i x ∂(bernoulliHomMeasure ι p))| ≤
        32 * Real.exp 1 * kkHyperconst p * coordInf p A k * coordInf p B k *
          Real.log (4 * Real.exp (3 / 2) *
            Real.sqrt ((bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B) /
            ((p : ℝ) * (1 - (p : ℝ)) * totalInfProduct p A B)) := by
  classical
  let μ := bernoulliHomMeasure ι p
  let f : ι → ℝ := fun k ↦
    |∑ i ∈ Finset.univ.erase k,
      (∫ x in sensitiveSet A k, rademacherBias (p : ℝ) i x ∂μ) *
      (∫ x in sensitiveSet B k, rademacherBias (p : ℝ) i x ∂μ)|
  let L : ℝ := Real.log (4 * Real.exp (3 / 2) *
    Real.sqrt (μ.real A * μ.real B) / ((p : ℝ) * (1 - (p : ℝ)) * totalInfProduct p A B))
  let g : ι → ℝ := fun k ↦
    32 * Real.exp 1 * kkHyperconst p * coordInf p A k * coordInf p B k * L
  have hsum_le : ∑ k : ι, f k ≤ ∑ k : ι, g k := by
    have htri : ∑ k : ι, f k ≤
        ∑ k : ι, ∑ i ∈ Finset.univ.erase k,
          |(∫ x in sensitiveSet A k, rademacherBias (p : ℝ) i x ∂μ) *
           (∫ x in sensitiveSet B k, rademacherBias (p : ℝ) i x ∂μ)| :=
      Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
    have hdec := rare_biased_decoupled p hp0 hp1 hA hB
    have hg_sum :
        ∑ k : ι, g k = 32 * Real.exp 1 * kkHyperconst p * totalInfProduct p A B * L := by
      simp only [g, totalInfProduct_def, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    exact htri.trans (hdec.trans hg_sum.ge)
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [totalInfProduct_def, hemp] at hI
  by_contra! hgt
  linarith [Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ hgt k]

end DecoupledEstimate

end Papers.arxiv_2610_32658
