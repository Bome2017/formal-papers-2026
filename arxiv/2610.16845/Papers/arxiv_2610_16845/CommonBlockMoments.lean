module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.CommonBlockModel
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Multi-Feature Common Block Model: Measurability, Square-Integrability, and Moment Recurrence

Measurability, fresh-step independence, square-integrability (`MemLp`), exact coordinatewise
second-moment recurrence (`commonBlockCoordMoments_succ`), and exact scalar moment reduction
(`commonBlockMoment_eq`, `eq:common-block-moments`) for Appendix D (`sec:common-block-details`) of
`arXiv:2610.16845v1` under standard Lean axioms.

## Source correspondence

* `sec:common-block-details` (`main.tex` lines 1582–1620) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal Matrix

/-! ### 1. Measurability, Independence, and `L²` Square-Integrability -/

section MeasurabilityAndL2

private lemma memLp_two_mul_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {C : ℝ} (hf : Measurable f) (hfC : ∀ᵐ ω ∂P, ‖f ω‖ ≤ C) (hg : MemLp g 2 P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  have hfm : AEStronglyMeasurable (fun ω ↦ f ω * g ω) P :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hfm]
  have hg2 := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hf2 : ∀ᵐ ω ∂P, ‖f ω ^ 2‖ ≤ C ^ 2 := by
    filter_upwards [hfC] with ω hω
    simpa [Real.norm_eq_abs, sq_abs] using sq_le_sq' (by linarith [norm_nonneg (f ω)]) hω
  simpa [mul_pow] using hg2.bdd_mul (hf.pow_const 2).aestronglyMeasurable hf2

private lemma memLp_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
        funext fun ω ↦ Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def obsBlockProcess {Ω : Type*} {m : ℕ} (I : ℕ → Ω → Fin m → ℝ)
    (J ε : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : (Fin m → ℝ) × ℝ × ℝ :=
  (I k ω, J k ω, ε k ω)

private lemma measurable_obsBlockProcess {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ}
    (hI : ∀ k, Measurable (I k)) (hJ : ∀ k, Measurable (J k)) (hε : ∀ k, Measurable (ε k))
    (k : ℕ) : Measurable (obsBlockProcess I J ε k) :=
  (hI k).prodMk ((hJ k).prodMk (hε k))

private lemma measurable_commonBlockIterate_aux {Ω : Type*} {m : ℕ} (A : FeatureScaling)
    (α q : ℝ) {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ}
    (βStarCommon : Fin m → ℝ) (βStarRare : ℝ) (k : ℕ) (mΩ : MeasurableSpace Ω)
    (hm : ∀ r < k, @Measurable Ω _ mΩ _ (obsBlockProcess I J ε r)) :
    @Measurable Ω _ mΩ _ (commonBlockIterate A α q I J ε βStarCommon βStarRare k) := by
  induction k with
  | zero =>
      rw [show commonBlockIterate A α q I J ε βStarCommon βStarRare 0 =
        fun _ ↦ ((0 : Fin m → ℝ), (0 : ℝ)) from by ext ω <;> simp]
      exact @measurable_const ((Fin m → ℝ) × ℝ) Ω _ mΩ _
  | succ k ih =>
      have hih := ih fun r hr ↦ hm r (Nat.lt_succ_of_lt hr)
      have hZk := hm k (Nat.lt_succ_self k)
      let _ : MeasurableSpace Ω := mΩ
      have hihC := fun j : Fin m ↦ (measurable_pi_apply j).comp (measurable_fst.comp hih)
      have hihR := measurable_snd.comp hih
      have hxC : ∀ j : Fin m, Measurable (fun ω ↦ centeredCommonFeature I k ω j) := fun j ↦ by
        simp only [centeredCommonFeature_apply]
        exact ((measurable_pi_apply j).comp (measurable_fst.comp hZk)).sub_const _
      have hxR : Measurable (fun ω ↦ J k ω - q) :=
        (measurable_fst.comp (measurable_snd.comp hZk)).sub_const _
      have hε : Measurable (ε k) := measurable_snd.comp (measurable_snd.comp hZk)
      have hresp : Measurable (commonBlockResponse q I J ε βStarCommon βStarRare k) := by
        change Measurable (fun ω ↦ commonBlockResponse q I J ε βStarCommon βStarRare k ω)
        simp only [commonBlockResponse_def]
        exact ((Finset.measurable_sum Finset.univ fun j _ ↦
          (hxC j).mul measurable_const).add (hxR.mul measurable_const)).add hε
      have hres : Measurable (fun ω ↦ (∑ l : Fin m, centeredCommonFeature I k ω l *
          (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 l) +
          (J k ω - q) * (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 -
          commonBlockResponse q I J ε βStarCommon βStarRare k ω) :=
        ((Finset.measurable_sum Finset.univ fun l _ ↦ (hxC l).mul (hihC l)).add
          (hxR.mul hihR)).sub hresp
      refine Measurable.prodMk (measurable_pi_iff.mpr fun j ↦ ?_) ?_
      · change Measurable (fun ω ↦
          (commonBlockIterate A α q I J ε βStarCommon βStarRare (k + 1) ω).1 j)
        simp_rw [commonBlockIterate_succ_fst]
        exact (hihC j).sub ((measurable_const.mul (hxC j)).mul hres)
      · change Measurable (fun ω ↦
          (commonBlockIterate A α q I J ε βStarCommon βStarRare (k + 1) ω).2)
        simp_rw [commonBlockIterate_succ_snd]
        exact hihR.sub ((measurable_const.mul hxR).mul hres)

private lemma measurable_commonBlockIterate_blockSigma {Ω : Type*} {m : ℕ}
    (A : FeatureScaling) (α q : ℝ) {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ}
    (βStarCommon : Fin m → ℝ) (βStarRare : ℝ) (k : ℕ) :
    Measurable[TauCeti.Probability.blockSigma (obsBlockProcess I J ε) (Set.Iio k)]
      (commonBlockIterate A α q I J ε βStarCommon βStarRare k) :=
  measurable_commonBlockIterate_aux A α q βStarCommon βStarRare k _ fun _ hr ↦
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := obsBlockProcess I J ε) hr

lemma measurable_commonBlockIterate {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ}
    (hI : ∀ k, Measurable (I k)) (hJ : ∀ k, Measurable (J k)) (hε : ∀ k, Measurable (ε k))
    (A : FeatureScaling) (α q : ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ) (k : ℕ) :
    Measurable (commonBlockIterate A α q I J ε βStarCommon βStarRare k) :=
  (measurable_commonBlockIterate_blockSigma A α q βStarCommon βStarRare k).mono
    (TauCeti.Probability.blockSigma_le (Set.Iio k) fun r _ ↦
      measurable_obsBlockProcess hI hJ hε r) le_rfl

lemma measurable_trainSigma_commonBlockIterate {Ω : Type*} {m : ℕ}
    (A : FeatureScaling) (α q : ℝ) (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ)
    (βStarCommon : Fin m → ℝ) (βStarRare : ℝ) (k : ℕ) :
    Measurable[MeasurableSpace.comap (fun ω r ↦ (I r ω, J r ω, ε r ω)) inferInstance]
      (commonBlockIterate A α q I J ε βStarCommon βStarRare k) :=
  measurable_commonBlockIterate_aux A α q βStarCommon βStarRare k _ fun r _ ↦
    (measurable_pi_apply (X := fun _ ↦ (Fin m → ℝ) × ℝ × ℝ) r).comp
      (Measurable.of_comap_le le_rfl)

lemma indepFun_commonBlockIterate_obs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ} {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ}
    {q σSq : ℝ} (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq)
    (A : FeatureScaling) (α : ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ) (k : ℕ) :
    IndepFun (commonBlockIterate A α q I J ε βStarCommon βStarRare k)
      (fun ω ↦ (I k ω, J k ω, ε k ω)) P := by
  have hind : ProbabilityTheory.Indep
      (TauCeti.Probability.blockSigma (obsBlockProcess I J ε) (Set.Iio k))
      (TauCeti.Probability.blockSigma (obsBlockProcess I J ε) {k}) P :=
    TauCeti.Probability.indep_blockSigma_of_disjoint h.indep_obs
      (measurable_obsBlockProcess h.measurable_I h.measurable_J h.measurable_ε)
      (Set.disjoint_singleton_right.mpr Set.self_notMem_Iio)
  rw [IndepFun_iff_Indep]
  exact ProbabilityTheory.indep_of_indep_of_le hind
    (measurable_commonBlockIterate_blockSigma A α q βStarCommon βStarRare k).comap_le
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := obsBlockProcess I J ε)
      (Set.mem_singleton k)).comap_le

private noncomputable def blockX {Ω : Type*} {m : ℕ} (q : ℝ)
    (I : ℕ → Ω → Fin m → ℝ) (J : ℕ → Ω → ℝ) (k : ℕ) (r : Fin m ⊕ Unit) (ω : Ω) : ℝ :=
  match r with | Sum.inl j => I k ω j - 1 / 2 | Sum.inr _ => J k ω - q

private lemma measurable_blockX {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (q : ℝ)
    {I : ℕ → Ω → Fin m → ℝ} {J : ℕ → Ω → ℝ}
    (hI : ∀ k, Measurable (I k)) (hJ : ∀ k, Measurable (J k)) (k : ℕ) (r : Fin m ⊕ Unit) :
    Measurable (blockX q I J k r) := by
  cases r with
  | inl j => exact ((measurable_pi_apply j).comp (hI k)).sub_const _
  | inr _ => exact (hJ k).sub_const _

private lemma blockX_sq_common_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ} {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ}
    {q σSq : ℝ} (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq) (k : ℕ) (j : Fin m) :
    ∀ᵐ ω ∂P, blockX q I J k (Sum.inl j) ω ^ 2 = 1 / 4 := by
  filter_upwards [ae_zero_or_one_of_hasLaw_bern (h.hasLaw_I k j)] with ω hω
  simp only [blockX]; rcases hω with h1 | h1 <;> rw [h1] <;> norm_num

private lemma blockX_ae_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ} {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ}
    {q σSq : ℝ} (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq) (k : ℕ) (r : Fin m ⊕ Unit) :
    ∀ᵐ ω ∂P, ‖blockX q I J k r ω‖ ≤ 1 := by
  cases r with
  | inl j =>
      filter_upwards [ae_zero_or_one_of_hasLaw_bern (h.hasLaw_I k j)] with ω hω
      simp only [blockX, Real.norm_eq_abs]; rcases hω with h1 | h1 <;> rw [h1] <;> norm_num
  | inr _ =>
      filter_upwards [ae_zero_or_one_of_hasLaw_bern (h.hasLaw_J k)] with ω hω
      simp only [blockX, Real.norm_eq_abs]
      rcases hω with h1 | h1 <;> rw [h1, abs_le] <;> constructor <;> linarith [h.hq_pos, h.hq_lt]

lemma memLp_commonBlockIterate_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ}
    {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq)
    (A : FeatureScaling) (α : ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ) (k : ℕ) :
    (∀ j : Fin m, MemLp (fun ω ↦
        (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 j - βStarCommon j) 2 P) ∧
      MemLp (fun ω ↦
        (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 - βStarRare) 2 P := by
  induction k with
  | zero => exact ⟨fun j ↦ by simp [memLp_const], by simp [memLp_const]⟩
  | succ k ih =>
      have hxCm : ∀ l, Measurable (blockX q I J k (Sum.inl l)) :=
        fun l ↦ measurable_blockX q h.measurable_I h.measurable_J k (Sum.inl l)
      have hxRm : Measurable (blockX q I J k (Sum.inr ())) :=
        measurable_blockX q h.measurable_I h.measurable_J k (Sum.inr ())
      let fTerm : Fin m → Ω → ℝ := fun l ω ↦ blockX q I J k (Sum.inl l) ω *
        ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 l - βStarCommon l)
      have hfTerm_L2 : ∀ l : Fin m, MemLp (fTerm l) 2 P := fun l ↦
        memLp_two_mul_of_bound (hxCm l) (blockX_ae_bound h k (Sum.inl l)) (ih.1 l)
      have hres : MemLp (fun ω ↦ (∑ l : Fin m, fTerm l ω) +
          blockX q I J k (Sum.inr ()) ω *
            ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 - βStarRare) -
          ε k ω) 2 P :=
        ((memLp_finset_sum Finset.univ fun l _ ↦ hfTerm_L2 l).add
          (memLp_two_mul_of_bound hxRm (blockX_ae_bound h k (Sum.inr ())) ih.2)).sub (h.memLp_ε k)
      have hres_eq : ∀ ω, (∑ l : Fin m, centeredCommonFeature I k ω l *
          (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 l) +
          (J k ω - q) * (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 -
          commonBlockResponse q I J ε βStarCommon βStarRare k ω =
          (∑ l : Fin m, fTerm l ω) + blockX q I J k (Sum.inr ()) ω *
            ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 - βStarRare) -
          ε k ω := fun ω ↦ by
        rw [commonBlockResponse_def]
        have hsum : (∑ l : Fin m, centeredCommonFeature I k ω l *
            (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 l) -
            ∑ l : Fin m, centeredCommonFeature I k ω l * βStarCommon l =
            ∑ l : Fin m, fTerm l ω := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ ↦ by
            simp only [fTerm, blockX, centeredCommonFeature_apply]; ring
        have hxr : J k ω - q = blockX q I J k (Sum.inr ()) ω := rfl
        rw [hxr] at *; linarith [hsum]
      have hd_bnd : ∀ r (c : ℝ), ∀ᵐ ω ∂P, ‖c * blockX q I J k r ω‖ ≤ |c| := fun r c ↦ by
        filter_upwards [blockX_ae_bound h k r] with ω hω
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hω)
      constructor
      · intro j
        have hupd := memLp_two_mul_of_bound (measurable_const.mul (hxCm j))
          (hd_bnd (Sum.inl j) (4 * commonStep q α A)) hres
        have heq : (fun ω ↦
            (commonBlockIterate A α q I J ε βStarCommon βStarRare (k + 1) ω).1 j -
              βStarCommon j) =
            fun ω ↦ ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 j -
              βStarCommon j) - ((4 * commonStep q α A) * blockX q I J k (Sum.inl j) ω) *
              ((∑ l : Fin m, fTerm l ω) + blockX q I J k (Sum.inr ()) ω *
                ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 - βStarRare) -
                ε k ω) := by
          ext ω; rw [commonBlockIterate_succ_fst, hres_eq]
          simp only [centeredCommonFeature_apply]
          change _ - _ * blockX q I J k (Sum.inl j) ω * _ - _ = _; ring
        rw [heq]; exact (ih.1 j).sub hupd
      · have hupd := memLp_two_mul_of_bound (measurable_const.mul hxRm)
          (hd_bnd (Sum.inr ()) α) hres
        have heq : (fun ω ↦
            (commonBlockIterate A α q I J ε βStarCommon βStarRare (k + 1) ω).2 - βStarRare) =
            fun ω ↦ ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 - βStarRare) -
              (α * blockX q I J k (Sum.inr ()) ω) * ((∑ l : Fin m, fTerm l ω) +
                blockX q I J k (Sum.inr ()) ω *
                  ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 - βStarRare) -
                ε k ω) := by
          ext ω; rw [commonBlockIterate_succ_snd, hres_eq]
          change _ - _ * blockX q I J k (Sum.inr ()) ω * _ - _ = _; ring
        rw [heq]; exact ih.2.sub hupd

end MeasurabilityAndL2

/-! ### 2. Exact Coordinate & Scalar Second-Moment Reduction (`eq:common-block-moments`) -/

section SecondMomentReduction

private lemma blockX_integral_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ} {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ}
    {q σSq : ℝ} (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq) (k : ℕ) (r : Fin m ⊕ Unit) :
    ∫ ω, blockX q I J k r ω ∂P = 0 := by
  cases r with
  | inl j =>
      change ∫ ω, (fun x : ℝ ↦ x - 1 / 2) (I k ω j) ∂P = 0
      rw [integral_comp_bern (h.hasLaw_I k j) (fun x : ℝ ↦ x - 1 / 2) (by fun_prop)]; norm_num
  | inr u =>
      cases u; change ∫ ω, (fun y : ℝ ↦ y - q) (J k ω) ∂P = 0
      rw [integral_comp_bern (h.hasLaw_J k) (fun y : ℝ ↦ y - q) (by fun_prop)]; ring

private lemma blockX_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ} {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ}
    {q σSq : ℝ} (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq) (k : ℕ) :
    iIndepFun (blockX q I J k) P := by
  let g : Fin m ⊕ Unit → ℝ → ℝ := Sum.elim (fun _ x ↦ x - 1 / 2) (fun _ y ↦ y - q)
  have heq : blockX q I J k = fun r ω ↦
      g r (Sum.elim (fun j ω ↦ I k ω j) (fun _ : Unit ↦ J k) r ω) := by
    ext r ω; cases r <;> rfl
  rw [heq]; exact (h.indep_IJ k).comp g fun r ↦ by cases r <;> dsimp [g] <;> fun_prop

private lemma integral_blockX_mul_of_mem_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ}
    {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq) (k : ℕ)
    {S : Set (Fin m ⊕ Unit)} {t : Fin m ⊕ Unit} (ht : t ∉ S)
    {g : Ω → ℝ} (hgm : Measurable[TauCeti.Probability.blockSigma (blockX q I J k) S] g) :
    ∫ ω, g ω * blockX q I J k t ω ∂P = 0 := by
  have hmZ := measurable_blockX q h.measurable_I h.measurable_J k
  have hind0 := TauCeti.Probability.indep_blockSigma_of_disjoint (blockX_iIndepFun h k) hmZ
    (Set.disjoint_singleton_right.mpr ht)
  have hind : IndepFun g (blockX q I J k t) P := by
    rw [IndepFun_iff_Indep]
    exact ProbabilityTheory.indep_of_indep_of_le hind0 hgm.comap_le
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := blockX q I J k)
        (Set.mem_singleton t)).comap_le
  have hgm0 : Measurable g :=
    hgm.mono (TauCeti.Probability.blockSigma_le S fun _ _ ↦ hmZ _) le_rfl
  rw [hind.integral_fun_mul_eq_mul_integral hgm0.aestronglyMeasurable
    (hmZ t).aestronglyMeasurable, blockX_integral_zero h k t, mul_zero]

private lemma integrable_block_obs_fn_mul_noise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {I : ℕ → Ω → Fin m → ℝ}
    {J ε : ℕ → Ω → ℝ} {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq) (k : ℕ)
    (φ : ((Fin m → ℝ) × ℝ) → ℝ) (hφm : Measurable φ)
    {C : ℝ} (hC : ∀ᵐ ω ∂P, ‖φ (centeredBlockFeature q I J k ω)‖ ≤ C) :
    Integrable (fun ω ↦ φ (centeredBlockFeature q I J k ω) * ε k ω) P ∧
      ∫ ω, φ (centeredBlockFeature q I J k ω) * ε k ω ∂P = 0 ∧
      Integrable (fun ω ↦ φ (centeredBlockFeature q I J k ω) * ε k ω ^ 2) P ∧
      ∫ ω, φ (centeredBlockFeature q I J k ω) * ε k ω ^ 2 ∂P =
        σSq * ∫ ω, φ (centeredBlockFeature q I J k ω) ∂P := by
  have hm := hφm.comp (measurable_centeredBlockFeature h.measurable_I h.measurable_J q k)
  have hmx : MeasurableSpace.comap (centeredBlockFeature q I J k) inferInstance ≤
      (inferInstance : MeasurableSpace Ω) :=
    (measurable_centeredBlockFeature h.measurable_I h.measurable_J q k).comap_le
  have hφs : StronglyMeasurable[MeasurableSpace.comap (centeredBlockFeature q I J k)
      inferInstance] (fun ω ↦ φ (centeredBlockFeature q I J k ω)) :=
    (hφm.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hint1 := ((h.memLp_ε k).integrable one_le_two).bdd_mul hm.aestronglyMeasurable hC
  have hε2 : Integrable (fun ω ↦ ε k ω ^ 2) P :=
    (memLp_two_iff_integrable_sq (h.measurable_ε k).aestronglyMeasurable).mp (h.memLp_ε k)
  have hint2 := hε2.bdd_mul hm.aestronglyMeasurable hC
  refine ⟨hint1, ?_, hint2, ?_⟩
  · have hce := condExp_mul_of_stronglyMeasurable_left hφs hint1
      ((h.memLp_ε k).integrable one_le_two)
    have hce0 : P[fun ω ↦ φ (centeredBlockFeature q I J k ω) * ε k ω |
        MeasurableSpace.comap (centeredBlockFeature q I J k) inferInstance] =ᵐ[P]
        fun _ ↦ 0 := by
      filter_upwards [hce, h.condExp_ε k] with ω hω1 hω2
      have hω1' : P[fun ω ↦ φ (centeredBlockFeature q I J k ω) * ε k ω |
          MeasurableSpace.comap (centeredBlockFeature q I J k) inferInstance] ω =
          φ (centeredBlockFeature q I J k ω) * (P[ε k |
            MeasurableSpace.comap (centeredBlockFeature q I J k) inferInstance]) ω := hω1
      rw [hω1', hω2]; simp
    rw [← integral_condExp hmx, integral_congr_ae hce0, integral_zero]
  · have hce := condExp_mul_of_stronglyMeasurable_left hφs hint2 hε2
    have hceσ : P[fun ω ↦ φ (centeredBlockFeature q I J k ω) * ε k ω ^ 2 |
        MeasurableSpace.comap (centeredBlockFeature q I J k) inferInstance] =ᵐ[P]
        fun ω ↦ σSq * φ (centeredBlockFeature q I J k ω) := by
      filter_upwards [hce, h.condExp_ε_sq k] with ω hω1 hω2
      have hω1' : P[fun ω ↦ φ (centeredBlockFeature q I J k ω) * ε k ω ^ 2 |
          MeasurableSpace.comap (centeredBlockFeature q I J k) inferInstance] ω =
          φ (centeredBlockFeature q I J k ω) * (P[fun ω ↦ ε k ω ^ 2 |
            MeasurableSpace.comap (centeredBlockFeature q I J k) inferInstance]) ω := hω1
      rw [hω1', hω2]; ring
    rw [← integral_condExp hmx, integral_congr_ae hceσ, integral_const_mul]

private lemma sum_elim_centeredBlockFeature {Ω : Type*} {m : ℕ} (q : ℝ)
    (I : ℕ → Ω → Fin m → ℝ) (J : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) (t : Fin m ⊕ Unit) :
    Sum.elim (centeredBlockFeature q I J k ω).1 (fun _ ↦ (centeredBlockFeature q I J k ω).2) t =
      blockX q I J k t ω := by
  cases t with
  | inl j => simp [centeredBlockFeature_fst, centeredCommonFeature_apply, blockX]
  | inr u => cases u; simp [centeredBlockFeature_snd, blockX]

private noncomputable def blockStepCoeff {m : ℕ} (dCoeff : Fin m ⊕ Unit → ℝ)
    (i r : Fin m ⊕ Unit) (z : (Fin m → ℝ) × ℝ) : ℝ :=
  (if i = r then 1 else 0) -
    dCoeff i * Sum.elim z.1 (fun _ ↦ z.2) i * Sum.elim z.1 (fun _ ↦ z.2) r

private lemma measurable_blockStepCoeff {m : ℕ} (dCoeff : Fin m ⊕ Unit → ℝ)
    (i r : Fin m ⊕ Unit) : Measurable (blockStepCoeff dCoeff i r) := by
  change Measurable (fun z : (Fin m → ℝ) × ℝ ↦ blockStepCoeff dCoeff i r z)
  cases i <;> cases r <;>
    simp only [blockStepCoeff, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, reduceCtorEq] <;>
    split_ifs <;> fun_prop

private lemma ae_bound_blockStepCoeff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ} {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ}
    {q σSq : ℝ} (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq) (k : ℕ)
    (dCoeff : Fin m ⊕ Unit → ℝ) (i r : Fin m ⊕ Unit) :
    ∀ᵐ ω ∂P, ‖blockStepCoeff dCoeff i r (centeredBlockFeature q I J k ω)‖ ≤ 1 + |dCoeff i| := by
  filter_upwards [blockX_ae_bound h k i, blockX_ae_bound h k r] with ω hi hr
  simp only [blockStepCoeff, sum_elim_centeredBlockFeature, Real.norm_eq_abs]
  have h1 : |if i = r then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
  have h2 : |dCoeff i * blockX q I J k i ω * blockX q I J k r ω| ≤ |dCoeff i| := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hi)
      (abs_nonneg _)) (by simpa [Real.norm_eq_abs] using hr) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  linarith [abs_sub (if i = r then (1 : ℝ) else 0)
    (dCoeff i * blockX q I J k i ω * blockX q I J k r ω)]

private lemma measurable_pow_of {Ω : Type*} (mΩ : MeasurableSpace Ω) {f : Ω → ℝ}
    (hf : @Measurable Ω ℝ mΩ _ f) (n : ℕ) : @Measurable Ω ℝ mΩ _ (fun ω ↦ f ω ^ n) := by
  let _ : MeasurableSpace Ω := mΩ; exact hf.pow_const n

private lemma measurable_mul_of {Ω : Type*} (mΩ : MeasurableSpace Ω) {f g : Ω → ℝ}
    (hf : @Measurable Ω ℝ mΩ _ f) (hg : @Measurable Ω ℝ mΩ _ g) :
    @Measurable Ω ℝ mΩ _ (fun ω ↦ f ω * g ω) := by
  let _ : MeasurableSpace Ω := mΩ; exact hf.mul hg

private lemma integral_blockStepCoeff_mul_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ}
    {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq) (k : ℕ)
    (dCoeff : Fin m ⊕ Unit → ℝ) (i : Fin m ⊕ Unit) {r s : Fin m ⊕ Unit} (hrs : r ≠ s) :
    ∫ ω, blockStepCoeff dCoeff i r (centeredBlockFeature q I J k ω) *
        blockStepCoeff dCoeff i s (centeredBlockFeature q I J k ω) ∂P = 0 := by
  have hmZ := measurable_blockX q h.measurable_I h.measurable_J k
  have hint : ∀ t, Integrable (blockX q I J k t) P := fun t ↦
    Integrable.of_bound (hmZ t).aestronglyMeasurable 1 (blockX_ae_bound h k t)
  have hint2 : ∀ a b, Integrable (fun ω ↦ blockX q I J k a ω * blockX q I J k b ω) P :=
    fun a b ↦ (hint b).bdd_mul (hmZ a).aestronglyMeasurable (blockX_ae_bound h k a)
  have hmemS : ∀ S (t : Fin m ⊕ Unit), t ∈ S →
      @Measurable Ω ℝ (TauCeti.Probability.blockSigma (blockX q I J k) S) _ (blockX q I J k t) :=
    fun _ _ ht ↦ TauCeti.Probability.measurable_blockSigma_of_mem (Z := blockX q I J k) ht
  have hmul0 : ∀ {a b : Fin m ⊕ Unit}, a ≠ b →
      ∫ ω, blockX q I J k a ω * blockX q I J k b ω ∂P = 0 := fun {a b} hab ↦
    integral_blockX_mul_of_mem_compl h k (S := {a}) (by simpa using hab.symm) (hmemS {a} a rfl)
  have hsq0 : ∫ ω, blockX q I J k i ω ^ 2 *
      (blockX q I J k r ω * blockX q I J k s ω) ∂P = 0 := by
    by_cases hsi : s = i
    · subst hsi
      rw [show (fun ω ↦ blockX q I J k s ω ^ 2 * (blockX q I J k r ω * blockX q I J k s ω)) =
          fun ω ↦ blockX q I J k s ω ^ 3 * blockX q I J k r ω from by ext ω; ring]
      exact integral_blockX_mul_of_mem_compl h k (S := {s}) (by simpa using hrs)
        (measurable_pow_of _ (hmemS {s} s rfl) 3)
    · have hdisj : s ∉ ({i, r} : Set (Fin m ⊕ Unit)) := by
        rintro (rfl | rfl) <;> [exact hsi rfl; exact hrs rfl]
      rw [show (fun ω ↦ blockX q I J k i ω ^ 2 * (blockX q I J k r ω * blockX q I J k s ω)) =
          fun ω ↦ (blockX q I J k i ω ^ 2 * blockX q I J k r ω) * blockX q I J k s ω from by
          ext ω; ring]
      exact integral_blockX_mul_of_mem_compl h k hdisj
        (measurable_mul_of _ (measurable_pow_of _ (hmemS {i, r} i (by simp)) 2)
          (hmemS {i, r} r (by simp)))
  let c1 : ℝ := if i = r then 1 else 0
  let c2 : ℝ := if i = s then 1 else 0
  have hc12 : (if i = r then (1 : ℝ) else 0) * (if i = s then 1 else 0) = 0 := by
    split_ifs with ha hb
    · exact absurd (ha.symm.trans hb) hrs
    all_goals norm_num
  have hexp : (fun ω ↦ blockStepCoeff dCoeff i r (centeredBlockFeature q I J k ω) *
      blockStepCoeff dCoeff i s (centeredBlockFeature q I J k ω)) =
      fun ω ↦ ((-c1 * dCoeff i) * (blockX q I J k i ω * blockX q I J k s ω) +
        (-c2 * dCoeff i) * (blockX q I J k i ω * blockX q I J k r ω)) +
        dCoeff i ^ 2 * (blockX q I J k i ω ^ 2 * (blockX q I J k r ω * blockX q I J k s ω)) := by
    ext ω; simp only [blockStepCoeff, sum_elim_centeredBlockFeature]
    rw [sub_mul, mul_sub, mul_sub, hc12]; dsimp only [c1, c2]; ring
  have hb_i2 : ∀ᵐ ω ∂P, ‖blockX q I J k i ω ^ 2‖ ≤ 1 := by
    filter_upwards [blockX_ae_bound h k i] with ω hω
    have h1 : |blockX q I J k i ω| ≤ 1 := by simpa [Real.norm_eq_abs] using hω
    rw [Real.norm_eq_abs, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (one_pow 2)
  have hint4 : Integrable (fun ω ↦ blockX q I J k i ω ^ 2 *
      (blockX q I J k r ω * blockX q I J k s ω)) P :=
    (hint2 r s).bdd_mul ((hmZ i).pow_const 2).aestronglyMeasurable hb_i2
  rw [hexp, integral_add (f := fun ω ↦ (-c1 * dCoeff i) * (blockX q I J k i ω *
      blockX q I J k s ω) + (-c2 * dCoeff i) * (blockX q I J k i ω * blockX q I J k r ω))
    (g := fun ω ↦ dCoeff i ^ 2 * (blockX q I J k i ω ^ 2 *
      (blockX q I J k r ω * blockX q I J k s ω)))
    (((hint2 i s).const_mul _).add ((hint2 i r).const_mul _)) (hint4.const_mul _),
    integral_add (f := fun ω ↦ (-c1 * dCoeff i) * (blockX q I J k i ω * blockX q I J k s ω))
      (g := fun ω ↦ (-c2 * dCoeff i) * (blockX q I J k i ω * blockX q I J k r ω))
      ((hint2 i s).const_mul _) ((hint2 i r).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hsq0]
  have h1 : c1 * ∫ ω, blockX q I J k i ω * blockX q I J k s ω ∂P = 0 :=
    if h0 : i = r then by rw [hmul0 (fun hs ↦ hrs (h0.symm.trans hs)), mul_zero]
    else by simp [c1, h0]
  have h2 : c2 * ∫ ω, blockX q I J k i ω * blockX q I J k r ω ∂P = 0 :=
    if h0 : i = s then by rw [hmul0 (fun hr ↦ hrs (hr.symm.trans h0)), mul_zero]
    else by simp [c2, h0]
  rw [show -c1 * dCoeff i * ∫ ω, blockX q I J k i ω * blockX q I J k s ω ∂P +
      -c2 * dCoeff i * ∫ ω, blockX q I J k i ω * blockX q I J k r ω ∂P + dCoeff i ^ 2 * 0 =
      -(dCoeff i * (c1 * ∫ ω, blockX q I J k i ω * blockX q I J k s ω ∂P)) -
      dCoeff i * (c2 * ∫ ω, blockX q I J k i ω * blockX q I J k r ω ∂P) from by ring, h1, h2]
  ring

private lemma integral_blockStepCoeff_diag_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ}
    {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq) (k : ℕ)
    (A : FeatureScaling) (α : ℝ) (i r : Fin m ⊕ Unit) :
    let dCoeff : Fin m ⊕ Unit → ℝ := Sum.elim (fun _ ↦ 4 * commonStep q α A) (fun _ ↦ α)
    ∫ ω, blockStepCoeff dCoeff i r (centeredBlockFeature q I J k ω) ^ 2 ∂P =
      match i, r with
      | Sum.inl j, Sum.inl l => if j = l then (1 - commonStep q α A) ^ 2 else commonStep q α A ^ 2
      | Sum.inl _, Sum.inr _ => 4 * commonStep q α A ^ 2 * rareVar q
      | Sum.inr _, Sum.inl _ => rareVar q * α ^ 2 / 4
      | Sum.inr _, Sum.inr _ => rareDiagMultiplier (rareVar q) α := by
  intro dCoeff
  have hC_feat : ∀ (j : Fin m) ω,
      (centeredBlockFeature q I J k ω).1 j = blockX q I J k (Sum.inl j) ω := fun j ω ↦ by
    simp [centeredBlockFeature_fst, centeredCommonFeature_apply, blockX]
  have hR_feat : ∀ ω, (centeredBlockFeature q I J k ω).2 = J k ω - q := fun ω ↦ by
    simp [centeredBlockFeature_snd]
  rcases i with j | ⟨⟩ <;> rcases r with l | ⟨⟩
  · by_cases hjl : j = l
    · subst hjl; simp only [↓reduceIte]
      have hae : (fun ω ↦ blockStepCoeff dCoeff (Sum.inl j) (Sum.inl j)
          (centeredBlockFeature q I J k ω) ^ 2) =ᵐ[P] fun _ ↦ (1 - commonStep q α A) ^ 2 := by
        filter_upwards [blockX_sq_common_ae h k j] with ω hω
        simp only [blockStepCoeff, ↓reduceIte, dCoeff, Sum.elim_inl, hC_feat]
        rw [show (1 - 4 * commonStep q α A * blockX q I J k (Sum.inl j) ω *
            blockX q I J k (Sum.inl j) ω) ^ 2 = (1 - 4 * commonStep q α A *
            blockX q I J k (Sum.inl j) ω ^ 2) ^ 2 from by ring, hω]; ring
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    · simp only [hjl, ↓reduceIte]
      have hne : (Sum.inl j : Fin m ⊕ Unit) ≠ Sum.inl l := fun h0 ↦ hjl (Sum.inl.inj h0)
      have hae : (fun ω ↦ blockStepCoeff dCoeff (Sum.inl j) (Sum.inl l)
          (centeredBlockFeature q I J k ω) ^ 2) =ᵐ[P] fun _ ↦ commonStep q α A ^ 2 := by
        filter_upwards [blockX_sq_common_ae h k j, blockX_sq_common_ae h k l] with ω hj hl
        simp only [blockStepCoeff, hne, ↓reduceIte, dCoeff, Sum.elim_inl, hC_feat]
        rw [show (0 - 4 * commonStep q α A * blockX q I J k (Sum.inl j) ω *
            blockX q I J k (Sum.inl l) ω) ^ 2 = 16 * commonStep q α A ^ 2 *
            (blockX q I J k (Sum.inl j) ω ^ 2 *
              blockX q I J k (Sum.inl l) ω ^ 2) from by ring, hj, hl]; ring
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  · have hae : (fun ω ↦ blockStepCoeff dCoeff (Sum.inl j) (Sum.inr ())
        (centeredBlockFeature q I J k ω) ^ 2) =ᵐ[P]
        fun ω ↦ (4 * commonStep q α A ^ 2) * (J k ω - q) ^ 2 := by
      filter_upwards [blockX_sq_common_ae h k j] with ω hj
      simp only [blockStepCoeff, reduceCtorEq, ↓reduceIte, dCoeff, Sum.elim_inl,
        Sum.elim_inr, hC_feat, hR_feat]
      rw [show (0 - 4 * commonStep q α A * blockX q I J k (Sum.inl j) ω * (J k ω - q)) ^ 2 =
          16 * commonStep q α A ^ 2 * blockX q I J k (Sum.inl j) ω ^ 2 *
            (J k ω - q) ^ 2 from by ring, hj]; ring
    rw [integral_congr_ae hae, integral_const_mul,
      integral_comp_bern (h.hasLaw_J k) (fun y ↦ (y - q) ^ 2) (by fun_prop), rareVar_def]; ring
  · have hae : (fun ω ↦ blockStepCoeff dCoeff (Sum.inr ()) (Sum.inl l)
        (centeredBlockFeature q I J k ω) ^ 2) =ᵐ[P]
        fun ω ↦ (α ^ 2 / 4) * (J k ω - q) ^ 2 := by
      filter_upwards [blockX_sq_common_ae h k l] with ω hl
      simp only [blockStepCoeff, reduceCtorEq, ↓reduceIte, dCoeff, Sum.elim_inl,
        Sum.elim_inr, hC_feat, hR_feat]
      rw [show (0 - α * (J k ω - q) * blockX q I J k (Sum.inl l) ω) ^ 2 = α ^ 2 *
        blockX q I J k (Sum.inl l) ω ^ 2 * (J k ω - q) ^ 2 from by ring, hl]; ring
    rw [integral_congr_ae hae, integral_const_mul,
      integral_comp_bern (h.hasLaw_J k) (fun y ↦ (y - q) ^ 2) (by fun_prop), rareVar_def]; ring
  · have heq : (fun ω ↦ blockStepCoeff dCoeff (Sum.inr ()) (Sum.inr ())
        (centeredBlockFeature q I J k ω) ^ 2) =
        fun ω ↦ (fun y : ℝ ↦ (1 - α * (y - q) ^ 2) ^ 2) (J k ω) := by
      ext ω; simp only [blockStepCoeff, ↓reduceIte, dCoeff, Sum.elim_inr, hR_feat]; ring
    rw [heq, integral_comp_bern (h.hasLaw_J k) (fun y ↦ (1 - α * (y - q) ^ 2) ^ 2)
      (by fun_prop), rareDiagMultiplier_def, rareVar_def]; ring

private lemma integral_block_obs_mul_past {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ} {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ}
    {q σSq : ℝ} (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq)
    (A : FeatureScaling) (α : ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ) (k : ℕ)
    {f : (Fin m → ℝ) × ℝ × ℝ → ℝ} (hf : Measurable f)
    {g : (Fin m → ℝ) × ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, f (I k ω, J k ω, ε k ω) *
        g (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω) ∂P =
      (∫ ω, f (I k ω, J k ω, ε k ω) ∂P) *
        (∫ ω, g (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω) ∂P) :=
  ((indepFun_commonBlockIterate_obs h A α βStarCommon βStarRare k).symm.comp
    hf hg).integral_fun_mul_eq_mul_integral
    (hf.comp (measurable_obsBlockProcess h.measurable_I h.measurable_J
      h.measurable_ε k)).aestronglyMeasurable
    (hg.comp (measurable_commonBlockIterate h.measurable_I h.measurable_J h.measurable_ε
      A α q βStarCommon βStarRare k)).aestronglyMeasurable

private lemma integrable_block_obs_mul_past {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ} {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ}
    {q σSq : ℝ} (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq)
    (A : FeatureScaling) (α : ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ) (k : ℕ)
    {f : (Fin m → ℝ) × ℝ × ℝ → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (I k ω, J k ω, ε k ω)) P)
    {g : (Fin m → ℝ) × ℝ → ℝ} (hg : Measurable g)
    (hg_int : Integrable
      (fun ω ↦ g (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω)) P) :
    Integrable (fun ω ↦ f (I k ω, J k ω, ε k ω) *
      g (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω)) P :=
  ((indepFun_commonBlockIterate_obs h A α βStarCommon βStarRare k).symm.comp
    hf hg).integrable_mul hf_int hg_int

private lemma commonBlock_step_l2_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ}
    {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq)
    (A : FeatureScaling) (α : ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ) (k : ℕ)
    (i : Fin m ⊕ Unit) :
    let dCoeff : Fin m ⊕ Unit → ℝ := Sum.elim (fun _ ↦ 4 * commonStep q α A) (fun _ ↦ α)
    let coordErr : Fin m ⊕ Unit → (Fin m → ℝ) × ℝ → ℝ := fun r β ↦ match r with
      | Sum.inl j => β.1 j - βStarCommon j | Sum.inr _ => β.2 - βStarRare
    let δVec : ℕ → Fin m ⊕ Unit → Ω → ℝ := fun n r ω ↦
      coordErr r (commonBlockIterate A α q I J ε βStarCommon βStarRare n ω)
    ∫ ω, δVec (k + 1) i ω ^ 2 ∂P =
      (∑ r : Fin m ⊕ Unit,
          (∫ ω, blockStepCoeff dCoeff i r (centeredBlockFeature q I J k ω) ^ 2 ∂P) *
          (∫ ω, δVec k r ω ^ 2 ∂P)) +
        dCoeff i ^ 2 * σSq * ∫ ω, blockX q I J k i ω ^ 2 ∂P := by
  intro dCoeff coordErr δVec
  have hcoordErr_m : ∀ r, Measurable (coordErr r) := fun r ↦ by
    cases r <;> dsimp [coordErr] <;> fun_prop
  have hδ_L2 : ∀ r, MemLp (δVec k r) 2 P := fun r ↦ by
    cases r with
    | inl j => exact (memLp_commonBlockIterate_sub h A α βStarCommon βStarRare k).1 j
    | inr _ => exact (memLp_commonBlockIterate_sub h A α βStarCommon βStarRare k).2
  let featOfObs : (Fin m → ℝ) × ℝ × ℝ → (Fin m → ℝ) × ℝ := fun obs ↦
    (fun j ↦ obs.1 j - 1 / 2, obs.2.1 - q)
  have hfeatOfObs_m : Measurable featOfObs :=
    (measurable_pi_iff.mpr fun j ↦
      ((measurable_pi_apply j).comp measurable_fst).sub_const _).prodMk
      ((measurable_fst.comp measurable_snd).sub_const _)
  have hfo : ∀ ω, featOfObs (I k ω, J k ω, ε k ω) = centeredBlockFeature q I J k ω := fun ω ↦ by
    rw [centeredBlockFeature_def]; refine Prod.ext (funext fun j ↦ ?_) rfl
    simp [featOfObs, centeredCommonFeature_apply]
  have hsucc : ∀ ω, δVec (k + 1) i ω =
      (∑ r : Fin m ⊕ Unit, blockStepCoeff dCoeff i r (centeredBlockFeature q I J k ω) *
        δVec k r ω) + dCoeff i * blockX q I J k i ω * ε k ω := by
    intro ω
    have hresid : (∑ l : Fin m, centeredCommonFeature I k ω l *
        (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 l) +
        (J k ω - q) * (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 -
        commonBlockResponse q I J ε βStarCommon βStarRare k ω =
        (∑ r : Fin m ⊕ Unit, blockX q I J k r ω * δVec k r ω) - ε k ω := by
      have hun : ∑ a : Unit, blockX q I J k (Sum.inr a) ω * δVec k (Sum.inr a) ω =
          blockX q I J k (Sum.inr ()) ω * δVec k (Sum.inr ()) ω := Fintype.sum_unique _
      rw [commonBlockResponse_def, Fintype.sum_sum_type, hun]
      have hsub : (∑ l : Fin m, centeredCommonFeature I k ω l *
          (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 l) -
          ∑ l : Fin m, centeredCommonFeature I k ω l * βStarCommon l =
          ∑ l : Fin m, blockX q I J k (Sum.inl l) ω * δVec k (Sum.inl l) ω := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by
          simp only [blockX, centeredCommonFeature_apply, δVec, coordErr]; ring
      have hxr : J k ω - q = blockX q I J k (Sum.inr ()) ω := rfl
      have hdr : (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 - βStarRare =
          δVec k (Sum.inr ()) ω := rfl
      have hsubR : (J k ω - q) *
          (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 -
          (J k ω - q) * βStarRare =
          blockX q I J k (Sum.inr ()) ω * δVec k (Sum.inr ()) ω := by
        rw [hxr, ← mul_sub, hdr]
      linarith [hsub, hsubR]
    have hsum_coeff : ∑ r : Fin m ⊕ Unit,
        blockStepCoeff dCoeff i r (centeredBlockFeature q I J k ω) * δVec k r ω =
        δVec k i ω - dCoeff i * blockX q I J k i ω *
          ∑ r : Fin m ⊕ Unit, blockX q I J k r ω * δVec k r ω := by
      have heq : (fun r : Fin m ⊕ Unit ↦
          blockStepCoeff dCoeff i r (centeredBlockFeature q I J k ω) * δVec k r ω) =
          fun r ↦ (if i = r then δVec k r ω else 0) -
            (dCoeff i * blockX q I J k i ω) * (blockX q I J k r ω * δVec k r ω) := by
        ext r; simp only [blockStepCoeff, sum_elim_centeredBlockFeature]
        by_cases hir : i = r
        · subst hir; simp; ring
        · simp [hir]; ring
      rw [Finset.sum_congr rfl (fun r _ ↦ congrFun heq r), Finset.sum_sub_distrib,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), Finset.sum_eq_zero (fun r hr ↦
          ite_eq_right_iff.mpr (fun h0 ↦ absurd h0.symm (Finset.ne_of_mem_erase hr))),
        add_zero, ← Finset.mul_sum]
    rw [hsum_coeff]
    cases i with
    | inl j =>
        change (commonBlockIterate A α q I J ε βStarCommon βStarRare (k + 1) ω).1 j -
          βStarCommon j = _
        rw [commonBlockIterate_succ_fst, hresid]; simp only [centeredCommonFeature_apply]
        change _ - (4 * commonStep q α A) * blockX q I J k (Sum.inl j) ω * _ - _ = _
        dsimp only [δVec, coordErr, dCoeff, Sum.elim_inl]; ring
    | inr z =>
        cases z
        change (commonBlockIterate A α q I J ε βStarCommon βStarRare (k + 1) ω).2 - βStarRare = _
        rw [commonBlockIterate_succ_snd, hresid]
        change _ - α * blockX q I J k (Sum.inr ()) ω * _ - _ = _
        dsimp only [δVec, coordErr, dCoeff, Sum.elim_inr]; ring
  let xComp : ((Fin m → ℝ) × ℝ) → ℝ := fun z ↦ Sum.elim z.1 (fun _ ↦ z.2) i
  have hxComp_m : Measurable xComp := by
    cases i <;> [exact (measurable_pi_apply _).comp measurable_fst; exact measurable_snd]
  have hx1 : ∀ ω, xComp (centeredBlockFeature q I J k ω) = blockX q I J k i ω := fun ω ↦
    sum_elim_centeredBlockFeature q I J k ω i
  let termA : Fin m ⊕ Unit → Fin m ⊕ Unit → Ω → ℝ := fun r s ω ↦
    (blockStepCoeff dCoeff i r (centeredBlockFeature q I J k ω) *
      blockStepCoeff dCoeff i s (centeredBlockFeature q I J k ω)) * (δVec k r ω * δVec k s ω)
  let termB : Fin m ⊕ Unit → Ω → ℝ := fun r ω ↦
    (2 * dCoeff i * blockStepCoeff dCoeff i r (centeredBlockFeature q I J k ω) *
      blockX q I J k i ω * ε k ω) * δVec k r ω
  let termN : Ω → ℝ := fun ω ↦ (dCoeff i ^ 2 * blockX q I J k i ω ^ 2) * ε k ω ^ 2
  have hA_prop : ∀ r s : Fin m ⊕ Unit, Integrable (termA r s) P ∧
      ∫ ω, termA r s ω ∂P =
        (∫ ω, blockStepCoeff dCoeff i r (centeredBlockFeature q I J k ω) *
          blockStepCoeff dCoeff i s (centeredBlockFeature q I J k ω) ∂P) *
          ∫ ω, δVec k r ω * δVec k s ω ∂P := fun r s ↦ by
    let φ := fun z ↦ blockStepCoeff dCoeff i r z * blockStepCoeff dCoeff i s z
    have hφm : Measurable φ :=
      (measurable_blockStepCoeff dCoeff i r).mul (measurable_blockStepCoeff dCoeff i s)
    let fA : (Fin m → ℝ) × ℝ × ℝ → ℝ := fun obs ↦ φ (featOfObs obs)
    let gA : (Fin m → ℝ) × ℝ → ℝ := fun β ↦ coordErr r β * coordErr s β
    have hC : ∀ᵐ ω ∂P, ‖φ (centeredBlockFeature q I J k ω)‖ ≤ (1 + |dCoeff i|) ^ 2 := by
      filter_upwards [ae_bound_blockStepCoeff h k dCoeff i r,
        ae_bound_blockStepCoeff h k dCoeff i s] with ω hr hs
      simpa [φ, norm_mul, sq] using mul_le_mul hr hs (norm_nonneg _) (by positivity)
    have hf_int : Integrable (fun ω ↦ fA (I k ω, J k ω, ε k ω)) P := by
      have hfeq : (fun ω ↦ fA (I k ω, J k ω, ε k ω)) =
          fun ω ↦ φ (centeredBlockFeature q I J k ω) := by ext ω; simp [fA, hfo]
      have hmφ := hφm.comp (measurable_centeredBlockFeature h.measurable_I h.measurable_J q k)
      rw [hfeq]; exact Integrable.of_bound hmφ.aestronglyMeasurable _ hC
    have htermA : termA r s = fun ω ↦ fA (I k ω, J k ω, ε k ω) *
        gA (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω) := by
      ext ω; simp [termA, fA, gA, φ, hfo, δVec]
    have hintA : Integrable (termA r s) P := by
      rw [htermA]
      exact integrable_block_obs_mul_past h A α βStarCommon βStarRare k
        (hφm.comp hfeatOfObs_m) hf_int ((hcoordErr_m r).mul (hcoordErr_m s))
        ((hδ_L2 r).integrable_mul (hδ_L2 s))
    refine ⟨hintA, ?_⟩
    rw [htermA]; dsimp only
    rw [integral_block_obs_mul_past h A α βStarCommon βStarRare k (f := fA) (g := gA)
      (hφm.comp hfeatOfObs_m) ((hcoordErr_m r).mul (hcoordErr_m s))]
    simp [fA, gA, φ, hfo, δVec]
  have hB_int_and_zero : ∀ r, Integrable (termB r) P ∧ ∫ ω, termB r ω ∂P = 0 := fun r ↦ by
    let φ := fun z ↦ 2 * dCoeff i * blockStepCoeff dCoeff i r z * xComp z
    have hφm : Measurable φ :=
      (measurable_const.mul (measurable_blockStepCoeff dCoeff i r)).mul hxComp_m
    have hC : ∀ᵐ ω ∂P, ‖φ (centeredBlockFeature q I J k ω)‖ ≤
        (2 * |dCoeff i| * (1 + |dCoeff i|)) * 1 := by
      filter_upwards [ae_bound_blockStepCoeff h k dCoeff i r, blockX_ae_bound h k i] with ω hr hi
      rw [show φ (centeredBlockFeature q I J k ω) = 2 * dCoeff i *
          blockStepCoeff dCoeff i r (centeredBlockFeature q I J k ω) * blockX q I J k i ω from by
          simp [φ, hx1], Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hr)
        (by positivity)) (by simpa [Real.norm_eq_abs] using hi) (abs_nonneg _) (by positivity)
    obtain ⟨hf_int, hf_zero, _⟩ := integrable_block_obs_fn_mul_noise h k φ hφm hC
    let fB : (Fin m → ℝ) × ℝ × ℝ → ℝ := fun obs ↦ φ (featOfObs obs) * obs.2.2
    have hfBm : Measurable fB := (hφm.comp hfeatOfObs_m).mul (measurable_snd.comp measurable_snd)
    have hfB_eq : (fun ω ↦ fB (I k ω, J k ω, ε k ω)) =
        fun ω ↦ φ (centeredBlockFeature q I J k ω) * ε k ω := by ext ω; simp [fB, hfo]
    have hterm : termB r = fun ω ↦ fB (I k ω, J k ω, ε k ω) *
        coordErr r (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω) := by
      ext ω; simp only [termB, fB, φ, hfo, hx1, δVec]
    have hintB : Integrable (termB r) P := by
      rw [hterm]
      exact integrable_block_obs_mul_past h A α βStarCommon βStarRare k hfBm
        (by rw [hfB_eq]; exact hf_int) (hcoordErr_m r) ((hδ_L2 r).integrable one_le_two)
    refine ⟨hintB, ?_⟩
    rw [hterm, integral_block_obs_mul_past h A α βStarCommon βStarRare k hfBm (hcoordErr_m r),
      hfB_eq, hf_zero, zero_mul]
  have hN_int_and_val : Integrable termN P ∧
      ∫ ω, termN ω ∂P = dCoeff i ^ 2 * σSq * ∫ ω, blockX q I J k i ω ^ 2 ∂P := by
    let φ := fun z ↦ dCoeff i ^ 2 * xComp z ^ 2
    have hφm : Measurable φ := measurable_const.mul (hxComp_m.pow_const 2)
    have hC : ∀ᵐ ω ∂P, ‖φ (centeredBlockFeature q I J k ω)‖ ≤ dCoeff i ^ 2 := by
      filter_upwards [blockX_ae_bound h k i] with ω hi
      have h1 : |blockX q I J k i ω| ≤ 1 := by simpa [Real.norm_eq_abs] using hi
      have h2 : blockX q I J k i ω ^ 2 ≤ 1 := by
        nlinarith [abs_nonneg (blockX q I J k i ω), sq_abs (blockX q I J k i ω), h1]
      rw [show φ (centeredBlockFeature q I J k ω) = dCoeff i ^ 2 * blockX q I J k i ω ^ 2
        from by simp [φ, hx1], Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) h2
    obtain ⟨_, _, hint, hval⟩ := integrable_block_obs_fn_mul_noise h k φ hφm hC
    have hφ_eq : (fun ω ↦ φ (centeredBlockFeature q I J k ω)) =
        fun ω ↦ dCoeff i ^ 2 * blockX q I J k i ω ^ 2 := by ext ω; simp [φ, hx1]
    rw [show termN = fun ω ↦ φ (centeredBlockFeature q I J k ω) * ε k ω ^ 2 from
      funext fun ω ↦ by simp [termN, congrFun hφ_eq ω]]
    exact ⟨hint, by rw [hval, hφ_eq, integral_const_mul]; ring⟩
  have hexp : (fun ω ↦ δVec (k + 1) i ω ^ 2) = fun ω ↦
      ((∑ r : Fin m ⊕ Unit, ∑ s : Fin m ⊕ Unit, termA r s ω) +
        ∑ r : Fin m ⊕ Unit, termB r ω) + termN ω := by
    ext ω; rw [hsucc ω, add_sq]
    have h1 : (∑ r : Fin m ⊕ Unit, blockStepCoeff dCoeff i r (centeredBlockFeature q I J k ω) *
        δVec k r ω) ^ 2 = ∑ r : Fin m ⊕ Unit, ∑ s : Fin m ⊕ Unit, termA r s ω := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by simp only [termA]; ring
    have h2 : 2 * (∑ r : Fin m ⊕ Unit, blockStepCoeff dCoeff i r
        (centeredBlockFeature q I J k ω) * δVec k r ω) * (dCoeff i * blockX q I J k i ω * ε k ω) =
        ∑ r : Fin m ⊕ Unit, termB r ω := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by simp only [termB]; ring
    rw [h1, h2]; simp [termN]; ring
  have hA_sum_int : Integrable (fun ω ↦ ∑ r : Fin m ⊕ Unit, ∑ s : Fin m ⊕ Unit, termA r s ω) P :=
    integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ (hA_prop r s).1
  have hB_sum_int : Integrable (fun ω ↦ ∑ r : Fin m ⊕ Unit, termB r ω) P :=
    integrable_finsetSum _ fun r _ ↦ (hB_int_and_zero r).1
  rw [hexp, integral_add (f := fun ω ↦ (∑ r : Fin m ⊕ Unit, ∑ s : Fin m ⊕ Unit, termA r s ω) +
      ∑ r : Fin m ⊕ Unit, termB r ω) (g := termN) (hA_sum_int.add hB_sum_int) hN_int_and_val.1,
    integral_add (f := fun ω ↦ ∑ r : Fin m ⊕ Unit, ∑ s : Fin m ⊕ Unit, termA r s ω)
      (g := fun ω ↦ ∑ r : Fin m ⊕ Unit, termB r ω) hA_sum_int hB_sum_int,
    integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ (hA_prop r s).1,
    integral_finsetSum _ fun r _ ↦ (hB_int_and_zero r).1]
  simp_rw [(hB_int_and_zero _).2, Finset.sum_const_zero, add_zero, hN_int_and_val.2]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum _ fun s _ ↦ (hA_prop r s).1, Finset.sum_eq_single r]
  · rw [(hA_prop r r).2]; simp_rw [sq]
  · intro s _ hrs
    rw [(hA_prop r s).2, integral_blockStepCoeff_mul_eq_zero h k dCoeff i hrs.symm, zero_mul]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- Exact coordinatewise second-moment recurrence `V_{j,k+1}` (`main.tex:1601-1604`) and rare
moment recurrence `H_{k+1}` for the `m`-common-feature model. -/
theorem commonBlockCoordMoments_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ}
    {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq)
    (A : FeatureScaling) (α : ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ) (k : ℕ) :
    let u := commonStep q α A
    let b := rareVar q
    let V : Fin m → ℕ → ℝ := fun j n ↦
      ∫ ω, ((commonBlockIterate A α q I J ε βStarCommon βStarRare n ω).1 j -
        βStarCommon j) ^ 2 ∂P
    let H : ℕ → ℝ := fun n ↦
      ∫ ω, ((commonBlockIterate A α q I J ε βStarCommon βStarRare n ω).2 - βStarRare) ^ 2 ∂P
    (∀ j : Fin m, V j (k + 1) = (1 - u) ^ 2 * V j k +
        u ^ 2 * (∑ l ∈ Finset.univ.erase j, V l k) + 4 * u ^ 2 * b * H k +
        4 * u ^ 2 * σSq) ∧
      H (k + 1) = rareDiagMultiplier b α * H k +
        b * α ^ 2 * ((1 / 4 : ℝ) * (∑ l : Fin m, V l k) + σSq) := by
  intro u b V H
  constructor
  · intro j
    have hmain := commonBlock_step_l2_moment h A α βStarCommon βStarRare k (Sum.inl j)
    dsimp only at hmain
    have hx_sq : ∫ ω, blockX q I J k (Sum.inl j) ω ^ 2 ∂P = 1 / 4 := by
      rw [integral_congr_ae (blockX_sq_common_ae h k j), integral_const, probReal_univ, one_smul]
    rw [hx_sq] at hmain
    simp_rw [integral_blockStepCoeff_diag_sq h k A α (Sum.inl j), Fintype.sum_sum_type,
      Fintype.sum_unique] at hmain
    have hsum_split : (∑ r : Fin m, (if j = r then (1 - u) ^ 2 else u ^ 2) * V r k) =
        (1 - u) ^ 2 * V j k + u ^ 2 * ∑ l ∈ Finset.univ.erase j, V l k := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), Finset.sum_congr rfl fun l hl ↦ by
          rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0.symm (Finset.ne_of_mem_erase hl))],
        ← Finset.mul_sum]
    have hd_eq : (4 * u) ^ 2 * σSq * (1 / 4) = 4 * u ^ 2 * σSq := by ring
    dsimp only [V, H]; rw [hmain, hsum_split]; simp only [Sum.elim_inl]; rw [hd_eq]
  · have hmain := commonBlock_step_l2_moment h A α βStarCommon βStarRare k (Sum.inr ())
    dsimp only at hmain
    have hx_sq : ∫ ω, blockX q I J k (Sum.inr ()) ω ^ 2 ∂P = b := by
      change ∫ ω, (fun y : ℝ ↦ (y - q) ^ 2) (J k ω) ∂P = b
      rw [integral_comp_bern (h.hasLaw_J k) (fun y ↦ (y - q) ^ 2) (by fun_prop)]
      dsimp only [b]; rw [rareVar_def]; ring
    rw [hx_sq] at hmain
    simp_rw [integral_blockStepCoeff_diag_sq h k A α (Sum.inr ()), Fintype.sum_sum_type,
      Fintype.sum_unique] at hmain
    dsimp only [V, H]; rw [hmain, ← Finset.mul_sum]; simp only [Sum.elim_inr]; ring

/-- Exact scalar moment reduction (`eq:common-block-moments`, `main.tex:1588-1595`). -/
theorem commonBlockMoment_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ}
    {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq)
    (A : FeatureScaling) (α : ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ) (k : ℕ) :
    ((1 / 4 : ℝ) * ∑ j : Fin m,
        ∫ ω, ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 j -
          βStarCommon j) ^ 2 ∂P,
      ∫ ω, ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 - βStarRare) ^ 2 ∂P) =
      commonBlockMomentPair m A q σSq (∑ j : Fin m, βStarCommon j ^ 2) (βStarRare ^ 2) α k := by
  induction k with
  | zero =>
      simp only [commonBlockIterate_zero, commonBlockMomentPair_zero, Pi.zero_apply, zero_sub,
        neg_sq, integral_const, probReal_univ, smul_eq_mul, Prod.ext_iff]
      refine ⟨?_, one_mul _⟩; ring
  | succ k ih =>
      obtain ⟨hV, hH⟩ := commonBlockCoordMoments_succ h A α βStarCommon βStarRare k
      dsimp only at hV hH
      have hG_ih := congrArg Prod.fst ih; have hH_ih := congrArg Prod.snd ih
      dsimp at hG_ih hH_ih
      rw [commonBlockMomentPair_succ, Prod.ext_iff]
      refine ⟨?_, by rw [hH, hG_ih, hH_ih]⟩
      dsimp only; simp_rw [hV]
      set V : Fin m → ℝ := fun j ↦ ∫ ω,
        ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 j - βStarCommon j) ^ 2 ∂P
      set Hk : ℝ := ∫ ω,
        ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 - βStarRare) ^ 2 ∂P
      have herase : ∀ j : Fin m, ∑ l ∈ Finset.univ.erase j, V l = (∑ l : Fin m, V l) - V j :=
        fun j ↦ eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ V (Finset.mem_univ j))
      have h1 : ∑ j : Fin m, ((1 - commonStep q α A) ^ 2 * V j +
          commonStep q α A ^ 2 * ∑ l ∈ Finset.univ.erase j, V l +
          4 * commonStep q α A ^ 2 * rareVar q * Hk + 4 * commonStep q α A ^ 2 * σSq) =
          ∑ j : Fin m, ((1 - 2 * commonStep q α A) * V j +
            commonStep q α A ^ 2 * (∑ l : Fin m, V l) +
            (4 * commonStep q α A ^ 2 * rareVar q * Hk + 4 * commonStep q α A ^ 2 * σSq)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [herase j]; ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        nsmul_eq_mul, hH_ih, show ∑ j : Fin m, V j = 4 * (commonBlockMomentPair m A q σSq
          (∑ j : Fin m, βStarCommon j ^ 2) (βStarRare ^ 2) α k).1 from by linarith [hG_ih]]
      ring

end SecondMomentReduction

end Papers.arxiv_2610_16845
