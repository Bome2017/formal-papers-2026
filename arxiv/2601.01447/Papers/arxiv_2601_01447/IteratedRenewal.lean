module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "On the
   integro-differential equation arising in the ruin problem for annuity payment models",
   arXiv:2601.01447v1, https://arxiv.org/abs/2601.01447v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01447.RenewalBalance

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor

/-!
# Iterated Renewal Expansion and Remainder Decay for the Ruin IDE Solution

Formalization of the $N$-jump iterated renewal expansion of $G(x_0)$ and factorial decay of the
$N$-th remainder term (Section 3, Lemma 4, lines 366–375) for Platon Promyslov's *"On the
integro-differential equation arising in the ruin problem for annuity payment models"*
(`arXiv:2601.01447`).

## Main declarations

* `Papers.«arxiv-2601.01447».measurable_shiftedReserveHat_triple`: joint measurability of
  $(s_0, r, x_0, \omega) \mapsto Y^{s_0, x_0}_r(\omega)$.
* `Papers.«arxiv-2601.01447».measurableSet_le_and_lt_stoppedDiffRuinTime`: joint measurability of
  $\{(s_0, r, x_0, \omega) \mid s_0 \le r < \tau^{s_0, x_0}(\omega)\}$.
* `Papers.«arxiv-2601.01447».iteratedTerm`: $n$-jump renewal contribution on $[s_0, T]$.
* `Papers.«arxiv-2601.01447».iteratedRemainder`: $n$-jump renewal remainder on $[s_0, T]$.
* `Papers.«arxiv-2601.01447».iteratedRemainder_le_pow_div_factorial`,
  `Papers.«arxiv-2601.01447».tendsto_iteratedRemainder_atTop`: factorial decay of the remainder.
* `Papers.«arxiv-2601.01447».sum_iteratedTerm_add_iteratedRemainder_eq`: telescoping renewal
  identity $\sum_{n < N} \mathrm{iteratedTerm}_n + \mathrm{iteratedRemainder}_N = G(x_0)$.

## Source correspondence

* Section 3 (Lemma 4, lines 366–375): `iteratedTerm`, `iteratedRemainder`,
  `tendsto_iteratedRemainder_atTop`, `sum_iteratedTerm_add_iteratedRemainder_eq`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_01447

section IteratedRenewal

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### 1. Joint Measurability of Shifted Diffusion and Survival Events -/

private lemma isFiniteMeasure_nnvolume_Ioc (a b : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Ioc a b)) := by
  have h0b : IsFiniteMeasure (nnvolume.restrict (Ioc 0 b)) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc]
    infer_instance
  refine ⟨lt_of_le_of_lt ?_ (measure_lt_top (nnvolume.restrict (Ioc 0 b)) univ)⟩
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact measure_mono (Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ a))

private lemma tendsto_dyadicFloor_nnreal (x : ℝ≥0) :
    Tendsto (fun k : ℕ ↦ ((⌊(x : ℝ) * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k)) atTop (𝓝 x) := by
  rw [← NNReal.tendsto_coe, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop k₀] with k hk
  rw [Real.dist_eq, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have hle1 : (⌊(x : ℝ) * 2 ^ k⌋₊ : ℝ) / 2 ^ k ≤ (x : ℝ) := by
    rw [div_le_iff₀ hpos]; exact Nat.floor_le (by positivity)
  have hlt2 : (x : ℝ) - 1 / 2 ^ k < (⌊(x : ℝ) * 2 ^ k⌋₊ : ℝ) / 2 ^ k := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hpos]
    have hfl := Nat.lt_floor_add_one ((x : ℝ) * 2 ^ k)
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
  have hpow_le : (1 : ℝ) / 2 ^ k ≤ (1 / 2 : ℝ) ^ k₀ := by
    rw [one_div, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
  linarith

private lemma measurable_dyadicFloor_prod (k : ℕ) :
    Measurable (fun a : ℝ≥0 × Ω ↦ (⌊(a.1 : ℝ) * 2 ^ k⌋₊, a.2)) := by
  have h1 : Measurable (fun a : ℝ≥0 × Ω ↦ ⌊(a.1 : ℝ) * 2 ^ k⌋₊) :=
    ((NNReal.continuous_coe.measurable.mul measurable_const :
      Measurable (fun t : ℝ≥0 ↦ (t : ℝ) * 2 ^ k)).nat_floor).comp
      measurable_fst
  exact h1.prodMk measurable_snd

private def discountBasePair (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (a : ℝ≥0 × Ω) : ℝ :=
  discountBase p W a.1 a.2

private def invDiscountIntPair (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (a : ℝ≥0 × Ω) : ℝ :=
  ∫ u in Ioc 0 a.1, (discountBase p W u a.2)⁻¹ ∂nnvolume

omit [MeasurableSpace Ω] in
private lemma tendsto_integral_Ioc_inv_discountBase {p : AnnuityParams} {W : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (hw : Continuous (fun t ↦ W t ω)) (t : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 ↦ invDiscountIntPair p W (s, ω))
      (𝓝 t) (𝓝 (invDiscountIntPair p W (t, ω))) := by
  dsimp only [invDiscountIntPair]
  have hZ_cont : Continuous (fun u ↦ discountBase p W u ω) := continuous_discountBase p hw
  have hZ_pos (u : ℝ≥0) : 0 < discountBase p W u ω := discountBase_pos p W u ω
  have hint_all (b : ℝ≥0) : IntegrableOn (fun u ↦ (discountBase p W u ω)⁻¹) (Ioc 0 b) nnvolume :=
    integrableOn_inv_discountBase p hw b
  obtain ⟨u_max, _, hu_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ≥0), left_mem_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ t + 1)⟩
      (hZ_cont.inv₀ fun u ↦ (hZ_pos u).ne').continuousOn
  let M : ℝ := max ((discountBase p W u_max ω)⁻¹) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Iio_mem_nhds (lt_add_one t),
    Metric.ball_mem_nhds t (div_pos hε hM_pos)] with s hs_lt hs_ball
  rw [Real.dist_eq]
  have hs_le : s ≤ t + 1 := hs_lt.le
  have ht_le : t ≤ t + 1 := le_add_of_nonneg_right zero_le_one
  have hdiff_bound (a b : ℝ≥0) (hab : a ≤ b) (hb : b ≤ t + 1) :
      (∫ u in Ioc 0 b, (discountBase p W u ω)⁻¹ ∂nnvolume) -
        (∫ u in Ioc 0 a, (discountBase p W u ω)⁻¹ ∂nnvolume) ≤ M * ((b : ℝ) - (a : ℝ)) := by
    have hsp := integral_Ioc_split_nnreal hab (hint_all b)
    have hfin_ab : IsFiniteMeasure (nnvolume.restrict (Ioc a b)) :=
      isFiniteMeasure_nnvolume_Ioc a b
    have hne_top : nnvolume (Ioc a b) ≠ ∞ := by
      rw [← Measure.restrict_apply_univ]
      exact hfin_ab.measure_univ_lt_top.ne
    have hle_M : (∫ u in Ioc a b, (discountBase p W u ω)⁻¹ ∂nnvolume) ≤
        M * ((b : ℝ) - (a : ℝ)) := by
      calc (∫ u in Ioc a b, (discountBase p W u ω)⁻¹ ∂nnvolume)
          ≤ ∫ _ in Ioc a b, M ∂nnvolume :=
            setIntegral_mono_on
              ((hint_all b).mono_set (Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ a)))
              (integrableOn_const hne_top)
              measurableSet_Ioc fun u hu ↦
                (hu_max ⟨(zero_le : (0 : ℝ≥0) ≤ a).trans hu.1.le, hu.2.trans hb⟩).trans
                  (le_max_left _ _)
        _ = M * ((b : ℝ) - (a : ℝ)) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
            congr 1
            simp only [Measure.real, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hab]
    linarith
  rw [abs_lt]
  rcases le_total s t with hst | hts
  · have hsp := integral_Ioc_split_nnreal hst (hint_all t)
    have hnonneg : 0 ≤ ∫ u in Ioc s t, (discountBase p W u ω)⁻¹ ∂nnvolume :=
      setIntegral_nonneg measurableSet_Ioc fun u _ ↦ inv_nonneg.mpr (hZ_pos u).le
    have hlt1 := hdiff_bound s t hst ht_le
    have hb := Metric.mem_ball.mp hs_ball
    rw [NNReal.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))] at hb
    have hlt2 := (mul_lt_mul_of_pos_left hb hM_pos).trans_eq (mul_div_cancel₀ ε hM_pos.ne')
    constructor <;> linarith
  · have hsp := integral_Ioc_split_nnreal hts (hint_all s)
    have hnonneg : 0 ≤ ∫ u in Ioc t s, (discountBase p W u ω)⁻¹ ∂nnvolume :=
      setIntegral_nonneg measurableSet_Ioc fun u _ ↦ inv_nonneg.mpr (hZ_pos u).le
    have hlt1 := hdiff_bound t s hts hs_le
    have hb := Metric.mem_ball.mp hs_ball
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))] at hb
    have hlt2 := (mul_lt_mul_of_pos_left hb hM_pos).trans_eq (mul_div_cancel₀ ε hM_pos.ne')
    constructor <;> linarith

private lemma measurable_of_dyadic_approx {F : ℝ≥0 × Ω → ℝ}
    (hstep : ∀ k : ℕ, ∀ n : ℕ, Measurable (fun ω ↦ F ((n : ℝ≥0) / 2 ^ k, ω)))
    (hlim : ∀ a : ℝ≥0 × Ω,
      Tendsto (fun k : ℕ ↦ F ((⌊(a.1 : ℝ) * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k, a.2)) atTop (𝓝 (F a))) :
    Measurable F := by
  refine measurable_of_tendsto_metrizable (fun k ↦ ?_) (tendsto_pi_nhds.mpr hlim)
  let g : ℕ × Ω → ℝ := fun b ↦ F ((b.1 : ℝ≥0) / 2 ^ k, b.2)
  have hg : Measurable g := fun S hS ↦ by
    rw [show g ⁻¹' S = ⋃ n : ℕ, {n} ×ˢ ((fun ω ↦ F ((n : ℝ≥0) / 2 ^ k, ω)) ⁻¹' S) by
      ext ⟨n, ω⟩; simp [g]]
    exact MeasurableSet.iUnion fun n ↦ (measurableSet_singleton n).prod (hstep k n hS)
  exact hg.comp (measurable_dyadicFloor_prod k)

/-- Joint measurability of $(s_0, r, x_0, \omega) \mapsto Y^{s_0, x_0}_r(\omega)$. -/
theorem measurable_shiftedReserveHat_triple {p : AnnuityParams} {ν : Measure ℝ}
    {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m) :
    Measurable (fun q : (ℝ≥0 × ℝ≥0) × ℝ × Ω ↦
      shiftedReserveHat p m.W q.1.1 q.2.1 q.1.2 q.2.2) := by
  have hZ_meas (t : ℝ≥0) : Measurable (discountBase p m.W t) :=
    (adapted_discountBase p hm.isFilteredPreBrownian.adapted t).mono (m.ℱ.le t) le_rfl
  have hpred_inv : IsStronglyPredictable m.ℱ (fun t ω ↦ (discountBase p m.W t ω)⁻¹) :=
    isStronglyPredictable_inv_discountBase p hm.isFilteredPreBrownian.adapted hm.continuous_W
  have hint_meas (t : ℝ≥0) : Measurable (fun ω ↦ invDiscountIntPair p m.W (t, ω)) :=
    ((isStronglyPredictable_integral_Ioc hpred_inv).stronglyAdapted t).measurable.mono
      (m.ℱ.le t) le_rfl
  have hZ_joint : Measurable (discountBasePair p m.W) :=
    measurable_of_dyadic_approx (fun k n ↦ hZ_meas _) fun a ↦
      ((continuous_discountBase p (hm.continuous_W a.2)).tendsto a.1).comp
        (tendsto_dyadicFloor_nnreal a.1)
  have hI_joint : Measurable (invDiscountIntPair p m.W) :=
    measurable_of_dyadic_approx (fun k n ↦ hint_meas _) fun a ↦
      (tendsto_integral_Ioc_inv_discountBase (hm.continuous_W a.2) a.1).comp
        (tendsto_dyadicFloor_nnreal a.1)
  have heq : (fun q : (ℝ≥0 × ℝ≥0) × ℝ × Ω ↦ shiftedReserveHat p m.W q.1.1 q.2.1 q.1.2 q.2.2) =
      fun q ↦ if q.1.2 ≤ q.1.1 then q.2.1
        else (discountBasePair p m.W (q.1.2, q.2.2) / discountBasePair p m.W (q.1.1, q.2.2)) *
          (q.2.1 - p.c * discountBasePair p m.W (q.1.1, q.2.2) *
            (invDiscountIntPair p m.W (q.1.2, q.2.2) -
              invDiscountIntPair p m.W (q.1.1, q.2.2))) := by
    ext ⟨⟨s₀, r⟩, x, ω⟩
    dsimp only [discountBasePair, invDiscountIntPair]
    split_ifs with hrs
    · exact shiftedReserveHat_of_le p m.W x hrs ω
    · rw [shiftedReserveHat_of_ge p m.W x (le_of_not_ge hrs) ω]
      have hZs₀ : discountBase p m.W s₀ ω ≠ 0 := discountBase_ne_zero p m.W s₀ ω
      have h1 : (∫ u in Ioc s₀ r, (discountBase p m.W u ω / discountBase p m.W s₀ ω)⁻¹
          ∂nnvolume) = discountBase p m.W s₀ ω *
            ∫ u in Ioc s₀ r, (discountBase p m.W u ω)⁻¹ ∂nnvolume := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
        field_simp [hZs₀, discountBase_ne_zero p m.W u ω]
      rw [h1, ← eq_sub_of_add_eq'
        (integral_Ioc_split_nnreal (le_of_not_ge hrs)
          (integrableOn_inv_discountBase p (hm.continuous_W ω) r)).symm]
      ring
  rw [heq]
  have hZs₀ : Measurable (fun q : (ℝ≥0 × ℝ≥0) × ℝ × Ω ↦ discountBasePair p m.W (q.1.1, q.2.2)) :=
    hZ_joint.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hZr : Measurable (fun q : (ℝ≥0 × ℝ≥0) × ℝ × Ω ↦ discountBasePair p m.W (q.1.2, q.2.2)) :=
    hZ_joint.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hIs₀ : Measurable (fun q : (ℝ≥0 × ℝ≥0) × ℝ × Ω ↦ invDiscountIntPair p m.W (q.1.1, q.2.2)) :=
    hI_joint.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hIr : Measurable (fun q : (ℝ≥0 × ℝ≥0) × ℝ × Ω ↦ invDiscountIntPair p m.W (q.1.2, q.2.2)) :=
    hI_joint.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  exact Measurable.ite
    (measurableSet_le (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_fst))
    (measurable_fst.comp measurable_snd)
    ((hZr.div hZs₀).mul ((measurable_fst.comp measurable_snd).sub
      ((measurable_const.mul hZs₀).mul (hIr.sub hIs₀))))

/-- Joint measurability of $\{(s_0, r, x_0, \omega) \mid s_0 \le r < \tau^{s_0, x_0}(\omega)\}$. -/
theorem measurableSet_le_and_lt_stoppedDiffRuinTime {p : AnnuityParams} {ν : Measure ℝ}
    {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m) :
    MeasurableSet {q : (ℝ≥0 × ℝ≥0) × ℝ × Ω |
      q.1.1 ≤ q.1.2 ∧ (q.1.2 : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W q.1.1 q.2.1 q.2.2} := by
  have hY_meas := measurable_shiftedReserveHat_triple hm
  have hiff (s₀ r : ℝ≥0) (x : ℝ) (ω : Ω) :
      s₀ ≤ r ∧ (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x ω ↔
        ∃ n : ℕ, s₀ ≤ r ∧
          (1 : ℝ) / ((n : ℝ) + 1) ≤ shiftedReserveHat p m.W s₀ x s₀ ω ∧
          (1 : ℝ) / ((n : ℝ) + 1) ≤ shiftedReserveHat p m.W s₀ x r ω ∧
          ∀ q : ℚ≥0, s₀ ≤ (q : ℝ≥0) → (q : ℝ≥0) ≤ r →
            (1 : ℝ) / ((n : ℝ) + 1) ≤ shiftedReserveHat p m.W s₀ x (q : ℝ≥0) ω := by
    have hcont : Continuous (fun v ↦ shiftedReserveHat p m.W s₀ x v ω) :=
      continuous_shiftedReserveHat p s₀ x (hm.continuous_W ω)
    constructor
    · rintro ⟨hsr, hlt⟩
      have hpos : ∀ v ∈ Icc s₀ r, 0 < shiftedReserveHat p m.W s₀ x v ω := by
        intro v hv
        by_contra hvle; push Not at hvle
        exact hlt.not_ge ((hittingAfter_le_of_mem hv.1 hvle).trans (WithTop.coe_le_coe.mpr hv.2))
      obtain ⟨v_min, hv_mem, hv_min⟩ :=
        isCompact_Icc.exists_isMinOn ⟨s₀, left_mem_Icc.mpr hsr⟩ hcont.continuousOn
      have hmin_pos : 0 < shiftedReserveHat p m.W s₀ x v_min ω := hpos v_min hv_mem
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / shiftedReserveHat p m.W s₀ x v_min ω)
      have hle_v : 1 / ((n : ℝ) + 1) ≤ shiftedReserveHat p m.W s₀ x v_min ω := by
        rw [div_le_iff₀ (by positivity)]
        have hn' := (div_lt_iff₀ hmin_pos).mp hn
        nlinarith
      exact ⟨n, hsr, hle_v.trans (hv_min (left_mem_Icc.mpr hsr)),
        hle_v.trans (hv_min (right_mem_Icc.mpr hsr)),
        fun q hsq hqr ↦ hle_v.trans (hv_min ⟨hsq, hqr⟩)⟩
    · rintro ⟨n, hsr, hs0, hr0, hrat⟩
      refine ⟨hsr, ?_⟩
      by_contra hle; push Not at hle
      obtain ⟨v₀, hv₀_eq, hv₀_ge, hv₀_mem⟩ :=
        isClosed_Iic.exists_hittingAfter_eq hcont
          (ne_top_of_lt (hle.trans_lt (WithTop.coe_lt_top r)))
      have hv₀_le_r : v₀ ≤ r := WithTop.coe_le_coe.mp (hv₀_eq.symm.trans_le hle)
      have hc_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hv₀_lt_c : shiftedReserveHat p m.W s₀ x v₀ ω < 1 / ((n : ℝ) + 1) :=
        lt_of_le_of_lt hv₀_mem hc_pos
      have hv₀_ne_s₀ : v₀ ≠ s₀ := fun heq ↦ hv₀_lt_c.not_ge (heq ▸ hs0)
      have hv₀_ne_r : v₀ ≠ r := fun heq ↦ hv₀_lt_c.not_ge (heq ▸ hr0)
      have hs₀_lt_v₀ : s₀ < v₀ := lt_of_le_of_ne hv₀_ge hv₀_ne_s₀.symm
      have hv₀_lt_r : v₀ < r := lt_of_le_of_ne hv₀_le_r hv₀_ne_r
      let U : Set ℝ≥0 := {v | shiftedReserveHat p m.W s₀ x v ω < 1 / ((n : ℝ) + 1)} ∩ Ioo s₀ r
      have hU_open : IsOpen U := (isOpen_lt hcont continuous_const).inter isOpen_Ioo
      obtain ⟨δ, _, hball⟩ := Metric.isOpen_iff.mp hU_open v₀ ⟨hv₀_lt_c, hs₀_lt_v₀, hv₀_lt_r⟩
      let b : ℝ≥0 := min r (v₀ + Real.toNNReal (δ / 2))
      have hv₀_lt_b : v₀ < b := lt_min hv₀_lt_r
        (lt_add_of_pos_right v₀ (Real.toNNReal_pos.mpr (by positivity)))
      obtain ⟨q, hq_btwn⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hv₀_lt_b)
      have hq_nn : 0 ≤ q := by exact_mod_cast (NNReal.coe_nonneg v₀).trans hq_btwn.1.le
      let q₀ : ℚ≥0 := ⟨q, hq_nn⟩
      have hv₀_lt_q₀ : v₀ < (q₀ : ℝ≥0) := NNReal.coe_lt_coe.mp hq_btwn.1
      have hq₀_lt_b : (q₀ : ℝ≥0) < b := NNReal.coe_lt_coe.mp hq_btwn.2
      have hq₀_mem_ball : (q₀ : ℝ≥0) ∈ Metric.ball v₀ δ := by
        rw [Metric.mem_ball, NNReal.dist_eq,
          abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hv₀_lt_q₀))]
        have h1 : ((q₀ : ℝ≥0) : ℝ) < (v₀ : ℝ) + δ / 2 := by
          have hb2 : (b : ℝ) ≤ (v₀ : ℝ) + δ / 2 := by
            have := NNReal.coe_le_coe.mpr (min_le_right r (v₀ + Real.toNNReal (δ / 2)))
            rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)] at this
            exact this
          exact (NNReal.coe_lt_coe.mpr hq₀_lt_b).trans_le hb2
        linarith
      have hq₀_U := hball hq₀_mem_ball
      exact hq₀_U.1.not_ge (hrat q₀ hq₀_U.2.1.le hq₀_U.2.2.le)
  have heq : {q : (ℝ≥0 × ℝ≥0) × ℝ × Ω |
      q.1.1 ≤ q.1.2 ∧ (q.1.2 : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W q.1.1 q.2.1 q.2.2} =
      ⋃ n : ℕ, {q : (ℝ≥0 × ℝ≥0) × ℝ × Ω | q.1.1 ≤ q.1.2} ∩
        {q | (1 : ℝ) / ((n : ℝ) + 1) ≤ shiftedReserveHat p m.W q.1.1 q.2.1 q.1.1 q.2.2} ∩
        {q | (1 : ℝ) / ((n : ℝ) + 1) ≤ shiftedReserveHat p m.W q.1.1 q.2.1 q.1.2 q.2.2} ∩
        ⋂ r : ℚ≥0, ({q : (ℝ≥0 × ℝ≥0) × ℝ × Ω | q.1.1 ≤ (r : ℝ≥0) ∧ (r : ℝ≥0) ≤ q.1.2}ᶜ ∪
          {q | (1 : ℝ) / ((n : ℝ) + 1) ≤ shiftedReserveHat p m.W q.1.1 q.2.1 (r : ℝ≥0) q.2.2}) := by
    ext ⟨⟨s₀, r⟩, x, ω⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    rw [hiff]
    refine exists_congr fun n ↦ ?_
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, fun q ↦ by
        by_cases hq : s₀ ≤ (q : ℝ≥0) ∧ (q : ℝ≥0) ≤ r
        · exact Or.inr (h4 q hq.1 hq.2)
        · exact Or.inl hq⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨h1, h2, h3, fun q hq1 hq2 ↦ ?_⟩
      rcases h4 q with hnot | hle
      · exact absurd ⟨hq1, hq2⟩ hnot
      · exact hle
  rw [heq]
  have : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})
  refine MeasurableSet.iUnion fun n ↦ ?_
  refine (((measurableSet_le
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)).inter
    (measurableSet_le measurable_const (hY_meas.comp
      (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd)))).inter
    (measurableSet_le measurable_const hY_meas)).inter
    (MeasurableSet.iInter fun r ↦ ?_)
  refine (((measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).inter
    (measurableSet_le measurable_const (measurable_snd.comp measurable_fst))).compl).union
    (measurableSet_le measurable_const (hY_meas.comp
      (((measurable_fst.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd)))

/-! ### 2. Iterated Renewal Terms and Remainders -/

/-- The `n`-jump renewal contribution on $[s_0, T]$ starting from capital $x_0$. -/
def iteratedTerm {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (m : ReserveModel Ω) (T : ℝ≥0) :
    ℕ → ℝ≥0 → ℝ → ℝ
  | 0, s₀, x₀ =>
      Real.exp (-p.lam * ((T : ℝ) - (s₀ : ℝ))) *
        ∫ ω, survivalCandidate p hp hν hγ hu₀
          (stoppedProcess (shiftedReserveHat p m.W s₀ x₀)
            (stoppedDiffRuinTime p m.W s₀ x₀) T ω) ∂m.P
  | n + 1, s₀, x₀ =>
      p.lam * ∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) *
        ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
          ∫ y, iteratedTerm hp hν hγ hu₀ m T n r (shiftedReserveHat p m.W s₀ x₀ r ω + y) ∂ν
        else 0) ∂m.P ∂nnvolume

/-- The `n`-jump renewal remainder on $[s_0, T]$ starting from capital $x_0$. -/
def iteratedRemainder {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (m : ReserveModel Ω) (T : ℝ≥0) :
    ℕ → ℝ≥0 → ℝ → ℝ
  | 0, _, x₀ => survivalCandidate p hp hν hγ hu₀ x₀
  | n + 1, s₀, x₀ =>
      p.lam * ∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) *
        ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
          ∫ y, iteratedRemainder hp hν hγ hu₀ m T n r (shiftedReserveHat p m.W s₀ x₀ r ω + y) ∂ν
        else 0) ∂m.P ∂nnvolume

private lemma measurable_integral_nu_shift {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    {φ : ℝ≥0 × ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (fun q : ℝ≥0 × ℝ ↦ ∫ y, φ (q.1, q.2 + y) ∂ν) := by
  have := hν.isProbabilityMeasure
  let ψ : (ℝ≥0 × ℝ) × ℝ → ℝ := fun p ↦ φ (p.1.1, p.1.2 + p.2)
  have hψ : Measurable ψ :=
    hφ.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add measurable_snd))
  exact hψ.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_renewalStep_of_measurable {p : AnnuityParams}
    (_hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) {m : ReserveModel Ω}
    (hm : IsValidReserveModel p ν m) (T : ℝ≥0) {φ : ℝ≥0 × ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (fun a : ℝ≥0 × ℝ ↦
      p.lam * ∫ r in Ioc a.1 T, Real.exp (-p.lam * ((r : ℝ) - (a.1 : ℝ))) *
        ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W a.1 a.2 ω then
          ∫ y, φ (r, shiftedReserveHat p m.W a.1 a.2 r ω + y) ∂ν
        else 0) ∂m.P ∂nnvolume) := by
  have := hm.isProbabilityMeasure
  have hY_meas := measurable_shiftedReserveHat_triple hm
  have hsurv_set := measurableSet_le_and_lt_stoppedDiffRuinTime hm
  let νInt : ℝ≥0 × ℝ → ℝ := fun q ↦ ∫ y, φ (q.1, q.2 + y) ∂ν
  have hν_int : Measurable νInt := measurable_integral_nu_shift hν hφ
  let inner : ((ℝ≥0 × ℝ) × ℝ≥0) × Ω → ℝ := fun q ↦
    if q.1.1.1 ≤ q.1.2 ∧ (q.1.2 : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W q.1.1.1 q.1.1.2 q.2 then
      νInt (q.1.2, shiftedReserveHat p m.W q.1.1.1 q.1.1.2 q.1.2 q.2)
    else 0
  have hinner_meas : Measurable inner := by
    let map1 : ((ℝ≥0 × ℝ) × ℝ≥0) × Ω → (ℝ≥0 × ℝ≥0) × ℝ × Ω :=
      fun q ↦ ((q.1.1.1, q.1.2), (q.1.1.2, q.2))
    have hmap1 : Measurable map1 :=
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
    refine Measurable.ite (hmap1 hsurv_set) ?_ measurable_const
    exact hν_int.comp ((measurable_snd.comp measurable_fst).prodMk (hY_meas.comp hmap1))
  have hE_meas : Measurable (fun z : (ℝ≥0 × ℝ) × ℝ≥0 ↦ ∫ ω, inner (z, ω) ∂m.P) :=
    hinner_meas.stronglyMeasurable.integral_prod_right'.measurable
  let μT : Measure ℝ≥0 := nnvolume.restrict (Ioc 0 T)
  have hμT_fin : IsFiniteMeasure μT := isFiniteMeasure_nnvolume_Ioc 0 T
  let outer : (ℝ≥0 × ℝ) × ℝ≥0 → ℝ := fun z ↦
    if z.1.1 < z.2 then
      Real.exp (-p.lam * ((z.2 : ℝ) - (z.1.1 : ℝ))) * ∫ ω, inner (z, ω) ∂m.P
    else 0
  have houter_meas : Measurable outer := by
    refine Measurable.ite
      (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd) ?_ measurable_const
    refine (Real.continuous_exp.measurable.comp (measurable_const.mul
      ((NNReal.continuous_coe.measurable.comp measurable_snd).sub
        (NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_fst))))).mul
      hE_meas
  have hint_outer : Measurable (fun a : ℝ≥0 × ℝ ↦ ∫ r, outer (a, r) ∂μT) :=
    houter_meas.stronglyMeasurable.integral_prod_right'.measurable
  have heq : (fun a : ℝ≥0 × ℝ ↦
      p.lam * ∫ r in Ioc a.1 T, Real.exp (-p.lam * ((r : ℝ) - (a.1 : ℝ))) *
        ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W a.1 a.2 ω then
          ∫ y, φ (r, shiftedReserveHat p m.W a.1 a.2 r ω + y) ∂ν
        else 0) ∂m.P ∂nnvolume) =
      fun a : ℝ≥0 × ℝ ↦ p.lam * ∫ r, outer (a, r) ∂μT := by
    ext ⟨s₀, x₀⟩
    congr 1
    dsimp only [μT]
    have hIoc_eq : Ioc s₀ T = Ioc 0 T ∩ Ioi s₀ := by
      ext r; simp only [mem_Ioc, mem_inter_iff, mem_Ioi]; constructor
      · intro ⟨h1, h2⟩; exact ⟨⟨(zero_le : (0 : ℝ≥0) ≤ s₀).trans_lt h1, h2⟩, h1⟩
      · intro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
    rw [hIoc_eq, ← setIntegral_indicator measurableSet_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    simp only [outer, inner, νInt, indicator, mem_Ioi]
    by_cases hsr : s₀ < r
    · rw [ite_eq_left hsr, ite_eq_left hsr]
      congr 1
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      by_cases hlt : (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω
      · simp only [hsr.le, hlt, and_self, ↓reduceIte]
      · simp only [hlt, and_false, ↓reduceIte]
    · rw [ite_eq_right hsr, ite_eq_right hsr]
  rw [heq]
  exact measurable_const.mul hint_outer

/-- Joint measurability of $(s_0, x_0) \mapsto \mathrm{iteratedTerm}\;\dots\;T\;n\;s_0\;x_0$. -/
theorem measurable_iteratedTerm {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    (T : ℝ≥0) (n : ℕ) :
    Measurable (fun q : ℝ≥0 × ℝ ↦ iteratedTerm hp hν hγ hu₀ m T n q.1 q.2) := by
  have := hm.isProbabilityMeasure
  induction n with
  | zero =>
    have hY_meas := measurable_shiftedReserveHat_triple hm
    have hsurv_set := measurableSet_le_and_lt_stoppedDiffRuinTime hm
    let g : (ℝ≥0 × ℝ) × Ω → ℝ := fun q ↦
      if q.1.1 ≤ T then
        if q.1.1 ≤ T ∧ (T : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W q.1.1 q.1.2 q.2 then
          survivalCandidate p hp hν hγ hu₀ (shiftedReserveHat p m.W q.1.1 q.1.2 T q.2)
        else 0
      else survivalCandidate p hp hν hγ hu₀ q.1.2
    have hg_meas : Measurable g := by
      let mapT : (ℝ≥0 × ℝ) × Ω → (ℝ≥0 × ℝ≥0) × ℝ × Ω :=
        fun q ↦ ((q.1.1, T), (q.1.2, q.2))
      have hmapT : Measurable mapT :=
        ((measurable_fst.comp measurable_fst).prodMk measurable_const).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      refine Measurable.ite
        (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const)
        (Measurable.ite (hmapT hsurv_set)
          ((survivalCandidate_continuous hp hν hγ hu₀).measurable.comp (hY_meas.comp hmapT))
          measurable_const)
        ((survivalCandidate_continuous hp hν hγ hu₀).measurable.comp
          (measurable_snd.comp measurable_fst))
    have hE_meas : Measurable (fun a : ℝ≥0 × ℝ ↦ ∫ ω, g (a, ω) ∂m.P) :=
      hg_meas.stronglyMeasurable.integral_prod_right'.measurable
    have heq : (fun q : ℝ≥0 × ℝ ↦ iteratedTerm hp hν hγ hu₀ m T 0 q.1 q.2) =
        fun q ↦ Real.exp (-p.lam * ((T : ℝ) - (q.1 : ℝ))) * ∫ ω, g (q, ω) ∂m.P := by
      ext ⟨s₀, x₀⟩
      dsimp only [iteratedTerm]
      congr 1
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [g]
      by_cases hsT : s₀ ≤ T
      · rw [ite_eq_left hsT]
        by_cases hx₀ : 0 < x₀
        · rw [survivalCandidate_stoppedProcess_eq_ite hp hν hγ hu₀ s₀ hx₀ T (hm.continuous_W ω)]
          by_cases hlt : (T : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω
          · simp only [hsT, hlt, and_self, ↓reduceIte]
          · simp only [hlt, and_false, ↓reduceIte]
        · push Not at hx₀
          have hτ_eq : stoppedDiffRuinTime p m.W s₀ x₀ ω = s₀ :=
            stoppedDiffRuinTime_eq_of_nonpos p m.W s₀ hx₀ ω
          have hnot : ¬ (T : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω := by
            rw [hτ_eq, WithTop.coe_lt_coe]; exact not_lt.mpr hsT
          rw [ite_eq_right (fun h ↦ hnot h.2),
            stoppedProcess_eq_of_ge (by rw [hτ_eq]; exact WithTop.coe_le_coe.mpr hsT)]
          have huntop : (stoppedDiffRuinTime p m.W s₀ x₀ ω).untopA = s₀ := by rw [hτ_eq]; rfl
          rw [huntop, shiftedReserveHat_of_le p m.W x₀ le_rfl ω]
          exact survivalCandidate_eq_zero_of_nonpos hp hν hγ hu₀ hx₀
      · rw [ite_eq_right hsT]
        have hle_τ : (T : WithTop ℝ≥0) ≤ stoppedDiffRuinTime p m.W s₀ x₀ ω :=
          (WithTop.coe_le_coe.mpr (not_le.mp hsT).le).trans
            (stoppedDiffRuinTime_ge p m.W s₀ x₀ ω)
        rw [stoppedProcess_eq_of_le hle_τ,
          shiftedReserveHat_of_le p m.W x₀ (not_le.mp hsT).le ω]
    rw [heq]
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_const.sub (NNReal.continuous_coe.measurable.comp measurable_fst)))).mul hE_meas
  | succ n ih =>
    exact measurable_renewalStep_of_measurable hp hν hm T ih

/-- Joint measurability of
$(s_0, x_0) \mapsto \mathrm{iteratedRemainder}\;\dots\;T\;n\;s_0\;x_0$. -/
theorem measurable_iteratedRemainder {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    (T : ℝ≥0) (n : ℕ) :
    Measurable (fun q : ℝ≥0 × ℝ ↦ iteratedRemainder hp hν hγ hu₀ m T n q.1 q.2) := by
  induction n with
  | zero =>
    exact (survivalCandidate_continuous hp hν hγ hu₀).measurable.comp measurable_snd
  | succ n ih =>
    exact measurable_renewalStep_of_measurable hp hν hm T ih

/-! ### 3. Bounds, Factorial Remainder Decay, and Telescoping Identity -/

private lemma integral_Ioc_exp_sub_eq_nn {lam : ℝ} (_hlam : 0 < lam) {a b : ℝ≥0} (hab : a ≤ b)
    (s₀ : ℝ≥0) :
    (∫ r in Ioc a b, lam * Real.exp (-lam * ((r : ℝ) - (s₀ : ℝ))) ∂nnvolume) =
      Real.exp (-lam * ((a : ℝ) - (s₀ : ℝ))) - Real.exp (-lam * ((b : ℝ) - (s₀ : ℝ))) := by
  let f : ℝ → ℝ := fun x ↦ lam * Real.exp (-lam * (x - (s₀ : ℝ)))
  have hf_cont : Continuous f :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))
  have hint_0c (c : ℝ≥0) : IntegrableOn (fun r : ℝ≥0 ↦ f (r : ℝ)) (Ioc 0 c) nnvolume := by
    have _ := isFiniteMeasure_nnvolume_Ioc 0 c
    exact (hf_cont.comp NNReal.continuous_coe).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hsub_0 (c : ℝ≥0) : (∫ r in Ioc 0 c, f (r : ℝ) ∂nnvolume) =
      Real.exp (lam * (s₀ : ℝ)) - Real.exp (-lam * ((c : ℝ) - (s₀ : ℝ))) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc]
    change (∫ x : Ici (0 : ℝ), f x ∂Measure.comap Subtype.val (volume.restrict (Ioc 0 ↑c))) = _
    have hsub : Ioc (0 : ℝ) ↑c ⊆ Ici (0 : ℝ) := fun _ hx ↦ hx.1.le
    rw [MeasureTheory.integral_subtype_comap measurableSet_Ici f,
      Measure.restrict_restrict measurableSet_Ici,
      inter_eq_right.mpr hsub,
      ← intervalIntegral.integral_of_le (NNReal.coe_nonneg c)]
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) (c : ℝ),
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-lam * (t - (s₀ : ℝ)))) (f x) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ ↦ -lam * (t - (s₀ : ℝ))) (-lam) x := by
        simpa using ((hasDerivAt_id x).sub_const (s₀ : ℝ)).const_mul (-lam)
      have hd2 := ((Real.hasDerivAt_exp (-lam * (x - (s₀ : ℝ)))).comp x hd1).neg
      exact hd2.congr_deriv (by dsimp only [f]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable _ _)]
    simp only [zero_sub, mul_neg]
    rw [show -(-lam * (s₀ : ℝ)) = lam * (s₀ : ℝ) by ring]
    ring
  have hsp := integral_Ioc_split_nnreal hab (hint_0c b)
  rw [hsub_0 b, hsub_0 a] at hsp
  linarith

private lemma integral_Ioc_lam_mul_pow_div_factorial {lam : ℝ} (_hlam : 0 < lam)
    {s₀ T : ℝ≥0} (hsT : s₀ ≤ T) (n : ℕ) :
    (∫ r in Ioc s₀ T, lam * ((lam * ((T : ℝ) - (r : ℝ))) ^ n / (n.factorial : ℝ)) ∂nnvolume) =
      (lam * ((T : ℝ) - (s₀ : ℝ))) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  let f : ℝ → ℝ := fun x ↦ lam * ((lam * ((T : ℝ) - x)) ^ n / (n.factorial : ℝ))
  have hf_cont : Continuous f :=
    continuous_const.mul ((continuous_const.mul (continuous_const.sub continuous_id)).pow n
      |>.div_const _)
  have hint_0c (c : ℝ≥0) : IntegrableOn (fun r : ℝ≥0 ↦ f (r : ℝ)) (Ioc 0 c) nnvolume := by
    have _ := isFiniteMeasure_nnvolume_Ioc 0 c
    exact (hf_cont.comp NNReal.continuous_coe).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hsub_0 (c : ℝ≥0) : (∫ r in Ioc 0 c, f (r : ℝ) ∂nnvolume) =
      (lam * (T : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ) -
        (lam * ((T : ℝ) - (c : ℝ))) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc]
    change (∫ x : Ici (0 : ℝ), f x ∂Measure.comap Subtype.val (volume.restrict (Ioc 0 ↑c))) = _
    have hsub : Ioc (0 : ℝ) ↑c ⊆ Ici (0 : ℝ) := fun _ hx ↦ hx.1.le
    rw [MeasureTheory.integral_subtype_comap measurableSet_Ici f,
      Measure.restrict_restrict measurableSet_Ici,
      inter_eq_right.mpr hsub,
      ← intervalIntegral.integral_of_le (NNReal.coe_nonneg c)]
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) (c : ℝ),
        HasDerivAt (fun t : ℝ ↦ -((lam * ((T : ℝ) - t)) ^ (n + 1) / ((n + 1).factorial : ℝ)))
          (f x) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ ↦ lam * ((T : ℝ) - t)) (-lam) x := by
        simpa using ((hasDerivAt_id x).const_sub (T : ℝ)).const_mul lam
      have hd2 := ((hd1.pow (n + 1)).div_const (((n + 1).factorial : ℝ))).neg
      refine hd2.congr_deriv ?_
      dsimp only [f]
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable _ _)]
    simp only [sub_zero]
    ring
  have hsp := integral_Ioc_split_nnreal hsT (hint_0c T)
  rw [hsub_0 T, hsub_0 s₀, sub_self, mul_zero, zero_pow (Nat.succ_ne_zero n), zero_div,
    sub_zero] at hsp
  linarith

private lemma integrable_nu_shift_of_bdd {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    {φ : ℝ≥0 × ℝ → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hφ_bdd : ∀ q : ℝ≥0 × ℝ, |φ q| ≤ C) (r : ℝ≥0) (x : ℝ) :
    Integrable (fun y ↦ φ (r, x + y)) ν := by
  have := hν.isProbabilityMeasure
  refine Integrable.of_bound
    (hφ.comp (measurable_const.prodMk (measurable_const_add x))).aestronglyMeasurable C
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]; exact hφ_bdd _

private lemma integrable_omega_renewal_of_bdd {p : AnnuityParams} {ν : Measure ℝ}
    (hν : IsValidJumpMeasure ν) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    {φ : ℝ≥0 × ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : 0 ≤ C)
    (hφ_bdd : ∀ q : ℝ≥0 × ℝ, |φ q| ≤ C) (s₀ r : ℝ≥0) (x₀ : ℝ) :
    Integrable (fun ω ↦
      if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
        ∫ y, φ (r, shiftedReserveHat p m.W s₀ x₀ r ω + y) ∂ν
      else 0) m.P := by
  have := hm.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  have hY_meas : Measurable (fun ω ↦ shiftedReserveHat p m.W s₀ x₀ r ω) :=
    ((isStronglyPredictable_shiftedReserveHat p hm.isFilteredPreBrownian.adapted
      hm.continuous_W s₀ x₀).stronglyAdapted r).measurable.mono (m.ℱ.le r) le_rfl
  let νInt : ℝ → ℝ := fun x ↦ ∫ y, φ (r, x + y) ∂ν
  have hν_int : Measurable νInt :=
    (measurable_integral_nu_shift hν hφ).comp (measurable_const.prodMk measurable_id)
  have hτ_set : MeasurableSet {ω | (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω} :=
    measurableSet_lt measurable_const (isStoppingTime_stoppedDiffRuinTime hm s₀ x₀).measurable'
  refine Integrable.of_bound
    (Measurable.ite hτ_set (hν_int.comp hY_meas) measurable_const).aestronglyMeasurable C
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  split_ifs
  · refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono (integrable_nu_shift_of_bdd hν hφ hφ_bdd r _).abs
      (integrable_const C) fun y ↦ hφ_bdd _).trans ?_
    simp
  · rw [abs_zero]; exact hC

private lemma integrableOn_renewalStep_of_bdd {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) {m : ReserveModel Ω}
    (hm : IsValidReserveModel p ν m) (T : ℝ≥0) {φ : ℝ≥0 × ℝ → ℝ} (hφ : Measurable φ)
    {C : ℝ} (hC : 0 ≤ C) (hφ_bdd : ∀ q : ℝ≥0 × ℝ, |φ q| ≤ C) (s₀ : ℝ≥0) (x₀ : ℝ) :
    IntegrableOn (fun r : ℝ≥0 ↦ Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) *
      ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
        ∫ y, φ (r, shiftedReserveHat p m.W s₀ x₀ r ω + y) ∂ν
      else 0) ∂m.P) (Ioc s₀ T) nnvolume := by
  have := hm.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  have _ := isFiniteMeasure_nnvolume_Ioc s₀ T
  have hY_meas := measurable_shiftedReserveHat_triple hm
  let νInt : ℝ≥0 × ℝ → ℝ := fun q ↦ ∫ y, φ (q.1, q.2 + y) ∂ν
  have hν_int : Measurable νInt := measurable_integral_nu_shift hν hφ
  let f : ℝ≥0 × Ω → ℝ := fun q ↦
    if (q.1 : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ q.2 then
      νInt (q.1, shiftedReserveHat p m.W s₀ x₀ q.1 q.2)
    else 0
  have hf_meas : Measurable f := by
    let map2 : ℝ≥0 × Ω → (ℝ≥0 × ℝ≥0) × ℝ × Ω := fun q ↦ ((s₀, q.1), (x₀, q.2))
    have hmap2 : Measurable map2 :=
      (measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
    refine Measurable.ite
      (measurableSet_lt (WithTop.measurable_coe.comp measurable_fst)
        ((isStoppingTime_stoppedDiffRuinTime hm s₀ x₀).measurable'.comp measurable_snd))
      (hν_int.comp (measurable_fst.prodMk (hY_meas.comp hmap2)))
      measurable_const
  have hE_meas : Measurable (fun r : ℝ≥0 ↦ ∫ ω, f (r, ω) ∂m.P) :=
    hf_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hprod_meas : Measurable (fun r : ℝ≥0 ↦
      Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) * ∫ ω, f (r, ω) ∂m.P) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul
      (NNReal.continuous_coe.measurable.sub measurable_const))).mul hE_meas
  change Integrable (fun r : ℝ≥0 ↦
      Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) * ∫ ω, f (r, ω) ∂m.P)
    (nnvolume.restrict (Ioc s₀ T))
  refine Integrable.of_bound hprod_meas.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine .of_forall fun r hr ↦ ?_
  dsimp only [f, νInt]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.lam_pos.le)
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.1.le)))
  have hE_le : |∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
      ∫ y, φ (r, shiftedReserveHat p m.W s₀ x₀ r ω + y) ∂ν
    else 0) ∂m.P| ≤ C := by
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono
      (integrable_omega_renewal_of_bdd hν hm hφ hC hφ_bdd s₀ r x₀).abs
      (integrable_const C) fun ω ↦ ?_).trans (by simp)
    split_ifs
    · refine (abs_integral_le_integral_abs).trans ?_
      refine (integral_mono (integrable_nu_shift_of_bdd hν hφ hφ_bdd r _).abs
        (integrable_const C) fun y ↦ hφ_bdd _).trans (by simp)
    · rw [abs_zero]; exact hC
  calc Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) * |∫ ω, _ ∂m.P|
      ≤ 1 * C := mul_le_mul hexp_le hE_le (abs_nonneg _) zero_le_one
    _ = C := one_mul _

/-- Nonnegativity of `iteratedTerm` for $s_0 \le T$. -/
theorem iteratedTerm_nonneg {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (_hm : IsValidReserveModel p ν m)
    {T s₀ : ℝ≥0} (hsT : s₀ ≤ T) (x₀ : ℝ) (n : ℕ) :
    0 ≤ iteratedTerm hp hν hγ hu₀ m T n s₀ x₀ := by
  induction n generalizing s₀ x₀ with
  | zero =>
    dsimp only [iteratedTerm]
    exact mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun ω ↦ survivalCandidate_nonneg hp hν hγ hu₀ _)
  | succ n ih =>
    dsimp only [iteratedTerm]
    refine mul_nonneg hp.lam_pos.le (setIntegral_nonneg measurableSet_Ioc fun r hr ↦ ?_)
    refine mul_nonneg (Real.exp_pos _).le (integral_nonneg fun ω ↦ ?_)
    split_ifs
    · exact integral_nonneg fun y ↦ ih hr.2 _
    · exact le_rfl

/-- Upper bound `iteratedTerm ≤ 1` for $s_0 \le T$. -/
theorem iteratedTerm_le_one {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    {T s₀ : ℝ≥0} (hsT : s₀ ≤ T) (x₀ : ℝ) (n : ℕ) :
    iteratedTerm hp hν hγ hu₀ m T n s₀ x₀ ≤ 1 := by
  have := hm.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  induction n generalizing s₀ x₀ with
  | zero =>
    dsimp only [iteratedTerm]
    have hexp : Real.exp (-p.lam * ((T : ℝ) - (s₀ : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.lam_pos.le)
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsT)))
    have hE_le : (∫ ω, survivalCandidate p hp hν hγ hu₀
        (stoppedProcess (shiftedReserveHat p m.W s₀ x₀)
          (stoppedDiffRuinTime p m.W s₀ x₀) T ω) ∂m.P) ≤ 1 := by
      refine (integral_mono_of_nonneg
        (.of_forall fun ω ↦ survivalCandidate_nonneg hp hν hγ hu₀ _)
        (integrable_const 1)
        (.of_forall fun ω ↦ survivalCandidate_le_one hp hν hγ hu₀ _)).trans (by simp)
    have hE_nonneg : 0 ≤ ∫ ω, survivalCandidate p hp hν hγ hu₀
        (stoppedProcess (shiftedReserveHat p m.W s₀ x₀)
          (stoppedDiffRuinTime p m.W s₀ x₀) T ω) ∂m.P :=
      integral_nonneg fun ω ↦ survivalCandidate_nonneg hp hν hγ hu₀ _
    calc Real.exp (-p.lam * ((T : ℝ) - (s₀ : ℝ))) * ∫ ω, _ ∂m.P
        ≤ 1 * 1 := mul_le_mul hexp hE_le hE_nonneg zero_le_one
      _ = 1 := one_mul 1
  | succ n ih =>
    dsimp only [iteratedTerm]
    let φ : ℝ≥0 × ℝ → ℝ := fun q ↦
      if q.1 ≤ T then iteratedTerm hp hν hγ hu₀ m T n q.1 q.2 else 0
    have hφ_meas : Measurable φ :=
      Measurable.ite (measurableSet_le measurable_fst measurable_const)
        (measurable_iteratedTerm hp hν hγ hu₀ hm T n) measurable_const
    have hφ_bdd (q : ℝ≥0 × ℝ) : |φ q| ≤ 1 := by
      dsimp only [φ]; split_ifs with hq
      · rw [abs_of_nonneg (iteratedTerm_nonneg hp hν hγ hu₀ hm hq q.2 n)]
        exact ih hq q.2
      · rw [abs_zero]; exact zero_le_one
    have hint_eq : (∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) *
          ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
            ∫ y, iteratedTerm hp hν hγ hu₀ m T n r (shiftedReserveHat p m.W s₀ x₀ r ω + y) ∂ν
          else 0) ∂m.P ∂nnvolume) =
        ∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) *
          ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
            ∫ y, φ (r, shiftedReserveHat p m.W s₀ x₀ r ω + y) ∂ν
          else 0) ∂m.P ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      congr 1
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only; split_ifs
      · refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only [φ]; rw [ite_eq_left hr.2]
      · rfl
    rw [hint_eq]
    have hint_le : (∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) *
          ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
            ∫ y, φ (r, shiftedReserveHat p m.W s₀ x₀ r ω + y) ∂ν
          else 0) ∂m.P ∂nnvolume) ≤
        ∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) ∂nnvolume := by
      refine setIntegral_mono_on
        (integrableOn_renewalStep_of_bdd hp hν hm T hφ_meas zero_le_one hφ_bdd s₀ x₀) ?_
        measurableSet_Ioc fun r hr ↦ ?_
      · have _ := isFiniteMeasure_nnvolume_Ioc s₀ T
        exact ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_id.sub continuous_const))).comp
          NNReal.continuous_coe).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
        refine (integral_mono_of_nonneg (.of_forall fun ω ↦ ?_) (integrable_const (1 : ℝ))
          (.of_forall fun ω ↦ ?_)).trans (by simp)
        · split_ifs
          · exact integral_nonneg fun y ↦ by
              dsimp only [φ]; rw [ite_eq_left hr.2]
              exact iteratedTerm_nonneg hp hν hγ hu₀ hm hr.2 _ n
          · exact le_rfl
        · split_ifs
          · refine (integral_mono_of_nonneg (.of_forall fun y ↦ by
                dsimp only [φ]; rw [ite_eq_left hr.2]
                exact iteratedTerm_nonneg hp hν hγ hu₀ hm hr.2 _ n)
              (integrable_const (1 : ℝ))
              (.of_forall fun y ↦ (le_abs_self _).trans (hφ_bdd _))).trans (by simp)
          · exact zero_le_one
    have hexp_int : p.lam * ∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) ∂nnvolume =
        1 - Real.exp (-p.lam * ((T : ℝ) - (s₀ : ℝ))) := by
      rw [← integral_const_mul]
      have h1 := integral_Ioc_exp_sub_eq_nn hp.lam_pos hsT s₀
      simpa using h1
    calc p.lam * ∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) * _ ∂nnvolume
        ≤ p.lam * ∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) ∂nnvolume :=
          mul_le_mul_of_nonneg_left hint_le hp.lam_pos.le
      _ = 1 - Real.exp (-p.lam * ((T : ℝ) - (s₀ : ℝ))) := hexp_int
      _ ≤ 1 := sub_le_self 1 (Real.exp_pos _).le

/-- Nonnegativity of `iteratedRemainder` for $s_0 \le T$. -/
theorem iteratedRemainder_nonneg {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (_hm : IsValidReserveModel p ν m)
    {T s₀ : ℝ≥0} (hsT : s₀ ≤ T) (x₀ : ℝ) (n : ℕ) :
    0 ≤ iteratedRemainder hp hν hγ hu₀ m T n s₀ x₀ := by
  induction n generalizing s₀ x₀ with
  | zero => exact survivalCandidate_nonneg hp hν hγ hu₀ x₀
  | succ n ih =>
    dsimp only [iteratedRemainder]
    refine mul_nonneg hp.lam_pos.le (setIntegral_nonneg measurableSet_Ioc fun r hr ↦ ?_)
    refine mul_nonneg (Real.exp_pos _).le (integral_nonneg fun ω ↦ ?_)
    split_ifs
    · exact integral_nonneg fun y ↦ ih hr.2 _
    · exact le_rfl

/-- Factorial upper bound on `iteratedRemainder` for $s_0 \le T$:
$$0 \le \mathrm{iteratedRemainder}_n(s_0, x_0) \le \frac{(\lambda (T - s_0))^n}{n!}.$$ -/
theorem iteratedRemainder_le_pow_div_factorial {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    {T s₀ : ℝ≥0} (hsT : s₀ ≤ T) (x₀ : ℝ) (n : ℕ) :
    iteratedRemainder hp hν hγ hu₀ m T n s₀ x₀ ≤
      (p.lam * ((T : ℝ) - (s₀ : ℝ))) ^ n / (n.factorial : ℝ) := by
  have := hm.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  induction n generalizing s₀ x₀ with
  | zero =>
    simp only [iteratedRemainder, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact survivalCandidate_le_one hp hν hγ hu₀ x₀
  | succ n ih =>
    dsimp only [iteratedRemainder]
    let C_n : ℝ := (p.lam * (T : ℝ)) ^ n / (n.factorial : ℝ)
    have hCn_nonneg : 0 ≤ C_n :=
      div_nonneg (pow_nonneg (mul_nonneg hp.lam_pos.le (NNReal.coe_nonneg T)) n) (Nat.cast_nonneg _)
    let φ : ℝ≥0 × ℝ → ℝ := fun q ↦
      if q.1 ≤ T then iteratedRemainder hp hν hγ hu₀ m T n q.1 q.2 else 0
    have hφ_meas : Measurable φ :=
      Measurable.ite (measurableSet_le measurable_fst measurable_const)
        (measurable_iteratedRemainder hp hν hγ hu₀ hm T n) measurable_const
    have hφ_bdd (q : ℝ≥0 × ℝ) : |φ q| ≤ C_n := by
      dsimp only [φ]; split_ifs with hq
      · rw [abs_of_nonneg (iteratedRemainder_nonneg hp hν hγ hu₀ hm hq q.2 n)]
        refine (ih hq q.2).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
        exact pow_le_pow_left₀
          (mul_nonneg hp.lam_pos.le (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hq)))
          (mul_le_mul_of_nonneg_left (sub_le_self _ (NNReal.coe_nonneg q.1)) hp.lam_pos.le) n
      · rw [abs_zero]; exact hCn_nonneg
    have hint_eq : (∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) *
          ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
            ∫ y, iteratedRemainder hp hν hγ hu₀ m T n r (shiftedReserveHat p m.W s₀ x₀ r ω + y) ∂ν
          else 0) ∂m.P ∂nnvolume) =
        ∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) *
          ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
            ∫ y, φ (r, shiftedReserveHat p m.W s₀ x₀ r ω + y) ∂ν
          else 0) ∂m.P ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      congr 1
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only; split_ifs
      · refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only [φ]; rw [ite_eq_left hr.2]
      · rfl
    rw [hint_eq]
    have hint_rhs : IntegrableOn
        (fun r : ℝ≥0 ↦ (p.lam * ((T : ℝ) - (r : ℝ))) ^ n / (n.factorial : ℝ))
        (Ioc s₀ T) nnvolume := by
      have _ := isFiniteMeasure_nnvolume_Ioc s₀ T
      have hcont : Continuous (fun x : ℝ ↦ (p.lam * ((T : ℝ) - x)) ^ n / (n.factorial : ℝ)) :=
        ((continuous_const.mul (continuous_const.sub continuous_id)).pow n).div_const _
      exact (hcont.comp NNReal.continuous_coe).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hint_mono : (∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) *
          ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
            ∫ y, φ (r, shiftedReserveHat p m.W s₀ x₀ r ω + y) ∂ν
          else 0) ∂m.P ∂nnvolume) ≤
        ∫ r in Ioc s₀ T, (p.lam * ((T : ℝ) - (r : ℝ))) ^ n / (n.factorial : ℝ) ∂nnvolume := by
      refine setIntegral_mono_on
        (integrableOn_renewalStep_of_bdd hp hν hm T hφ_meas hCn_nonneg hφ_bdd s₀ x₀)
        hint_rhs measurableSet_Ioc (fun r hr ↦ ?_)
      have hexp_le : Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.lam_pos.le)
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.1.le)))
      let b_r : ℝ := (p.lam * ((T : ℝ) - (r : ℝ))) ^ n / (n.factorial : ℝ)
      have hb_r_nonneg : 0 ≤ b_r := div_nonneg (pow_nonneg (mul_nonneg hp.lam_pos.le
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.2))) n) (Nat.cast_nonneg _)
      have hE_le : (∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
            ∫ y, φ (r, shiftedReserveHat p m.W s₀ x₀ r ω + y) ∂ν
          else 0) ∂m.P) ≤ b_r := by
        refine (integral_mono_of_nonneg (.of_forall fun ω ↦ ?_) (integrable_const b_r)
          (.of_forall fun ω ↦ ?_)).trans (by simp)
        · split_ifs
          · exact integral_nonneg fun y ↦ by
              dsimp only [φ]; rw [ite_eq_left hr.2]
              exact iteratedRemainder_nonneg hp hν hγ hu₀ hm hr.2 _ n
          · exact le_rfl
        · split_ifs
          · refine (integral_mono_of_nonneg (.of_forall fun y ↦ by
                dsimp only [φ]; rw [ite_eq_left hr.2]
                exact iteratedRemainder_nonneg hp hν hγ hu₀ hm hr.2 _ n)
              (integrable_const b_r) (.of_forall fun y ↦ by
                dsimp only [φ]; rw [ite_eq_left hr.2]; exact ih hr.2 _)).trans (by simp)
          · exact hb_r_nonneg
      have hE_nonneg : 0 ≤ ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
            ∫ y, φ (r, shiftedReserveHat p m.W s₀ x₀ r ω + y) ∂ν
          else 0) ∂m.P := by
        refine integral_nonneg fun ω ↦ ?_
        split_ifs
        · exact integral_nonneg fun y ↦ by
            dsimp only [φ]; rw [ite_eq_left hr.2]
            exact iteratedRemainder_nonneg hp hν hγ hu₀ hm hr.2 _ n
        · exact le_rfl
      calc Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) * ∫ ω, _ ∂m.P
          ≤ 1 * b_r := mul_le_mul hexp_le hE_le hE_nonneg zero_le_one
        _ = b_r := one_mul _
    calc p.lam * ∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) * _ ∂nnvolume
        ≤ p.lam * ∫ r in Ioc s₀ T,
            (p.lam * ((T : ℝ) - (r : ℝ))) ^ n / (n.factorial : ℝ) ∂nnvolume :=
          mul_le_mul_of_nonneg_left hint_mono hp.lam_pos.le
      _ = ∫ r in Ioc s₀ T,
            p.lam * ((p.lam * ((T : ℝ) - (r : ℝ))) ^ n / (n.factorial : ℝ)) ∂nnvolume := by
          rw [integral_const_mul]
      _ = (p.lam * ((T : ℝ) - (s₀ : ℝ))) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
          integral_Ioc_lam_mul_pow_div_factorial hp.lam_pos hsT n

/-- Factorial decay $\lim_{N \to \infty} \mathrm{iteratedRemainder}_N(0, u) = 0$. -/
theorem tendsto_iteratedRemainder_atTop {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    (T : ℝ≥0) (u : ℝ) :
    Tendsto (fun N : ℕ ↦ iteratedRemainder hp hν hγ hu₀ m T N 0 u) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Real.summable_pow_div_factorial (p.lam * ((T : ℝ) - ((0 : ℝ≥0) : ℝ)))).tendsto_atTop_zero
    (fun N ↦ iteratedRemainder_nonneg hp hν hγ hu₀ hm zero_le u N)
    (fun N ↦ iteratedRemainder_le_pow_div_factorial hp hν hγ hu₀ hm zero_le u N)

/-- Telescoping renewal expansion on $[s_0, T]$:
$$\sum_{n < N} \mathrm{iteratedTerm}_n(s_0, x_0) +
  \mathrm{iteratedRemainder}_N(s_0, x_0) = G(x_0).$$ -/
theorem sum_iteratedTerm_add_iteratedRemainder_eq {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    {T s₀ : ℝ≥0} (hsT : s₀ ≤ T) (x₀ : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, iteratedTerm hp hν hγ hu₀ m T n s₀ x₀) +
      iteratedRemainder hp hν hγ hu₀ m T N s₀ x₀ =
      survivalCandidate p hp hν hγ hu₀ x₀ := by
  have hstep (n : ℕ) {s : ℝ≥0} (hs : s ≤ T) (x : ℝ) :
      iteratedTerm hp hν hγ hu₀ m T n s x + iteratedRemainder hp hν hγ hu₀ m T (n + 1) s x =
        iteratedRemainder hp hν hγ hu₀ m T n s x := by
    induction n generalizing s x with
    | zero =>
      exact shiftedReserveHat_renewal_balance hp hν hγ hu₀ hm hs x
    | succ n ih =>
      let φ₁ : ℝ≥0 × ℝ → ℝ := fun q ↦
        if q.1 ≤ T then iteratedTerm hp hν hγ hu₀ m T n q.1 q.2 else 0
      let φ₂ : ℝ≥0 × ℝ → ℝ := fun q ↦
        if q.1 ≤ T then iteratedRemainder hp hν hγ hu₀ m T (n + 1) q.1 q.2 else 0
      have hφ₁_meas : Measurable φ₁ :=
        Measurable.ite (measurableSet_le measurable_fst measurable_const)
          (measurable_iteratedTerm hp hν hγ hu₀ hm T n) measurable_const
      have hφ₂_meas : Measurable φ₂ :=
        Measurable.ite (measurableSet_le measurable_fst measurable_const)
          (measurable_iteratedRemainder hp hν hγ hu₀ hm T (n + 1)) measurable_const
      have hφ₁_bdd (q : ℝ≥0 × ℝ) : |φ₁ q| ≤ 1 := by
        dsimp only [φ₁]; split_ifs with hq
        · rw [abs_of_nonneg (iteratedTerm_nonneg hp hν hγ hu₀ hm hq q.2 n)]
          exact iteratedTerm_le_one hp hν hγ hu₀ hm hq q.2 n
        · rw [abs_zero]; exact zero_le_one
      let C_r1 : ℝ := (p.lam * (T : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ)
      have hCr1_nonneg : 0 ≤ C_r1 :=
        div_nonneg (pow_nonneg (mul_nonneg hp.lam_pos.le (NNReal.coe_nonneg T)) (n + 1))
          (Nat.cast_nonneg _)
      have hφ₂_bdd (q : ℝ≥0 × ℝ) : |φ₂ q| ≤ C_r1 := by
        dsimp only [φ₂]; split_ifs with hq
        · rw [abs_of_nonneg (iteratedRemainder_nonneg hp hν hγ hu₀ hm hq q.2 (n + 1))]
          refine (iteratedRemainder_le_pow_div_factorial hp hν hγ hu₀ hm hq q.2 (n + 1)).trans
            (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
          exact pow_le_pow_left₀
            (mul_nonneg hp.lam_pos.le (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hq)))
            (mul_le_mul_of_nonneg_left (sub_le_self _ (NNReal.coe_nonneg q.1)) hp.lam_pos.le)
            (n + 1)
        · rw [abs_zero]; exact hCr1_nonneg
      have hrew (ψ : ℝ≥0 → ℝ → ℝ) :
          (p.lam * ∫ r in Ioc s T, Real.exp (-p.lam * ((r : ℝ) - (s : ℝ))) *
            ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s x ω then
              ∫ y, ψ r (shiftedReserveHat p m.W s x r ω + y) ∂ν
            else 0) ∂m.P ∂nnvolume) =
          p.lam * ∫ r in Ioc s T, Real.exp (-p.lam * ((r : ℝ) - (s : ℝ))) *
            ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s x ω then
              ∫ y, (if r ≤ T then ψ r (shiftedReserveHat p m.W s x r ω + y) else 0) ∂ν
            else 0) ∂m.P ∂nnvolume := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        congr 1
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only
        by_cases hlt : (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s x ω
        · rw [ite_eq_left hlt, ite_eq_left hlt]
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          exact (ite_eq_left hr.2).symm
        · rw [ite_eq_right hlt, ite_eq_right hlt]
      have hi_r1 := integrableOn_renewalStep_of_bdd hp hν hm T hφ₁_meas zero_le_one hφ₁_bdd s x
      have hi_r2 := integrableOn_renewalStep_of_bdd hp hν hm T hφ₂_meas hCr1_nonneg hφ₂_bdd s x
      rw [iteratedTerm, iteratedRemainder, iteratedRemainder,
        hrew (iteratedTerm hp hν hγ hu₀ m T n),
        hrew (iteratedRemainder hp hν hγ hu₀ m T (n + 1)),
        hrew (iteratedRemainder hp hν hγ hu₀ m T n),
        ← mul_add, ← integral_add hi_r1 hi_r2]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hi_ω1 := integrable_omega_renewal_of_bdd hν hm hφ₁_meas zero_le_one hφ₁_bdd s r x
      have hi_ω2 := integrable_omega_renewal_of_bdd hν hm hφ₂_meas hCr1_nonneg hφ₂_bdd s r x
      rw [← mul_add, ← integral_add hi_ω1 hi_ω2]
      congr 1
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      by_cases hlt : (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s x ω
      · rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_left hlt]
        have hi_y1 := integrable_nu_shift_of_bdd hν hφ₁_meas hφ₁_bdd r
          (shiftedReserveHat p m.W s x r ω)
        have hi_y2 := integrable_nu_shift_of_bdd hν hφ₂_meas hφ₂_bdd r
          (shiftedReserveHat p m.W s x r ω)
        rw [← integral_add hi_y1 hi_y2]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only [φ₁, φ₂]
        rw [ite_eq_left hr.2, ite_eq_left hr.2, ite_eq_left hr.2]
        exact ih hr.2 _
      · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right hlt, add_zero]
  induction N with
  | zero => simp [iteratedRemainder]
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc, hstep N hsT x₀, ih]

end IteratedRenewal

end Papers.arxiv_2601_01447

end
