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

public import Papers.arxiv_2601_01447.ReserveModel

import PaperLib.Probability.BrownianMotion.ParabolicDrift
import TauCeti.Probability.BrownianMotion.RunningMaximum

/-!
# Asymptotic Explosion of the Discount Base $Z_t$ for $\gamma > 1$

Formalization of the almost-sure explosion $Z_t \to +\infty$ and integrability
$\int_0^\infty Z_s^{-1}\,ds < \infty$ when $\gamma > 1$ from Section 3, Lemma 4 (lines 363–377)
of Platon Promyslov's *"On the integro-differential equation arising in the ruin problem for annuity
payment models"* (`arXiv:2601.01447`).

## Main declarations

* `Papers.arxiv_2601_01447.discountBase_ae_tendsto_atTop`: when $\gamma > 1$, $Z_t \to \infty$
  and $\int_0^\infty Z_s^{-1}\,ds < \infty$ almost surely.

## Source correspondence

* Section 3 (Lemma 4, lines 363–377): `discountBase_ae_tendsto_atTop`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_01447

section DiscountExplosion

private lemma ratGrid_dense_sup {f : ℝ≥0 → ℝ≥0∞} (hf : Continuous f) :
    (⨆ r ≤ (1 : ℝ≥0), f r) = ⨆ q : {q : ℚ≥0 // (q : ℝ≥0) ≤ 1}, f (q : ℝ≥0) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun r (hr : r ≤ 1) ↦ ?_
    by_cases hr0 : r = 0
    · subst hr0
      refine le_iSup (f := fun q : {q : ℚ≥0 // (q : ℝ≥0) ≤ 1} ↦ f (q : ℝ≥0))
        ⟨0, by simp⟩ |>.trans_eq' ?_
      simp
    · have hr_pos : 0 < r := pos_iff_ne_zero.mpr hr0
      let lo (k : ℕ) : ℝ≥0 := max (r / 2) (r - Real.toNNReal (1 / ((k : ℝ) + 1)))
      have hlo_lt (k : ℕ) : (lo k : ℝ) < (r : ℝ) := by
        refine NNReal.coe_lt_coe.mpr ?_
        exact max_lt (half_lt_self hr_pos)
          (tsub_lt_self hr_pos (Real.toNNReal_pos.mpr (by positivity)))
      let a (k : ℕ) : ℚ := (exists_rat_btwn (hlo_lt k)).choose
      have ha_spec (k : ℕ) : (lo k : ℝ) < (a k : ℝ) ∧ (a k : ℝ) < (r : ℝ) :=
        (exists_rat_btwn (hlo_lt k)).choose_spec
      have ha_nonneg (k : ℕ) : 0 ≤ a k := by
        exact_mod_cast (NNReal.coe_nonneg (lo k)).trans (ha_spec k).1.le
      let u (k : ℕ) : ℚ≥0 := ⟨a k, ha_nonneg k⟩
      have hu_lt (k : ℕ) : (u k : ℝ≥0) < r := by
        rw [← NNReal.coe_lt_coe]
        exact (ha_spec k).2
      have hu_mem (k : ℕ) : (u k : ℝ≥0) ≤ 1 := (hu_lt k).le.trans hr
      have hu_lim : Tendsto (fun k ↦ (u k : ℝ≥0)) atTop (𝓝 r) := by
        refine NNReal.tendsto_coe.mp ?_
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (g := fun k : ℕ ↦ (r : ℝ) - 1 / ((k : ℝ) + 1)) (h := fun _ ↦ (r : ℝ)) ?_
          tendsto_const_nhds ?_ ?_
        · simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        · filter_upwards with k
          have hcoe := NNReal.coe_le_coe.mpr
            (le_max_right (r / 2) (r - Real.toNNReal (1 / ((k : ℝ) + 1))))
          have hsub : (r : ℝ) - 1 / ((k : ℝ) + 1) ≤
              ((r - Real.toNNReal (1 / ((k : ℝ) + 1)) : ℝ≥0) : ℝ) := by
            rcases le_total (Real.toNNReal (1 / ((k : ℝ) + 1))) r with hle | hlt
            · rw [NNReal.coe_sub hle, Real.coe_toNNReal _ (by positivity)]
            · rw [tsub_eq_zero_of_le hlt, NNReal.coe_zero]
              have := NNReal.coe_le_coe.mpr hlt
              rw [Real.coe_toNNReal _ (by positivity)] at this
              linarith
          have hau : ((u k : ℝ≥0) : ℝ) = (a k : ℝ) := rfl
          linarith [(ha_spec k).1]
        · filter_upwards with k
          exact (NNReal.coe_lt_coe.mpr (hu_lt k)).le
      exact le_of_tendsto' ((hf.tendsto r).comp hu_lim) fun k ↦
        le_iSup (f := fun q : {q : ℚ≥0 // (q : ℝ≥0) ≤ 1} ↦ f (q : ℝ≥0)) ⟨u k, hu_mem k⟩
  · exact iSup_le fun q ↦ le_iSup₂ (f := fun u (_ : u ≤ 1) ↦ f u) (q.1 : ℝ≥0) q.2

private def unitSupPow (p : AnnuityParams) (q : ℝ) (f : ℚ≥0 → ℝ) : ℝ≥0∞ :=
  ⨆ r : {u : ℚ≥0 // (u : ℝ≥0) ≤ 1},
    ENNReal.ofReal ((1 * Real.exp ((p.drift - p.vol ^ 2 / 2) * (r.1 : ℝ) + p.vol * f r.1)) ^ q)

private lemma measurable_unitSupPow (p : AnnuityParams) (q : ℝ) :
    Measurable (unitSupPow p q) := by
  have : Countable {u : ℚ≥0 // (u : ℝ≥0) ≤ 1} :=
    Function.Injective.countable (f := fun u : {u : ℚ≥0 // (u : ℝ≥0) ≤ 1} ↦ (u.1 : ℚ))
      fun _ _ h ↦ Subtype.ext (NNRat.coe_injective h)
  refine Measurable.iSup fun r : {u : ℚ≥0 // (u : ℝ≥0) ≤ 1} ↦ ?_
  refine ENNReal.measurable_ofReal.comp ?_
  refine Measurable.pow_const ?_ q
  refine measurable_const.mul (Real.continuous_exp.measurable.comp ?_)
  exact measurable_const.add (measurable_const.mul (measurable_pi_apply r.1))

private lemma unitSupPow_eq_iSup {Ω : Type*} (p : AnnuityParams) (q : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (hW : ∀ ω, Continuous (fun t ↦ W t ω)) (n : ℕ) (ω : Ω) :
    unitSupPow p q (fun u : ℚ≥0 ↦ W ((n : ℝ≥0) + (u : ℝ≥0)) ω - W (n : ℝ≥0) ω) =
      ⨆ r ≤ (1 : ℝ≥0), ENNReal.ofReal (geometricBrownianMotion 1 p.drift p.vol
        (fun u ω' ↦ W ((n : ℝ≥0) + u) ω' - W (n : ℝ≥0) ω') r ω ^ q) := by
  have hcont : Continuous (fun r : ℝ≥0 ↦ ENNReal.ofReal (geometricBrownianMotion 1 p.drift p.vol
      (fun u ω' ↦ W ((n : ℝ≥0) + u) ω' - W (n : ℝ≥0) ω') r ω ^ q)) := by
    refine ENNReal.continuous_ofReal.comp ?_
    have hgb : Continuous (fun r : ℝ≥0 ↦ geometricBrownianMotion 1 p.drift p.vol
        (fun u ω' ↦ W ((n : ℝ≥0) + u) ω' - W (n : ℝ≥0) ω') r ω) := by
      simp only [geometricBrownianMotion_def]
      exact continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul NNReal.continuous_coe).add
          (continuous_const.mul (((hW ω).comp
            (continuous_const.add continuous_id)).sub continuous_const))))
    exact hgb.rpow_const fun _ ↦ Or.inl (geometricBrownianMotion_pos zero_lt_one _ _ _ _ ω).ne'
  rw [ratGrid_dense_sup hcont]
  refine iSup_congr fun r ↦ ?_
  simp only [geometricBrownianMotion_def]
  rfl

private lemma measurable_shift_ratPath {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (t₀ : ℝ≥0) :
    Measurable (fun ω (u : ℚ≥0) ↦ W (t₀ + (u : ℝ≥0)) ω - W t₀ ω) := by
  refine measurable_pi_iff.mpr fun u ↦ ?_
  have h1 : Measurable (W (t₀ + (u : ℝ≥0))) := (hW.adapted _).mono (ℱ.le _) le_rfl
  have h2 : Measurable (W t₀) := (hW.adapted _).mono (ℱ.le _) le_rfl
  exact h1.sub h2

private lemma lintegral_shift_unitSupPow {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (p : AnnuityParams) (q : ℝ) (n : ℕ) :
    (∫⁻ ω, unitSupPow p q (fun u : ℚ≥0 ↦ W ((n : ℝ≥0) + (u : ℝ≥0)) ω - W (n : ℝ≥0) ω) ∂P) =
      ∫⁻ ω, unitSupPow p q (fun u : ℚ≥0 ↦ W (0 + (u : ℝ≥0)) ω - W 0 ω) ∂P := by
  have hmap := (hW.toIsPreBrownianReal.shift (n : ℝ≥0)).map_ratPath_eq
    (hW.toIsPreBrownianReal.shift 0)
  have hid : IdentDistrib (fun ω (u : ℚ≥0) ↦ W ((n : ℝ≥0) + (u : ℝ≥0)) ω - W (n : ℝ≥0) ω)
      (fun ω (u : ℚ≥0) ↦ W (0 + (u : ℝ≥0)) ω - W 0 ω) P P :=
    ⟨(measurable_shift_ratPath hW (n : ℝ≥0)).aemeasurable,
      (measurable_shift_ratPath hW 0).aemeasurable, hmap⟩
  exact (hid.comp (measurable_unitSupPow p q)).lintegral_eq

private lemma lintegral_unitSupPow_zero_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {p : AnnuityParams} {ν : Measure ℝ} {m : ReserveModel Ω}
    (hm : IsValidReserveModel p ν m) (q : ℝ) :
    (∫⁻ ω, unitSupPow p q
      (fun u : ℚ≥0 ↦ m.W (0 + (u : ℝ≥0)) ω - m.W 0 ω) ∂m.P) < ∞ := by
  have hcont : ∀ᵐ ω ∂m.P, ∀ t < (1 : ℝ≥0), ContinuousWithinAt (fun u ↦ m.W u ω) (Ioi t) t :=
    .of_forall fun ω t _ ↦ (hm.continuous_W ω).continuousWithinAt
  have hbound := hm.isFilteredPreBrownian.lintegral_iSup_rpow_geometricBrownianMotion_lt_top
    (T := 1) hcont 1 p.drift p.vol q
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hbound
  dsimp only [unitSupPow]
  refine iSup_le fun r ↦ ?_
  refine le_iSup₂_of_le (r.1 : ℝ≥0) r.2 ?_
  rw [zero_add, hm.eval_zero_W ω, sub_zero, geometricBrownianMotion_def]
  exact le_rfl

private lemma ae_tendsto_zero_of_exp_sum {Ω : Type*} [MeasurableSpace Ω]
    {p : AnnuityParams} {ν : Measure ℝ} {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    (q η : ℝ) (hη_eq : η = -(q * p.drift + q * (q - 1) * p.vol ^ 2 / 2)) (hη_pos : 0 < η) :
    ∀ᵐ ω ∂m.P, Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (discountBase p m.W (n : ℝ≥0) ω ^ q) *
        unitSupPow p q (fun u : ℚ≥0 ↦ m.W ((n : ℝ≥0) + (u : ℝ≥0)) ω - m.W (n : ℝ≥0) ω))
      atTop (𝓝 0) := by
  have := hm.isProbabilityMeasure
  let S : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    unitSupPow p q (fun u : ℚ≥0 ↦ m.W ((n : ℝ≥0) + (u : ℝ≥0)) ω - m.W (n : ℝ≥0) ω)
  let A : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal (Real.exp (η * (n : ℝ) / 2)) *
      ENNReal.ofReal (discountBase p m.W (n : ℝ≥0) ω ^ q)
  let B : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (Real.exp (-η * (n : ℝ) / 2)) * S n ω
  have hZ_meas (t : ℝ≥0) : Measurable (fun ω ↦ discountBase p m.W t ω) := by
    simp only [discountBase_apply]
    have hWt : Measurable (m.W t) :=
      (hm.isFilteredPreBrownian.adapted t).mono (m.ℱ.le t) le_rfl
    exact Real.continuous_exp.measurable.comp (measurable_const.add (measurable_const.mul hWt))
  have hS_meas (n : ℕ) : Measurable (S n) :=
    (measurable_unitSupPow p q).comp (measurable_shift_ratPath hm.isFilteredPreBrownian (n : ℝ≥0))
  have hA_meas (n : ℕ) : Measurable (A n) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp ((hZ_meas _).pow_const q))
  have hB_meas (n : ℕ) : Measurable (B n) := measurable_const.mul (hS_meas n)
  have hA_int (n : ℕ) : (∫⁻ ω, A n ω ∂m.P) = ENNReal.ofReal (Real.exp (-η * (n : ℝ) / 2)) := by
    dsimp only [A]
    have hpow_m : Measurable (fun ω ↦ ENNReal.ofReal (discountBase p m.W (n : ℝ≥0) ω ^ q)) :=
      ENNReal.measurable_ofReal.comp ((hZ_meas _).pow_const q)
    rw [lintegral_const_mul _ hpow_m]
    have hint_rpow :=
      hm.isFilteredPreBrownian.toIsPreBrownianReal.integral_rpow_geometricBrownianMotion
        1 p.drift p.vol q (n : ℝ≥0)
    have hint_int : Integrable (fun ω ↦ discountBase p m.W (n : ℝ≥0) ω ^ q) m.P := by
      simpa only [discountBase_def] using
        hm.isFilteredPreBrownian.toIsPreBrownianReal.integrable_rpow_geometricBrownianMotion
          1 p.drift p.vol q (n : ℝ≥0)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_int
      (.of_forall fun ω ↦ Real.rpow_nonneg (discountBase_nonneg p m.W (n : ℝ≥0) ω) q)]
    change ENNReal.ofReal (Real.exp (η * (n : ℝ) / 2)) *
        ENNReal.ofReal (∫ ω, geometricBrownianMotion 1 p.drift p.vol m.W (n : ℝ≥0) ω ^ q ∂m.P) = _
    rw [hint_rpow, Real.one_rpow, one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    rw [NNReal.coe_natCast, hη_eq]
    ring
  have hS_int (n : ℕ) : (∫⁻ ω, S n ω ∂m.P) =
      ∫⁻ ω, unitSupPow p q (fun u : ℚ≥0 ↦ m.W (0 + (u : ℝ≥0)) ω - m.W 0 ω) ∂m.P :=
    lintegral_shift_unitSupPow hm.isFilteredPreBrownian p q n
  have hB_int (n : ℕ) : (∫⁻ ω, B n ω ∂m.P) =
      ENNReal.ofReal (Real.exp (-η * (n : ℝ) / 2)) *
        ∫⁻ ω, unitSupPow p q (fun u : ℚ≥0 ↦ m.W (0 + (u : ℝ≥0)) ω - m.W 0 ω) ∂m.P := by
    dsimp only [B]
    rw [lintegral_const_mul _ (hS_meas n), hS_int n]
  have hgeom : (∑' n : ℕ, ENNReal.ofReal (Real.exp (-η * (n : ℝ) / 2))) < ∞ := by
    have heq : (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-η * (n : ℝ) / 2))) =
        fun n : ℕ ↦ (ENNReal.ofReal (Real.exp (-η / 2))) ^ n := by
      ext n; rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 2; ring
    rw [heq, ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr
      (Real.exp_lt_one_iff.mpr (by linarith))))
  have hae_fin : ∀ᵐ ω ∂m.P, (∑' n : ℕ, A n ω) < ∞ ∧ (∑' n : ℕ, B n ω) < ∞ := by
    refine Eventually.and ?_ ?_
    · refine ae_lt_top (Measurable.tsum hA_meas) ?_
      rw [lintegral_tsum fun n ↦ (hA_meas n).aemeasurable]
      simp only [hA_int]; exact hgeom.ne
    · refine ae_lt_top (Measurable.tsum hB_meas) ?_
      rw [lintegral_tsum fun n ↦ (hB_meas n).aemeasurable]
      simp only [hB_int, ENNReal.tsum_mul_right]
      exact (ENNReal.mul_lt_top hgeom (lintegral_unitSupPow_zero_lt_top hm q)).ne
  filter_upwards [hae_fin] with ω ⟨hA_ω, hB_ω⟩
  have hA_lim : Tendsto (fun n : ℕ ↦ A n ω) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hA_ω.ne
  have hB_lim : Tendsto (fun n : ℕ ↦ B n ω) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hB_ω.ne
  have heq : (fun n : ℕ ↦ ENNReal.ofReal (discountBase p m.W (n : ℝ≥0) ω ^ q) * S n ω) =
      fun n : ℕ ↦ A n ω * B n ω := by
    ext n; dsimp only [A, B]
    have h1 : ENNReal.ofReal (Real.exp (η * (n : ℝ) / 2)) *
        ENNReal.ofReal (Real.exp (-η * (n : ℝ) / 2)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      have hz : η * (n : ℝ) / 2 + -η * (n : ℝ) / 2 = 0 := by ring
      rw [hz, Real.exp_zero, ENNReal.ofReal_one]
    calc ENNReal.ofReal (discountBase p m.W (n : ℝ≥0) ω ^ q) * S n ω
        = (ENNReal.ofReal (Real.exp (η * (n : ℝ) / 2)) *
            ENNReal.ofReal (Real.exp (-η * (n : ℝ) / 2))) *
            (ENNReal.ofReal (discountBase p m.W (n : ℝ≥0) ω ^ q) * S n ω) := by rw [h1, one_mul]
      _ = A n ω * B n ω := by dsimp only [A, B]; ring
  rw [heq]
  simpa using ENNReal.Tendsto.mul hA_lim (Or.inr ENNReal.zero_ne_top) hB_lim
    (Or.inr ENNReal.zero_ne_top)

private lemma discountBase_ae_tendsto_atTop_part1 {Ω : Type*} [MeasurableSpace Ω]
    {p : AnnuityParams} {ν : Measure ℝ} {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    (q η : ℝ) (hq_neg : q < 0)
    (hη_eq : η = -(q * p.drift + q * (q - 1) * p.vol ^ 2 / 2)) (hη_pos : 0 < η) :
    ∀ᵐ ω ∂m.P, Tendsto (fun t : ℝ≥0 ↦ discountBase p m.W t ω) atTop atTop := by
  filter_upwards [ae_tendsto_zero_of_exp_sum hm q η hη_eq hη_pos] with ω hprod_lim
  have hZ_pow_lim : Tendsto (fun t : ℝ≥0 ↦ discountBase p m.W t ω ^ q) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ :=
      (ENNReal.tendsto_atTop_zero.mp hprod_lim) (ENNReal.ofReal (ε / 2))
        (ENNReal.ofReal_pos.mpr (half_pos hε))
    refine ⟨(N : ℝ≥0), fun t (ht : (N : ℝ≥0) ≤ t) ↦ ?_⟩
    let n : ℕ := Nat.floor (t : ℝ)
    have hn_le : (n : ℝ≥0) ≤ t := by
      rw [← NNReal.coe_le_coe]; exact Nat.floor_le (NNReal.coe_nonneg t)
    have ht_le : t ≤ (n : ℝ≥0) + 1 := by
      rw [← NNReal.coe_le_coe]; push_cast; exact (Nat.lt_floor_add_one (t : ℝ)).le
    have hNn : N ≤ n := Nat.le_floor (NNReal.coe_le_coe.mp ht)
    let r : ℝ≥0 := t - (n : ℝ≥0)
    have hr1 : r ≤ 1 := by
      rw [← NNReal.coe_le_coe, NNReal.coe_sub hn_le, NNReal.coe_one]
      have h2 := NNReal.coe_le_coe.mpr ht_le
      rw [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h2
      rw [NNReal.coe_natCast]
      linarith
    have hntr : (n : ℝ≥0) + r = t := add_tsub_cancel_of_le hn_le
    have hmul : discountBase p m.W t ω ^ q =
        discountBase p m.W (n : ℝ≥0) ω ^ q *
          geometricBrownianMotion 1 p.drift p.vol
            (fun u ω' ↦ m.W ((n : ℝ≥0) + u) ω' - m.W (n : ℝ≥0) ω') r ω ^ q := by
      have hZ_split : discountBase p m.W t ω =
          discountBase p m.W (n : ℝ≥0) ω *
            geometricBrownianMotion 1 p.drift p.vol
              (fun u ω' ↦ m.W ((n : ℝ≥0) + u) ω' - m.W (n : ℝ≥0) ω') r ω := by
        simp only [discountBase_apply, geometricBrownianMotion_def, one_mul, ← Real.exp_add]
        have hcoe_sum : ((n : ℝ≥0) : ℝ) + (r : ℝ) = (t : ℝ) := by
          exact_mod_cast congrArg NNReal.toReal hntr
        have hW_split : m.W ((n : ℝ≥0) + r) ω = m.W t ω := by rw [hntr]
        rw [hW_split, ← hcoe_sum]
        congr 1
        ring
      rw [hZ_split, Real.mul_rpow (discountBase_nonneg p m.W (n : ℝ≥0) ω)
        (geometricBrownianMotion_pos zero_lt_one _ _ _ r ω).le]
    have hofReal_le : ENNReal.ofReal (discountBase p m.W t ω ^ q) ≤ ENNReal.ofReal (ε / 2) := by
      calc ENNReal.ofReal (discountBase p m.W t ω ^ q)
          = ENNReal.ofReal (discountBase p m.W (n : ℝ≥0) ω ^ q) *
              ENNReal.ofReal (geometricBrownianMotion 1 p.drift p.vol
                (fun u ω' ↦ m.W ((n : ℝ≥0) + u) ω' - m.W (n : ℝ≥0) ω') r ω ^ q) := by
            rw [hmul, ENNReal.ofReal_mul (Real.rpow_nonneg (discountBase_nonneg p m.W _ ω) q)]
        _ ≤ ENNReal.ofReal (discountBase p m.W (n : ℝ≥0) ω ^ q) *
              unitSupPow p q (fun u : ℚ≥0 ↦ m.W ((n : ℝ≥0) + (u : ℝ≥0)) ω - m.W (n : ℝ≥0) ω) := by
            refine mul_le_mul_right ?_ _
            rw [unitSupPow_eq_iSup p q m.W hm.continuous_W n ω]
            exact le_iSup₂ (f := fun u (_ : u ≤ 1) ↦
              ENNReal.ofReal (geometricBrownianMotion 1 p.drift p.vol
                (fun u ω' ↦ m.W ((n : ℝ≥0) + u) ω' - m.W (n : ℝ≥0) ω') u ω ^ q)) r hr1
        _ ≤ ENNReal.ofReal (ε / 2) := hN n hNn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.rpow_nonneg (discountBase_nonneg p m.W t ω) q)]
    exact ((ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp hofReal_le).trans_lt (half_lt_self hε)
  rw [tendsto_atTop]
  intro B
  let B' := max B 1
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hZ_pow_lim (B' ^ q) (Real.rpow_pos_of_pos hB'_pos q)
  rw [eventually_atTop]
  refine ⟨T₀, fun t ht ↦ ?_⟩
  have hlt := hT₀ t ht
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (Real.rpow_nonneg (discountBase_nonneg p m.W t ω) q)] at hlt
  have hle_B' : B' ≤ discountBase p m.W t ω := by
    by_contra hnot
    push Not at hnot
    have hge := Real.rpow_le_rpow_of_nonpos (discountBase_pos p m.W t ω) hnot.le hq_neg.le
    linarith
  exact (le_max_left B 1).trans hle_B'

private lemma discountBase_ae_tendsto_atTop_part2 {Ω : Type*} [MeasurableSpace Ω]
    {p : AnnuityParams} {ν : Measure ℝ} {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    (q η : ℝ) (hη_eq : η = -(q * p.drift + q * (q - 1) * p.vol ^ 2 / 2)) (hη_pos : 0 < η) :
    ∀ᵐ ω ∂m.P,
      (∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (discountBase p m.W s ω ^ q) ∂nnvolume) < ∞ := by
  have := hm.isProbabilityMeasure
  have hZq_prod_meas : Measurable (fun q0 : Ω × ℝ≥0 ↦
      ENNReal.ofReal (discountBase p m.W q0.2 q0.1 ^ q)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hZ2 : Measurable (fun q0 : Ω × ℝ≥0 ↦ discountBase p m.W q0.2 q0.1) := by
      simp only [discountBase_apply]
      have hW_prod : Measurable (Function.uncurry m.W) :=
        ((hm.isFilteredPreBrownian.adapted.stronglyAdapted).isStronglyPredictable_of_continuous
          hm.continuous_W |>.mono m.ℱ.predictable_le_prod).measurable
      exact Real.continuous_exp.measurable.comp
        ((measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_snd)).add
          (measurable_const.mul (hW_prod.comp measurable_swap)))
    exact hZ2.pow_const q
  refine ae_lt_top (hZq_prod_meas.lintegral_prod_right') ?_
  have hsf : SFinite (nnvolume.restrict (Ioi (0 : ℝ≥0))) := by
    have : SFinite (nnvolume : Measure ℝ≥0) := inferInstance
    infer_instance
  rw [← lintegral_prod _ hZq_prod_meas.aemeasurable]
  rw [lintegral_prod_symm _ hZq_prod_meas.aemeasurable]
  have hslice (s : ℝ≥0) :
      (∫⁻ ω, ENNReal.ofReal (discountBase p m.W s ω ^ q) ∂m.P) =
        ENNReal.ofReal (Real.exp (-η * (s : ℝ))) := by
    have hint_rpow :=
      hm.isFilteredPreBrownian.toIsPreBrownianReal.integral_rpow_geometricBrownianMotion
        1 p.drift p.vol q s
    have hint_s : Integrable (fun ω ↦ discountBase p m.W s ω ^ q) m.P := by
      simpa only [discountBase_def] using
        hm.isFilteredPreBrownian.toIsPreBrownianReal.integrable_rpow_geometricBrownianMotion
          1 p.drift p.vol q s
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s
      (.of_forall fun ω ↦ Real.rpow_nonneg (discountBase_nonneg p m.W s ω) q)]
    change ENNReal.ofReal
      (∫ ω, geometricBrownianMotion 1 p.drift p.vol m.W s ω ^ q ∂m.P) = _
    rw [hint_rpow, Real.one_rpow, one_mul]
    congr 2; rw [hη_eq]; ring
  simp_rw [hslice]
  have hcover : (Ioi (0 : ℝ≥0)) ⊆ ⋃ n : ℕ, Ico (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) := by
    intro x _
    simp only [mem_iUnion, mem_Ico]
    refine ⟨⌊(x : ℝ)⌋₊, ?_, ?_⟩
    · rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact Nat.floor_le x.coe_nonneg
    · rw [← NNReal.coe_lt_coe, NNReal.coe_natCast]; push_cast; exact Nat.lt_floor_add_one (x : ℝ)
  have hbound : (∫⁻ x : ℝ≥0, ENNReal.ofReal (Real.exp (-η * (x : ℝ)))
      ∂(nnvolume.restrict (Ioi 0))) ≤
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-η * (n : ℝ))) := by
    calc (∫⁻ x : ℝ≥0, ENNReal.ofReal (Real.exp (-η * (x : ℝ))) ∂(nnvolume.restrict (Ioi 0)))
        ≤ ∫⁻ x in ⋃ n : ℕ, Ico (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0),
            ENNReal.ofReal (Real.exp (-η * (x : ℝ))) ∂nnvolume := lintegral_mono_set hcover
      _ ≤ ∑' n : ℕ, ∫⁻ x in Ico (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0),
            ENNReal.ofReal (Real.exp (-η * (x : ℝ))) ∂nnvolume := lintegral_iUnion_le _ _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-η * (n : ℝ))) := by
          refine tsum_le_tsum fun n ↦ ?_
          calc (∫⁻ x in Ico (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0),
                ENNReal.ofReal (Real.exp (-η * (x : ℝ))) ∂nnvolume)
              ≤ ∫⁻ _ in Ico (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0),
                  ENNReal.ofReal (Real.exp (-η * (n : ℝ))) ∂nnvolume := by
                refine setLIntegral_mono' measurableSet_Ico fun x hx ↦ ?_
                exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
                  (mul_le_mul_of_nonpos_left (by exact_mod_cast hx.1) (neg_nonpos.mpr hη_pos.le)))
            _ = ENNReal.ofReal (Real.exp (-η * (n : ℝ))) := by
                rw [setLIntegral_const, nnvolume_Ico]
                have hdiff : ((n + 1 : ℕ) : ℝ≥0) - (n : ℝ≥0) = 1 := by
                  rw [← NNReal.coe_inj, NNReal.coe_sub (Nat.cast_le.mpr (Nat.le_succ n)),
                    NNReal.coe_natCast, NNReal.coe_natCast, NNReal.coe_one]
                  push_cast; ring
                rw [hdiff, ENNReal.coe_one, mul_one]
  have hgeom : (∑' n : ℕ, ENNReal.ofReal (Real.exp (-η * (n : ℝ)))) < ∞ := by
    have heq : (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-η * (n : ℝ)))) =
        fun n : ℕ ↦ (ENNReal.ofReal (Real.exp (-η))) ^ n := by
      ext n; rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 2; ring
    rw [heq, ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη_pos))))
  exact (lt_of_le_of_lt hbound hgeom).ne

/-- When $\gamma > 1$, the discount base $Z_t$ explodes to $+\infty$ and $Z_s^{-1}$ is
integrable on $(0, \infty)$ almost surely. -/
theorem discountBase_ae_tendsto_atTop {Ω : Type*} [MeasurableSpace Ω]
    {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    (hγ : 1 < p.gamma) :
    ∀ᵐ ω ∂m.P, Tendsto (fun t : ℝ≥0 ↦ discountBase p m.W t ω) atTop atTop ∧
      IntegrableOn (fun s : ℝ≥0 ↦ (discountBase p m.W s ω)⁻¹) (Ioi 0) nnvolume := by
  have hvol_ne : p.vol ≠ 0 := hp.vol_ne_zero
  have hvol_sq_pos : 0 < p.vol ^ 2 := sq_pos_of_ne_zero hvol_ne
  have hγ_eq : p.gamma = 2 * p.drift / p.vol ^ 2 := by
    rw [AnnuityParams.gamma_def, AnnuityParams.drift_def, AnnuityParams.vol_def]
    have hκ : p.κ ≠ 0 := hp.kappa_ne_zero
    have hσ : p.σ ≠ 0 := hp.sigma_pos.ne'
    field_simp
  let q : ℝ := -min (1 / 2) ((p.gamma - 1) / 2)
  have hq_neg : q < 0 := by
    dsimp only [q]
    have : 0 < min (1 / 2) ((p.gamma - 1) / 2) := lt_min (by positivity) (by linarith)
    linarith
  have hq_ge : -1 ≤ q := by
    dsimp only [q]
    have : min (1 / 2) ((p.gamma - 1) / 2) ≤ 1 / 2 := min_le_left _ _
    linarith
  have hq_gt : 1 - p.gamma < q := by
    dsimp only [q]
    have hle : min (1 / 2) ((p.gamma - 1) / 2) ≤ (p.gamma - 1) / 2 := min_le_right _ _
    linarith
  have hexp_neg : q * p.drift + q * (q - 1) * p.vol ^ 2 / 2 < 0 := by
    have hfac : q * p.drift + q * (q - 1) * p.vol ^ 2 / 2 =
        q * (p.vol ^ 2 / 2 * (p.gamma + q - 1)) := by
      rw [hγ_eq]
      field_simp [hvol_ne]
      ring
    rw [hfac]
    exact mul_neg_of_neg_of_pos hq_neg (mul_pos (by positivity) (by linarith))
  let η : ℝ := -(q * p.drift + q * (q - 1) * p.vol ^ 2 / 2)
  have hη_pos : 0 < η := neg_pos.mpr hexp_neg
  have h1 := discountBase_ae_tendsto_atTop_part1 hm q η hq_neg rfl hη_pos
  have h2 := discountBase_ae_tendsto_atTop_part2 hm q η rfl hη_pos
  filter_upwards [h1, h2] with ω hZ_top hZq_ω
  refine ⟨hZ_top, ?_⟩
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (tendsto_atTop.mp hZ_top 1)
  have hint_0T₁ : IntegrableOn (fun s : ℝ≥0 ↦ (discountBase p m.W s ω)⁻¹) (Ioc 0 T₁) nnvolume :=
    integrableOn_inv_discountBase p (hm.continuous_W ω) T₁
  have hint_T₁ : IntegrableOn (fun s : ℝ≥0 ↦ (discountBase p m.W s ω)⁻¹) (Ioi T₁) nnvolume := by
    have hmeas_inv : Measurable (fun s : ℝ≥0 ↦ (discountBase p m.W s ω)⁻¹) :=
      ((continuous_discountBase p (hm.continuous_W ω)).inv₀
        (discountBase_ne_zero p m.W · ω)).measurable
    refine ⟨hmeas_inv.aestronglyMeasurable, ?_⟩
    calc (∫⁻ s in Ioi T₁, ‖(discountBase p m.W s ω)⁻¹‖ₑ ∂nnvolume)
        ≤ ∫⁻ s in Ioi T₁, ENNReal.ofReal (discountBase p m.W s ω ^ q) ∂nnvolume := by
          refine setLIntegral_mono' measurableSet_Ioi fun s (hs : T₁ < s) ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (inv_nonneg.mpr (discountBase_nonneg p m.W s ω)),
            ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (discountBase_nonneg p m.W s ω) q)]
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (hT₁ s hs.le) hq_ge
      _ ≤ ∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (discountBase p m.W s ω ^ q) ∂nnvolume :=
          lintegral_mono_set (Ioi_subset_Ioi (zero_le : (0 : ℝ≥0) ≤ T₁))
      _ < ∞ := hZq_ω
  have hunion : Ioi (0 : ℝ≥0) = Ioc 0 T₁ ∪ Ioi T₁ :=
    (Ioc_union_Ioi_eq_Ioi (zero_le : (0 : ℝ≥0) ≤ T₁)).symm
  rw [hunion]
  exact hint_0T₁.union hint_T₁

end DiscountExplosion

end Papers.arxiv_2601_01447

end
