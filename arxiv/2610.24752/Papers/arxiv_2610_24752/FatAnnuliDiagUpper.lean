module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, "Sharp Capacity Estimates
   and Volume Growth for Fractional Sobolev Spaces", arXiv:2610.24752,
   https://arxiv.org/abs/2610.24752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24752.FatAnnuliDyadicSetup

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Diagonal and Upper Dyadic Energy Estimates for Convex Combinations

Proves the diagonal-band energy estimate (`energy_diag_terms_le`) and upper-tail dyadic
energy estimate (`energy_upper_terms_le`) for convex combinations of single-scale admissible
functions (`Theorem 3.8`, `thm0_1.9`, `main.tex:1346-1560`) under standard Lean axioms.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_24752

section DiagAndUpper

theorem lintegral_fracInnerOn_diag_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {s p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) {i₀ : ℕ} {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    {v : ℕ → X → ℝ} (hv : ∀ k ∈ Finset.Icc 1 i₀, Measurable (v k))
    {E S : Set X} (hE : MeasurableSet E) {t : Finset ℕ} (ht : t ⊆ Finset.Icc 1 i₀)
    (ht_card : t.card ≤ 3)
    (heq : ∀ x ∈ E, ∀ y ∈ S, ∀ k ∈ Finset.Icc 1 i₀, k ∉ t → v k x = v k y) :
    ∫⁻ x in E, (fracInnerOn μ s q (fun z ↦ ∑ k ∈ Finset.Icc 1 i₀, b k * v k z) S x) ^ p ∂μ ≤
      ENNReal.ofReal ((3 : ℝ) ^ (p + divQ p q)) *
        ∑ k ∈ t, ENNReal.ofReal (b k ^ p) * ∫⁻ x in E, (fracInner μ s q (v k) x) ^ p ∂μ := by
  let u : X → ℝ := fun z ↦ ∑ k ∈ Finset.Icc 1 i₀, b k * v k z
  have hpt : ∀ x ∈ E, (fracInnerOn μ s q u S x) ^ p ≤
      ENNReal.ofReal ((3 : ℝ) ^ (p + divQ p q)) *
        ∑ k ∈ t, ENNReal.ofReal (b k ^ p) * (fracInner μ s q (v k) x) ^ p := fun x hx ↦ by
    by_cases htop : q = ⊤
    · subst htop; rw [divQ_top, add_zero]
      have hess : fracInnerOn μ s ⊤ u S x ≤
          ∑ k ∈ t, ENNReal.ofReal (b k) * fracInner μ s ⊤ (v k) x := by
        rw [fracInnerOn_top]; simp_rw [fracInner_top]
        refine essSup_le_of_ae_le _ ?_
        have hae : ∀ᵐ y ∂μ, ∀ k ∈ t, (if dist x y = 0 then (0 : ℝ≥0∞) else
            ENNReal.ofReal (|v k x - v k y| / dist x y ^ s)) ≤ fracInner μ s ⊤ (v k) x :=
          (ae_ball_iff t.countable_toSet).mpr fun k _ ↦ by
            simpa [fracInner_top] using (ae_le_essSup (μ := μ) (f := fun y ↦
              if dist x y = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (|v k x - v k y| / dist x y ^ s)))
        filter_upwards [hae] with y hy
        by_cases hyS : y ∈ S
        · rw [indicator_of_mem hyS]; split_ifs with hd
          · exact zero_le
          · have hdiv : |u x - u y| / dist x y ^ s ≤
                ∑ k ∈ t, b k * (|v k x - v k y| / dist x y ^ s) :=
              ((div_le_div_of_nonneg_right (abs_comb_sub_le hb ht (heq x hx y hyS))
                (Real.rpow_nonneg dist_nonneg s)).trans_eq (Finset.sum_div _ _ _)).trans_eq
                (Finset.sum_congr rfl fun _ _ ↦ mul_div_assoc _ _ _)
            refine (ENNReal.ofReal_le_ofReal hdiv).trans ?_
            rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦
              mul_nonneg (hb k) (div_nonneg (abs_nonneg _) (Real.rpow_nonneg dist_nonneg s))]
            exact Finset.sum_le_sum fun k hk ↦ by
              rw [ENNReal.ofReal_mul (hb k)]
              exact mul_le_mul_of_nonneg_left (by simpa [fracInner_top, hd] using hy k hk) zero_le
        · simp [indicator_of_notMem hyS]
      refine (ENNReal.rpow_le_rpow hess hp.le).trans
        ((ennreal_rpow_sum_le_card_rpow t ht_card _ hp).trans_eq ?_)
      simp only [Nat.cast_ofNat]
      exact congrArg (_ * ·) (Finset.sum_congr rfl fun k _ ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_nonneg (hb k) hp.le])
    · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
      have hker : ∀ y ∈ S, fracKernel μ s q.toReal u x y ≤ ENNReal.ofReal ((3 : ℝ) ^ q.toReal) *
          ∑ k ∈ t, ENNReal.ofReal (b k ^ q.toReal) * fracKernel μ s q.toReal (v k) x y :=
        fun y hyS ↦ by
          by_cases hxy : dist x y = 0
          · simp [fracKernel_def, hxy]
          · have hle1 : ENNReal.ofReal |u x - u y| ≤
                ∑ k ∈ t, ENNReal.ofReal (b k * |v k x - v k y|) :=
              (ENNReal.ofReal_le_ofReal (abs_comb_sub_le hb ht (heq x hx y hyS))).trans_eq
                (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hb k) (abs_nonneg _))
            have hpow1 := (ENNReal.rpow_le_rpow hle1 hqr.le).trans
              (ennreal_rpow_sum_le_card_rpow t ht_card _ hqr)
            rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hqr.le] at hpow1
            have hdpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
            rw [fracKernel_of_dist_pos hqr hdpos, div_eq_mul_inv]
            refine (mul_le_mul_of_nonneg_right hpow1 zero_le).trans_eq ?_
            rw [Nat.cast_ofNat, mul_assoc, Finset.sum_mul]
            refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
            rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hb k) (abs_nonneg _)) hqr.le,
              Real.mul_rpow (hb k) (abs_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg (hb k) _),
              mul_assoc, fracKernel_of_dist_pos hqr hdpos, div_eq_mul_inv]
      have hmeas_y : ∀ k ∈ t, Measurable fun y ↦
          ENNReal.ofReal (b k ^ q.toReal) * fracKernel μ s q.toReal (v k) x y := fun k hk ↦
        measurable_const.mul ((measurable_fracKernel_opens μ s q.toReal
          (hv k (ht hk))).comp (measurable_const.prodMk measurable_id))
      have hint : ∫⁻ y in S, fracKernel μ s q.toReal u x y ∂μ ≤
          ENNReal.ofReal ((3 : ℝ) ^ q.toReal) * ∑ k ∈ t,
            ENNReal.ofReal (b k ^ q.toReal) * ∫⁻ y, fracKernel μ s q.toReal (v k) x y ∂μ := by
        refine (setLIntegral_mono_ae ((Finset.measurable_sum t hmeas_y).const_mul _).aemeasurable
          (ae_of_all _ hker)).trans ?_
        rw [lintegral_const_mul _ (Finset.measurable_sum t hmeas_y), lintegral_finsetSum t hmeas_y]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le) zero_le
      have hpq : 0 < p / q.toReal := div_pos hp hqr
      rw [fracInnerOn_of_ne_top _ _ htop, ← ENNReal.rpow_mul, one_div_mul_eq_div]
      have hpow := ENNReal.rpow_le_rpow hint hpq.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.le, ENNReal.ofReal_rpow_of_pos (by positivity),
        ← Real.rpow_mul zero_le_three, show q.toReal * (p / q.toReal) = p by field_simp [hqr.ne']]
        at hpow
      refine hpow.trans ((mul_le_mul_of_nonneg_left
        (ennreal_rpow_sum_le_card_rpow t ht_card _ hpq) zero_le).trans_eq ?_)
      rw [← mul_assoc, divQ_of_ne_top htop, Nat.cast_ofNat, ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add zero_lt_three]
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hb k) _) hpq.le,
        ← Real.rpow_mul (hb k), show q.toReal * (p / q.toReal) = p by field_simp [hqr.ne'],
        fracInner_of_ne_top _ _ htop, ← ENNReal.rpow_mul, one_div_mul_eq_div]
  have hmeas_x : ∀ k ∈ t, Measurable fun x ↦
      ENNReal.ofReal (b k ^ p) * (fracInner μ s q (v k) x) ^ p := fun k hk ↦ by
    have hm : Measurable (fracInner μ s q (v k)) := by
      rw [show fracInner μ s q (v k) = fracInnerOn μ s q (v k) univ from
        funext fun _ ↦ (fracInnerOn_univ _ _ _ _ _).symm]
      exact measurable_fracInnerOn_opens μ s q (hv k (ht hk)) MeasurableSet.univ
    exact measurable_const.mul (hm.pow_const p)
  refine (setLIntegral_mono' hE hpt).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum t hmeas_x]
  exact congrArg (_ * ·)
    (Finset.sum_congr rfl fun _ _ ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

theorem energy_diag_terms_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {O : X} {s p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) {r : ℝ} (hr : 0 < r) {i₀ : ℕ}
    (hi₀ : 1 ≤ i₀) {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) {v : ℕ → X → ℝ}
    (hv : ∀ k ∈ Finset.Icc 1 i₀, IsCapAdmissible (dBall O r (k - 1)) (dBall O r k) (v k)) :
    let u : X → ℝ := fun z ↦ ∑ k ∈ Finset.Icc 1 i₀, b k * v k z
    (∑ i ∈ Finset.range (i₀ + 1),
        ∫⁻ x in dAnn O r i, (fracInnerOn μ s q u (diagSet O r i₀ i) x) ^ p ∂μ) +
        ∫⁻ x in (dBall O r i₀)ᶜ, (fracInnerOn μ s q u (dAnn O r i₀) x) ^ p ∂μ ≤
      ENNReal.ofReal (4 * (3 : ℝ) ^ (p + divQ p q)) *
        ∑ k ∈ Finset.Icc 1 i₀, ENNReal.ofReal (b k ^ p) * fracEnergy μ s p q (v k) := by
  intro u; have hv_m : ∀ k ∈ Finset.Icc 1 i₀, Measurable (v k) := fun k hk ↦ (hv k hk).measurable
  let t : ℕ → Finset ℕ := fun i ↦ Finset.Icc (max 1 (i - 1)) (min (i + 1) i₀)
  let C₃ : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (p + divQ p q))
  have h1 : ∀ i ∈ Finset.range (i₀ + 1),
      ∫⁻ x in dAnn O r i, (fracInnerOn μ s q u (diagSet O r i₀ i) x) ^ p ∂μ ≤
        C₃ * ∑ k ∈ t i, ENNReal.ofReal (b k ^ p) *
          ∫⁻ x in dAnn O r i, (fracInner μ s q (v k) x) ^ p ∂μ := fun i hi ↦ by
    have hi_le : i ≤ i₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine lintegral_fracInnerOn_diag_le μ hp hq hb hv_m (dAnn_measurableSet O r i)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨(le_max_left 1 _).trans (Finset.mem_Icc.mp hk).1,
        (Finset.mem_Icc.mp hk).2.trans (min_le_right _ _)⟩)
      (by dsimp [t]; rw [Nat.card_Icc]; omega) fun x hx y hy k hk hkt ↦ ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; simp only [t, Finset.mem_Icc, not_and, not_le] at hkt
    by_cases hlt : k < max 1 (i - 1)
    · have hi2 : 2 ≤ i := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hxm : x ∈ dAnn O r (m + 1) := by simpa [hm] using hx
      rw [dAnn_succ] at hxm
      rw [(hv k hk).zero_compl fun hxb ↦ hxm.2 (dBall_subset_dBall_of_le O hr (by omega) hxb),
        (hv k hk).zero_compl fun hyb ↦ by
          by_cases hii₀ : i < i₀
          · simp only [diagSet_def, hii₀, ↓reduceIte, mem_iUnion₂] at hy
            obtain ⟨j, hj, hyj⟩ := hy
            obtain ⟨hj', _⟩ := Finset.mem_Icc.mp hj
            obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
            have hym' : y ∈ dAnn O r (m' + 1) := by simpa [hm'] using hyj
            rw [dAnn_succ] at hym'
            exact hym'.2 (dBall_subset_dBall_of_le O hr (by omega) hyb)
          · have heq_i : i = i₀ := by omega
            subst heq_i
            simp only [diagSet_def, lt_irrefl, ↓reduceIte, mem_compl_iff, lowerBall_def, hi2] at hy
            exact hy (dBall_subset_dBall_of_le O hr (by omega) hyb)]
    · have hkt2 : min (i + 1) i₀ < k := hkt (not_lt.mp hlt); have hii₀ : i < i₀ := by omega
      simp only [diagSet_def, hii₀, ↓reduceIte, mem_iUnion₂] at hy; obtain ⟨j, hj, hyj⟩ := hy
      have hj_le : j ≤ i + 1 := (Finset.mem_Icc.mp hj).2
      rw [(hv k hk).eq_one_of_mem (dBall_subset_dBall_of_le O hr (by omega)
          (dAnn_subset_dBall O r i hx)),
        (hv k hk).eq_one_of_mem (dBall_subset_dBall_of_le O hr (by omega)
          (dAnn_subset_dBall O r j hyj))]
  have h2 := lintegral_fracInnerOn_diag_le μ (s := s) hp hq hb hv_m (E := (dBall O r i₀)ᶜ)
    (S := dAnn O r i₀) (dBall_measurableSet O r i₀).compl
    (Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨hi₀, le_rfl⟩)) (by simp)
    fun x hx y hy k hk hkt ↦ by
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      have hkne : k ≠ i₀ := Finset.notMem_singleton.mp hkt
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i₀ ≠ 0)
      have hym : y ∈ dAnn O r (m + 1) := by simpa [hm] using hy
      rw [dAnn_succ] at hym
      rw [(hv k hk).zero_compl fun hxb ↦ hx (dBall_subset_dBall_of_le O hr (by omega) hxb),
        (hv k hk).zero_compl fun hyb ↦ hym.2 (dBall_subset_dBall_of_le O hr (by omega) hyb)]
  simp only [Finset.sum_singleton] at h2
  have hsum1 : ∑ i ∈ Finset.range (i₀ + 1),
      ∑ k ∈ t i, ENNReal.ofReal (b k ^ p) * ∫⁻ x in dAnn O r i, (fracInner μ s q (v k) x) ^ p ∂μ ≤
      3 * ∑ k ∈ Finset.Icc 1 i₀, ENNReal.ofReal (b k ^ p) * fracEnergy μ s p q (v k) := by
    calc _ ≤ ∑ i ∈ Finset.range (i₀ + 1), ∑ k ∈ Finset.Icc 1 i₀,
            if k ∈ t i then ENNReal.ofReal (b k ^ p) * fracEnergy μ s p q (v k) else 0 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [← Finset.sum_filter]
          exact (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨(le_max_left _ _).trans (Finset.mem_Icc.mp hk).1,
              (Finset.mem_Icc.mp hk).2.trans (min_le_right _ _)⟩, hk⟩)
            fun _ _ _ ↦ zero_le).trans (Finset.sum_le_sum fun k _ ↦ by
              rw [fracEnergy_def]
              exact mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le)
      _ = ∑ k ∈ Finset.Icc 1 i₀, ∑ i ∈ Finset.range (i₀ + 1),
            if k ∈ t i then ENNReal.ofReal (b k ^ p) * fracEnergy μ s p q (v k) else 0 :=
          Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.Icc 1 i₀, 3 * (ENNReal.ofReal (b k ^ p) * fracEnergy μ s p q (v k)) :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ zero_le; norm_cast
            exact (Finset.card_le_card (fun i hi ↦ by
              have hmem := (Finset.mem_filter.mp hi).2; simp only [t, Finset.mem_Icc] at hmem
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩ :
              (Finset.range (i₀ + 1)).filter (fun i ↦ k ∈ t i) ⊆ Finset.Icc (k - 1) (k + 1))).trans
              (by rw [Nat.card_Icc]; omega)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hsum2 : ENNReal.ofReal (b i₀ ^ p) *
      ∫⁻ x in (dBall O r i₀)ᶜ, (fracInner μ s q (v i₀) x) ^ p ∂μ ≤
      ∑ k ∈ Finset.Icc 1 i₀, ENNReal.ofReal (b k ^ p) * fracEnergy μ s p q (v k) :=
    (mul_le_mul_of_nonneg_left (by rw [fracEnergy_def]; exact setLIntegral_le_lintegral _ _)
      zero_le).trans (Finset.single_le_sum (f := fun k ↦ ENNReal.ofReal (b k ^ p) *
        fracEnergy μ s p q (v k)) (fun _ _ ↦ zero_le) (Finset.mem_Icc.mpr ⟨hi₀, le_rfl⟩))
  have h1_sum : ∑ i ∈ Finset.range (i₀ + 1),
        ∫⁻ x in dAnn O r i, (fracInnerOn μ s q u (diagSet O r i₀ i) x) ^ p ∂μ ≤
      C₃ * (3 * ∑ k ∈ Finset.Icc 1 i₀, ENNReal.ofReal (b k ^ p) * fracEnergy μ s p q (v k)) :=
    ((Finset.sum_le_sum h1).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left hsum1 zero_le)
  have h2_sum : ∫⁻ x in (dBall O r i₀)ᶜ, (fracInnerOn μ s q u (dAnn O r i₀) x) ^ p ∂μ ≤
      C₃ * ∑ k ∈ Finset.Icc 1 i₀, ENNReal.ofReal (b k ^ p) * fracEnergy μ s p q (v k) :=
    h2.trans (mul_le_mul_of_nonneg_left hsum2 zero_le)
  refine (add_le_add h1_sum h2_sum).trans_eq ?_
  rw [ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_ofNat]
  dsimp [C₃]; ring

theorem sum_upper_hardy_real_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnBounded μ] (O : X) {p sp ε₀ σ cσ : ℝ} (hp1 : 1 < p)
    (hεsp : ε₀ < sp) (hcσ : 0 < cσ) (hεσ : ε₀ < σ)
    (hRD_b : ∀ x : X, ∀ {r r₀ : ℝ}, 0 < r → r < r₀ → ENNReal.ofReal r₀ < ediam (univ : Set X) →
      μ (ball x r) ≤ ENNReal.ofReal (cσ * (r / r₀) ^ σ) * μ (ball x r₀)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ} {i₀ : ℕ}, 0 < r →
      ENNReal.ofReal (4 * ((2 : ℝ) ^ i₀ * r)) < ediam (univ : Set X) →
      ∀ {b : ℕ → ℝ}, (∀ k, 0 ≤ b k) → b 0 = 0 →
        ∑ i ∈ Finset.range i₀, μ.real (dAnn O r i) * ((2 : ℝ) ^ i * r) ^ (-sp) *
            ∑ l ∈ Finset.Icc 1 (i₀ - i), (2 : ℝ) ^ (-(l : ℝ) * (sp - ε₀)) *
              (∑ k ∈ Finset.Icc i (i + l), b k) ^ p ≤
          C * ∑ m ∈ Finset.Icc 1 i₀,
            μ.real (dBall O r m) * ((2 : ℝ) ^ m * r) ^ (-sp) * b m ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let α : ℝ := sp - ε₀; have hα : 0 < α := sub_pos.mpr hεsp
  obtain ⟨C_H, hCH, hhardy⟩ := hardy_real_of_geom_decay hp1 hα
  let C_g : ℝ := (1 - (2 : ℝ) ^ (-α))⁻¹
  have hCg : 0 < C_g := inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)))
  let C_rd : ℝ := max cσ 1 * (1 - (2 : ℝ) ^ (-(σ - ε₀)))⁻¹
  have hC_rd : 0 < C_rd := mul_pos (by positivity) (inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (sub_pos.mpr hεσ)))))
  refine ⟨(2 : ℝ) ^ p * (C_g + C_H * C_rd), by positivity, fun {r i₀} hr hdiam {b} hb hb0 ↦ ?_⟩
  have hbp : ∀ k, 0 ≤ b k ^ p := fun k ↦ Real.rpow_nonneg (hb k) _
  let w_ann : ℕ → ℝ := fun i ↦ μ.real (dAnn O r i) * ((2 : ℝ) ^ i * r) ^ (-sp)
  have hw_ann0 : ∀ i, 0 ≤ w_ann i := fun i ↦ mul_nonneg measureReal_nonneg (by positivity)
  have hrow : ∀ i ∈ Finset.range i₀,
      ∑ l ∈ Finset.Icc 1 (i₀ - i), (2 : ℝ) ^ (-(l : ℝ) * α) *
          (∑ k ∈ Finset.Icc i (i + l), b k) ^ p ≤
        (2 : ℝ) ^ p * (C_g * b i ^ p + C_H * ∑ l ∈ Finset.Icc 1 (i₀ - i),
          (2 : ℝ) ^ (-(l : ℝ) * α) * b (i + l) ^ p) := fun i _ ↦ by
    have hpow_le : ∀ l ∈ Finset.Icc 1 (i₀ - i), (∑ k ∈ Finset.Icc i (i + l), b k) ^ p ≤
        (2 : ℝ) ^ p * (b i ^ p + (∑ m ∈ Finset.Icc 1 l, b (i + m)) ^ p) := fun l hl ↦ by
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      rw [show Finset.Icc i (i + l) = insert i (Finset.Icc (i + 1) (i + l)) by
          ext z; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), sum_Icc_add_shift i (i + l) b, Nat.add_sub_cancel_left]
      exact real_rpow_add_le_two_rpow hp0 (hb i) (Finset.sum_nonneg fun _ _ ↦ hb _)
    have hsum1 : ∑ l ∈ Finset.Icc 1 (i₀ - i), (2 : ℝ) ^ (-(l : ℝ) * α) * b i ^ p ≤
        C_g * b i ^ p := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (real_sum_two_pow_inj_le (fun _ _ _ _ h ↦ h) hα) (hbp i)
    calc _ ≤ ∑ l ∈ Finset.Icc 1 (i₀ - i), ((2 : ℝ) ^ p * ((2 : ℝ) ^ (-(l : ℝ) * α) * b i ^ p) +
          (2 : ℝ) ^ p * ((2 : ℝ) ^ (-(l : ℝ) * α) * (∑ m ∈ Finset.Icc 1 l, b (i + m)) ^ p)) :=
          Finset.sum_le_sum fun l hl ↦ (mul_le_mul_of_nonneg_left (hpow_le l hl)
            (by positivity)).trans_eq (by ring)
      _ = (2 : ℝ) ^ p * (∑ l ∈ Finset.Icc 1 (i₀ - i), (2 : ℝ) ^ (-(l : ℝ) * α) * b i ^ p +
            ∑ l ∈ Finset.Icc 1 (i₀ - i), (2 : ℝ) ^ (-(l : ℝ) * α) *
              (∑ m ∈ Finset.Icc 1 l, b (i + m)) ^ p) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hsum1
          (hhardy (i₀ - i) (fun m ↦ b (i + m)) fun _ _ ↦ hb _)) (by positivity)
  have hfirst : ∑ i ∈ Finset.range i₀, w_ann i * b i ^ p ≤
      ∑ m ∈ Finset.Icc 1 i₀, μ.real (dBall O r m) * ((2 : ℝ) ^ m * r) ^ (-sp) * b m ^ p := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := insert 0 (Finset.Icc 1 i₀))
      (fun i hi ↦ by simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega)
      fun i _ _ ↦ mul_nonneg (hw_ann0 i) (hbp i)).trans ?_
    rw [Finset.sum_insert (by simp), hb0, Real.zero_rpow hp0.ne', mul_zero, zero_add]
    exact Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (measureReal_mono (dAnn_subset_dBall O r m) (by
        rw [dBall_def]; exact measure_ball_ne_top_of_bounded)) (by positivity))
      (hbp m)
  have hsecond : ∑ i ∈ Finset.range i₀, w_ann i * ∑ l ∈ Finset.Icc 1 (i₀ - i),
        (2 : ℝ) ^ (-(l : ℝ) * α) * b (i + l) ^ p ≤
      C_rd * ∑ m ∈ Finset.Icc 1 i₀,
        μ.real (dBall O r m) * ((2 : ℝ) ^ m * r) ^ (-sp) * b m ^ p := by
    have hreidx : ∀ i ∈ Finset.range i₀, ∑ l ∈ Finset.Icc 1 (i₀ - i),
          w_ann i * ((2 : ℝ) ^ (-(l : ℝ) * α) * b (i + l) ^ p) =
        ∑ m ∈ Finset.Icc 1 i₀, if i < m then
          w_ann i * ((2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * α) * b m ^ p) else 0 := fun i hi ↦ by
      have hi₀ : i < i₀ := Finset.mem_range.mp hi; rw [← Finset.sum_filter]
      exact Finset.sum_bij (fun l _ ↦ i + l)
        (fun l hl ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hl ⊢; omega)
        (fun _ _ _ _ h ↦ by omega) (fun m hm ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          exact ⟨m - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ by simp)
    have hswap : ∑ i ∈ Finset.range i₀, w_ann i * ∑ l ∈ Finset.Icc 1 (i₀ - i),
          (2 : ℝ) ^ (-(l : ℝ) * α) * b (i + l) ^ p =
        ∑ m ∈ Finset.Icc 1 i₀, (∑ i ∈ Finset.range m,
          w_ann i * (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * α)) * b m ^ p := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_congr rfl hreidx, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ i₀ := (Finset.mem_Icc.mp hm).2
      rw [← Finset.sum_filter, show (Finset.range i₀).filter (fun i ↦ i < m) = Finset.range m by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ (mul_le_mul_of_nonneg_right ?_ (hbp m)).trans_eq
      (mul_assoc _ _ _)
    have hm_le : m ≤ i₀ := (Finset.mem_Icc.mp hm).2
    calc ∑ i ∈ Finset.range m, w_ann i * (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * α)
      _ ≤ ∑ i ∈ Finset.range m, max cσ 1 * μ.real (dBall O r m) * ((2 : ℝ) ^ m * r) ^ (-sp) *
            (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * (σ - ε₀)) := Finset.sum_le_sum fun i hi ↦ by
          have him : i < m := Finset.mem_range.mp hi
          have hμ_le := measureReal_dAnn_le_two_pow_mul_dBall O hcσ hRD_b hr him.le hm_le hdiam
          have hrad : ((2 : ℝ) ^ i * r) ^ (-sp) * (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * α) =
              ((2 : ℝ) ^ m * r) ^ (-sp) * (2 : ℝ) ^ (((m - i : ℕ) : ℝ) * ε₀) := by
            conv_rhs =>
              rw [two_pow_mul_split him.le r, Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul zero_le_two, mul_assoc _ (((2 : ℝ) ^ i * r) ^ (-sp)) _,
                mul_left_comm _ (((2 : ℝ) ^ i * r) ^ (-sp)) _, ← Real.rpow_add zero_lt_two]
            congr 2; dsimp [α]; ring
          have h2s : (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * σ) * (2 : ℝ) ^ (((m - i : ℕ) : ℝ) * ε₀) =
              (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * (σ - ε₀)) := by
            rw [← Real.rpow_add zero_lt_two]; congr 1; ring
          calc w_ann i * (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * α)
            _ = μ.real (dAnn O r i) *
                  (((2 : ℝ) ^ i * r) ^ (-sp) * (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * α)) :=
                by dsimp [w_ann]; ring
            _ ≤ (max cσ 1 * (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * σ) * μ.real (dBall O r m)) *
                  (((2 : ℝ) ^ m * r) ^ (-sp) * (2 : ℝ) ^ (((m - i : ℕ) : ℝ) * ε₀)) := by
                rw [← hrad]; exact mul_le_mul_of_nonneg_right hμ_le (by positivity)
            _ = max cσ 1 * μ.real (dBall O r m) * ((2 : ℝ) ^ m * r) ^ (-sp) *
                  (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * (σ - ε₀)) := by rw [← h2s]; ring
      _ = (max cσ 1 * μ.real (dBall O r m) * ((2 : ℝ) ^ m * r) ^ (-sp)) *
            ∑ i ∈ Finset.range m, (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * (σ - ε₀)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_rd * (μ.real (dBall O r m) * ((2 : ℝ) ^ m * r) ^ (-sp)) :=
          (mul_le_mul_of_nonneg_left (real_sum_two_pow_inj_le (f := fun i ↦ m - i)
            (fun a ha b hb h ↦ by
              have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb
              dsimp only at h; omega) (sub_pos.mpr hεσ)) (by positivity)).trans_eq
            (by dsimp [C_rd]; ring)
  calc _ ≤ ∑ i ∈ Finset.range i₀, ((2 : ℝ) ^ p * C_g * (w_ann i * b i ^ p) + (2 : ℝ) ^ p * C_H *
        (w_ann i * ∑ l ∈ Finset.Icc 1 (i₀ - i), (2 : ℝ) ^ (-(l : ℝ) * α) * b (i + l) ^ p)) :=
        Finset.sum_le_sum fun i hi ↦ (mul_le_mul_of_nonneg_left (hrow i hi) (hw_ann0 i)).trans_eq
          (by ring)
    _ = (2 : ℝ) ^ p * (C_g * ∑ i ∈ Finset.range i₀, w_ann i * b i ^ p + C_H *
          ∑ i ∈ Finset.range i₀, w_ann i * ∑ l ∈ Finset.Icc 1 (i₀ - i),
            (2 : ℝ) ^ (-(l : ℝ) * α) * b (i + l) ^ p) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hfirst hCg.le)
        (mul_le_mul_of_nonneg_left hsecond hCH.le)) (by positivity)).trans_eq (by ring)

theorem fracKernel_upperSet_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    (hcD : 1 ≤ cD) (O : X) {s qR r : ℝ}
    (hs0 : 0 < s) (hqr : 0 < qR) (hr : 0 < r) {i₀ : ℕ} {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    {v : ℕ → X → ℝ}
    (hv : ∀ k ∈ Finset.Icc 1 i₀, IsCapAdmissible (dBall O r (k - 1)) (dBall O r k) (v k))
    {i : ℕ} (hi : i ∈ Finset.range i₀) {x : X} (hx : x ∈ dAnn O r i) :
    let u : X → ℝ := fun z ↦ ∑ k ∈ Finset.Icc 1 i₀, b k * v k z
    ∫⁻ y in upperSet O r i, fracKernel μ s qR u x y ∂μ ≤
      ENNReal.ofReal (((cD : ℝ) ^ 6 * (4 : ℝ) ^ (s * qR) +
        (cD : ℝ) ^ 8 * (2 : ℝ) ^ (s * qR) * (1 - (2 : ℝ) ^ (-(s * qR)))⁻¹) *
        ∑ j ∈ Finset.Icc (i + 1) i₀,
          ((2 : ℝ) ^ j * r) ^ (-(s * qR)) * (∑ k ∈ Finset.Icc i j, b k) ^ qR) := by
  intro u; have hii₀ : i < i₀ := Finset.mem_range.mp hi
  have hbs : ∀ a c, 0 ≤ ∑ k ∈ Finset.Icc a c, b k := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hb _
  have hterm_nn : ∀ j, 0 ≤ ((2 : ℝ) ^ j * r) ^ (-(s * qR)) * (∑ k ∈ Finset.Icc i j, b k) ^ qR :=
    fun j ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (hbs i j) _)
  let K₁ : ℝ := (cD : ℝ) ^ 6 * (4 : ℝ) ^ (s * qR)
  let K₂ : ℝ := (cD : ℝ) ^ 8 * (2 : ℝ) ^ (s * qR) * (1 - (2 : ℝ) ^ (-(s * qR)))⁻¹
  have hK₁ : 0 < K₁ := by positivity
  have hK₂ : 0 < K₂ := mul_pos (by positivity) (inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (mul_pos hs0 hqr)))))
  have hxb : dist O x < (2 : ℝ) ^ i * r := by
    rw [dist_comm]; exact mem_ball.mp (by rw [← dBall_def]; exact dAnn_subset_dBall O r i hx)
  have hpart1 : ∑ j ∈ Finset.Icc (i + 2) i₀, ∫⁻ y in dAnn O r j, fracKernel μ s qR u x y ∂μ ≤
      ENNReal.ofReal (K₁ * ∑ j ∈ Finset.Icc (i + 1) i₀,
        ((2 : ℝ) ^ j * r) ^ (-(s * qR)) * (∑ k ∈ Finset.Icc i j, b k) ^ qR) := by
    calc ∑ j ∈ Finset.Icc (i + 2) i₀, ∫⁻ y in dAnn O r j, fracKernel μ s qR u x y ∂μ
      _ ≤ ∑ j ∈ Finset.Icc (i + 2) i₀,
            ENNReal.ofReal (K₁ * (((2 : ℝ) ^ j * r) ^ (-(s * qR)) *
              (∑ k ∈ Finset.Icc i j, b k) ^ qR)) := Finset.sum_le_sum fun j hj ↦ by
          obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
          have hx8 : dist O x + (2 : ℝ) ^ j * r ≤ 8 * ((2 : ℝ) ^ j * r / 4) := by
            have : (2 : ℝ) ^ i * r ≤ (2 : ℝ) ^ j * r :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hr.le
            linarith [show (0 : ℝ) < (2 : ℝ) ^ j * r by positivity]
          have hle := setLIntegral_fracKernel_ann_le hD hcD hs0 hqr (by positivity) (u := u)
            (dAnn_measurableSet O r j) hx8 fun y hyj ↦
              ⟨(dist_dAnn_ge hr hj1 hx hyj).1, abs_comb_sub_dAnn hr (by omega) hj2 hb hv hx hyj⟩
          have hμ1 : μ (dAnn O r j) * (μ (ball O ((2 : ℝ) ^ j * r)))⁻¹ ≤ 1 :=
            (mul_le_mul_of_nonneg_right (by
              rw [← dBall_def O r j]; exact measure_mono (dAnn_subset_dBall O r j)) zero_le).trans
              (ennreal_mul_inv_le_one _)
          refine hle.trans ((mul_le_mul_of_nonneg_left hμ1 zero_le).trans_eq ?_)
          rw [mul_one, coe_pow_eq_ofReal 6, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [Real.div_rpow (by positivity) zero_le_four, Real.rpow_neg zero_le_four,
            div_inv_eq_mul]; dsimp [K₁]; ring
      _ = ENNReal.ofReal (K₁ * ∑ j ∈ Finset.Icc (i + 2) i₀,
            ((2 : ℝ) ^ j * r) ^ (-(s * qR)) * (∑ k ∈ Finset.Icc i j, b k) ^ qR) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg hK₁.le (hterm_nn j),
            ← Finset.mul_sum]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp hj).1; omega, (Finset.mem_Icc.mp hj).2⟩)
            fun j _ _ ↦ hterm_nn j) hK₁.le)
  have hpart2 : ∫⁻ y in (dBall O r i₀)ᶜ, fracKernel μ s qR u x y ∂μ ≤
      ENNReal.ofReal (K₂ * ∑ j ∈ Finset.Icc (i + 1) i₀,
        ((2 : ℝ) ^ j * r) ^ (-(s * qR)) * (∑ k ∈ Finset.Icc i j, b k) ^ qR) := by
    let C₀ : ℝ := (cD : ℝ) ^ 8 * (2 : ℝ) ^ (s * qR) *
      ((2 : ℝ) ^ i₀ * r) ^ (-(s * qR)) * (∑ k ∈ Finset.Icc i i₀, b k) ^ qR
    have hC₀ : 0 ≤ C₀ := mul_nonneg (by positivity) (Real.rpow_nonneg (hbs i i₀) _)
    have hcompl := setLIntegral_compl_dBall_le (μ := μ) O hr i₀ (fracKernel μ s qR u x)
      (C := ENNReal.ofReal C₀)
      (g := fun m ↦ ENNReal.ofReal ((2 : ℝ) ^ (-((m - i₀ : ℕ) : ℝ) * (s * qR)))) fun m ↦ by
        have him : i < m.1 := lt_of_lt_of_le hii₀ m.2.1
        have hx8 : dist O x + (2 : ℝ) ^ m.1 * r ≤ 8 * ((2 : ℝ) ^ m.1 * r / 2) := by
          have : (2 : ℝ) ^ i * r ≤ (2 : ℝ) ^ m.1 * r :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two him.le) hr.le
          linarith [show (0 : ℝ) < (2 : ℝ) ^ m.1 * r by positivity]
        have hle := setLIntegral_fracKernel_ann_le hD hcD hs0 hqr (by positivity) (u := u)
          (S := dBall O r (m.1 + 1) \ dBall O r m.1)
          ((dBall_measurableSet O r _).diff (dBall_measurableSet O r _))
          hx8 fun y hy ↦ ⟨(dist_dAnn_compl_ge hr him hx hy.2).1,
            abs_comb_sub_dAnn_compl hr hii₀.le hb hv hx
              fun hy0 ↦ hy.2 (dBall_subset_dBall_of_le O hr m.2.1 hy0)⟩
        have hdb : μ (dBall O r (m.1 + 1) \ dBall O r m.1) ≤
            (cD : ℝ≥0∞) ^ 2 * μ (ball O ((2 : ℝ) ^ m.1 * r)) :=
          (measure_mono sdiff_subset).trans (by
            rw [dBall_def, pow_succ', mul_assoc]
            exact hD.measure_ball_two_mul_le O (by positivity))
        have hμ2 : μ (dBall O r (m.1 + 1) \ dBall O r m.1) *
            (μ (ball O ((2 : ℝ) ^ m.1 * r)))⁻¹ ≤ (cD : ℝ≥0∞) ^ 2 :=
          ((mul_le_mul_of_nonneg_right hdb zero_le).trans_eq (mul_assoc _ _ _)).trans
            ((mul_le_mul_of_nonneg_left (ennreal_mul_inv_le_one _) zero_le).trans_eq (mul_one _))
        refine (hle.trans (mul_le_mul_of_nonneg_left hμ2 zero_le)).trans_eq ?_
        rw [mul_right_comm ((cD : ℝ≥0∞) ^ 6), ← pow_add, show 6 + 2 = 8 by norm_num,
          coe_pow_eq_ofReal 8, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC₀]
        congr 1; dsimp [C₀]
        rw [Real.div_rpow (by positivity) zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
          two_pow_mul_split m.2.1 r, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul zero_le_two, mul_neg, neg_mul]; ring
    refine hcompl.trans ((mul_le_mul_of_nonneg_left
      (ennreal_tsum_Sidx_two_pow_le i₀ (mul_pos hs0 hqr) _) zero_le).trans ?_)
    rw [← ENNReal.ofReal_mul hC₀]
    refine ENNReal.ofReal_le_ofReal ((le_of_eq (by dsimp [C₀, K₂]; ring)).trans
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j ↦ ((2 : ℝ) ^ j * r) ^
        (-(s * qR)) * (∑ k ∈ Finset.Icc i j, b k) ^ qR) (fun j _ ↦ hterm_nn j)
        (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩ : i₀ ∈ Finset.Icc (i + 1) i₀)) hK₂.le))
  have hS0 : 0 ≤ ∑ j ∈ Finset.Icc (i + 1) i₀,
      ((2 : ℝ) ^ j * r) ^ (-(s * qR)) * (∑ k ∈ Finset.Icc i j, b k) ^ qR :=
    Finset.sum_nonneg fun j _ ↦ hterm_nn j
  calc _ ≤ ∫⁻ y in (⋃ j ∈ Finset.Icc (i + 2) i₀, dAnn O r j) ∪ (dBall O r i₀)ᶜ,
        fracKernel μ s qR u x y ∂μ := lintegral_mono_set (upperSet_subset hr)
    _ ≤ (∑ j ∈ Finset.Icc (i + 2) i₀, ∫⁻ y in dAnn O r j, fracKernel μ s qR u x y ∂μ) +
          ∫⁻ y in (dBall O r i₀)ᶜ, fracKernel μ s qR u x y ∂μ :=
        ((lintegral_mono' (Measure.restrict_union_le _ _) le_rfl).trans_eq
          (lintegral_add_measure _ _ _)).trans
          (add_le_add (setLIntegral_biUnion_finset_le _ _ _ _) le_rfl)
    _ ≤ _ := (add_le_add hpart1 hpart2).trans_eq (by
        rw [← ENNReal.ofReal_add (mul_nonneg hK₁.le hS0) (mul_nonneg hK₂.le hS0)]; congr 1; ring)

theorem energy_upper_terms_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (O : X)
    {s p : ℝ} (hs0 : 0 < s) (hp1 : 1 < p) {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ} {i₀ : ℕ}, 0 < r → 1 ≤ i₀ →
      ENNReal.ofReal (4 * ((2 : ℝ) ^ i₀ * r)) < ediam (univ : Set X) →
      ∀ {b : ℕ → ℝ}, (∀ k, 0 ≤ b k) → b 0 = 0 → ∀ {v : ℕ → X → ℝ},
        (∀ k ∈ Finset.Icc 1 i₀, IsCapAdmissible (dBall O r (k - 1)) (dBall O r k) (v k)) →
        let u : X → ℝ := fun z ↦ ∑ k ∈ Finset.Icc 1 i₀, b k * v k z
        ∑ i ∈ Finset.range i₀,
            ∫⁻ x in dAnn O r i, (fracInnerOn μ s q u (upperSet O r i) x) ^ p ∂μ ≤
          ENNReal.ofReal C * ∑ m ∈ Finset.Icc 1 i₀,
            ENNReal.ofReal (b m ^ p) *
              (μ (dBall O r m) / ENNReal.ofReal (((2 : ℝ) ^ m * r) ^ (s * p))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1; have hsp : 0 < s * p := mul_pos hs0 hp0
  have hcD : 1 ≤ cD := one_le_cD_at hD O
  obtain ⟨σ, hσ, cσ, hcσ, hRD_b⟩ := hRD.exists_iterated_bound
  let ε₀ : ℝ := min (s * p / 2) (σ / 2)
  have hε₀ : 0 < ε₀ := lt_min (half_pos hsp) (half_pos hσ)
  have hεsp : ε₀ < s * p := (min_le_left _ _).trans_lt (half_lt_self hsp)
  have hεσ : ε₀ < σ := (min_le_right _ _).trans_lt (half_lt_self hσ)
  obtain ⟨C_UH, hCUH, hUH⟩ := sum_upper_hardy_real_le O hp1 hεsp hcσ hεσ hRD_b
  have hterm_mono : ∀ {r : ℝ}, 0 < r → ∀ (i i₀ : ℕ) (b : ℕ → ℝ), (∀ k, 0 ≤ b k) →
      ((2 : ℝ) ^ i * r) ^ (-(s * p)) * ∑ l ∈ Finset.Icc 1 (i₀ - i), (2 : ℝ) ^ (-(l : ℝ) * (s * p)) *
          (∑ k ∈ Finset.Icc i (i + l), b k) ^ p ≤
        ((2 : ℝ) ^ i * r) ^ (-(s * p)) * ∑ l ∈ Finset.Icc 1 (i₀ - i),
          (2 : ℝ) ^ (-(l : ℝ) * (s * p - ε₀)) * (∑ k ∈ Finset.Icc i (i + l), b k) ^ p :=
    fun {_} hr i i₀ b hb ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith))
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ hb _) _)) (by positivity)
  have hfinish : ∀ {C₀ : ℝ}, 0 < C₀ → (∀ {r : ℝ} {i₀ : ℕ}, 0 < r → ∀ {b : ℕ → ℝ}, (∀ k, 0 ≤ b k) →
      ∀ {v : ℕ → X → ℝ}, (∀ k ∈ Finset.Icc 1 i₀, IsCapAdmissible (dBall O r (k - 1)) (dBall O r k)
        (v k)) → ∀ i ∈ Finset.range i₀, ∀ x ∈ dAnn O r i,
        (fracInnerOn μ s q (fun z ↦ ∑ k ∈ Finset.Icc 1 i₀, b k * v k z) (upperSet O r i) x) ^ p ≤
          ENNReal.ofReal (C₀ * (((2 : ℝ) ^ i * r) ^ (-(s * p)) *
            ∑ l ∈ Finset.Icc 1 (i₀ - i), (2 : ℝ) ^ (-(l : ℝ) * (s * p - ε₀)) *
              (∑ k ∈ Finset.Icc i (i + l), b k) ^ p))) →
      ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ} {i₀ : ℕ}, 0 < r → 1 ≤ i₀ →
        ENNReal.ofReal (4 * ((2 : ℝ) ^ i₀ * r)) < ediam (univ : Set X) →
        ∀ {b : ℕ → ℝ}, (∀ k, 0 ≤ b k) → b 0 = 0 → ∀ {v : ℕ → X → ℝ},
          (∀ k ∈ Finset.Icc 1 i₀, IsCapAdmissible (dBall O r (k - 1)) (dBall O r k) (v k)) →
          ∑ i ∈ Finset.range i₀, ∫⁻ x in dAnn O r i, (fracInnerOn μ s q
              (fun z ↦ ∑ k ∈ Finset.Icc 1 i₀, b k * v k z) (upperSet O r i) x) ^ p ∂μ ≤
            ENNReal.ofReal C * ∑ m ∈ Finset.Icc 1 i₀, ENNReal.ofReal (b m ^ p) *
              (μ (dBall O r m) / ENNReal.ofReal (((2 : ℝ) ^ m * r) ^ (s * p))) :=
    fun {C₀} hC₀ hpt_all ↦ ⟨C₀ * C_UH, mul_pos hC₀ hCUH, fun {r i₀} hr _ hdiam {b} hb hb0 {v} hv ↦
      sum_row_ennreal_le_ball O hr hC₀.le hCUH.le (Finset.range i₀) _
        (fun i ↦ μ.real (dAnn O r i) * ((2 : ℝ) ^ i * r) ^ (-(s * p)) *
          ∑ l ∈ Finset.Icc 1 (i₀ - i), (2 : ℝ) ^ (-(l : ℝ) * (s * p - ε₀)) *
            (∑ k ∈ Finset.Icc i (i + l), b k) ^ p)
        (fun i _ ↦ mul_nonneg (mul_nonneg measureReal_nonneg (by positivity))
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ hb _) _)))
        (fun i hi ↦ (setLIntegral_mono' (dAnn_measurableSet O r i) (hpt_all hr hb hv i hi)).trans
          (by rw [setLIntegral_const, measure_dAnn_eq_ofReal μ O r i, ← ENNReal.ofReal_mul
                  (mul_nonneg hC₀.le (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
                    mul_nonneg (by positivity)
                      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ hb _) _))))]
              exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))))
        hb (hUH hr hdiam hb hb0)⟩
  by_cases htop : q = ⊤
  · subst htop; refine hfinish (show 0 < (4 : ℝ) ^ (s * p) by positivity)
      fun {r i₀} hr {b} hb {v} hv i hi x hx ↦ ?_
    have hii₀ : i < i₀ := Finset.mem_range.mp hi
    have hbs : ∀ a c, 0 ≤ ∑ k ∈ Finset.Icc a c, b k := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hb _
    let f : ℕ → ℝ := fun j ↦ ((2 : ℝ) ^ j * r) ^ (-s) * ∑ k ∈ Finset.Icc i j, b k
    have hne : (Finset.Icc (i + 1) i₀).Nonempty := ⟨i₀, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
    let M : ℝ := (Finset.Icc (i + 1) i₀).sup' hne f
    have hM0 : 0 ≤ M := (mul_nonneg (by positivity) (hbs i i₀)).trans
      (Finset.le_sup' f (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩ : i₀ ∈ Finset.Icc (i + 1) i₀))
    have hker : ∀ y ∈ upperSet O r i, dist x y ≠ 0 →
        |(∑ k ∈ Finset.Icc 1 i₀, b k * v k x) - ∑ k ∈ Finset.Icc 1 i₀, b k * v k y| /
          dist x y ^ s ≤ (4 : ℝ) ^ s * M := fun y hy _ ↦ by
      rcases upperSet_subset hr hy with hy_in | hy_out
      · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hy_in; obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
        exact ((div_le_div₀ (hbs i j) (abs_comb_sub_dAnn hr (by omega) hj2 hb hv hx hyj)
          (by positivity) (Real.rpow_le_rpow (by positivity) (dist_dAnn_ge hr hj1 hx hyj).1
            hs0.le)).trans_eq (by
          rw [Real.div_rpow (by positivity) zero_le_four, div_div_eq_mul_div,
            mul_comm _ ((4 : ℝ) ^ s), div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
          dsimp [f]; ring)).trans (mul_le_mul_of_nonneg_left (Finset.le_sup' f (Finset.mem_Icc.mpr
          ⟨by omega, hj2⟩ : j ∈ Finset.Icc (i + 1) i₀)) (by positivity))
      · have hpos0 : (0 : ℝ) < (2 : ℝ) ^ i₀ * r := by positivity
        exact ((div_le_div₀ (hbs i i₀) (abs_comb_sub_dAnn_compl hr hii₀.le hb hv hx hy_out)
          (by positivity) (Real.rpow_le_rpow (by positivity)
            ((by linarith : (2 : ℝ) ^ i₀ * r / 4 ≤ (2 : ℝ) ^ i₀ * r / 2).trans
              (dist_dAnn_compl_ge hr hii₀ hx hy_out).1) hs0.le)).trans_eq (by
          rw [Real.div_rpow (by positivity) zero_le_four, div_div_eq_mul_div,
            mul_comm _ ((4 : ℝ) ^ s), div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
          dsimp [f]; ring)).trans (mul_le_mul_of_nonneg_left (Finset.le_sup' f (Finset.mem_Icc.mpr
          ⟨by omega, le_rfl⟩ : i₀ ∈ Finset.Icc (i + 1) i₀)) (by positivity))
    refine (essSup_indicator_rpow_le hp0 (by positivity) hker).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.mul_rpow (by positivity) hM0, ← Real.rpow_mul zero_le_four]
    refine mul_le_mul_of_nonneg_left ((real_sup'_rpow_le_sum _ hne f (fun _ _ ↦
      mul_nonneg (by positivity) (hbs _ _)) hp0).trans ((le_of_eq ?_).trans
        (hterm_mono hr i i₀ b hb))) (by positivity)
    rw [Finset.mul_sum, sum_Icc_add_shift i i₀]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1; dsimp [f]
    rw [Real.mul_rpow (by positivity) (hbs i (i + l)), ← Real.rpow_mul (by positivity), neg_mul,
      two_pow_mul_split (by omega : i ≤ i + l) r, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul zero_le_two, Nat.add_sub_cancel_left, mul_neg, ← neg_mul]; ring
  · set qR : ℝ := q.toReal; have hqr : 0 < qR := ENNReal.toReal_pos hq.ne' htop
    let K : ℝ := (cD : ℝ) ^ 6 * (4 : ℝ) ^ (s * qR) +
      (cD : ℝ) ^ 8 * (2 : ℝ) ^ (s * qR) * (1 - (2 : ℝ) ^ (-(s * qR)))⁻¹
    have hK : 0 < K := add_pos (by positivity) (mul_pos (by positivity) (inv_pos.mpr (sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (mul_pos hs0 hqr))))))
    have hpq_pos : 0 < p / qR := div_pos hp0 hqr
    by_cases hpq : p ≤ qR
    · refine hfinish (Real.rpow_pos_of_pos hK (p / qR))
        fun {r i₀} hr {b} hb {v} hv i hi x hx ↦ ?_
      have hbs : ∀ a c, 0 ≤ ∑ k ∈ Finset.Icc a c, b k := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hb _
      have hS0 : 0 ≤ ∑ j ∈ Finset.Icc (i + 1) i₀,
          ((2 : ℝ) ^ j * r) ^ (-(s * qR)) * (∑ k ∈ Finset.Icc i j, b k) ^ qR :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (hbs i _) _)
      rw [fracInnerOn_of_ne_top _ _ htop, ← ENNReal.rpow_mul, one_div_mul_eq_div]
      refine (ENNReal.rpow_le_rpow (fracKernel_upperSet_le hD hcD O hs0 hqr hr hb hv hi hx)
        hpq_pos.le).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK.le hS0) hpq_pos.le, Real.mul_rpow hK.le hS0]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        ((real_rpow_sum_le_sum_rpow _ _ (fun _ _ ↦ mul_nonneg (by positivity)
          (Real.rpow_nonneg (hbs _ _) _)) hpq_pos ((div_le_one hqr).mpr hpq)).trans
          ((le_of_eq ?_).trans (hterm_mono hr i i₀ b hb))) (by positivity))
      rw [Finset.mul_sum, sum_Icc_add_shift i i₀]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (hbs i (i + l)) _),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (hbs i (i + l)),
        show -(s * qR) * (p / qR) = -(s * p) by field_simp [hqr.ne'],
        show qR * (p / qR) = p by field_simp [hqr.ne'],
        two_pow_mul_split (by omega : i ≤ i + l) r, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul zero_le_two, Nat.add_sub_cancel_left, mul_neg, ← neg_mul]; ring
    · have hqp : qR < p := lt_of_not_ge hpq
      let θ : ℝ := p / qR; have hθ1 : 1 < θ := (one_lt_div hqr).mpr hqp
      let δ : ℝ := ε₀ * qR / p; have hδ : 0 < δ := by positivity
      have hδθ : δ * θ = ε₀ := by dsimp [δ, θ]; field_simp [hp0.ne', hqr.ne']
      let C_h : ℝ := (1 - (2 : ℝ) ^ (-(δ * (θ / (θ - 1)))))⁻¹ ^ (θ - 1)
      have hCh_pos : 0 < C_h := Real.rpow_pos_of_pos (inv_pos.mpr (sub_pos.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
          (neg_lt_zero.mpr (mul_pos hδ (div_pos (zero_lt_one.trans hθ1) (sub_pos.mpr hθ1))))))) _
      refine hfinish (show 0 < K ^ θ * C_h by positivity)
        fun {r i₀} hr {b} hb {v} hv i hi x hx ↦ ?_
      have hbs : ∀ a c, 0 ≤ ∑ k ∈ Finset.Icc a c, b k := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hb _
      let f : ℕ → ℝ := fun j ↦ ((2 : ℝ) ^ j * r) ^ (-(s * qR)) * (∑ k ∈ Finset.Icc i j, b k) ^ qR
      have hf0 : ∀ j, 0 ≤ f j := fun j ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (hbs i j) _)
      have hS0 : 0 ≤ ∑ j ∈ Finset.Icc (i + 1) i₀, f j := Finset.sum_nonneg fun j _ ↦ hf0 j
      have hsum_eq : (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ) * δ * θ) *
            ∑ j ∈ Finset.Icc (i + 1) i₀, (2 : ℝ) ^ ((j : ℝ) * δ * θ) * f j ^ θ ≤
          ((2 : ℝ) ^ i * r) ^ (-(s * p)) * ∑ l ∈ Finset.Icc 1 (i₀ - i),
            (2 : ℝ) ^ (-(l : ℝ) * (s * p - ε₀)) * (∑ k ∈ Finset.Icc i (i + l), b k) ^ p := by
        rw [Finset.mul_sum]
        conv_rhs =>
          rw [show (∑ l ∈ Finset.Icc 1 (i₀ - i), (2 : ℝ) ^ (-(l : ℝ) * (s * p - ε₀)) *
              (∑ k ∈ Finset.Icc i (i + l), b k) ^ p) =
            ∑ l ∈ Finset.Icc 1 (i₀ - i), (2 : ℝ) ^ (-((i + l - i : ℕ) : ℝ) * (s * p - ε₀)) *
              (∑ k ∈ Finset.Icc i (i + l), b k) ^ p from
              Finset.sum_congr rfl fun l _ ↦ by rw [Nat.add_sub_cancel_left],
            ← sum_Icc_add_shift i i₀ (fun j ↦
              (2 : ℝ) ^ (-((j - i : ℕ) : ℝ) * (s * p - ε₀)) * (∑ k ∈ Finset.Icc i j, b k) ^ p),
            Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hij1 : i + 1 ≤ j := (Finset.mem_Icc.mp hj).1; have hij : i ≤ j := by omega
        have hf_θ : f j ^ θ = ((2 : ℝ) ^ j * r) ^ (-(s * p)) *
            (∑ k ∈ Finset.Icc i j, b k) ^ p := by
          dsimp [f]; rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (hbs i j) _),
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (hbs i j),
            show -(s * qR) * θ = -(s * p) by dsimp [θ]; field_simp [hqr.ne'],
            show qR * θ = p by dsimp [θ]; field_simp [hqr.ne']]
        have h2_le : (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ) * δ * θ) * (2 : ℝ) ^ ((j : ℝ) * δ * θ) ≤
            (2 : ℝ) ^ (((j - i : ℕ) : ℝ) * ε₀) := by
          rw [← Real.rpow_add zero_lt_two]; refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have hcast : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := Nat.cast_sub hij
          rw [show -((i + 1 : ℕ) : ℝ) * δ * θ + (j : ℝ) * δ * θ =
              ((j : ℝ) - ((i : ℝ) + 1)) * (δ * θ) by push_cast; ring, hδθ, hcast]
          exact mul_le_mul_of_nonneg_right (by linarith) hε₀.le
        have hrad : (2 : ℝ) ^ (((j - i : ℕ) : ℝ) * ε₀) * ((2 : ℝ) ^ j * r) ^ (-(s * p)) =
            ((2 : ℝ) ^ i * r) ^ (-(s * p)) * (2 : ℝ) ^ (-((j - i : ℕ) : ℝ) * (s * p - ε₀)) := by
          rw [two_pow_mul_split hij r, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul zero_le_two, ← mul_assoc, ← Real.rpow_add zero_lt_two,
            mul_comm _ (((2 : ℝ) ^ i * r) ^ (-(s * p)))]; congr 2; ring
        calc _ = ((2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ) * δ * θ) * (2 : ℝ) ^ ((j : ℝ) * δ * θ)) * f j ^ θ :=
              by ring
          _ ≤ (2 : ℝ) ^ (((j - i : ℕ) : ℝ) * ε₀) * f j ^ θ :=
              mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg (hf0 j) _)
          _ = (((2 : ℝ) ^ (((j - i : ℕ) : ℝ) * ε₀) * ((2 : ℝ) ^ j * r) ^ (-(s * p))) *
                (∑ k ∈ Finset.Icc i j, b k) ^ p) := by rw [hf_θ]; ring
          _ = _ := by rw [hrad]; ring
      have hS_pow : (∑ j ∈ Finset.Icc (i + 1) i₀, f j) ^ θ ≤ C_h * (((2 : ℝ) ^ i * r) ^ (-(s * p)) *
          ∑ l ∈ Finset.Icc 1 (i₀ - i), (2 : ℝ) ^ (-(l : ℝ) * (s * p - ε₀)) *
            (∑ k ∈ Finset.Icc i (i + l), b k) ^ p) :=
        ((real_holder_Icc_weight_rpow hθ1 hδ (i + 1) i₀ f fun j _ ↦ hf0 j).trans_eq
          (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left hsum_eq hCh_pos.le)
      rw [fracInnerOn_of_ne_top _ _ htop, ← ENNReal.rpow_mul, one_div_mul_eq_div]
      refine (ENNReal.rpow_le_rpow (fracKernel_upperSet_le hD hcD O hs0 hqr hr hb hv hi hx)
        hpq_pos.le).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK.le hS0) hpq_pos.le, Real.mul_rpow hK.le hS0]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hS_pow (by positivity)).trans_eq
        (by dsimp [θ]; ring))

end DiagAndUpper

end Papers.arxiv_2610_24752

end
