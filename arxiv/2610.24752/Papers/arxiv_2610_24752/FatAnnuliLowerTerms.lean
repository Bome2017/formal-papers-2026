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
import Papers.arxiv_2610_24752.FatAnnuliUpper

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Lower-Tail Dyadic Energy Estimates for Convex Combinations

Proves the shell and full lower-tail dyadic energy estimates (`energy_lower_terms_le`) for
convex combinations of single-scale admissible functions (`Theorem 3.8`, `thm0_1.9`,
`main.tex:1405-1546`) under standard Lean axioms.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_24752

section LowerTerms

theorem sum_range_lowerBall_eq_Icc {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (O : X) (s : ℝ) {p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    (r : ℝ) (i₀ : ℕ) (u : X → ℝ) :
    ∑ i ∈ Finset.range (i₀ + 1),
        ∫⁻ x in dAnn O r i, (fracInnerOn μ s q u (lowerBall O r i) x) ^ p ∂μ =
      ∑ i ∈ Finset.Icc 2 i₀,
        ∫⁻ x in dAnn O r i, (fracInnerOn μ s q u (dBall O r (i - 2)) x) ^ p ∂μ := by
  have hsub : Finset.Icc 2 i₀ ⊆ Finset.range (i₀ + 1) := fun i hi ↦ by
    simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
  rw [← Finset.sum_sdiff hsub, Finset.sum_eq_zero (fun i hi ↦ ?_), zero_add]
  · exact Finset.sum_congr rfl fun i hi ↦ by
      simp only [lowerBall_def, (Finset.mem_Icc.mp hi).1, ↓reduceIte]
  · simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hi
    have hlb : lowerBall O r i = ∅ := by simp [lowerBall_def, show ¬ 2 ≤ i by omega]
    have hpt0 : ∀ x, (fracInnerOn μ s q u ∅ x) ^ p = 0 := fun x ↦ by
      by_cases htop : q = ⊤
      · subst htop; have hess : fracInnerOn μ s ⊤ u ∅ x = 0 := by
          rw [fracInnerOn_top, indicator_empty]
          exact le_zero_iff.mp (essSup_le_of_ae_le 0 (Eventually.of_forall fun _ ↦ le_rfl))
        rw [hess, ENNReal.zero_rpow_of_pos hp]
      · simp only [fracInnerOn_of_ne_top _ _ htop, setLIntegral_empty, one_div]
        rw [ENNReal.zero_rpow_of_pos (inv_pos.mpr (ENNReal.toReal_pos hq.ne' htop)),
          ENNReal.zero_rpow_of_pos hp]
    simp [hlb, hpt0]

theorem fracInnerOn_lower_shell_top_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (O : X) {s p r K_r C_μ : ℝ} (hs : 0 < s) (hp : 0 < p)
    (hr : 0 < r) (hKr : 0 < K_r) (hCμ : 0 ≤ C_μ) {u : X → ℝ} {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    {E S : Set X} (hE : MeasurableSet E) {c n_lim M : ℕ}
    (hS : S ⊆ ⋃ j ∈ Finset.range n_lim, dAnn O r j)
    (hμE : μ E ≤ ENNReal.ofReal C_μ * μ (dBall O r c))
    (hpt : ∀ x ∈ E, ∀ j ∈ Finset.range n_lim, ∀ y ∈ dAnn O r j,
      (2 : ℝ) ^ c * r / K_r ≤ dist x y ∧ |u x - u y| ≤ ∑ k ∈ Finset.Icc 1 M, b k) :
    ∫⁻ x in E, (fracInnerOn μ s ⊤ u S x) ^ p ∂μ ≤
      ENNReal.ofReal (K_r ^ (s * p) * C_μ * (∑ k ∈ Finset.Icc 1 M, b k) ^ p) *
        (ENNReal.ofReal (((2 : ℝ) ^ c * r) ^ (-(s * p))) * μ (dBall O r c)) := by
  have hbs : 0 ≤ ∑ k ∈ Finset.Icc 1 M, b k := Finset.sum_nonneg fun _ _ ↦ hb _
  let B : ℝ := K_r ^ s * (((2 : ℝ) ^ c * r) ^ (-s) * ∑ k ∈ Finset.Icc 1 M, b k)
  have hB : 0 ≤ B := mul_nonneg (by positivity) (mul_nonneg (by positivity) hbs)
  have hpt_ess : ∀ x ∈ E, (fracInnerOn μ s ⊤ u S x) ^ p ≤ ENNReal.ofReal (B ^ p) := fun x hx ↦
    essSup_indicator_rpow_le hp hB fun y hy _ ↦ by
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp (hS hy); obtain ⟨hdist, hub⟩ := hpt x hx j hj y hyj
      refine (div_le_div₀ hbs hub (by positivity)
        (Real.rpow_le_rpow (by positivity) hdist hs.le)).trans_eq ?_
      rw [Real.div_rpow (by positivity) hKr.le, div_div_eq_mul_div, mul_comm _ (K_r ^ s),
        div_eq_mul_inv, ← Real.rpow_neg (by positivity)]; dsimp [B]; ring
  refine ((setLIntegral_mono' hE hpt_ess).trans
    ((setLIntegral_const E (ENNReal.ofReal (B ^ p))).le.trans
      (mul_le_mul_of_nonneg_left hμE zero_le))).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hB _),
    ← mul_assoc (ENNReal.ofReal (K_r ^ (s * p) * C_μ * (∑ k ∈ Finset.Icc 1 M, b k) ^ p)),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity) hCμ)
      (Real.rpow_nonneg hbs _))]
  congr 2; dsimp [B]
  rw [Real.mul_rpow (by positivity) (mul_nonneg (by positivity) hbs),
    Real.mul_rpow (by positivity) hbs, ← Real.rpow_mul hKr.le, ← Real.rpow_mul (by positivity),
    show -s * p = -(s * p) by ring]; ring

theorem fracInnerOn_lower_shell_lt_top_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {cD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (hcD : 1 ≤ cD) (O : X) {s p : ℝ} (hs : 0 < s) (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    (htop : q ≠ ⊤) {r K_r C_μ : ℝ} (hr : 0 < r) (hKr : 0 < K_r)
    {u : X → ℝ} {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) {E S : Set X} (hE : MeasurableSet E)
    {c n_lim M : ℕ} (hS : S ⊆ ⋃ j ∈ Finset.range n_lim, dAnn O r j)
    (hμE : μ E ≤ ENNReal.ofReal C_μ * μ (dBall O r c))
    (hx8 : ∀ x ∈ E, dist O x + (2 : ℝ) ^ c * r ≤ 8 * ((2 : ℝ) ^ c * r / K_r))
    (hpt : ∀ x ∈ E, ∀ j ∈ Finset.range n_lim, ∀ y ∈ dAnn O r j,
      (2 : ℝ) ^ c * r / K_r ≤ dist x y ∧ |u x - u y| ≤ ∑ k ∈ Finset.Icc j M, b k) :
    ∫⁻ x in E, (fracInnerOn μ s q u S x) ^ p ∂μ ≤
      ENNReal.ofReal ((cD : ℝ) ^ (6 * (p / q.toReal)) * K_r ^ (s * p) * C_μ *
        (∑ j ∈ Finset.range n_lim, μ.real (dAnn O r j) *
          (∑ k ∈ Finset.Icc j M, b k) ^ q.toReal) ^ (p / q.toReal)) *
        (ENNReal.ofReal (((2 : ℝ) ^ c * r) ^ (-(s * p))) * μ (dBall O r c) ^ oneSubDivQ p q) := by
  set qR : ℝ := q.toReal; have hqr : 0 < qR := ENNReal.toReal_pos hq.ne' htop
  have hpq : 0 < p / qR := div_pos hp hqr
  have hbs : ∀ a c', 0 ≤ ∑ k ∈ Finset.Icc a c', b k := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hb _
  let T : ℝ := ∑ j ∈ Finset.range n_lim, μ.real (dAnn O r j) * (∑ k ∈ Finset.Icc j M, b k) ^ qR
  have hT : 0 ≤ T := Finset.sum_nonneg fun j _ ↦
    mul_nonneg measureReal_nonneg (Real.rpow_nonneg (hbs j M) _)
  have hpt_int : ∀ x ∈ E, (fracInnerOn μ s q u S x) ^ p ≤
      ENNReal.ofReal ((cD : ℝ) ^ (6 * (p / qR)) * K_r ^ (s * p) * T ^ (p / qR)) *
        (ENNReal.ofReal (((2 : ℝ) ^ c * r) ^ (-(s * p))) * (μ (dBall O r c)) ^ (-(p / qR))) :=
    fun x hx ↦ by
      have hint : ∫⁻ y in S, fracKernel μ s qR u x y ∂μ ≤
          (cD : ℝ≥0∞) ^ 6 * ENNReal.ofReal (K_r ^ (s * qR) * ((2 : ℝ) ^ c * r) ^ (-(s * qR))) *
            (μ (dBall O r c))⁻¹ * ENNReal.ofReal T := by
        calc ∫⁻ y in S, fracKernel μ s qR u x y ∂μ
          _ ≤ ∫⁻ y in ⋃ j ∈ Finset.range n_lim, dAnn O r j, fracKernel μ s qR u x y ∂μ :=
              lintegral_mono_set hS
          _ ≤ ∑ j ∈ Finset.range n_lim, ∫⁻ y in dAnn O r j, fracKernel μ s qR u x y ∂μ :=
              setLIntegral_biUnion_finset_le _ _ _ _
          _ ≤ ∑ j ∈ Finset.range n_lim, (cD : ℝ≥0∞) ^ 6 *
                ENNReal.ofReal (K_r ^ (s * qR) * ((2 : ℝ) ^ c * r) ^ (-(s * qR))) *
                (μ (dBall O r c))⁻¹ *
                ENNReal.ofReal (μ.real (dAnn O r j) * (∑ k ∈ Finset.Icc j M, b k) ^ qR) :=
              Finset.sum_le_sum fun j hj ↦ by
                refine (setLIntegral_fracKernel_ann_le hD hcD hs hqr (by positivity) (u := u)
                  (dAnn_measurableSet O r j) (hx8 x hx) (hpt x hx j hj)).trans_eq ?_
                rw [measure_dAnn_eq_ofReal μ O r j, Real.div_rpow (by positivity) hKr.le,
                  Real.rpow_neg hKr.le, div_inv_eq_mul, mul_comm (((2 : ℝ) ^ c * r) ^ (-(s * qR))),
                  ENNReal.ofReal_mul (mul_nonneg (by positivity) (by positivity)),
                  ENNReal.ofReal_mul measureReal_nonneg, ← dBall_def O r c]; ring
          _ = _ := by
              rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦
                mul_nonneg measureReal_nonneg (Real.rpow_nonneg (hbs j M) _)]
      rw [fracInnerOn_of_ne_top _ _ htop, ← ENNReal.rpow_mul, one_div_mul_eq_div]
      refine (ENNReal.rpow_le_rpow hint hpq.le).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.le, ENNReal.mul_rpow_of_nonneg _ _ hpq.le,
        ENNReal.mul_rpow_of_nonneg _ _ hpq.le, coe_pow_eq_ofReal 6,
        ENNReal.ofReal_rpow_of_pos (by exact_mod_cast pow_pos (zero_lt_one.trans_le hcD) 6),
        ← Real.rpow_natCast (cD : ℝ) 6, ← Real.rpow_mul (NNReal.coe_nonneg cD),
        show ((6 : ℕ) : ℝ) * (p / qR) = 6 * (p / qR) by norm_num,
        ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hKr.le, ← Real.rpow_mul (by positivity),
        show s * qR * (p / qR) = s * p by field_simp [hqr.ne'],
        show -(s * qR) * (p / qR) = -(s * p) by field_simp [hqr.ne'],
        ENNReal.ofReal_mul (by positivity), ENNReal.inv_rpow, ← ENNReal.rpow_neg,
        ENNReal.ofReal_rpow_of_nonneg hT hpq.le]
      calc _ = (ENNReal.ofReal ((cD : ℝ) ^ (6 * (p / qR))) * ENNReal.ofReal (K_r ^ (s * p)) *
              ENNReal.ofReal (T ^ (p / qR))) * (ENNReal.ofReal (((2 : ℝ) ^ c * r) ^ (-(s * p))) *
                (μ (dBall O r c)) ^ (-(p / qR))) := by ring
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hμ_rpow : μ (dBall O r c) * (μ (dBall O r c)) ^ (-(p / qR)) =
      μ (dBall O r c) ^ oneSubDivQ p q := by
    rw [dBall_def]
    nth_rw 1 [← ENNReal.rpow_one (μ (ball O ((2 : ℝ) ^ c * r)))]
    rw [← ENNReal.rpow_add 1 (-(p / qR)) (measure_ball_pos_of_openPos μ O (by positivity)).ne'
      measure_ball_ne_top_of_bounded, oneSubDivQ_of_ne_top htop, sub_eq_add_neg]
  refine ((setLIntegral_mono' hE hpt_int).trans
    ((setLIntegral_const E _).le.trans
      (mul_le_mul_of_nonneg_left hμE zero_le))).trans_eq ?_
  calc _ = (ENNReal.ofReal ((cD : ℝ) ^ (6 * (p / qR)) * K_r ^ (s * p) * T ^ (p / qR)) *
          ENNReal.ofReal C_μ) * (ENNReal.ofReal (((2 : ℝ) ^ c * r) ^ (-(s * p))) *
          (μ (dBall O r c) * (μ (dBall O r c)) ^ (-(p / qR)))) := by ring
    _ = _ := by
      rw [hμ_rpow, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg hT _))]
      congr 2; ring

theorem energy_lower_terms_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (O : X)
    {s p : ℝ} (hs0 : 0 < s) (hp1 : 1 < p) {q : ℝ≥0∞} (hq : 0 < q)
    {C_DT : ℝ} (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ} {i₀ : ℕ}, 0 < r → 1 ≤ i₀ →
      ENNReal.ofReal (4 * ((2 : ℝ) ^ i₀ * r)) < ediam (univ : Set X) →
      ∀ {b : ℕ → ℝ}, (∀ k, 0 ≤ b k) → b 0 = 0 → ∀ {v : ℕ → X → ℝ},
        (∀ k ∈ Finset.Icc 1 i₀, IsCapAdmissible (dBall O r (k - 1)) (dBall O r k) (v k)) →
        let u : X → ℝ := fun z ↦ ∑ k ∈ Finset.Icc 1 i₀, b k * v k z
        (∑ i ∈ Finset.range (i₀ + 1),
            ∫⁻ x in dAnn O r i, (fracInnerOn μ s q u (lowerBall O r i) x) ^ p ∂μ) +
          ∫⁻ x in (dBall O r i₀)ᶜ, (fracInnerOn μ s q u (dBall O r (i₀ - 1)) x) ^ p ∂μ ≤
          ENNReal.ofReal C * ∑ m ∈ Finset.Icc 1 i₀,
            ENNReal.ofReal (b m ^ p) *
              (μ (dBall O r m) / ENNReal.ofReal (((2 : ℝ) ^ m * r) ^ (s * p))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1; have hcD : 1 ≤ cD := one_le_cD_at hD O
  obtain ⟨C_DT', hDT'⟩ : ∃ C_DT', HasDyadicTail μ O s p q C_DT' := hTail.elim
    (fun hqp ↦ ⟨_, hasDyadicTail_inv_one_sub_of_ge μ O hs0 hq hqp⟩) (fun h ↦ ⟨C_DT, h⟩)
  have hCDT_pos : 0 < C_DT' := zero_lt_one.trans_le (hasDyadicTail_iff.mp hDT').1
  have hdb_m : ∀ {r : ℝ} {m : ℕ}, 0 < r → μ (dBall O r (m + 1) \ dBall O r m) ≤
      ENNReal.ofReal ((cD : ℝ) ^ 2) * μ (dBall O r m) := fun {r m} hr ↦
    (measure_mono sdiff_subset).trans (by
      rw [← coe_pow_eq_ofReal 2, dBall_def, dBall_def, pow_succ', mul_assoc]
      exact hD.measure_ball_two_mul_le O (by positivity))
  by_cases htop : q = ⊤
  · subst htop
    obtain ⟨C_H, hCH, hhardy⟩ := hardy_real_of_tail_decay (C_DT := C_DT') hp1
    let C₁ : ℝ := (4 : ℝ) ^ (s * p) + (2 : ℝ) ^ (s * p) * (cD : ℝ) ^ 2 * C_DT'
    have hC₁ : 0 < C₁ := by positivity
    refine ⟨C₁ * C_H, mul_pos hC₁ hCH, fun {r i₀} hr hi₀ hdiam {b} hb hb0 {v} hv ↦ ?_⟩
    dsimp only
    let u : X → ℝ := fun z ↦ ∑ k ∈ Finset.Icc 1 i₀, b k * v k z
    have hbs : ∀ a c, 0 ≤ ∑ k ∈ Finset.Icc a c, b k := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hb _
    have hb_sub : ∀ a c, ∑ k ∈ Finset.Icc a c, b k ≤ ∑ k ∈ Finset.Icc 1 c, b k := fun a c ↦ by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (t := insert 0 (Finset.Icc 1 c))
        (fun k hk ↦ by simp only [Finset.mem_insert, Finset.mem_Icc] at hk ⊢; omega)
        fun _ _ _ ↦ hb _).trans ?_
      rw [Finset.sum_insert (by simp), hb0, zero_add]
    let f : ℕ → ℝ := fun i ↦
      μ.real (dBall O r i) * ((2 : ℝ) ^ i * r) ^ (-(s * p)) * (∑ k ∈ Finset.Icc 1 i, b k) ^ p
    have hf0 : ∀ i, 0 ≤ f i := fun i ↦
      mul_nonneg (mul_nonneg measureReal_nonneg (by positivity)) (Real.rpow_nonneg (hbs 1 i) _)
    have hI11 : ∀ i ∈ Finset.Icc 2 i₀,
        ∫⁻ x in dAnn O r i, (fracInnerOn μ s ⊤ u (dBall O r (i - 2)) x) ^ p ∂μ ≤
          ENNReal.ofReal ((4 : ℝ) ^ (s * p) * f i) := fun i hi ↦ by
      obtain ⟨hi2, hii₀⟩ := Finset.mem_Icc.mp hi
      have hsh := fracInnerOn_lower_shell_top_le (μ := μ) O hs0 hp0 hr four_pos zero_le_one hb
        (dAnn_measurableSet O r i) (S := dBall O r (i - 2)) (c := i) (n_lim := i - 1) (M := i)
        (C_μ := 1) (by rw [dBall_eq_biUnion_dAnn O hr (i - 2), show i - 2 + 1 = i - 1 by omega])
        (by rw [ENNReal.ofReal_one, one_mul]; exact measure_mono (dAnn_subset_dBall O r i))
        fun x hx j hj y hyj ↦ ⟨by rw [dist_comm]; exact (dist_dAnn_ge hr
          (by have := Finset.mem_range.mp hj; omega) hyj hx).1, by
          rw [abs_sub_comm]; exact (abs_comb_sub_dAnn hr (by have := Finset.mem_range.mp hj; omega)
            hii₀ hb hv hyj hx).trans (hb_sub j i)⟩
      refine hsh.trans_eq ?_
      rw [measure_dBall_eq_ofReal μ O r i, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg (hbs 1 i) _))]
      congr 1; dsimp [f]; ring
    have hI32 : ∫⁻ x in (dBall O r i₀)ᶜ, (fracInnerOn μ s ⊤ u (dBall O r (i₀ - 1)) x) ^ p ∂μ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (s * p) * (cD : ℝ) ^ 2 * C_DT' * f i₀) := by
      have hcompl := setLIntegral_compl_dBall_le (μ := μ) O hr i₀
        (fun x ↦ (fracInnerOn μ s ⊤ u (dBall O r (i₀ - 1)) x) ^ p)
        (C := ENNReal.ofReal ((2 : ℝ) ^ (s * p) * (cD : ℝ) ^ 2 *
          (∑ k ∈ Finset.Icc 1 i₀, b k) ^ p))
        (g := fun m ↦ ENNReal.ofReal (((2 : ℝ) ^ m * r) ^ (-(s * p))) * μ (dBall O r m))
        fun m ↦ fracInnerOn_lower_shell_top_le (μ := μ) O hs0 hp0 hr two_pos (by positivity) hb
          (E := dBall O r (m.1 + 1) \ dBall O r m.1)
          ((dBall_measurableSet O r _).diff (dBall_measurableSet O r _))
          (S := dBall O r (i₀ - 1)) (c := m.1) (n_lim := i₀) (M := i₀) (C_μ := (cD : ℝ) ^ 2)
          (by rw [dBall_eq_biUnion_dAnn O hr (i₀ - 1), Nat.sub_add_cancel hi₀]) (hdb_m hr)
          fun x hx j hj y hyj ↦ ⟨by rw [dist_comm]; exact (dist_dAnn_compl_ge hr
            (lt_of_lt_of_le (Finset.mem_range.mp hj) m.2.1) hyj hx.2).1, by
            rw [abs_sub_comm]
            exact (abs_comb_sub_dAnn_compl hr (Finset.mem_range.mp hj).le hb hv hyj
              fun hx0 ↦ hx.2 (dBall_subset_dBall_of_le O hr m.2.1 hx0)).trans (hb_sub j i₀)⟩
      have htail := hasDyadicTail_compl_le hDT' hr hdiam
      simp only [oneSubDivQ_top, ENNReal.rpow_one] at htail
      refine (hcompl.trans (mul_le_mul_of_nonneg_left htail zero_le)).trans_eq ?_
      rw [measure_dBall_eq_ofReal μ O r i₀, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hCDT_pos.le,
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg (hbs 1 i₀) _))]
      congr 1; dsimp [f]; ring
    have hcomb : (∑ i ∈ Finset.range (i₀ + 1),
          ∫⁻ x in dAnn O r i, (fracInnerOn μ s ⊤ u (lowerBall O r i) x) ^ p ∂μ) +
        ∫⁻ x in (dBall O r i₀)ᶜ, (fracInnerOn μ s ⊤ u (dBall O r (i₀ - 1)) x) ^ p ∂μ ≤
        ∑ i ∈ Finset.Icc 1 i₀, ENNReal.ofReal (C₁ * f i) := by
      rw [sum_range_lowerBall_eq_Icc μ O s hp0 hq r i₀ u]
      have h1 := (Finset.sum_le_sum hI11).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (t := Finset.Icc 1 i₀) (fun i hi ↦ Finset.mem_Icc.mpr
          ⟨by have := (Finset.mem_Icc.mp hi).1; omega, (Finset.mem_Icc.mp hi).2⟩)
        fun _ _ _ ↦ zero_le)
      have h2 := hI32.trans (Finset.single_le_sum
        (f := fun i ↦ ENNReal.ofReal ((2 : ℝ) ^ (s * p) * (cD : ℝ) ^ 2 * C_DT' * f i))
        (fun _ _ ↦ zero_le) (Finset.mem_Icc.mpr ⟨hi₀, le_rfl⟩))
      refine (add_le_add h1 h2).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (hf0 i))
        (mul_nonneg (by positivity) (hf0 i))]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp [C₁]; ring))
    exact hcomb.trans (sum_row_ennreal_le_ball O hr hC₁.le hCH.le (Finset.Icc 1 i₀) _ f
      (fun i _ ↦ hf0 i) (fun _ _ ↦ le_rfl) hb (hhardy i₀ (fun i ↦ μ.real (dBall O r i) *
        ((2 : ℝ) ^ i * r) ^ (-(s * p))) b
        (fun i _ ↦ mul_pos (by
          rw [dBall_def]; exact measureReal_ball_pos μ O (by positivity)) (by positivity))
        (fun k _ ↦ hb k) fun k hk ↦ by
          simpa only [oneSubDivQ_top, Real.rpow_one, mul_comm (μ.real _)] using
            hasDyadicTail_Icc_real_le hDT' hr (Finset.mem_Icc.mp hk).2 hdiam))
  · set qR : ℝ := q.toReal; have hqr : 0 < qR := ENNReal.toReal_pos hq.ne' htop
    have hpq_pos : 0 < p / qR := div_pos hp0 hqr
    have h1pq : oneSubDivQ p q = 1 - p / qR := oneSubDivQ_of_ne_top htop
    let C_a : ℝ := (cD : ℝ) ^ (6 * (p / qR)) * (4 : ℝ) ^ (s * p)
    let C_b : ℝ := (cD : ℝ) ^ (6 * (p / qR) + 2) * (2 : ℝ) ^ (s * p) * C_DT'
    have hCa : 0 < C_a := by positivity
    have hCb : 0 < C_b := by positivity
    have hC1 : 0 < C_a + C_b := add_pos hCa hCb
    have hcomb_base : ∀ {r : ℝ} {i₀ : ℕ}, 0 < r → 1 ≤ i₀ →
        ENNReal.ofReal (4 * ((2 : ℝ) ^ i₀ * r)) < ediam (univ : Set X) →
        ∀ {b : ℕ → ℝ}, (∀ k, 0 ≤ b k) → ∀ {v : ℕ → X → ℝ},
        (∀ k ∈ Finset.Icc 1 i₀, IsCapAdmissible (dBall O r (k - 1)) (dBall O r k) (v k)) →
        let u : X → ℝ := fun z ↦ ∑ k ∈ Finset.Icc 1 i₀, b k * v k z
        (∑ i ∈ Finset.range (i₀ + 1),
            ∫⁻ x in dAnn O r i, (fracInnerOn μ s q u (lowerBall O r i) x) ^ p ∂μ) +
          ∫⁻ x in (dBall O r i₀)ᶜ, (fracInnerOn μ s q u (dBall O r (i₀ - 1)) x) ^ p ∂μ ≤
          ∑ i ∈ Finset.Icc 1 i₀, ENNReal.ofReal ((C_a + C_b) *
            (μ.real (dBall O r i) ^ (1 - p / qR) * ((2 : ℝ) ^ i * r) ^ (-(s * p)) *
              (∑ j ∈ Finset.range i, μ.real (dAnn O r j) * (∑ k ∈ Finset.Icc j i, b k) ^ qR) ^
                (p / qR))) := by
      intro r i₀ hr hi₀ hdiam b hb v hv u
      have hbs : ∀ a c, 0 ≤ ∑ k ∈ Finset.Icc a c, b k := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hb _
      let T : ℕ → ℝ := fun i ↦
        ∑ j ∈ Finset.range i, μ.real (dAnn O r j) * (∑ k ∈ Finset.Icc j i, b k) ^ qR
      have hT0 : ∀ i, 0 ≤ T i := fun i ↦
        Finset.sum_nonneg fun j _ ↦ mul_nonneg measureReal_nonneg (Real.rpow_nonneg (hbs j i) _)
      let f : ℕ → ℝ := fun i ↦
        μ.real (dBall O r i) ^ (1 - p / qR) * ((2 : ℝ) ^ i * r) ^ (-(s * p)) * T i ^ (p / qR)
      have hf0 : ∀ i, 0 ≤ f i := fun i ↦ mul_nonneg
        (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (by positivity))
        (Real.rpow_nonneg (hT0 i) _)
      have hI11 : ∀ i ∈ Finset.Icc 2 i₀,
          ∫⁻ x in dAnn O r i, (fracInnerOn μ s q u (dBall O r (i - 2)) x) ^ p ∂μ ≤
            ENNReal.ofReal (C_a * f i) := fun i hi ↦ by
        obtain ⟨hi2, hii₀⟩ := Finset.mem_Icc.mp hi
        have hsh := fracInnerOn_lower_shell_lt_top_le hD hcD O hs0 hp0 hq htop hr four_pos
          hb (dAnn_measurableSet O r i) (S := dBall O r (i - 2)) (c := i)
          (n_lim := i - 1) (M := i) (C_μ := 1)
          (by rw [dBall_eq_biUnion_dAnn O hr (i - 2), show i - 2 + 1 = i - 1 by omega])
          (by rw [ENNReal.ofReal_one, one_mul]; exact measure_mono (dAnn_subset_dBall O r i))
          (fun x hx ↦ by
            have hxb : dist O x < (2 : ℝ) ^ i * r := by
              rw [dist_comm]
              exact mem_ball.mp (by rw [← dBall_def]; exact dAnn_subset_dBall O r i hx)
            linarith [show (0 : ℝ) < (2 : ℝ) ^ i * r by positivity])
          fun x hx j hj y hyj ↦ ⟨by rw [dist_comm]; exact (dist_dAnn_ge hr
            (by have := Finset.mem_range.mp hj; omega) hyj hx).1, by
            rw [abs_sub_comm]; exact abs_comb_sub_dAnn hr
              (by have := Finset.mem_range.mp hj; omega) hii₀ hb hv hyj hx⟩
        have hT_sub : ∑ j ∈ Finset.range (i - 1), μ.real (dAnn O r j) *
            (∑ k ∈ Finset.Icc j i, b k) ^ qR ≤ T i :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_range.mpr
            (by have := Finset.mem_range.mp hj; omega)) fun j _ _ ↦
            mul_nonneg measureReal_nonneg (Real.rpow_nonneg (hbs j i) _)
        refine hsh.trans ?_
        rw [h1pq, measure_dBall_eq_ofReal μ O r i, dBall_def]
        rw [ENNReal.ofReal_rpow_of_pos (measureReal_ball_pos μ O (by positivity)),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
              mul_nonneg measureReal_nonneg (Real.rpow_nonneg (hbs _ i) _)) _))]
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg
            (Real.rpow_nonneg (hbs _ i) _)) hT_sub hpq_pos.le) (by positivity))
          (by positivity)).trans_eq (by dsimp [C_a, f]; rw [dBall_def]; ring))
      have hI32 : ∫⁻ x in (dBall O r i₀)ᶜ, (fracInnerOn μ s q u (dBall O r (i₀ - 1)) x) ^ p ∂μ ≤
          ENNReal.ofReal (C_b * f i₀) := by
        have hcompl := setLIntegral_compl_dBall_le (μ := μ) O hr i₀
          (fun x ↦ (fracInnerOn μ s q u (dBall O r (i₀ - 1)) x) ^ p)
          (C := ENNReal.ofReal ((cD : ℝ) ^ (6 * (p / qR)) * (2 : ℝ) ^ (s * p) *
            (cD : ℝ) ^ 2 * T i₀ ^ (p / qR)))
          (g := fun m ↦ ENNReal.ofReal (((2 : ℝ) ^ m * r) ^ (-(s * p))) *
            μ (dBall O r m) ^ oneSubDivQ p q) fun m ↦
            fracInnerOn_lower_shell_lt_top_le hD hcD O hs0 hp0 hq htop hr two_pos
              hb (E := dBall O r (m.1 + 1) \ dBall O r m.1)
              ((dBall_measurableSet O r _).diff (dBall_measurableSet O r _))
              (S := dBall O r (i₀ - 1)) (c := m.1) (n_lim := i₀) (M := i₀) (C_μ := (cD : ℝ) ^ 2)
              (by rw [dBall_eq_biUnion_dAnn O hr (i₀ - 1), Nat.sub_add_cancel hi₀]) (hdb_m hr)
              (fun x hx ↦ by
                have hxb : dist O x < (2 : ℝ) ^ (m.1 + 1) * r := by
                  rw [dBall_def] at hx; simpa [mem_ball, dist_comm] using hx.1
                have h2m : (2 : ℝ) ^ (m.1 + 1) * r = 2 * ((2 : ℝ) ^ m.1 * r) := by
                  rw [pow_succ']; ring
                linarith [show (0 : ℝ) < (2 : ℝ) ^ m.1 * r by positivity])
              fun x hx j hj y hyj ↦ ⟨by rw [dist_comm]; exact (dist_dAnn_compl_ge hr
                (lt_of_lt_of_le (Finset.mem_range.mp hj) m.2.1) hyj hx.2).1, by
                rw [abs_sub_comm]; exact abs_comb_sub_dAnn_compl hr (Finset.mem_range.mp hj).le hb
                  hv hyj fun hx0 ↦ hx.2 (dBall_subset_dBall_of_le O hr m.2.1 hx0)⟩
        refine (hcompl.trans (mul_le_mul_of_nonneg_left (hasDyadicTail_compl_le hDT' hr hdiam)
          zero_le)).trans_eq ?_
        rw [h1pq, measure_dBall_eq_ofReal μ O r i₀, dBall_def]
        rw [ENNReal.ofReal_rpow_of_pos (measureReal_ball_pos μ O (by positivity)),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hCDT_pos.le,
          ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg (hT0 i₀) _))]
        congr 1; dsimp [C_b, f]; rw [dBall_def]
        rw [show 6 * (p / qR) + 2 = 6 * (p / qR) + (2 : ℕ) by norm_num,
          Real.rpow_add (by exact_mod_cast zero_lt_one.trans_le hcD), Real.rpow_natCast]; ring
      rw [sum_range_lowerBall_eq_Icc μ O s hp0 hq r i₀ u]
      have h1 := (Finset.sum_le_sum hI11).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (t := Finset.Icc 1 i₀) (fun i hi ↦ Finset.mem_Icc.mpr
          ⟨by have := (Finset.mem_Icc.mp hi).1; omega, (Finset.mem_Icc.mp hi).2⟩)
        fun _ _ _ ↦ zero_le)
      have h2 := hI32.trans (Finset.single_le_sum (f := fun i ↦ ENNReal.ofReal (C_b * f i))
        (fun _ _ ↦ zero_le) (Finset.mem_Icc.mpr ⟨hi₀, le_rfl⟩))
      refine (add_le_add h1 h2).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← ENNReal.ofReal_add (mul_nonneg hCa.le (hf0 i)) (mul_nonneg hCb.le (hf0 i))]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    by_cases hpq : p ≤ qR
    · obtain ⟨C_hold, hChold, hhold⟩ := sum_dAnn_holder_real_le hRD O hp1 hp0 le_rfl hpq_pos
      refine ⟨(C_a + C_b) * (C_hold * C_DT'), by positivity,
        fun {r i₀} hr hi₀ hdiam {b} hb hb0 {v} hv ↦ ?_⟩
      dsimp only
      have hbs : ∀ a c, 0 ≤ ∑ k ∈ Finset.Icc a c, b k := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hb _
      have hstep1 : ∀ i ∈ Finset.Icc 1 i₀,
          (∑ j ∈ Finset.range i, μ.real (dAnn O r j) * (∑ k ∈ Finset.Icc j i, b k) ^ qR) ^
            (p / qR) ≤ C_hold * ∑ k ∈ Finset.Icc 1 i, μ.real (dBall O r k) ^ (p / qR) * b k ^ p :=
        fun i hi ↦ by
          have hsum_rew : ∑ j ∈ Finset.range i,
              (μ.real (dAnn O r j) * (∑ k ∈ Finset.Icc j i, b k) ^ qR) ^ (p / qR) =
            ∑ j ∈ Finset.range i,
              μ.real (dAnn O r j) ^ (p / qR) * (∑ k ∈ Finset.Icc j i, b k) ^ p :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [Real.mul_rpow measureReal_nonneg (Real.rpow_nonneg (hbs j i) _),
                ← Real.rpow_mul (hbs j i), show qR * (p / qR) = p by field_simp [hqr.ne']]
          exact (real_rpow_sum_le_sum_rpow (Finset.range i) _ (fun j _ ↦
            mul_nonneg measureReal_nonneg (Real.rpow_nonneg (hbs j i) _)) hpq_pos
            ((div_le_one hqr).mpr hpq)).trans (hsum_rew ▸
              hhold hr hdiam hb hb0 (Finset.mem_Icc.mp hi).2)
      let w : ℕ → ℝ := fun i ↦ μ.real (dBall O r i) ^ (1 - p / qR) * ((2 : ℝ) ^ i * r) ^ (-(s * p))
      have hw0 : ∀ i, 0 ≤ w i := fun i ↦ mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
        (by positivity)
      have hreal : ∑ i ∈ Finset.Icc 1 i₀, w i * (∑ j ∈ Finset.range i, μ.real (dAnn O r j) *
            (∑ k ∈ Finset.Icc j i, b k) ^ qR) ^ (p / qR) ≤
          (C_hold * C_DT') * ∑ k ∈ Finset.Icc 1 i₀,
            μ.real (dBall O r k) * ((2 : ℝ) ^ k * r) ^ (-(s * p)) * b k ^ p := by
        calc _ ≤ ∑ i ∈ Finset.Icc 1 i₀, w i * (C_hold * ∑ k ∈ Finset.Icc 1 i,
                μ.real (dBall O r k) ^ (p / qR) * b k ^ p) :=
              Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hstep1 i hi) (hw0 i)
          _ = C_hold * ∑ i ∈ Finset.Icc 1 i₀, ∑ k ∈ Finset.Icc 1 i₀,
                if k ≤ i then (μ.real (dBall O r k) ^ (p / qR) * b k ^ p) * w i else 0 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [mul_left_comm, Finset.mul_sum, ← Finset.sum_filter,
                show (Finset.Icc 1 i₀).filter (fun k ↦ k ≤ i) = Finset.Icc 1 i by
                  ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
                  have := (Finset.mem_Icc.mp hi).2; omega]
              exact congrArg (C_hold * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
          _ = C_hold * ∑ k ∈ Finset.Icc 1 i₀, (μ.real (dBall O r k) ^ (p / qR) * b k ^ p) *
                ∑ i ∈ Finset.Icc k i₀, w i := by
              congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [← Finset.sum_filter, Finset.mul_sum,
                show (Finset.Icc 1 i₀).filter (fun i ↦ k ≤ i) = Finset.Icc k i₀ by
                  ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
                  have := (Finset.mem_Icc.mp hk).1; omega]
          _ ≤ C_hold * ∑ k ∈ Finset.Icc 1 i₀,
                (μ.real (dBall O r k) ^ (p / qR) * b k ^ p) * (C_DT' * w k) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (by
                have htail_k := hasDyadicTail_Icc_real_le hDT' hr (Finset.mem_Icc.mp hk).2 hdiam
                rw [h1pq] at htail_k
                exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans_le
                  (htail_k.trans_eq (by dsimp [w]; ring)))
                (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (Real.rpow_nonneg (hb k) _)))
                hChold.le
          _ = _ := by
              rw [mul_assoc C_hold C_DT']; refine congrArg (C_hold * ·) ?_; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hμk := measureReal_ball_pos μ O (by positivity : 0 < (2 : ℝ) ^ k * r)
              dsimp [w]; rw [dBall_def]
              rw [show (μ.real (ball O ((2 : ℝ) ^ k * r)) ^ (p / qR) * b k ^ p) *
                (C_DT' * (μ.real (ball O ((2 : ℝ) ^ k * r)) ^ (1 - p / qR) *
                  ((2 : ℝ) ^ k * r) ^ (-(s * p)))) = C_DT' *
                ((μ.real (ball O ((2 : ℝ) ^ k * r)) ^ (p / qR) *
                  μ.real (ball O ((2 : ℝ) ^ k * r)) ^ (1 - p / qR)) *
                  ((2 : ℝ) ^ k * r) ^ (-(s * p)) * b k ^ p) by ring,
                ← Real.rpow_add hμk, add_sub_cancel, Real.rpow_one]
      exact (hcomb_base hr hi₀ hdiam hb hv).trans (sum_row_ennreal_le_ball O hr hC1.le
        (mul_nonneg hChold.le hCDT_pos.le) (Finset.Icc 1 i₀) _
        (fun i ↦ w i * (∑ j ∈ Finset.range i, μ.real (dAnn O r j) *
          (∑ k ∈ Finset.Icc j i, b k) ^ qR) ^ (p / qR))
        (fun i _ ↦ mul_nonneg (hw0 i) (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg measureReal_nonneg (Real.rpow_nonneg (hbs _ i) _)) _))
        (fun _ _ ↦ le_rfl) hb hreal)
    · have hqp : qR < p := lt_of_not_ge hpq
      obtain ⟨C_hold, hChold, hhold⟩ := sum_dAnn_holder_real_le hRD O hp1 hqr hqp.le one_pos
      obtain ⟨C_H, hCH, hhardy⟩ := hardy_real_of_monotone_ball μ O hs0 hp1 hqr hqp
      refine ⟨(C_a + C_b) * (C_hold ^ (p / qR) * C_H), by positivity,
        fun {r i₀} hr hi₀ hdiam {b} hb hb0 {v} hv ↦ ?_⟩
      dsimp only
      have hbs : ∀ a c, 0 ≤ ∑ k ∈ Finset.Icc a c, b k := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hb _
      let a : ℕ → ℝ := fun k ↦ μ.real (dBall O r k) * b k ^ qR
      have ha0 : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg measureReal_nonneg (Real.rpow_nonneg (hb k) _)
      have hstep1 : ∀ i ∈ Finset.Icc 1 i₀,
          (∑ j ∈ Finset.range i, μ.real (dAnn O r j) * (∑ k ∈ Finset.Icc j i, b k) ^ qR) ^
            (p / qR) ≤ C_hold ^ (p / qR) * (∑ k ∈ Finset.Icc 1 i, a k) ^ (p / qR) :=
        fun i hi ↦ by
          have h1 := hhold hr hdiam hb hb0 (Finset.mem_Icc.mp hi).2
          simp only [Real.rpow_one] at h1
          have h2 := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg measureReal_nonneg (Real.rpow_nonneg (hbs _ i) _)) h1 hpq_pos.le
          rwa [Real.mul_rpow hChold.le (Finset.sum_nonneg fun k _ ↦ ha0 k)] at h2
      have hreal : ∑ i ∈ Finset.Icc 1 i₀, μ.real (dBall O r i) ^ (1 - p / qR) *
            ((2 : ℝ) ^ i * r) ^ (-(s * p)) *
            (∑ j ∈ Finset.range i, μ.real (dAnn O r j) *
              (∑ k ∈ Finset.Icc j i, b k) ^ qR) ^ (p / qR) ≤
          (C_hold ^ (p / qR) * C_H) * ∑ m ∈ Finset.Icc 1 i₀,
            μ.real (dBall O r m) * ((2 : ℝ) ^ m * r) ^ (-(s * p)) * b m ^ p := by
        calc _ ≤ C_hold ^ (p / qR) * ∑ i ∈ Finset.Icc 1 i₀, μ.real (dBall O r i) ^ (1 - p / qR) *
              ((2 : ℝ) ^ i * r) ^ (-(s * p)) * (∑ k ∈ Finset.Icc 1 i, a k) ^ (p / qR) := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦
                (mul_le_mul_of_nonneg_left (hstep1 i hi) (mul_nonneg
                  (Real.rpow_nonneg measureReal_nonneg _) (by positivity))).trans_eq (by ring)
          _ ≤ C_hold ^ (p / qR) * (C_H * ∑ m ∈ Finset.Icc 1 i₀,
                μ.real (dBall O r m) ^ (1 - p / qR) * ((2 : ℝ) ^ m * r) ^ (-(s * p)) *
                  a m ^ (p / qR)) := mul_le_mul_of_nonneg_left
              (by simp_rw [dBall_def]; exact hhardy r i₀ a hr fun _ _ ↦ ha0 _) (by positivity)
          _ = _ := by
              rw [← mul_assoc]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
              have hμm := measureReal_ball_pos μ O (by positivity : 0 < (2 : ℝ) ^ m * r)
              dsimp [a]; rw [dBall_def]
              rw [Real.mul_rpow hμm.le (Real.rpow_nonneg (hb m) _), ← Real.rpow_mul (hb m),
                show qR * (p / qR) = p by field_simp [hqr.ne'],
                show μ.real (ball O ((2 : ℝ) ^ m * r)) ^ (1 - p / qR) *
                  ((2 : ℝ) ^ m * r) ^ (-(s * p)) *
                  (μ.real (ball O ((2 : ℝ) ^ m * r)) ^ (p / qR) * b m ^ p) =
                  (μ.real (ball O ((2 : ℝ) ^ m * r)) ^ (1 - p / qR) *
                    μ.real (ball O ((2 : ℝ) ^ m * r)) ^ (p / qR)) *
                  ((2 : ℝ) ^ m * r) ^ (-(s * p)) * b m ^ p by ring,
                ← Real.rpow_add hμm, sub_add_cancel, Real.rpow_one]
      exact (hcomb_base hr hi₀ hdiam hb hv).trans (sum_row_ennreal_le_ball O hr hC1.le
        (by positivity) (Finset.Icc 1 i₀) _
        (fun i ↦ μ.real (dBall O r i) ^ (1 - p / qR) * ((2 : ℝ) ^ i * r) ^ (-(s * p)) *
          (∑ j ∈ Finset.range i, μ.real (dAnn O r j) *
            (∑ k ∈ Finset.Icc j i, b k) ^ qR) ^ (p / qR))
        (fun i _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (by positivity))
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg measureReal_nonneg (Real.rpow_nonneg (hbs _ i) _)) _))
        (fun _ _ ↦ le_rfl) hb hreal)

end LowerTerms

end Papers.arxiv_2610_24752

end
