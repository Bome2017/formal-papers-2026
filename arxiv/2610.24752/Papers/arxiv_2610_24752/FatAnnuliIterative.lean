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

public import Papers.arxiv_2610_24752.Defs
public import Papers.arxiv_2610_24752.FatAnnuliLower
public import Papers.arxiv_2610_24752.FatAnnuliUpper
public import Papers.arxiv_2610_24752.FatAnnuliDiagUpper
public import Papers.arxiv_2610_24752.FatAnnuliLowerTerms

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Iterative Dyadic Capacity Bound for Fat Annuli

This module formalizes `Theorem 3.8` (`thm0_1.9`, `main.tex:1346-1359`) of `arxiv-2610.24752`
under standard Lean axioms: for `0 < s < 1`, `1 < p < ∞`, `0 < q ≤ ∞`, and
`2 ^ i₀ * r < diam X / 4` (`1 ≤ i₀`), `relCap μ s p q (ball O r) (ball O (2 ^ i₀ * r))` is bounded
by `C * (∑ i ∈ Icc 1 i₀, relCap μ s p q (B_{i-1}, B_i) ^ (1 / (1 - p))) ^ (1 - p)` whenever
either `q ≤ p` or `HasDyadicTail μ O s p q C_DT`.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_24752

section IterativeCapacity

private lemma fracEnergy_comb_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (O : X)
    {s p : ℝ} (hs0 : 0 < s) (hp1 : 1 < p) {q : ℝ≥0∞} (hq : 0 < q)
    {C_DT : ℝ} (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ} {i₀ : ℕ}, 0 < r → 1 ≤ i₀ →
      ENNReal.ofReal (4 * ((2 : ℝ) ^ i₀ * r)) < ediam (univ : Set X) →
      ∀ {b : ℕ → ℝ}, (∀ k, 0 ≤ b k) → b 0 = 0 → ∀ {v : ℕ → X → ℝ},
        (∀ k ∈ Finset.Icc 1 i₀, IsCapAdmissible (dBall O r (k - 1)) (dBall O r k) (v k)) →
        fracEnergy μ s p q (fun z ↦ ∑ k ∈ Finset.Icc 1 i₀, b k * v k z) ≤
          ENNReal.ofReal C * ∑ m ∈ Finset.Icc 1 i₀,
            ENNReal.ofReal (b m ^ p) *
              (μ (dBall O r m) / ENNReal.ofReal (((2 : ℝ) ^ m * r) ^ (s * p)) +
                fracEnergy μ s p q (v m)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let C_diag : ℝ := 4 * (3 : ℝ) ^ (p + divQ p q)
  have hCdiag : 0 < C_diag := by positivity
  obtain ⟨C_up, hCup, hup⟩ := energy_upper_terms_le hD hRD O hs0 hp1 hq
  obtain ⟨C_low, hClow, hlow⟩ := energy_lower_terms_le hD hRD O hs0 hp1 hq hTail
  let α₂ : ℝ := (2 : ℝ) ^ (if q = ⊤ then p else max p (p / q.toReal))
  have hα₂ : 0 < α₂ := by positivity
  refine ⟨(α₂ ^ 2 + α₂) * (C_diag + C_up + C_low), by positivity,
    fun {r i₀} hr hi₀ hdiam {b} hb hb0 {v} hv ↦ ?_⟩
  let u : X → ℝ := fun z ↦ ∑ k ∈ Finset.Icc 1 i₀, b k * v k z
  have hu_meas : Measurable u := Finset.measurable_sum _ fun k hk ↦
    measurable_const.mul (hv k hk).measurable
  have hmeas_on : ∀ {S : Set X}, MeasurableSet S → Measurable (fracInnerOn μ s q u S) :=
    fun hS ↦ measurable_fracInnerOn_opens μ s q hu_meas hS
  have hsplit_inner : ∀ {A B S E : Set X}, S ⊆ A ∪ B → MeasurableSet E →
      Measurable (fracInnerOn μ s q u A) → Measurable (fracInnerOn μ s q u B) →
      ∫⁻ x in E, (fracInnerOn μ s q u S x) ^ p ∂μ ≤
        ENNReal.ofReal α₂ * (∫⁻ x in E, (fracInnerOn μ s q u A x) ^ p ∂μ +
          ∫⁻ x in E, (fracInnerOn μ s q u B x) ^ p ∂μ) :=
    fun hS hE hA hB ↦ (setLIntegral_mono' hE fun x _ ↦
      fracInnerOn_rpow_add_le μ s hp0 hq u hS x).trans (by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hA.pow_const p)])
  have hsplit3 : ∀ {A B C E : Set X}, (univ : Set X) ⊆ (A ∪ B) ∪ C → MeasurableSet E →
      MeasurableSet A → MeasurableSet B → MeasurableSet C →
      ∫⁻ x in E, (fracInner μ s q u x) ^ p ∂μ ≤ ENNReal.ofReal (α₂ ^ 2 + α₂) *
        (∫⁻ x in E, (fracInnerOn μ s q u A x) ^ p ∂μ +
          ∫⁻ x in E, (fracInnerOn μ s q u B x) ^ p ∂μ +
          ∫⁻ x in E, (fracInnerOn μ s q u C x) ^ p ∂μ) := by
    intro A B C E hS hE hA hB hC
    rw [show (fun x ↦ (fracInner μ s q u x) ^ p) = fun x ↦ (fracInnerOn μ s q u univ x) ^ p by
      ext x; rw [fracInnerOn_univ]]
    have h1 := hsplit_inner hS hE (hmeas_on (hA.union hB)) (hmeas_on hC)
    have h2 := hsplit_inner Subset.rfl hE (hmeas_on hA) (hmeas_on hB)
    refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add h2 le_rfl) zero_le).trans ?_)
    rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hα₂.le, ← sq]
    refine (add_le_add
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hα₂.le))
        zero_le)
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _)))
        zero_le)).trans_eq (by rw [← mul_add, add_assoc])
  have hdiag_meas : ∀ i, MeasurableSet (diagSet O r i₀ i) := diagSet_measurableSet O r i₀
  have hlow_meas : ∀ i, MeasurableSet (lowerBall O r i) := lowerBall_measurableSet O r
  have hI1 : ∀ i ∈ Finset.range (i₀ + 1),
      ∫⁻ x in dAnn O r i, (fracInner μ s q u x) ^ p ∂μ ≤ ENNReal.ofReal (α₂ ^ 2 + α₂) *
        (∫⁻ x in dAnn O r i, (fracInnerOn μ s q u (lowerBall O r i) x) ^ p ∂μ +
          ∫⁻ x in dAnn O r i, (fracInnerOn μ s q u (diagSet O r i₀ i) x) ^ p ∂μ +
          if i < i₀ then ∫⁻ x in dAnn O r i, (fracInnerOn μ s q u (upperSet O r i) x) ^ p ∂μ
          else 0) := fun i hi ↦ by
    have hii₀ : i ≤ i₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hlt : i < i₀
    · simp only [hlt, ↓reduceIte]
      refine hsplit3 (fun y _ ↦ ?_) (dAnn_measurableSet O r i) (hlow_meas i) (hdiag_meas i)
        (upperSet_measurableSet O r i)
      by_cases hy : y ∈ dBall O r (i + 1)
      · rw [dBall_eq_biUnion_dAnn O hr (i + 1), mem_iUnion₂] at hy
        obtain ⟨j, hj, hyj⟩ := hy
        have hj_le : j ≤ i + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hj_lo : 2 ≤ i ∧ j ≤ i - 2
        · refine Or.inl (Or.inl ?_)
          simp only [lowerBall_def, hj_lo.1, ↓reduceIte]
          exact dBall_subset_dBall_of_le O hr hj_lo.2 (dAnn_subset_dBall O r j hyj)
        · exact Or.inl (Or.inr (by
            simp only [diagSet_def, hlt, ↓reduceIte, mem_iUnion₂]
            exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj_le⟩, hyj⟩))
      · rw [upperSet_def]; exact Or.inr hy
    · have heq : i = i₀ := by omega
      subst heq; simp only [lt_irrefl, ↓reduceIte, add_zero]
      rw [show (fun x ↦ (fracInner μ s q u x) ^ p) = fun x ↦ (fracInnerOn μ s q u univ x) ^ p by
        ext x; rw [fracInnerOn_univ]]
      refine (hsplit_inner (fun y _ ↦ by simp [diagSet_def]) (dAnn_measurableSet O r i)
        (hmeas_on (hlow_meas i)) (hmeas_on (hdiag_meas i))).trans ?_
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))) zero_le
  have hI3_zero : ∀ x ∉ dBall O r i₀, fracInnerOn μ s q u (dBall O r i₀)ᶜ x = 0 := fun x hx ↦ by
    have hu0 : u x = 0 := Finset.sum_eq_zero fun k hk ↦ by
      rw [(hv k hk).zero_compl fun hxb ↦ hx (dBall_subset_dBall_of_le O hr
        (Finset.mem_Icc.mp hk).2 hxb), mul_zero]
    have huy0 : ∀ y ∉ dBall O r i₀, u y = 0 := fun y hy ↦ Finset.sum_eq_zero fun k hk ↦ by
      rw [(hv k hk).zero_compl fun hyb ↦ hy (dBall_subset_dBall_of_le O hr
        (Finset.mem_Icc.mp hk).2 hyb), mul_zero]
    by_cases htop : q = ⊤
    · subst htop; rw [fracInnerOn_top]
      refine le_zero_iff.mp (essSup_le_of_ae_le 0 (Eventually.of_forall fun y ↦ ?_))
      by_cases hy : y ∈ (dBall O r i₀)ᶜ
      · rw [indicator_of_mem hy]; split_ifs <;> simp [hu0, huy0 y hy]
      · simp [indicator_of_notMem hy]
    · rw [fracInnerOn_of_ne_top _ _ htop]
      have h0 : ∫⁻ y in (dBall O r i₀)ᶜ, fracKernel μ s q.toReal u x y ∂μ = 0 :=
        setLIntegral_eq_zero (dBall_measurableSet O r i₀).compl
          fun y hy ↦ by simp [fracKernel_def, hu0, huy0 y hy]
      rw [h0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr (ENNReal.toReal_pos hq.ne' htop))]
  have hI3 : ∫⁻ x in (dBall O r i₀)ᶜ, (fracInner μ s q u x) ^ p ∂μ ≤
      ENNReal.ofReal (α₂ ^ 2 + α₂) *
        (∫⁻ x in (dBall O r i₀)ᶜ, (fracInnerOn μ s q u (dAnn O r i₀) x) ^ p ∂μ +
          ∫⁻ x in (dBall O r i₀)ᶜ, (fracInnerOn μ s q u (dBall O r (i₀ - 1)) x) ^ p ∂μ) := by
    have hsub1 : (univ : Set X) ⊆ (dAnn O r i₀ ∪ dBall O r (i₀ - 1)) ∪ (dBall O r i₀)ᶜ := by
      intro y _
      by_cases hy : y ∈ dBall O r i₀
      · by_cases hy1 : y ∈ dBall O r (i₀ - 1)
        · exact Or.inl (Or.inr hy1)
        · refine Or.inl (Or.inl ?_)
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i₀ ≠ 0)
          rw [hm] at hy hy1 ⊢; rw [dAnn_succ]; exact ⟨hy, hy1⟩
      · exact Or.inr hy
    have h3 := hsplit3 hsub1 (dBall_measurableSet O r i₀).compl
      (dAnn_measurableSet O r i₀) (dBall_measurableSet O r (i₀ - 1))
      (dBall_measurableSet O r i₀).compl
    have hzero : ∫⁻ x in (dBall O r i₀)ᶜ, (fracInnerOn μ s q u (dBall O r i₀)ᶜ x) ^ p ∂μ = 0 :=
      setLIntegral_eq_zero (dBall_measurableSet O r i₀).compl
        fun x hx ↦ by simp [hI3_zero x hx, ENNReal.zero_rpow_of_pos hp0]
    rwa [hzero, add_zero] at h3
  have hball_part : ∫⁻ x in dBall O r i₀, (fracInner μ s q u x) ^ p ∂μ ≤
      ENNReal.ofReal (α₂ ^ 2 + α₂) *
        ((∑ i ∈ Finset.range (i₀ + 1),
            ∫⁻ x in dAnn O r i, (fracInnerOn μ s q u (lowerBall O r i) x) ^ p ∂μ) +
          (∑ i ∈ Finset.range (i₀ + 1),
            ∫⁻ x in dAnn O r i, (fracInnerOn μ s q u (diagSet O r i₀ i) x) ^ p ∂μ) +
          ∑ i ∈ Finset.range i₀,
            ∫⁻ x in dAnn O r i, (fracInnerOn μ s q u (upperSet O r i) x) ^ p ∂μ) := by
    rw [dBall_eq_biUnion_dAnn O hr i₀]
    refine (setLIntegral_biUnion_finset_le _ _ _ _).trans ((Finset.sum_le_sum hI1).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) zero_le
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le i₀) (Nat.le_succ i₀),
      ← Finset.range_eq_Ico]
    have htail_0 : ∑ i ∈ Finset.Ico i₀ (i₀ + 1), (if i < i₀ then
        ∫⁻ x in dAnn O r i, (fracInnerOn μ s q u (upperSet O r i) x) ^ p ∂μ else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_Ico] at hi; simp [show ¬ i < i₀ by omega]
    rw [htail_0, add_zero]
    exact Finset.sum_le_sum fun i hi ↦ by simp [Finset.mem_range.mp hi]
  let S_ball : ℝ≥0∞ := ∑ m ∈ Finset.Icc 1 i₀,
    ENNReal.ofReal (b m ^ p) * (μ (dBall O r m) / ENNReal.ofReal (((2 : ℝ) ^ m * r) ^ (s * p)))
  let S_eng : ℝ≥0∞ := ∑ m ∈ Finset.Icc 1 i₀, ENNReal.ofReal (b m ^ p) * fracEnergy μ s p q (v m)
  calc fracEnergy μ s p q u
    _ = ∫⁻ x in dBall O r i₀, (fracInner μ s q u x) ^ p ∂μ +
          ∫⁻ x in (dBall O r i₀)ᶜ, (fracInner μ s q u x) ^ p ∂μ := by
        rw [fracEnergy_def, ← lintegral_add_compl _ (dBall_measurableSet O r i₀)]
    _ ≤ ENNReal.ofReal (α₂ ^ 2 + α₂) *
          (((∑ i ∈ Finset.range (i₀ + 1),
              ∫⁻ x in dAnn O r i, (fracInnerOn μ s q u (diagSet O r i₀ i) x) ^ p ∂μ) +
            ∫⁻ x in (dBall O r i₀)ᶜ, (fracInnerOn μ s q u (dAnn O r i₀) x) ^ p ∂μ) +
          (∑ i ∈ Finset.range i₀,
              ∫⁻ x in dAnn O r i, (fracInnerOn μ s q u (upperSet O r i) x) ^ p ∂μ) +
          ((∑ i ∈ Finset.range (i₀ + 1),
              ∫⁻ x in dAnn O r i, (fracInnerOn μ s q u (lowerBall O r i) x) ^ p ∂μ) +
            ∫⁻ x in (dBall O r i₀)ᶜ, (fracInnerOn μ s q u (dBall O r (i₀ - 1)) x) ^ p ∂μ)) := by
        refine (add_le_add hball_part hI3).trans_eq ?_; rw [← mul_add]; congr 1; ring
    _ ≤ ENNReal.ofReal (α₂ ^ 2 + α₂) *
          (ENNReal.ofReal C_diag * S_eng + ENNReal.ofReal C_up * S_ball +
            ENNReal.ofReal C_low * S_ball) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (energy_diag_terms_le μ hp0 hq hr hi₀ hb hv)
            (hup hr hi₀ hdiam hb hb0 hv)) (hlow hr hi₀ hdiam hb hb0 hv)) zero_le
    _ ≤ ENNReal.ofReal (α₂ ^ 2 + α₂) *
          (ENNReal.ofReal (C_diag + C_up + C_low) * (S_ball + S_eng)) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        have hle : ∀ {C' : ℝ}, 0 ≤ C' → C' ≤ C_diag + C_up + C_low → ∀ S,
            ENNReal.ofReal C' * S ≤ ENNReal.ofReal (C_diag + C_up + C_low) * S :=
          fun _ hC S ↦ mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hC) zero_le
        rw [add_assoc (ENNReal.ofReal C_diag * S_eng), ← add_mul,
          ← ENNReal.ofReal_add hCup.le hClow.le]
        exact (add_le_add (hle hCdiag.le (by linarith) S_eng)
          (hle (add_pos hCup hClow).le (by linarith) S_ball)).trans_eq
          (by rw [← mul_add, add_comm S_eng S_ball])
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Finset.sum_add_distrib]
        exact congrArg (_ * ·) (Finset.sum_congr rfl fun m _ ↦ by ring)

/-- `Theorem 3.8` (`thm0_1.9`, `main.tex:1346-1359`): iterative dyadic capacity bound on fat
annuli `(ball O r, ball O (2 ^ i₀ * r))` (`1 ≤ i₀`, `4 * (2 ^ i₀ * r) < diam X`) for `0 < s < 1`,
`1 < p < ∞`, `0 < q ≤ ∞`, under either `q ≤ p` or `HasDyadicTail μ O s p q C_DT`. -/
theorem relCap_ball_dyadic_iterative_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (O : X)
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp1 : 1 < p) {q : ℝ≥0∞} (hq : 0 < q)
    {C_DT : ℝ} (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ} {i₀ : ℕ}, 0 < r → 1 ≤ i₀ →
      ENNReal.ofReal (4 * ((2 : ℝ) ^ i₀ * r)) < ediam (univ : Set X) →
      relCap μ s p q (ball O r) (ball O ((2 : ℝ) ^ i₀ * r)) ≤
        ENNReal.ofReal C * (∑ i ∈ Finset.Icc 1 i₀,
          (relCap μ s p q (ball O ((2 : ℝ) ^ (i - 1) * r))
            (ball O ((2 : ℝ) ^ i * r))) ^ (1 / (1 - p))) ^ (1 - p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨c_low, hc_low, hlow⟩ := relCap_ball_two_mul_ge hD hRD hs0 hs1 hp0 hq
  obtain ⟨C_up, hCup, hup⟩ := relCap_ball_two_mul_le hD hs0 hs1 hp0 hq hTail
  obtain ⟨C_comb, hCcomb, hcomb⟩ := fracEnergy_comb_le hD hRD O hs0 hp1 hq hTail
  let C_mu : ℝ := (cD : ℝ) ^ 2 * (2 : ℝ) ^ (-(s * p)) / c_low
  have hCmu : 0 < C_mu := by
    have : (0 : ℝ) < cD := by exact_mod_cast zero_lt_one.trans_le (one_le_cD_at hD O)
    positivity
  refine ⟨C_comb * (C_mu + 1), by positivity, fun {r i₀} hr hi₀ hdiam ↦ ?_⟩
  let cap : ℕ → ℝ≥0∞ := fun i ↦
    relCap μ s p q (ball O ((2 : ℝ) ^ (i - 1) * r)) (ball O ((2 : ℝ) ^ i * r))
  have hcap_bound : ∀ i ∈ Finset.Icc 1 i₀,
      μ (dBall O r i) / ENNReal.ofReal (((2 : ℝ) ^ i * r) ^ (s * p)) ≤
        ENNReal.ofReal C_mu * cap i ∧ 0 < cap i ∧ cap i < ⊤ := fun i hi ↦ by
    obtain ⟨hi1, hii₀⟩ := Finset.mem_Icc.mp hi
    let r' : ℝ := (2 : ℝ) ^ (i - 1) * r
    have hr' : 0 < r' := by positivity
    have h2r' : 2 * r' = (2 : ℝ) ^ i * r := by
      dsimp [r']; rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hi1]
    have hdiam' : ENNReal.ofReal (8 * r') < ediam (univ : Set X) := by
      refine (ENNReal.ofReal_le_ofReal ?_).trans_lt hdiam
      rw [show 8 * r' = 4 * (2 * r') by ring, h2r']
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hii₀) hr.le) zero_le_four
    have hgl := hlow O hr' hdiam'; have hgu := hup hr'; rw [h2r'] at hgl hgu
    have hcap_pos : 0 < cap i := lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_low).ne'
      (ENNReal.div_pos (measure_ball_pos_of_openPos μ O hr').ne' ENNReal.ofReal_ne_top).ne') hgl
    have hcap_lt : cap i < ⊤ := hgu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.div_lt_top measure_ball_ne_top_of_bounded
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr' _)).ne'))
    have hdb : μ (dBall O r i) ≤ (cD : ℝ≥0∞) ^ 2 * μ (ball O r') := by
      rw [dBall_def, ← h2r']; exact hD.measure_ball_two_mul_le O hr'
    have hrad_inv : (ENNReal.ofReal (((2 : ℝ) ^ i * r) ^ (s * p)))⁻¹ =
        ENNReal.ofReal ((2 : ℝ) ^ (-(s * p))) * (ENNReal.ofReal (r' ^ (s * p)))⁻¹ := by
      rw [← h2r', Real.mul_rpow zero_le_two hr'.le, ENNReal.ofReal_mul (by positivity),
        ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
          (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_inv_of_pos (by positivity), Real.rpow_neg zero_le_two]
    refine ⟨?_, hcap_pos, hcap_lt⟩
    calc μ (dBall O r i) / ENNReal.ofReal (((2 : ℝ) ^ i * r) ^ (s * p))
      _ ≤ ((cD : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((2 : ℝ) ^ (-(s * p)))) *
            (μ (ball O r') / ENNReal.ofReal (r' ^ (s * p))) := by
          rw [div_eq_mul_inv, hrad_inv, div_eq_mul_inv (μ (ball O r'))]
          exact (mul_le_mul_of_nonneg_right hdb zero_le).trans_eq (by ring)
      _ = ENNReal.ofReal C_mu *
            (ENNReal.ofReal c_low * (μ (ball O r') / ENNReal.ofReal (r' ^ (s * p)))) := by
          rw [coe_pow_eq_ofReal 2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hCmu.le]
          congr 2; dsimp [C_mu]; field_simp [hc_low.ne']
      _ ≤ ENNReal.ofReal C_mu * cap i := mul_le_mul_of_nonneg_left hgl zero_le
  have hterm_pos : ∀ i ∈ Finset.Icc 1 i₀, 0 < (cap i).toReal := fun i hi ↦
    ENNReal.toReal_pos (hcap_bound i hi).2.1.ne' (hcap_bound i hi).2.2.ne
  let S : ℝ := ∑ i ∈ Finset.Icc 1 i₀, (cap i).toReal ^ (1 / (1 - p))
  have hS_pos : 0 < S := Finset.sum_pos (fun i hi ↦ Real.rpow_pos_of_pos (hterm_pos i hi) _)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hi₀⟩⟩
  let b : ℕ → ℝ := fun i ↦ if i ∈ Finset.Icc 1 i₀ then (cap i).toReal ^ (1 / (1 - p)) / S else 0
  have hb0_nn : ∀ i, 0 ≤ b i := fun i ↦ by
    dsimp [b]; split_ifs with hi
    · exact div_nonneg (Real.rpow_nonneg (hterm_pos i hi).le _) hS_pos.le
    · exact le_rfl
  have hb0_zero : b 0 = 0 := by simp [b]
  have hb_sum : ∑ i ∈ Finset.Icc 1 i₀, b i = 1 := by
    calc ∑ i ∈ Finset.Icc 1 i₀, b i
      _ = ∑ i ∈ Finset.Icc 1 i₀, (cap i).toReal ^ (1 / (1 - p)) / S :=
          Finset.sum_congr rfl fun i hi ↦ by dsimp [b]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      _ = S / S := by rw [← Finset.sum_div]
      _ = 1 := div_self hS_pos.ne'
  have hb_le1 : ∀ i ∈ Finset.Icc 1 i₀, b i ^ p ≤ 1 := fun i hi ↦ by
    have hle1 : b i ≤ 1 := by
      simp only [b, hi, ↓reduceIte]
      exact (div_le_one hS_pos).mpr (Finset.single_le_sum
        (f := fun m ↦ (cap m).toReal ^ (1 / (1 - p)))
        (fun m hm ↦ Real.rpow_nonneg (hterm_pos m hm).le _) hi)
    exact Real.rpow_le_one (hb0_nn i) hle1 hp0.le
  have hrhs_eq : (∑ i ∈ Finset.Icc 1 i₀, cap i ^ (1 / (1 - p))) ^ (1 - p) =
      ENNReal.ofReal (S ^ (1 - p)) := by
    have hsum_eq : ∑ i ∈ Finset.Icc 1 i₀, cap i ^ (1 / (1 - p)) = ENNReal.ofReal S := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ Real.rpow_nonneg (hterm_pos i hi).le _]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      nth_rw 1 [← ENNReal.ofReal_toReal (hcap_bound i hi).2.2.ne]
      rw [ENNReal.ofReal_rpow_of_pos (hterm_pos i hi)]
    rw [hsum_eq, ENNReal.ofReal_rpow_of_pos hS_pos]
  have hsum_cap_eq : ∑ m ∈ Finset.Icc 1 i₀, ENNReal.ofReal (b m ^ p) * cap m =
      ENNReal.ofReal (S ^ (1 - p)) := by
    have hterm_eq : ∀ m ∈ Finset.Icc 1 i₀, ENNReal.ofReal (b m ^ p) * cap m =
        ENNReal.ofReal ((cap m).toReal ^ (1 / (1 - p)) / S ^ p) := fun m hm ↦ by
      nth_rw 1 [← ENNReal.ofReal_toReal (hcap_bound m hm).2.2.ne]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hb0_nn m) _)]
      congr 1; have h1p : 1 - p ≠ 0 := by linarith
      simp only [b, hm, ↓reduceIte,
        Real.div_rpow (Real.rpow_nonneg (hterm_pos m hm).le _) hS_pos.le]
      rw [← Real.rpow_mul (hterm_pos m hm).le, div_mul_eq_mul_div]
      nth_rw 2 [← Real.rpow_one (cap m).toReal]
      rw [← Real.rpow_add (hterm_pos m hm),
        show 1 / (1 - p) * p + 1 = 1 / (1 - p) by field_simp [h1p]; ring]
    rw [Finset.sum_congr rfl hterm_eq, ← ENNReal.ofReal_sum_of_nonneg fun m hm ↦
      div_nonneg (Real.rpow_nonneg (hterm_pos m hm).le _) (Real.rpow_nonneg hS_pos.le _),
      ← Finset.sum_div]
    congr 1; change S / S ^ p = S ^ (1 - p)
    rw [div_eq_mul_inv, ← Real.rpow_neg hS_pos.le]
    nth_rw 1 [← Real.rpow_one S]; rw [← Real.rpow_add hS_pos, ← sub_eq_add_neg]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hεR : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  let δ : ℝ := (ε : ℝ) / (C_comb * (i₀ : ℝ))
  have hδ : 0 < δ := by
    have : (0 : ℝ) < i₀ := by exact_mod_cast hi₀
    positivity
  have hchoose : ∀ m ∈ Finset.Icc 1 i₀, ∃ vm : X → ℝ,
      IsCapAdmissible (dBall O r (m - 1)) (dBall O r m) vm ∧
        fracEnergy μ s p q vm < cap m + ENNReal.ofReal δ := fun m hm ↦ by
    have hlt : cap m < cap m + ENNReal.ofReal δ :=
      ENNReal.lt_add_right (hcap_bound m hm).2.2.ne (ENNReal.ofReal_pos.mpr hδ).ne'
    nth_rw 1 [show cap m = ⨅ u, ⨅ (_ : IsCapAdmissible (dBall O r (m - 1)) (dBall O r m) u),
      fracEnergy μ s p q u from by simp [cap, dBall_def, relCap_def]] at hlt
    obtain ⟨vm, h1⟩ := iInf_lt_iff.mp hlt; obtain ⟨hvm, h2⟩ := iInf_lt_iff.mp h1
    exact ⟨vm, hvm, h2⟩
  choose v hv_adm hv_eng using hchoose
  let v' : ℕ → X → ℝ := fun m ↦ if hm : m ∈ Finset.Icc 1 i₀ then v m hm else fun _ ↦ 0
  have hv'_adm : ∀ m ∈ Finset.Icc 1 i₀, IsCapAdmissible (dBall O r (m - 1)) (dBall O r m) (v' m) :=
    fun m hm ↦ by dsimp [v']; split_ifs; exact hv_adm m hm
  have hv'_eng : ∀ m ∈ Finset.Icc 1 i₀, fracEnergy μ s p q (v' m) ≤ cap m + ENNReal.ofReal δ :=
    fun m hm ↦ by dsimp [v']; split_ifs; exact (hv_eng m hm).le
  let u : X → ℝ := fun z ↦ ∑ m ∈ Finset.Icc 1 i₀, b m * v' m z
  have hu_adm : IsCapAdmissible (ball O r) (ball O ((2 : ℝ) ^ i₀ * r)) u := by
    rw [show ball O r = dBall O r 0 by simp [dBall_def], ← dBall_def]
    refine IsCapAdmissible.finset_sum (Finset.Icc 1 i₀) (fun i _ ↦ hb0_nn i) hb_sum
      fun m hm ↦ (hv'_adm m hm).mono (dBall_subset_dBall_of_le O hr (Nat.zero_le _))
        (dBall_subset_dBall_of_le O hr (Finset.mem_Icc.mp hm).2)
  calc relCap μ s p q (ball O r) (ball O ((2 : ℝ) ^ i₀ * r))
    _ ≤ fracEnergy μ s p q u := relCap_le_of_isCapAdmissible hu_adm
    _ ≤ ENNReal.ofReal C_comb * ∑ m ∈ Finset.Icc 1 i₀, ENNReal.ofReal (b m ^ p) *
          (μ (dBall O r m) / ENNReal.ofReal (((2 : ℝ) ^ m * r) ^ (s * p)) +
            fracEnergy μ s p q (v' m)) := hcomb hr hi₀ hdiam hb0_nn hb0_zero hv'_adm
    _ ≤ ENNReal.ofReal C_comb * ∑ m ∈ Finset.Icc 1 i₀, ENNReal.ofReal (b m ^ p) *
          (ENNReal.ofReal C_mu * cap m + (cap m + ENNReal.ofReal δ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦
          mul_le_mul_of_nonneg_left (add_le_add (hcap_bound m hm).1 (hv'_eng m hm)) zero_le) zero_le
    _ = ENNReal.ofReal (C_comb * (C_mu + 1)) * (∑ m ∈ Finset.Icc 1 i₀, ENNReal.ofReal (b m ^ p) *
          cap m) + ENNReal.ofReal C_comb * ∑ m ∈ Finset.Icc 1 i₀,
            ENNReal.ofReal (b m ^ p) * ENNReal.ofReal δ := by
        have hterm : ∀ m ∈ Finset.Icc 1 i₀, ENNReal.ofReal (b m ^ p) *
              (ENNReal.ofReal C_mu * cap m + (cap m + ENNReal.ofReal δ)) =
            ENNReal.ofReal (C_mu + 1) * (ENNReal.ofReal (b m ^ p) * cap m) +
              ENNReal.ofReal (b m ^ p) * ENNReal.ofReal δ := fun m _ ↦ by
          rw [ENNReal.ofReal_add hCmu.le zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum,
          ← mul_assoc, ← ENNReal.ofReal_mul hCcomb.le]
    _ ≤ ENNReal.ofReal (C_comb * (C_mu + 1)) * (∑ i ∈ Finset.Icc 1 i₀,
            (relCap μ s p q (ball O ((2 : ℝ) ^ (i - 1) * r))
              (ball O ((2 : ℝ) ^ i * r))) ^ (1 / (1 - p))) ^ (1 - p) + (ε : ℝ≥0∞) := by
        rw [hsum_cap_eq, hrhs_eq, ← ENNReal.ofReal_coe_nnreal]
        refine add_le_add le_rfl ?_
        have hsum_δ : ENNReal.ofReal C_comb *
              ∑ m ∈ Finset.Icc 1 i₀, ENNReal.ofReal (b m ^ p) * ENNReal.ofReal δ ≤
            ENNReal.ofReal C_comb * ∑ _ ∈ Finset.Icc 1 i₀, ENNReal.ofReal δ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦
            (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hb_le1 m hm)) zero_le).trans_eq
              (by rw [ENNReal.ofReal_one, one_mul])) zero_le
        refine hsum_δ.trans_eq ?_
        rw [Finset.sum_const, Nat.card_Icc, show i₀ + 1 - 1 = i₀ by omega, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul hCcomb.le]
        congr 1; dsimp [δ]; have hi₀_ne : (i₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : i₀ ≠ 0)
        field_simp [hCcomb.ne', hi₀_ne]

end IterativeCapacity

end Papers.arxiv_2610_24752

end
