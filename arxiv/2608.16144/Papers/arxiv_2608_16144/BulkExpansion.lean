module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Fu, Jiange Li, "Central limit theorem
   in Rényi divergence for lattice random variables", arXiv:2608.16144,
   https://arxiv.org/abs/2608.16144. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_16144/README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.LatticeEdgeworth.LocalLimit
public import Papers.arxiv_2608_16144.Basic
public import Papers.arxiv_2608_16144.BulkTaylorSetup

import Papers.arxiv_2608_16144.GaussianMoments

/-!
# Bulk Estimate of the Lattice Rényi Divergence

Formalizes Section 7 (*Bulk estimate of $D_\alpha(S_n \Vert Z_n)$*) of Zhen Fu and Jiange Li,
*"Central limit theorem in Rényi divergence for lattice random variables"* (`arXiv:2608.16144`),
building on `BulkTaylorSetup`:

## Main declarations

* `Papers.arxiv_2608_16144.prop_bulk_expansion` (`prop:bulk-expansion`).

## Source correspondence

* Section 7 (`sec:bulk`, `prop:bulk-expansion`, `eq:I_M continous`--end, lines 1650--1787) of
  `Renyi_CLT.tex` (`arXiv:2608.16144`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Nat Pointwise Topology

namespace Papers.arxiv_2608_16144

/-! ### 1. Discrepancy Between Bulk Rényi Sum and Taylor Polynomials -/

private lemma bddAbove_lattice_discrepancy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (h_law : ∀ i, P.map (X i) = μ)
    {a h : ℝ} (hmax : IsMaximalLatticeSpan μ a h) {s : ℕ}
    (hint : Integrable (fun x : ℝ ↦ |x| ^ s) μ) {n : ℕ} (hn : 1 ≤ n) :
    BddAbove (Set.range fun k : ℤ ↦ (1 + |latticePoint a h n k| ^ s) *
      |sumMass P X a h n k - quantizedGaussianWeight a h n k *
        (1 + bulkEdgeworthPolySum μ s n (latticePoint a h n k))|) := by
  let νn := normalizedSumLaw P X n
  have : IsProbabilityMeasure νn := isProbabilityMeasure_normalizedSumLaw hX n
  have hlat : IsLatticeLaw νn ((n : ℝ) * a / Real.sqrt n) (h / Real.sqrt n) := by
    simpa only [← latticeSpanN_def] using
      isLatticeLaw_normalizedSumLaw hX h_law hmax.isLatticeLaw hn
  have hcd : ContDiff ℝ s (charFun νn) := by
    rw [show charFun νn = fun u : ℝ ↦ (charFun μ (u / Real.sqrt n)) ^ n from
      funext (charFun_normalizedSumLaw h_indep hX h_law)]
    exact ((contDiff_charFun_of_integrable_abs_pow hint).comp (contDiff_id.div_const _)).pow n
  obtain ⟨M, hM⟩ := bddAbove_range_latticeEdgeworth_discrepancy hlat (measureMomentCumulant μ)
    (n := n) hcd
  refine ⟨M, fun _ ⟨k, hk⟩ ↦ ?_⟩; subst hk
  have hpt : (n : ℝ) * a / Real.sqrt n + (k : ℝ) * (h / Real.sqrt n) = latticePoint a h n k := by
    rw [latticePoint_def]; ring
  have heq : (1 + |latticePoint a h n k| ^ s) *
      |sumMass P X a h n k - quantizedGaussianWeight a h n k *
        (1 + bulkEdgeworthPolySum μ s n (latticePoint a h n k))| =
      (1 + |((n : ℝ) * a / Real.sqrt n + (k : ℝ) * (h / Real.sqrt n))| ^ s) *
        |νn.real {((n : ℝ) * a / Real.sqrt n + (k : ℝ) * (h / Real.sqrt n))} -
          (h / Real.sqrt n) * edgeworthDensity (measureMomentCumulant μ) s n
            ((n : ℝ) * a / Real.sqrt n + (k : ℝ) * (h / Real.sqrt n))| := by
    rw [hpt, sumMass_def, edgeworthDensity_eq_stdGaussianPDF_mul_one_add, ← latticeSpanN_def,
      ← mul_assoc, ← quantizedGaussianWeight_def]
  dsimp only; rw [heq]; exact hM ⟨k, rfl⟩

private lemma tendsto_rpow_mul_exp_neg_div_one_sub_zero (r c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ r * (Real.exp (-c * n) / (1 - Real.exp (-c * n))))
      atTop (𝓝 0) := by
  have hnum : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ r * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r c hc).comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).comp
      tendsto_natCast_atTop_atTop
  simpa [Pi.div_def, mul_div_assoc'] using
    hnum.div (by simpa using tendsto_const_nhds.sub hexp) one_ne_zero

private lemma tendsto_tsum_eval_mul_quantizedGaussianWeight (f : Polynomial ℝ) (a : ℝ)
    {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ ∑' k : ℤ, f.eval (latticePoint a h n k) *
      quantizedGaussianWeight a h n k) atTop (𝓝 (∫ x : ℝ, f.eval x * stdGaussianPDF x)) := by
  obtain ⟨C, _, hCP⟩ := exists_abs_sum_eval_mul_quantizedGaussianWeight_sub_integral_le f a hh
  have hbd := (tendsto_rpow_mul_exp_neg_div_one_sub_zero 0 (Real.pi ^ 2 / h ^ 2)
    (by positivity)).const_mul C
  rw [mul_zero] at hbd; rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs, show -(Real.pi ^ 2 / h ^ 2) * (n : ℝ) = -Real.pi ^ 2 * n / h ^ 2 by ring,
    Real.rpow_zero, one_mul]
  exact hCP n hn

private lemma tendsto_bulk_ratio_discrepancy_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (h_law : ∀ i, P.map (X i) = μ)
    {a h : ℝ} (hmax : IsMaximalLatticeSpan μ a h) {s : ℕ} (hs : 3 ≤ s) {α : ℝ} (hα : 1 < α)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ s) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
      |latticeBulkSum (normalizedSumLaw P X n) a h s n α -
        ∑ k ∈ bulkIndexFinset a h s n,
          (1 + ∑ m ∈ Finset.Icc 1 (s - 2),
            (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) *
              bulkEdgeworthPolySum μ s n (latticePoint a h n k) ^ m) *
            quantizedGaussianWeight a h n k|) atTop (𝓝 0) := by
  have hh : 0 < h := hmax.isLatticeLaw.pos_span
  have hclt := latticeEdgeworth_localCLT h_indep hX h_law hmax (by omega : 2 ≤ s) hint hmean hvar
  obtain ⟨C_R, _, hCR⟩ := abs_bulkEdgeworthPolySum_le μ s
  obtain ⟨C_T, _, hCT⟩ := taylor_one_add_rpow_bound α (s - 2)
  let taylorR : ℝ → ℝ := fun u ↦ 1 + ∑ m ∈ Finset.Icc 1 (s - 2),
    (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) * u ^ m
  have htaylorR_eq : ∀ u : ℝ, taylorR u = ∑ m ∈ Finset.range (s - 1),
      (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) * u ^ m := fun u ↦ by
    have hrg : Finset.range (s - 1) = insert 0 (Finset.Icc 1 (s - 2)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    dsimp only [taylorR]; rw [hrg, Finset.sum_insert (by simp)]; simp
  have hRn_lim : Tendsto (fun n : ℕ ↦ C_R * (Real.sqrt n)⁻¹ +
      C_R * (bulkRadiusM s n ^ (3 * (s - 2)) * (Real.sqrt n)⁻¹)) atTop (𝓝 0) := by
    simpa using ((tendsto_bulkRadiusM_pow_mul_inv_sqrt_zero s 0).const_mul C_R).add
      ((tendsto_bulkRadiusM_pow_mul_inv_sqrt_zero s (3 * (s - 2))).const_mul C_R)
  let err : ℕ → ℝ := fun n ↦ ⨆ k : ℤ, (1 + |latticePoint a h n k| ^ s) *
    |sumMass P X a h n k - quantizedGaussianWeight a h n k *
      (1 + bulkEdgeworthPolySum μ s n (latticePoint a h n k))|
  have herr_eq : ∀ n : ℕ, err n = ⨆ k : ℤ,
      let x : ℝ := ((n : ℝ) * a + (k : ℝ) * h) / Real.sqrt n
      (1 + |x| ^ s) * |P.real {ω | (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n = x} -
        (h / Real.sqrt n) * edgeworthDensity (measureMomentCumulant μ) s n x| := fun n ↦ by
    refine congrArg iSup (funext fun k ↦ ?_); dsimp only
    rw [← latticePoint_def, sumMass_eq_prob hX a h n k]
    simp_rw [normalizedSum_def]
    rw [edgeworthDensity_eq_stdGaussianPDF_mul_one_add, ← latticeSpanN_def, ← mul_assoc,
      ← quantizedGaussianWeight_def]
  have hclt_err : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 1) / 2) * err n) atTop (𝓝 0) := by
    simpa only [← herr_eq] using hclt
  let D : ℕ := 3 * (s - 1) * (s - 2)
  have hD_even : Even D := by
    rcases Nat.even_or_odd (s - 2) with ⟨k, hk⟩ | ⟨k, _⟩
    · exact ⟨3 * (s - 1) * k, by dsimp only [D]; rw [hk]; ring⟩
    · exact ⟨3 * (k + 1) * (s - 2),
        by dsimp only [D]; rw [show s - 1 = 2 * (k + 1) by omega]; ring⟩
  let P_dom : Polynomial ℝ := 1 + Polynomial.X ^ D
  let C_rem : ℝ := C_T * C_R ^ (s - 1) * 2 ^ (s - 1)
  let maj : ℕ → ℝ := fun n ↦
    (α * 2 ^ (α - 1) * 6 * ((Real.sqrt n)⁻¹ + h⁻¹)) * ((n : ℝ) ^ (((s : ℝ) - 1) / 2) * err n) +
    C_rem * (Real.sqrt n)⁻¹ *
      ∑' k : ℤ, P_dom.eval (latticePoint a h n k) * quantizedGaussianWeight a h n k
  have hmaj_lim : Tendsto maj atTop (𝓝 0) := by
    have ht1 := ((tendsto_inv_sqrt_zero.add (tendsto_const_nhds (x := h⁻¹))).const_mul
      (α * 2 ^ (α - 1) * 6)).mul hclt_err
    have ht2 := (tendsto_inv_sqrt_zero.const_mul C_rem).mul
      (tendsto_tsum_eval_mul_quantizedGaussianWeight P_dom a hh)
    simpa [maj] using ht1.add ht2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_lim
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (abs_nonneg _)) ?_
  have hRn_ev : ∀ᶠ n : ℕ in atTop,
      C_R * (Real.sqrt n)⁻¹ + C_R * (bulkRadiusM s n ^ (3 * (s - 2)) * (Real.sqrt n)⁻¹) ≤
        1 / 2 :=
    (hRn_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  have hclt_ev : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (((s : ℝ) - 1) / 2) * err n ≤ h / (4 * Real.sqrt (2 * Real.pi)) :=
    (hclt_err.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < h / (4 * Real.sqrt (2 * Real.pi))))).mono
        fun _ h ↦ h.le
  filter_upwards [eventually_ge_atTop 1, hRn_ev, hclt_ev] with n hn hRn_bd hclt_bd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have herr_le : ∀ k : ℤ, (1 + |latticePoint a h n k| ^ s) *
      |sumMass P X a h n k - quantizedGaussianWeight a h n k *
        (1 + bulkEdgeworthPolySum μ s n (latticePoint a h n k))| ≤ err n :=
    fun k ↦ le_ciSup (bddAbove_lattice_discrepancy h_indep hX h_law hmax hint hn) k
  have herr_nn : 0 ≤ err n := (mul_nonneg (by positivity) (abs_nonneg _)).trans (herr_le 0)
  have hRn_bulk : ∀ k ∈ bulkIndexFinset a h s n,
      |bulkEdgeworthPolySum μ s n (latticePoint a h n k)| ≤ 1 / 2 := fun k hk ↦ by
    have hpow := pow_le_pow_left₀ (abs_nonneg _) ((mem_bulkIndexFinset_iff hh s hn k).mp hk)
      (3 * (s - 2))
    calc _ ≤ C_R * (Real.sqrt n)⁻¹ * (1 + bulkRadiusM s n ^ (3 * (s - 2))) :=
          (hCR n hn _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow) (by positivity))
      _ ≤ 1 / 2 := by linarith
  have hinv_q_bd : ∀ k ∈ bulkIndexFinset a h s n, (quantizedGaussianWeight a h n k)⁻¹ ≤
      (Real.sqrt (2 * Real.pi) / h) * (n : ℝ) ^ (((s : ℝ) - 1) / 2) := fun k hk ↦ by
    have hsq_le : latticePoint a h n k ^ 2 ≤ ((s : ℝ) - 2) * Real.log (n : ℝ) := by
      rw [← bulkRadiusM_sq (by omega : 2 ≤ s) hn, ← sq_abs (latticePoint a h n k)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((mem_bulkIndexFinset_iff hh s hn k).mp hk) 2
    have hexp_le : Real.exp (latticePoint a h n k ^ 2 / 2) ≤ (n : ℝ) ^ (((s : ℝ) - 2) / 2) := by
      rw [Real.rpow_def_of_pos hn_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [quantizedGaussianWeight_def, latticeSpanN_def, stdGaussianPDF_eq, mul_inv, mul_inv,
      inv_div, inv_inv, Real.exp_neg, inv_inv, mul_comm (Real.sqrt n / h)]
    calc _ ≤ (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ (((s : ℝ) - 2) / 2)) * (Real.sqrt n / h) := by
          gcongr
      _ = (Real.sqrt (2 * Real.pi) / h) * ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * Real.sqrt n) := by ring
      _ = (Real.sqrt (2 * Real.pi) / h) * (n : ℝ) ^ (((s : ℝ) - 1) / 2) := by
          nth_rw 2 [Real.sqrt_eq_rpow]; rw [← Real.rpow_add hn_pos]; congr 2; ring
  have hmvt_sum : ∑ k ∈ bulkIndexFinset a h s n,
      |(sumMass P X a h n k / quantizedGaussianWeight a h n k) ^ α -
        (1 + bulkEdgeworthPolySum μ s n (latticePoint a h n k)) ^ α| *
        quantizedGaussianWeight a h n k ≤
      α * 2 ^ (α - 1) * err n * (6 * (1 + Real.sqrt n / h)) := by
    have hpt_bd : ∀ k ∈ bulkIndexFinset a h s n,
        |(sumMass P X a h n k / quantizedGaussianWeight a h n k) ^ α -
          (1 + bulkEdgeworthPolySum μ s n (latticePoint a h n k)) ^ α| *
          quantizedGaussianWeight a h n k ≤
        α * 2 ^ (α - 1) * err n * (1 + |latticePoint a h n k| ^ s)⁻¹ := fun k hk ↦ by
      let x := latticePoint a h n k; let q := quantizedGaussianWeight a h n k
      let p := sumMass P X a h n k; let R := bulkEdgeworthPolySum μ s n x
      have hqk := quantizedGaussianWeight_pos (a := a) hh hn k
      have hRk := abs_le.mp (hRn_bulk k hk)
      have hdisc_k : |p / q - (1 + R)| ≤ q⁻¹ * ((1 + |x| ^ s)⁻¹ * err n) := by
        rw [show p / q - (1 + R) = q⁻¹ * (p - q * (1 + R)) by
            rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hqk.ne', one_mul, div_eq_inv_mul],
          abs_mul, abs_of_nonneg (inv_nonneg.mpr hqk.le)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hqk.le)
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + |x| ^ s), mul_comm]
        exact herr_le k
      have heps_14 : |p / q - (1 + R)| ≤ 1 / 4 := by
        have h1 : (1 + |x| ^ s)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [pow_nonneg (abs_nonneg x) s])
        calc _ ≤ q⁻¹ * ((1 + |x| ^ s)⁻¹ * err n) := hdisc_k
          _ ≤ q⁻¹ * (1 * err n) := by gcongr
          _ ≤ ((Real.sqrt (2 * Real.pi) / h) * (n : ℝ) ^ (((s : ℝ) - 1) / 2)) * err n := by
              rw [one_mul]; gcongr; exact hinv_q_bd k hk
          _ ≤ (Real.sqrt (2 * Real.pi) / h) * (h / (4 * Real.sqrt (2 * Real.pi))) := by
              rw [mul_assoc]; gcongr
          _ = 1 / 4 := by
              have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
              field_simp [hh.ne', h2pi]
      have heps := abs_le.mp heps_14
      have hmvt := rpow_sub_rpow_le_of_mem_Icc hα (x := p / q) (y := 1 + R)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      calc _ ≤ (α * 2 ^ (α - 1) * (q⁻¹ * ((1 + |x| ^ s)⁻¹ * err n))) * q :=
            mul_le_mul_of_nonneg_right (hmvt.trans (mul_le_mul_of_nonneg_left hdisc_k
              (by positivity))) hqk.le
        _ = α * 2 ^ (α - 1) * err n * (1 + |x| ^ s)⁻¹ * (q⁻¹ * q) := by ring
        _ = α * 2 ^ (α - 1) * err n * (1 + |x| ^ s)⁻¹ := by
            rw [inv_mul_cancel₀ hqk.ne', mul_one]
    calc _ ≤ ∑ k ∈ bulkIndexFinset a h s n,
          α * 2 ^ (α - 1) * err n * (1 + |latticePoint a h n k| ^ s)⁻¹ := Finset.sum_le_sum hpt_bd
      _ = α * 2 ^ (α - 1) * err n *
            ∑ k ∈ bulkIndexFinset a h s n, (1 + |latticePoint a h n k| ^ s)⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ _ := by gcongr; exact sum_inv_one_add_abs_pow_bulk_le hh (by omega : 2 ≤ s) hn
  have hP_eq : ∀ x : ℝ, P_dom.eval x = 1 + |x| ^ D := fun x ↦ by
    rcases hD_even with ⟨d, hd⟩
    simp only [P_dom, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, hd, ← two_mul, pow_mul, sq_abs]
  have htay_sum : ∑ k ∈ bulkIndexFinset a h s n,
      |(1 + bulkEdgeworthPolySum μ s n (latticePoint a h n k)) ^ α -
        taylorR (bulkEdgeworthPolySum μ s n (latticePoint a h n k))| *
        quantizedGaussianWeight a h n k ≤ C_rem * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) *
        ∑' k : ℤ, P_dom.eval (latticePoint a h n k) * quantizedGaussianWeight a h n k := by
    have hpow_comb : ((Real.sqrt n)⁻¹) ^ (s - 1) = (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hn_pos.le]
      congr 1; rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]; ring
    have hpt_bd : ∀ k ∈ bulkIndexFinset a h s n,
        |(1 + bulkEdgeworthPolySum μ s n (latticePoint a h n k)) ^ α -
          taylorR (bulkEdgeworthPolySum μ s n (latticePoint a h n k))| *
          quantizedGaussianWeight a h n k ≤ C_rem * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) *
          (P_dom.eval (latticePoint a h n k) * quantizedGaussianWeight a h n k) := fun k hk ↦ by
      let x := latticePoint a h n k
      have ht := hCT (bulkEdgeworthPolySum μ s n x) (abs_le.mp (hRn_bulk k hk))
      rw [show (s - 2) + 1 = s - 1 by omega, ← htaylorR_eq] at ht
      have hpow_sum := one_add_pow_le_two_pow_mul
        (pow_nonneg (abs_nonneg x) (3 * (s - 2))) (s - 1)
      rw [← pow_mul, show 3 * (s - 2) * (s - 1) = D by dsimp only [D]; ring, ← hP_eq] at hpow_sum
      have hR_pow : |bulkEdgeworthPolySum μ s n x| ^ (s - 1) ≤
          C_R ^ (s - 1) * 2 ^ (s - 1) * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) * P_dom.eval x := by
        calc _ ≤ (C_R * (Real.sqrt n)⁻¹ * (1 + |x| ^ (3 * (s - 2)))) ^ (s - 1) :=
              pow_le_pow_left₀ (abs_nonneg _) (hCR n hn _) _
          _ = C_R ^ (s - 1) * ((Real.sqrt n)⁻¹) ^ (s - 1) *
                (1 + |x| ^ (3 * (s - 2))) ^ (s - 1) := by
              rw [mul_pow, mul_pow]
          _ ≤ C_R ^ (s - 1) * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) *
                (2 ^ (s - 1) * P_dom.eval x) := by
              rw [hpow_comb]; gcongr
          _ = _ := by ring
      have hqk_nn := quantizedGaussianWeight_nonneg (a := a) hh.le n k
      calc _ ≤ (C_T * |bulkEdgeworthPolySum μ s n x| ^ (s - 1)) *
                quantizedGaussianWeight a h n k :=
            mul_le_mul_of_nonneg_right ht hqk_nn
        _ ≤ C_T * (C_R ^ (s - 1) * 2 ^ (s - 1) * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) *
              P_dom.eval x) * quantizedGaussianWeight a h n k := by gcongr
        _ = _ := by dsimp only [C_rem, x]; ring
    have htsum_ge := (summable_eval_mul_quantizedGaussianWeight P_dom a hh hn).sum_le_tsum
      (bulkIndexFinset a h s n) fun k _ ↦
        mul_nonneg (by rw [hP_eq]; positivity) (quantizedGaussianWeight_nonneg (a := a) hh.le n k)
    calc _ ≤ C_rem * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) * ∑ k ∈ bulkIndexFinset a h s n,
          P_dom.eval (latticePoint a h n k) * quantizedGaussianWeight a h n k := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt_bd
      _ ≤ _ := by gcongr
  have hbulk_eq : latticeBulkSum (normalizedSumLaw P X n) a h s n α =
      ∑ k ∈ bulkIndexFinset a h s n,
        (sumMass P X a h n k / quantizedGaussianWeight a h n k) ^ α *
          quantizedGaussianWeight a h n k := by
    rw [latticeBulkSum_eq_sum _ hh s hn]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hqk := quantizedGaussianWeight_pos (a := a) hh hn k
    have hpm : 0 ≤ sumMass P X a h n k := by rw [sumMass_def]; exact measureReal_nonneg
    rw [← sumMass_def, Real.div_rpow hpm hqk.le,
      show quantizedGaussianWeight a h n k ^ α =
        quantizedGaussianWeight a h n k ^ (α - 1) * quantizedGaussianWeight a h n k by
      conv_lhs => rw [show α = (α - 1) + 1 by ring]; rw [Real.rpow_add hqk, Real.rpow_one]]
    field_simp [(Real.rpow_pos_of_pos hqk (α - 1)).ne', hqk.ne']
  have htri : |latticeBulkSum (normalizedSumLaw P X n) a h s n α -
      ∑ k ∈ bulkIndexFinset a h s n,
        taylorR (bulkEdgeworthPolySum μ s n (latticePoint a h n k)) *
          quantizedGaussianWeight a h n k| ≤
      α * 2 ^ (α - 1) * err n * (6 * (1 + Real.sqrt n / h)) +
      C_rem * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) *
        ∑' k : ℤ, P_dom.eval (latticePoint a h n k) * quantizedGaussianWeight a h n k := by
    rw [hbulk_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ bulkIndexFinset a h s n,
          (|(sumMass P X a h n k / quantizedGaussianWeight a h n k) ^ α -
              (1 + bulkEdgeworthPolySum μ s n (latticePoint a h n k)) ^ α| *
            quantizedGaussianWeight a h n k +
          |(1 + bulkEdgeworthPolySum μ s n (latticePoint a h n k)) ^ α -
              taylorR (bulkEdgeworthPolySum μ s n (latticePoint a h n k))| *
            quantizedGaussianWeight a h n k) := Finset.sum_le_sum fun k _ ↦ by
          have hqk_nn := quantizedGaussianWeight_nonneg (a := a) hh.le n k
          let A₀ := (sumMass P X a h n k / quantizedGaussianWeight a h n k) ^ α
          let B₀ := (1 + bulkEdgeworthPolySum μ s n (latticePoint a h n k)) ^ α
          let C₀ := taylorR (bulkEdgeworthPolySum μ s n (latticePoint a h n k))
          calc |(sumMass P X a h n k / quantizedGaussianWeight a h n k) ^ α *
                  quantizedGaussianWeight a h n k -
                taylorR (bulkEdgeworthPolySum μ s n (latticePoint a h n k)) *
                  quantizedGaussianWeight a h n k|
              = |A₀ - C₀| * quantizedGaussianWeight a h n k := by
                  dsimp only [A₀, C₀]; rw [← sub_mul, abs_mul, abs_of_nonneg hqk_nn]
            _ ≤ (|A₀ - B₀| + |B₀ - C₀|) * quantizedGaussianWeight a h n k :=
                  mul_le_mul_of_nonneg_right
                    (by rw [show A₀ - C₀ = (A₀ - B₀) + (B₀ - C₀) by ring]; exact abs_add_le _ _)
                    hqk_nn
            _ = _ := by dsimp only [A₀, B₀, C₀]; ring
      _ = (∑ k ∈ bulkIndexFinset a h s n, _) + ∑ k ∈ bulkIndexFinset a h s n, _ :=
          Finset.sum_add_distrib
      _ ≤ _ := add_le_add hmvt_sum htay_sum
  have hmul_pow1 : (n : ℝ) ^ (((s : ℝ) - 2) / 2) * (6 * (1 + Real.sqrt n / h)) =
      6 * ((Real.sqrt n)⁻¹ + h⁻¹) * (n : ℝ) ^ (((s : ℝ) - 1) / 2) := by
    have h1 : (n : ℝ) ^ (((s : ℝ) - 2) / 2) * Real.sqrt n = (n : ℝ) ^ (((s : ℝ) - 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; congr 1; ring
    have h2 : (n : ℝ) ^ (((s : ℝ) - 2) / 2) * 1 =
        (Real.sqrt n)⁻¹ * (n : ℝ) ^ (((s : ℝ) - 1) / 2) := by
      rw [mul_one, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
      congr 1; ring
    calc _ = 6 * ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * 1 +
            ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * Real.sqrt n) * h⁻¹) := by ring
      _ = 6 * ((Real.sqrt n)⁻¹ * (n : ℝ) ^ (((s : ℝ) - 1) / 2) +
            (n : ℝ) ^ (((s : ℝ) - 1) / 2) * h⁻¹) := by rw [h1, h2]
      _ = _ := by ring
  have hmul_pow2 : (n : ℝ) ^ (((s : ℝ) - 2) / 2) * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) =
      (Real.sqrt n)⁻¹ := by
    rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]; congr 1; ring
  calc _ ≤ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
          (α * 2 ^ (α - 1) * err n * (6 * (1 + Real.sqrt n / h)) +
          C_rem * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) *
            ∑' k : ℤ, P_dom.eval (latticePoint a h n k) * quantizedGaussianWeight a h n k) :=
        mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = maj n := by
        dsimp only [maj]
        calc _ = α * 2 ^ (α - 1) * err n *
                ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * (6 * (1 + Real.sqrt n / h))) +
                C_rem * ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2))) *
                  ∑' k : ℤ,
                    P_dom.eval (latticePoint a h n k) * quantizedGaussianWeight a h n k := by ring
          _ = _ := by rw [hmul_pow1, hmul_pow2]; ring

/-! ### 2. Gaussian Tail Bounds and Discrete-to-Continuous Moments -/

private lemma setIntegral_Ici_pow_mul_stdGaussianPDF_le (ℓ : ℕ) :
    ∃ C ≥ 0, ∀ M : ℝ, Real.sqrt (2 * (ℓ : ℝ)) + 1 ≤ M →
      ∫ x in Set.Ici M, |x| ^ ℓ * stdGaussianPDF x ≤
        C * M ^ ((ℓ : ℤ) - 1) * Real.exp (-(M ^ 2 / 2)) := by
  let inv2pi := (Real.sqrt (2 * Real.pi))⁻¹
  refine ⟨2 * inv2pi, by positivity, fun M hM ↦ ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hM_sq : 2 * (ℓ : ℝ) ≤ M ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2)
  have hcast : ∫ x in Set.Ici M, |x| ^ ℓ * stdGaussianPDF x =
      inv2pi * ∫ x in Set.Ioi M, x ^ ℓ * Real.exp (-(x ^ 2 / 2)) := by
    rw [integral_Ici_eq_integral_Ioi, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [stdGaussianPDF_eq, abs_of_pos (lt_trans hM_pos hx)]; ring
  have hint_exp : IntegrableOn (fun x : ℝ ↦ x ^ ℓ * Real.exp (-(x ^ 2 / 2))) (Set.Ioi M) := by
    refine ((integrable_abs_pow_mul_stdGaussianPDF ℓ).const_mul (Real.sqrt (2 * Real.pi))
        |>.integrableOn (s := Set.Ioi M)).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only; rw [stdGaussianPDF_eq, abs_of_pos (lt_trans hM_pos hx)]
    have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hpos.ne']
  have h1_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-(M / 2) * (x - M))) (Set.Ioi M) := by
    rw [show (fun x : ℝ ↦ Real.exp (-(M / 2) * (x - M))) =
        fun x : ℝ ↦ Real.exp (M ^ 2 / 2) * Real.exp (-(M / 2) * x) from funext fun x ↦ by
        rw [← Real.exp_add]; congr 1; ring]
    exact (integrableOn_exp_mul_Ioi (by linarith) M).const_mul _
  have hexp_int : ∫ x in Set.Ioi M, Real.exp (-(M / 2) * (x - M)) = 2 / M := by
    let F : ℝ → ℝ := fun x ↦ -(2 / M) * Real.exp (-(M / 2) * (x - M))
    have hd : ∀ x ∈ Set.Ici M, HasDerivAt F (Real.exp (-(M / 2) * (x - M))) x := fun x _ ↦ by
      have h1 := (((hasDerivAt_id x).sub_const M).const_mul (-(M / 2))).exp.const_mul (-(2 / M))
      refine h1.congr_deriv ?_; simp only [id_eq, mul_one]; field_simp [hM_pos.ne']
    have hlim : Tendsto F atTop (𝓝 0) := by
      have hsub : Tendsto (fun x : ℝ ↦ x - M) atTop atTop := by
        simp_rw [sub_eq_add_neg]; exact tendsto_atTop_add_const_right atTop (-M) tendsto_id
      simpa [F] using (Real.tendsto_exp_atBot.comp
        (hsub.const_mul_atTop_of_neg (by linarith : -(M / 2) < 0))).const_mul (-(2 / M))
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd h1_int hlim]; dsimp only [F]; simp
  have hmono : ∫ x in Set.Ioi M, x ^ ℓ * Real.exp (-(x ^ 2 / 2)) ≤
      M ^ ℓ * Real.exp (-(M ^ 2 / 2)) * (2 / M) := by
    calc _ ≤ ∫ x in Set.Ioi M,
          M ^ ℓ * Real.exp (-(M ^ 2 / 2)) * Real.exp (-(M / 2) * (x - M)) := by
          refine setIntegral_mono_on hint_exp (h1_int.const_mul _) measurableSet_Ioi fun x hx ↦ ?_
          have hx_pos : 0 < x := lt_trans hM_pos hx
          have h1 : x / M ≤ Real.exp ((x - M) / M) := by
            have := Real.add_one_le_exp ((x - M) / M)
            rwa [show (x - M) / M + 1 = x / M by field_simp [hM_pos.ne']; ring] at this
          have h2 : x ^ ℓ ≤ M ^ ℓ * Real.exp ((ℓ : ℝ) * ((x - M) / M)) := by
            rw [show x ^ ℓ = M ^ ℓ * (x / M) ^ ℓ by
                rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero ℓ hM_pos.ne')],
              Real.exp_nat_mul]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (div_nonneg hx_pos.le hM_pos.le) h1 ℓ) (pow_nonneg hM_pos.le ℓ)
          have h3 : (ℓ : ℝ) * ((x - M) / M) - x ^ 2 / 2 ≤ -(M ^ 2 / 2) + -(M / 2) * (x - M) := by
            have h4 : (ℓ : ℝ) / M ≤ x / 2 := by
              have : (ℓ : ℝ) / M ≤ M / 2 := (div_le_iff₀ hM_pos).mpr (by linarith)
              linarith [hx.le]
            have hdiff : ((ℓ : ℝ) * ((x - M) / M) - x ^ 2 / 2) -
                (-(M ^ 2 / 2) + -(M / 2) * (x - M)) = (x - M) * ((ℓ : ℝ) / M - x / 2) := by
              field_simp [hM_pos.ne']; ring
            nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.le) (sub_nonpos.mpr h4)]
          calc x ^ ℓ * Real.exp (-(x ^ 2 / 2))
              ≤ (M ^ ℓ * Real.exp ((ℓ : ℝ) * ((x - M) / M))) * Real.exp (-(x ^ 2 / 2)) :=
                mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
            _ = M ^ ℓ * Real.exp ((ℓ : ℝ) * ((x - M) / M) - x ^ 2 / 2) := by
                rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
            _ ≤ M ^ ℓ * Real.exp (-(M ^ 2 / 2) + -(M / 2) * (x - M)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (pow_nonneg hM_pos.le ℓ)
            _ = _ := by rw [Real.exp_add]; ring
      _ = M ^ ℓ * Real.exp (-(M ^ 2 / 2)) * (2 / M) := by rw [integral_const_mul, hexp_int]
  rw [hcast]
  calc inv2pi * ∫ x in Set.Ioi M, x ^ ℓ * Real.exp (-(x ^ 2 / 2))
      ≤ inv2pi * (M ^ ℓ * Real.exp (-(M ^ 2 / 2)) * (2 / M)) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = 2 * inv2pi * (M ^ (ℓ : ℤ) / M ^ (1 : ℤ)) * Real.exp (-(M ^ 2 / 2)) := by
        rw [zpow_natCast, zpow_one]; ring
    _ = 2 * inv2pi * M ^ ((ℓ : ℤ) - 1) * Real.exp (-(M ^ 2 / 2)) := by
        rw [← zpow_sub₀ hM_pos.ne']

private lemma setIntegral_abs_pow_mul_stdGaussianPDF_tail_le (ℓ : ℕ) :
    ∃ C ≥ 0, ∀ M : ℝ, Real.sqrt (2 * (ℓ : ℝ)) + 1 ≤ M →
      ∫ x in {x : ℝ | M ≤ |x|}, |x| ^ ℓ * stdGaussianPDF x ≤
        C * M ^ ((ℓ : ℤ) - 1) * Real.exp (-(M ^ 2 / 2)) := by
  obtain ⟨C, hC_nn, hC⟩ := setIntegral_Ici_pow_mul_stdGaussianPDF_le ℓ
  refine ⟨2 * C, by positivity, fun M hM ↦ ?_⟩
  have hset : {x : ℝ | M ≤ |x|} = Set.Ici M ∪ Set.Iic (-M) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs']
    tauto
  have hdisj : Disjoint (Set.Ici M) (Set.Iic (-M)) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    simp only [Set.mem_Ici, Set.mem_Iic] at hx1 hx2; linarith [lt_of_lt_of_le (by positivity) hM]
  have hsym : ∫ x in Set.Iic (-M), |x| ^ ℓ * stdGaussianPDF x =
      ∫ x in Set.Ici M, |x| ^ ℓ * stdGaussianPDF x := by
    have hsmul : (-1 : ℝ) • Set.Iic (-M) = Set.Ici M := by
      ext y; simp only [Set.mem_smul_set, smul_eq_mul, neg_mul, one_mul, Set.mem_Iic, Set.mem_Ici]
      exact ⟨fun ⟨_, _, _⟩ ↦ by linarith, fun _ ↦ ⟨-y, by linarith, neg_neg y⟩⟩
    have hs := Measure.setIntegral_comp_smul (μ := (volume : Measure ℝ))
      (fun x : ℝ ↦ |x| ^ ℓ * stdGaussianPDF x) (Set.Iic (-M)) (by norm_num : (-1 : ℝ) ≠ 0)
    simp only [Module.finrank_self, pow_one, inv_neg, inv_one, abs_neg, abs_one, one_smul,
      neg_smul, hsmul] at hs
    rw [← hs]
    exact setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by simp [stdGaussianPDF_neg]
  have hint1 : IntegrableOn (fun x : ℝ ↦ |x| ^ ℓ * stdGaussianPDF x) (Set.Ici M) :=
    (integrable_abs_pow_mul_stdGaussianPDF ℓ).integrableOn
  have hint2 : IntegrableOn (fun x : ℝ ↦ |x| ^ ℓ * stdGaussianPDF x) (Set.Iic (-M)) :=
    (integrable_abs_pow_mul_stdGaussianPDF ℓ).integrableOn
  rw [hset, setIntegral_union hdisj measurableSet_Iic hint1 hint2, hsym]; linarith [hC M hM]

private lemma sum_bulkIndexFinset_eq_tsum_sub_tail {a h : ℝ} (hh : 0 < h) (s : ℕ) {n : ℕ}
    (hn : 1 ≤ n) {g : ℤ → ℝ} (hg : Summable g) :
    ∑ k ∈ bulkIndexFinset a h s n, g k = (∑' k : ℤ, g k) - ∑' k : ℤ,
      Set.indicator {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|} g k := by
  have hsum := hg.sum_add_tsum_subtype_compl (bulkIndexFinset a h s n)
  have hsub : (∑' x : {x : ℤ // x ∉ bulkIndexFinset a h s n}, g x) =
      ∑' x : ((bulkIndexFinset a h s n : Set ℤ)ᶜ : Set ℤ), g x := rfl
  rw [hsub, tsum_subtype (bulkIndexFinset a h s n : Set ℤ)ᶜ g] at hsum
  have hind : (bulkIndexFinset a h s n : Set ℤ)ᶜ =
      {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|} := by
    ext j; simp only [Set.mem_compl_iff, Finset.mem_coe, Set.mem_ofPred_eq,
      mem_bulkIndexFinset_iff hh s hn, not_le]
  rw [hind] at hsum; linarith

private lemma tail_moment_le_of_closed_tail (a : ℝ) {h : ℝ} (hh : 0 < h) {s ℓ : ℕ} (hs : 3 ≤ s) :
    ∃ C ≥ 0, ∀ n : ℕ, 2 ≤ n → Real.sqrt (2 * (ℓ : ℝ)) + 1 ≤ bulkRadiusM s n →
      ∑' k : ℤ, Set.indicator {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|}
          (fun k ↦ |latticePoint a h n k| ^ ℓ * quantizedGaussianWeight a h n k) k ≤
        C * (bulkRadiusM s n ^ ((ℓ : ℤ) - 1) + bulkRadiusM s n ^ ℓ * (Real.sqrt n)⁻¹) *
          (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) := by
  obtain ⟨C, hC_nn, hC⟩ := setIntegral_abs_pow_mul_stdGaussianPDF_tail_le ℓ
  let C' : ℝ := max C (2 * h * (Real.sqrt (2 * Real.pi))⁻¹)
  refine ⟨C', le_max_of_le_left hC_nn, fun n hn hM ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hsumm := summable_abs_pow_mul_quantizedGaussianWeight a hh hn1 ℓ
  have hmono : ∑' k : ℤ, Set.indicator {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|}
        (fun k ↦ |latticePoint a h n k| ^ ℓ * quantizedGaussianWeight a h n k) k ≤
      ∑' k : ℤ, Set.indicator {k : ℤ | bulkRadiusM s n ≤ |latticePoint a h n k|}
        (fun k ↦ |latticePoint a h n k| ^ ℓ * quantizedGaussianWeight a h n k) k := by
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (hsumm.indicator _) (hsumm.indicator _)
    have hnn : 0 ≤ |latticePoint a h n k| ^ ℓ * quantizedGaussianWeight a h n k :=
      mul_nonneg (pow_nonneg (abs_nonneg _) _) (quantizedGaussianWeight_nonneg (a := a) hh.le n k)
    by_cases hlt : bulkRadiusM s n < |latticePoint a h n k|
    · rw [Set.indicator_of_mem hlt, Set.indicator_of_mem hlt.le]
    · rw [Set.indicator_of_notMem hlt]; exact Set.indicator_nonneg (fun _ _ ↦ hnn) _
  have hsqrt_ℓ : Real.sqrt (ℓ : ℝ) < bulkRadiusM s n := by
    have h1 : Real.sqrt (ℓ : ℝ) ≤ Real.sqrt (2 * (ℓ : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
    linarith
  have htail := abs_tsum_abs_pow_mul_quantizedGaussianWeight_tail_le a hh hn1 hsqrt_ℓ
  have hexp_M : Real.exp (-(bulkRadiusM s n ^ 2 / 2)) = (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) := by
    rw [bulkRadiusM_sq (by omega : 2 ≤ s) hn1,
      show -(((s : ℝ) - 2) * Real.log (n : ℝ) / 2) = Real.log (n : ℝ) * (-(((s : ℝ) - 2) / 2))
        by ring, ← Real.rpow_def_of_pos (Nat.cast_pos.mpr hn1)]
  have hdisc : 2 * latticeSpanN h n * bulkRadiusM s n ^ ℓ * stdGaussianPDF (bulkRadiusM s n) =
      2 * h * (Real.sqrt (2 * Real.pi))⁻¹ *
        (bulkRadiusM s n ^ ℓ * (Real.sqrt n)⁻¹) * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) := by
    rw [latticeSpanN_def, stdGaussianPDF_eq, hexp_M]; ring
  have hcont_bd : ∫ x in {x : ℝ | bulkRadiusM s n ≤ |x|}, |x| ^ ℓ * stdGaussianPDF x ≤
      C * bulkRadiusM s n ^ ((ℓ : ℤ) - 1) * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) := by
    simpa only [hexp_M] using hC (bulkRadiusM s n) hM
  have hM_pos : 0 < bulkRadiusM s n := bulkRadiusM_pos hs hn
  calc _ ≤ (C * bulkRadiusM s n ^ ((ℓ : ℤ) - 1) +
          2 * h * (Real.sqrt (2 * Real.pi))⁻¹ * (bulkRadiusM s n ^ ℓ * (Real.sqrt n)⁻¹)) *
          (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) := by
        linarith [hmono, (le_abs_self _).trans htail, hcont_bd, hdisc]
    _ ≤ C' * (bulkRadiusM s n ^ ((ℓ : ℤ) - 1) + bulkRadiusM s n ^ ℓ * (Real.sqrt n)⁻¹) *
          (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) := by
        have h1 : 0 ≤ bulkRadiusM s n ^ ((ℓ : ℤ) - 1) := zpow_nonneg hM_pos.le _
        have h2 : 0 ≤ bulkRadiusM s n ^ ℓ * (Real.sqrt n)⁻¹ := by positivity
        have h3 : 0 ≤ (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) := by positivity
        rw [add_mul]
        calc _ ≤ C' * bulkRadiusM s n ^ ((ℓ : ℤ) - 1) * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) +
              C' * (bulkRadiusM s n ^ ℓ * (Real.sqrt n)⁻¹) *
                (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) := by
              gcongr; exacts [le_max_left _ _, le_max_right _ _]
          _ = _ := by ring

private lemma tendsto_bulk_sum_quantizedGaussianWeight_sub_one_zero (a : ℝ) {h : ℝ} (hh : 0 < h)
    {s : ℕ} (hs : 3 ≤ s) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
      |∑ k ∈ bulkIndexFinset a h s n, quantizedGaussianWeight a h n k - 1|) atTop (𝓝 0) := by
  obtain ⟨C, _, hC_tail⟩ := tail_moment_le_of_closed_tail a hh (ℓ := 0) hs
  have hM_inv : Tendsto (fun n : ℕ ↦ (bulkRadiusM s n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_bulkRadiusM_atTop hs)
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
      (2 * Real.exp (-2 * Real.pi ^ 2 * (n : ℝ) / h ^ 2) /
        (1 - Real.exp (-2 * Real.pi ^ 2 * (n : ℝ) / h ^ 2)))) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_div_one_sub_zero (((s : ℝ) - 2) / 2)
      (2 * Real.pi ^ 2 / h ^ 2) (by positivity)).const_mul 2
    rw [mul_zero] at h0
    refine h0.congr fun n ↦ ?_
    rw [show -(2 * Real.pi ^ 2 / h ^ 2) * (n : ℝ) = -2 * Real.pi ^ 2 * (n : ℝ) / h ^ 2 by ring]
    ring
  have h2 : Tendsto (fun n : ℕ ↦ C * ((bulkRadiusM s n)⁻¹ + (Real.sqrt n)⁻¹)) atTop (𝓝 0) := by
    have hsum := hM_inv.add tendsto_inv_sqrt_zero
    rw [add_zero] at hsum
    have hmul := hsum.const_mul C
    rw [mul_zero] at hmul
    exact hmul
  have hmaj_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
        (2 * Real.exp (-2 * Real.pi ^ 2 * (n : ℝ) / h ^ 2) /
          (1 - Real.exp (-2 * Real.pi ^ 2 * (n : ℝ) / h ^ 2))) +
      C * ((bulkRadiusM s n)⁻¹ + (Real.sqrt n)⁻¹)) atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_lim
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (abs_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_bulkRadiusM_atTop hs).eventually_ge_atTop 1]
    with n hn hM1
  have hn1 : 1 ≤ n := by omega
  have hM : Real.sqrt (2 * ((0 : ℕ) : ℝ)) + 1 ≤ bulkRadiusM s n := by simpa using hM1
  have hsplit := sum_bulkIndexFinset_eq_tsum_sub_tail (a := a) hh s hn1
    (summable_quantizedGaussianWeight (a := a) hh hn1)
  rw [← quantizedGaussianMassSum_def] at hsplit
  have htail := hC_tail n hn hM
  have htail_lhs :
      (∑' k : ℤ, Set.indicator {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|}
        (quantizedGaussianWeight a h n) k) =
      ∑' k : ℤ, Set.indicator {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|}
        (fun k ↦ |latticePoint a h n k| ^ 0 * quantizedGaussianWeight a h n k) k :=
    tsum_congr fun k ↦ by simp only [pow_zero, one_mul]
  have htail_rhs :
      C * (bulkRadiusM s n ^ (((0 : ℕ) : ℤ) - 1) +
          bulkRadiusM s n ^ 0 * (Real.sqrt n)⁻¹) * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) =
      C * ((bulkRadiusM s n)⁻¹ + (Real.sqrt n)⁻¹) * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) := by
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_sub, zpow_neg_one]
  have htail_nn : 0 ≤ ∑' k : ℤ, Set.indicator {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|}
      (quantizedGaussianWeight a h n) k :=
    tsum_nonneg fun k ↦
      Set.indicator_nonneg (fun _ _ ↦ quantizedGaussianWeight_nonneg (a := a) hh.le n k) _
  have hpow_cancel : (n : ℝ) ^ (((s : ℝ) - 2) / 2) * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) = 1 := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr hn1), add_neg_cancel, Real.rpow_zero]
  have htail_abs : |∑' k : ℤ, Set.indicator {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|}
      (quantizedGaussianWeight a h n) k| ≤
      C * ((bulkRadiusM s n)⁻¹ + (Real.sqrt n)⁻¹) * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) := by
    rw [abs_of_nonneg htail_nn, htail_lhs, ← htail_rhs]
    exact htail
  have htri : |∑ k ∈ bulkIndexFinset a h s n, quantizedGaussianWeight a h n k - 1| ≤
      2 * Real.exp (-2 * Real.pi ^ 2 * (n : ℝ) / h ^ 2) /
        (1 - Real.exp (-2 * Real.pi ^ 2 * (n : ℝ) / h ^ 2)) +
      C * ((bulkRadiusM s n)⁻¹ + (Real.sqrt n)⁻¹) * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) := by
    rw [hsplit]
    have hre : quantizedGaussianMassSum a h n -
        (∑' k : ℤ, Set.indicator {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|}
          (quantizedGaussianWeight a h n) k) - 1 =
        (quantizedGaussianMassSum a h n - 1) -
          ∑' k : ℤ, Set.indicator {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|}
            (quantizedGaussianWeight a h n) k := by ring
    rw [hre]
    exact (abs_sub _ _).trans (add_le_add (abs_quantizedGaussianMassSum_sub_one_le a hh hn1)
      htail_abs)
  refine (mul_le_mul_of_nonneg_left htri
    (Real.rpow_nonneg (Nat.cast_nonneg n) (((s : ℝ) - 2) / 2))).trans_eq ?_
  calc (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
        (2 * Real.exp (-2 * Real.pi ^ 2 * (n : ℝ) / h ^ 2) /
          (1 - Real.exp (-2 * Real.pi ^ 2 * (n : ℝ) / h ^ 2)) +
        C * ((bulkRadiusM s n)⁻¹ + (Real.sqrt n)⁻¹) * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)))
      = (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
          (2 * Real.exp (-2 * Real.pi ^ 2 * (n : ℝ) / h ^ 2) /
            (1 - Real.exp (-2 * Real.pi ^ 2 * (n : ℝ) / h ^ 2))) +
        C * ((bulkRadiusM s n)⁻¹ + (Real.sqrt n)⁻¹) *
          ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2))) := by ring
    _ = _ := by rw [hpow_cancel, mul_one]

private lemma tendsto_bulk_sum_pow_mul_quantizedGaussianWeight_sub_integral_zero
    (μ : Measure ℝ) (a : ℝ) {h : ℝ} (hh : 0 < h) {s m : ℕ} (hs : 3 ≤ s) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
      |∑ k ∈ bulkIndexFinset a h s n, bulkEdgeworthPolySum μ s n (latticePoint a h n k) ^ m *
          quantizedGaussianWeight a h n k -
        ∫ x : ℝ, bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x|) atTop (𝓝 0) := by
  let Pσ : Sym ℕ m → Polynomial ℝ := fun σ ↦
    ∏ r ∈ Finset.Icc 1 (s - 2), edgeworthPoly (measureMomentCumulant μ) r ^ σ.val.count r
  choose Cσ _ hCσ_bd using fun σ ↦
    exists_abs_sum_eval_mul_quantizedGaussianWeight_sub_integral_le (Pσ σ) a hh
  let C_full : ℝ := ∑ σ ∈ (Finset.Icc 1 (s - 2)).sym m, (σ.val.countPerms : ℝ) * Cσ σ
  obtain ⟨C_R, _, hCR⟩ := abs_bulkEdgeworthPolySum_le μ s
  let D : ℕ := 3 * (s - 2) * m
  obtain ⟨C₀, _, hC₀_tail⟩ := tail_moment_le_of_closed_tail a hh (ℓ := 0) hs
  obtain ⟨CD, _, hCD_tail⟩ := tail_moment_le_of_closed_tail a hh (ℓ := D) hs
  let C_tail : ℝ := C_R ^ m * 2 ^ m * max C₀ CD
  have h1 : Tendsto (fun n : ℕ ↦ C_full * ((n : ℝ) ^ (((s : ℝ) - 2) / 2) *
      (Real.exp (-Real.pi ^ 2 * (n : ℝ) / h ^ 2) /
        (1 - Real.exp (-Real.pi ^ 2 * (n : ℝ) / h ^ 2))))) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_div_one_sub_zero (((s : ℝ) - 2) / 2)
      (Real.pi ^ 2 / h ^ 2) (by positivity)).const_mul C_full
    rw [mul_zero] at h0
    refine h0.congr fun n ↦ ?_
    rw [show -(Real.pi ^ 2 / h ^ 2) * (n : ℝ) = -Real.pi ^ 2 * (n : ℝ) / h ^ 2 by ring]
  have hiM : Tendsto (fun n : ℕ ↦ (bulkRadiusM s n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_bulkRadiusM_atTop hs)
  have hD1 : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ * bulkRadiusM s n ^ ((D : ℤ) - 1))
      atTop (𝓝 0) := by
    rcases eq_or_ne D 0 with hD0 | hD0
    · simp only [hD0, Nat.cast_zero, zero_sub, zpow_neg_one]
      simpa using tendsto_inv_sqrt_zero.mul hiM
    · have hD1' : (D : ℤ) - 1 = ((D - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero hD0), Nat.cast_one]
      exact (tendsto_bulkRadiusM_pow_mul_inv_sqrt_zero s (D - 1)).congr fun n ↦ by
        rw [hD1', zpow_natCast, mul_comm]
  have hD2 : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ * (bulkRadiusM s n ^ D * (Real.sqrt n)⁻¹))
      atTop (𝓝 0) := by
    simpa [mul_assoc, mul_left_comm] using
      tendsto_inv_sqrt_zero.mul (tendsto_bulkRadiusM_pow_mul_inv_sqrt_zero s D)
  have h2 : Tendsto (fun n : ℕ ↦ C_tail * (Real.sqrt n)⁻¹ *
      (((bulkRadiusM s n)⁻¹ + (Real.sqrt n)⁻¹) +
        (bulkRadiusM s n ^ ((D : ℤ) - 1) + bulkRadiusM s n ^ D * (Real.sqrt n)⁻¹)))
      atTop (𝓝 0) := by
    have hsum1 : Tendsto (fun n : ℕ ↦ (bulkRadiusM s n)⁻¹ + (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
      simpa only [add_zero] using hiM.add tendsto_inv_sqrt_zero
    have hmul1 : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ *
        ((bulkRadiusM s n)⁻¹ + (Real.sqrt n)⁻¹)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_inv_sqrt_zero.mul hsum1
    have hsum2 : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ * bulkRadiusM s n ^ ((D : ℤ) - 1) +
        (Real.sqrt n)⁻¹ * (bulkRadiusM s n ^ D * (Real.sqrt n)⁻¹)) atTop (𝓝 0) := by
      simpa only [add_zero] using hD1.add hD2
    have hpart : Tendsto (fun n : ℕ ↦ C_tail *
        ((Real.sqrt n)⁻¹ * ((bulkRadiusM s n)⁻¹ + (Real.sqrt n)⁻¹) +
          ((Real.sqrt n)⁻¹ * bulkRadiusM s n ^ ((D : ℤ) - 1) +
            (Real.sqrt n)⁻¹ * (bulkRadiusM s n ^ D * (Real.sqrt n)⁻¹)))) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (hmul1.add hsum2).const_mul C_tail
    refine hpart.congr fun n ↦ ?_; ring
  let maj : ℕ → ℝ := fun n ↦
    C_full * ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * (Real.exp (-Real.pi ^ 2 * (n : ℝ) / h ^ 2) /
      (1 - Real.exp (-Real.pi ^ 2 * (n : ℝ) / h ^ 2)))) +
    C_tail * (Real.sqrt n)⁻¹ * (((bulkRadiusM s n)⁻¹ + (Real.sqrt n)⁻¹) +
      (bulkRadiusM s n ^ ((D : ℤ) - 1) + bulkRadiusM s n ^ D * (Real.sqrt n)⁻¹))
  have hmaj_lim : Tendsto maj atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_lim
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (abs_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_bulkRadiusM_atTop hs).eventually_ge_atTop (Real.sqrt (2 * ((0 : ℕ) : ℝ)) + 1),
    (tendsto_bulkRadiusM_atTop hs).eventually_ge_atTop (Real.sqrt (2 * (D : ℝ)) + 1)]
    with n hn hM0 hMD
  have hn1 : 1 ≤ n := by omega
  have hsq1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
  have hinv_le : (Real.sqrt n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq1
  have hinv_nn : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let g_n : ℤ → ℝ := fun k ↦
    bulkEdgeworthPolySum μ s n (latticePoint a h n k) ^ m * quantizedGaussianWeight a h n k
  have hg_rew : g_n = fun k ↦ ∑ σ ∈ (Finset.Icc 1 (s - 2)).sym m,
      ((σ.val.countPerms : ℝ) * (Real.sqrt n)⁻¹ ^ σ.val.sum) *
        ((Pσ σ).eval (latticePoint a h n k) * quantizedGaussianWeight a h n k) := by
    ext k; dsimp only [g_n]; rw [bulkEdgeworthPolySum_pow_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hg_summ : Summable g_n := by
    rw [hg_rew]; exact summable_sum fun σ _ ↦
      (summable_eval_mul_quantizedGaussianWeight (Pσ σ) a hh hn1).mul_left _
  have hsplit := sum_bulkIndexFinset_eq_tsum_sub_tail (a := a) hh s hn1 hg_summ
  have hfull_bd :
      |∑' k : ℤ, g_n k - ∫ x : ℝ, bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x| ≤
      C_full * (Real.exp (-Real.pi ^ 2 * (n : ℝ) / h ^ 2) /
        (1 - Real.exp (-Real.pi ^ 2 * (n : ℝ) / h ^ 2))) := by
    have htsum_eq : (∑' k : ℤ, g_n k) = ∑ σ ∈ (Finset.Icc 1 (s - 2)).sym m,
        ((σ.val.countPerms : ℝ) * (Real.sqrt n)⁻¹ ^ σ.val.sum) *
          ∑' k : ℤ, (Pσ σ).eval (latticePoint a h n k) * quantizedGaussianWeight a h n k := by
      rw [hg_rew, Summable.tsum_finsetSum fun σ _ ↦
        (summable_eval_mul_quantizedGaussianWeight (Pσ σ) a hh hn1).mul_left _]
      exact Finset.sum_congr rfl fun _ _ ↦ tsum_mul_left
    have hint_eq : (∫ x : ℝ, bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x) =
        ∑ σ ∈ (Finset.Icc 1 (s - 2)).sym m,
          ((σ.val.countPerms : ℝ) * (Real.sqrt n)⁻¹ ^ σ.val.sum) *
            ∫ x : ℝ, (Pσ σ).eval x * stdGaussianPDF x := by
      rw [show (fun x : ℝ ↦ bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x) =
          fun x : ℝ ↦ ∑ σ ∈ (Finset.Icc 1 (s - 2)).sym m,
            ((σ.val.countPerms : ℝ) * (Real.sqrt n)⁻¹ ^ σ.val.sum) *
              ((Pσ σ).eval x * stdGaussianPDF x) by
          ext x; rw [bulkEdgeworthPolySum_pow_eq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        integral_finsetSum _ fun _ _ ↦ (integrable_eval_mul_stdGaussianPDF _).const_mul _]
      exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    rw [htsum_eq, hint_eq, ← Finset.sum_sub_distrib, show C_full =
      ∑ σ ∈ (Finset.Icc 1 (s - 2)).sym m, (σ.val.countPerms : ℝ) * Cσ σ from rfl, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hinv_nn _))]
    have hpow1 : (Real.sqrt n)⁻¹ ^ σ.val.sum ≤ 1 := pow_le_one₀ hinv_nn hinv_le
    calc _ ≤ (σ.val.countPerms : ℝ) * 1 *
            (Cσ σ * (Real.exp (-Real.pi ^ 2 * (n : ℝ) / h ^ 2) /
              (1 - Real.exp (-Real.pi ^ 2 * (n : ℝ) / h ^ 2)))) := by gcongr; exact hCσ_bd σ n hn1
      _ = _ := by ring
  have htail_bd : |∑' k : ℤ,
      Set.indicator {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|} g_n k| ≤
      C_tail * (Real.sqrt n)⁻¹ * (((bulkRadiusM s n)⁻¹ + (Real.sqrt n)⁻¹) +
        (bulkRadiusM s n ^ ((D : ℤ) - 1) + bulkRadiusM s n ^ D * (Real.sqrt n)⁻¹)) *
        (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) := by
    let maj_k : ℤ → ℝ := fun k ↦ C_R ^ m * 2 ^ m * (Real.sqrt n)⁻¹ *
      (|latticePoint a h n k| ^ 0 * quantizedGaussianWeight a h n k +
        |latticePoint a h n k| ^ D * quantizedGaussianWeight a h n k)
    have hsumm0 := summable_abs_pow_mul_quantizedGaussianWeight a hh hn1 0
    have hsummD := summable_abs_pow_mul_quantizedGaussianWeight a hh hn1 D
    have hpt_norm : ∀ k : ℤ,
        ‖Set.indicator {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|} g_n k‖ ≤
          Set.indicator {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|} maj_k k := fun k ↦ by
      by_cases hk : bulkRadiusM s n < |latticePoint a h n k|
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, Real.norm_eq_abs]
        dsimp only [g_n, maj_k]
        rw [abs_mul, abs_pow, abs_of_nonneg (quantizedGaussianWeight_nonneg (a := a) hh.le n k)]
        have hinv_m : (Real.sqrt n)⁻¹ ^ m ≤ (Real.sqrt n)⁻¹ :=
          (pow_le_pow_of_le_one hinv_nn hinv_le hm).trans_eq (pow_one _)
        have hpow_1x := one_add_pow_le_two_pow_mul
          (pow_nonneg (abs_nonneg (latticePoint a h n k)) (3 * (s - 2))) m
        rw [← pow_mul] at hpow_1x
        calc _ ≤ (C_R * (Real.sqrt n)⁻¹ * (1 + |latticePoint a h n k| ^ (3 * (s - 2)))) ^ m *
              quantizedGaussianWeight a h n k := by
              gcongr; exacts [quantizedGaussianWeight_nonneg (a := a) hh.le n k, hCR n hn1 _]
          _ = C_R ^ m * (Real.sqrt n)⁻¹ ^ m * (1 + |latticePoint a h n k| ^ (3 * (s - 2))) ^ m *
                quantizedGaussianWeight a h n k := by rw [mul_pow, mul_pow]
          _ ≤ C_R ^ m * (Real.sqrt n)⁻¹ * (2 ^ m * (1 + |latticePoint a h n k| ^ D)) *
                quantizedGaussianWeight a h n k := by
              gcongr; exact quantizedGaussianWeight_nonneg (a := a) hh.le n k
          _ = _ := by simp only [pow_zero]; ring
      · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, norm_zero]
    have hnorm_tsum := (norm_tsum_le_tsum_norm (hg_summ.indicator _).norm).trans
      (Summable.tsum_le_tsum hpt_norm (hg_summ.indicator _).norm
        (((hsumm0.add hsummD).mul_left _).indicator _))
    rw [Real.norm_eq_abs] at hnorm_tsum
    have hmaj_eq : (∑' k : ℤ, Set.indicator {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|}
          maj_k k) = C_R ^ m * 2 ^ m * (Real.sqrt n)⁻¹ *
        ((∑' k : ℤ, Set.indicator {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|}
          (fun k ↦ |latticePoint a h n k| ^ 0 * quantizedGaussianWeight a h n k) k) +
        ∑' k : ℤ, Set.indicator {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|}
          (fun k ↦ |latticePoint a h n k| ^ D * quantizedGaussianWeight a h n k) k) := by
      have hrew : (fun k : ℤ ↦ Set.indicator {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|}
            maj_k k) = fun k : ℤ ↦ (C_R ^ m * 2 ^ m * (Real.sqrt n)⁻¹) *
            (Set.indicator {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|}
              (fun k ↦ |latticePoint a h n k| ^ 0 * quantizedGaussianWeight a h n k) k +
            Set.indicator {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|}
              (fun k ↦ |latticePoint a h n k| ^ D * quantizedGaussianWeight a h n k) k) := by
        ext k; by_cases hk : bulkRadiusM s n < |latticePoint a h n k| <;> simp [hk, maj_k]
      rw [hrew, tsum_mul_left, Summable.tsum_add (hsumm0.indicator _) (hsummD.indicator _)]
    have h0' := hC₀_tail n hn hM0
    have hD' := hCD_tail n hn hMD
    simp only [Nat.cast_zero, zero_sub, zpow_neg_one] at h0'
    rw [pow_zero] at h0'
    have hM_pos : 0 < bulkRadiusM s n := bulkRadiusM_pos hs hn
    have h1nn : 0 ≤ (bulkRadiusM s n)⁻¹ + (Real.sqrt n)⁻¹ := by positivity
    have h2nn : 0 ≤ bulkRadiusM s n ^ ((D : ℤ) - 1) + bulkRadiusM s n ^ D * (Real.sqrt n)⁻¹ :=
      add_nonneg (zpow_nonneg hM_pos.le _) (by positivity)
    calc _ ≤ C_R ^ m * 2 ^ m * (Real.sqrt n)⁻¹ *
            (C₀ * ((bulkRadiusM s n)⁻¹ + 1 * (Real.sqrt n)⁻¹) *
                (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) +
              CD * (bulkRadiusM s n ^ ((D : ℤ) - 1) +
                  bulkRadiusM s n ^ D * (Real.sqrt n)⁻¹) *
                (n : ℝ) ^ (-(((s : ℝ) - 2) / 2))) :=
          hnorm_tsum.trans
            (hmaj_eq ▸ mul_le_mul_of_nonneg_left (add_le_add h0' hD') (by positivity))
      _ ≤ C_R ^ m * 2 ^ m * (Real.sqrt n)⁻¹ *
            (max C₀ CD * ((bulkRadiusM s n)⁻¹ + (Real.sqrt n)⁻¹) *
                (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) +
              max C₀ CD * (bulkRadiusM s n ^ ((D : ℤ) - 1) +
                  bulkRadiusM s n ^ D * (Real.sqrt n)⁻¹) *
                (n : ℝ) ^ (-(((s : ℝ) - 2) / 2))) := by
          rw [one_mul]; gcongr; exacts [le_max_left _ _, le_max_right _ _]
      _ = _ := by dsimp only [C_tail]; ring
  have hpow_cancel : (n : ℝ) ^ (((s : ℝ) - 2) / 2) * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) = 1 := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr hn1), add_neg_cancel, Real.rpow_zero]
  calc _ ≤ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
          (|∑' k : ℤ, g_n k - ∫ x : ℝ, bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x| +
            |∑' k : ℤ,
              Set.indicator {k : ℤ | bulkRadiusM s n < |latticePoint a h n k|} g_n k|) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        change |∑ k ∈ bulkIndexFinset a h s n, g_n k - _| ≤ _
        rw [hsplit, sub_right_comm]; exact abs_sub _ _
    _ ≤ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
          (C_full * (Real.exp (-Real.pi ^ 2 * (n : ℝ) / h ^ 2) /
              (1 - Real.exp (-Real.pi ^ 2 * (n : ℝ) / h ^ 2))) +
            C_tail * (Real.sqrt n)⁻¹ * (((bulkRadiusM s n)⁻¹ + (Real.sqrt n)⁻¹) +
              (bulkRadiusM s n ^ ((D : ℤ) - 1) + bulkRadiusM s n ^ D * (Real.sqrt n)⁻¹)) *
              (n : ℝ) ^ (-(((s : ℝ) - 2) / 2))) := by gcongr
    _ = C_full * ((n : ℝ) ^ (((s : ℝ) - 2) / 2) *
            (Real.exp (-Real.pi ^ 2 * (n : ℝ) / h ^ 2) /
              (1 - Real.exp (-Real.pi ^ 2 * (n : ℝ) / h ^ 2)))) +
          C_tail * (Real.sqrt n)⁻¹ * (((bulkRadiusM s n)⁻¹ + (Real.sqrt n)⁻¹) +
            (bulkRadiusM s n ^ ((D : ℤ) - 1) + bulkRadiusM s n ^ D * (Real.sqrt n)⁻¹)) *
            ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2))) := by ring
    _ = maj n := by dsimp only [maj]; rw [hpow_cancel, mul_one]

/-! ### 3. Main Bulk Expansion Theorem (`prop:bulk-expansion`) -/

/-- **Bulk expansion of the lattice Rényi sum** (`prop:bulk-expansion`): for `1 < α`, integer
`s ≥ 3`, and i.i.d. standardized lattice random variables `X : ℕ → Ω → ℝ` with maximal
span `h > 0` and finite `s`-th absolute moment,
`I(M_n(s)) = 1 + ∑_{j=1}^{⌊s/2 - 1⌋} b_j n ^ (-j) + o(n ^ (-(s - 2) / 2))`. -/
theorem prop_bulk_expansion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (h_law : ∀ i, P.map (X i) = μ)
    {a h : ℝ} (hmax : IsMaximalLatticeSpan μ a h) {s : ℕ} (hs : 3 ≤ s) {α : ℝ} (hα : 1 < α)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ s) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
      |latticeBulkSum (normalizedSumLaw P X n) a h s n α -
        (1 + ∑ j ∈ Finset.Icc 1 ((s - 2) / 2),
          bulkExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ)))|) atTop (𝓝 0) := by
  have hh : 0 < h := hmax.isLatticeLaw.pos_span
  have h1 := tendsto_bulk_ratio_discrepancy_zero h_indep hX h_law hmax hs hα hint hmean hvar
  have h2 := tendsto_bulk_sum_quantizedGaussianWeight_sub_one_zero a hh hs
  have h3 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
      |∑ m ∈ Finset.Icc 1 (s - 2),
          (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) *
            ((∑ k ∈ bulkIndexFinset a h s n,
              bulkEdgeworthPolySum μ s n (latticePoint a h n k) ^ m *
                quantizedGaussianWeight a h n k) -
            ∫ x : ℝ, bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x)|) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun n : ℕ ↦ ∑ m ∈ Finset.Icc 1 (s - 2),
        |(∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ)| *
          ((n : ℝ) ^ (((s : ℝ) - 2) / 2) *
            |∑ k ∈ bulkIndexFinset a h s n,
              bulkEdgeworthPolySum μ s n (latticePoint a h n k) ^ m *
                quantizedGaussianWeight a h n k -
            ∫ x : ℝ, bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x|)) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _ ∈ Finset.Icc 1 (s - 2), 0 by rw [Finset.sum_const_zero]]
      refine tendsto_finsetSum _ fun m hm ↦ ?_
      have hterm_lim :=
        tendsto_bulk_sum_pow_mul_quantizedGaussianWeight_sub_integral_zero
          μ a hh hs (Finset.mem_Icc.mp hm).1
      simpa only [mul_zero] using hterm_lim.const_mul
        |(∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ)|
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (abs_nonneg _)) (Eventually.of_forall fun n ↦ ?_)
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [abs_mul]; exact le_of_eq (by ring)
  have hsum := ((h1.add h2).add h3).add (tendsto_bulkTaylor_sub_expansion_zero μ α hs)
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (abs_nonneg _)) (Eventually.of_forall fun n ↦ ?_)
  let A := latticeBulkSum (normalizedSumLaw P X n) a h s n α
  let B := ∑ k ∈ bulkIndexFinset a h s n,
    (1 + ∑ m ∈ Finset.Icc 1 (s - 2),
      (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) *
        bulkEdgeworthPolySum μ s n (latticePoint a h n k) ^ m) * quantizedGaussianWeight a h n k
  let C := 1 + ∑ m ∈ Finset.Icc 1 (s - 2),
    (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) *
      ∫ x : ℝ, bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x
  let D := 1 + ∑ j ∈ Finset.Icc 1 ((s - 2) / 2),
    bulkExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ))
  have hB_eq : B = (∑ k ∈ bulkIndexFinset a h s n, quantizedGaussianWeight a h n k) +
      ∑ m ∈ Finset.Icc 1 (s - 2),
        (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) *
          ∑ k ∈ bulkIndexFinset a h s n,
            bulkEdgeworthPolySum μ s n (latticePoint a h n k) ^ m *
              quantizedGaussianWeight a h n k := by
    dsimp only [B]
    have hadd_sum : ∀ k ∈ bulkIndexFinset a h s n,
        (1 + ∑ m ∈ Finset.Icc 1 (s - 2),
          (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) *
            bulkEdgeworthPolySum μ s n (latticePoint a h n k) ^ m) *
          quantizedGaussianWeight a h n k =
        quantizedGaussianWeight a h n k +
          ∑ m ∈ Finset.Icc 1 (s - 2),
            (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) *
              (bulkEdgeworthPolySum μ s n (latticePoint a h n k) ^ m *
                quantizedGaussianWeight a h n k) := fun k _ ↦ by
      rw [add_mul, one_mul, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hadd_sum, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
  have hswap : B - C = (∑ k ∈ bulkIndexFinset a h s n, quantizedGaussianWeight a h n k - 1) +
      ∑ m ∈ Finset.Icc 1 (s - 2),
        (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) *
          ((∑ k ∈ bulkIndexFinset a h s n,
            bulkEdgeworthPolySum μ s n (latticePoint a h n k) ^ m *
              quantizedGaussianWeight a h n k) -
          ∫ x : ℝ, bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x) := by
    rw [hB_eq]; dsimp only [C]
    have hsub_m : (∑ m ∈ Finset.Icc 1 (s - 2),
          (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) *
            ∑ k ∈ bulkIndexFinset a h s n,
              bulkEdgeworthPolySum μ s n (latticePoint a h n k) ^ m *
                quantizedGaussianWeight a h n k) -
        ∑ m ∈ Finset.Icc 1 (s - 2),
          (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) *
            ∫ x : ℝ, bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x =
        ∑ m ∈ Finset.Icc 1 (s - 2),
          (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) *
            ((∑ k ∈ bulkIndexFinset a h s n,
              bulkEdgeworthPolySum μ s n (latticePoint a h n k) ^ m *
                quantizedGaussianWeight a h n k) -
            ∫ x : ℝ, bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ (mul_sub _ _ _).symm
    linarith
  have h12 : |A - D| ≤ |A - B| + |B - C| + |C - D| := by
    calc |A - D| ≤ |A - B| + |B - D| := abs_sub_le A B D
      _ ≤ |A - B| + (|B - C| + |C - D|) := by gcongr; exact abs_sub_le B C D
      _ = _ := by ring
  have hBC : |B - C| ≤ |∑ k ∈ bulkIndexFinset a h s n, quantizedGaussianWeight a h n k - 1| +
      |∑ m ∈ Finset.Icc 1 (s - 2),
        (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) *
          ((∑ k ∈ bulkIndexFinset a h s n,
            bulkEdgeworthPolySum μ s n (latticePoint a h n k) ^ m *
              quantizedGaussianWeight a h n k) -
          ∫ x : ℝ, bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x)| := by
    rw [hswap]; exact abs_add_le _ _
  have htri : |A - D| ≤ |A - B| +
      |∑ k ∈ bulkIndexFinset a h s n, quantizedGaussianWeight a h n k - 1| +
      |∑ m ∈ Finset.Icc 1 (s - 2),
        (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) *
          ((∑ k ∈ bulkIndexFinset a h s n,
            bulkEdgeworthPolySum μ s n (latticePoint a h n k) ^ m *
              quantizedGaussianWeight a h n k) -
          ∫ x : ℝ, bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x)| + |C - D| := by
    linarith
  calc (n : ℝ) ^ (((s : ℝ) - 2) / 2) * |A - D|
      ≤ (n : ℝ) ^ (((s : ℝ) - 2) / 2) * (|A - B| +
          |∑ k ∈ bulkIndexFinset a h s n, quantizedGaussianWeight a h n k - 1| +
          |∑ m ∈ Finset.Icc 1 (s - 2),
            (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) *
              ((∑ k ∈ bulkIndexFinset a h s n,
                bulkEdgeworthPolySum μ s n (latticePoint a h n k) ^ m *
                  quantizedGaussianWeight a h n k) -
              ∫ x : ℝ, bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x)| + |C - D|) :=
        mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by dsimp only [A, B, C, D]; ring

end Papers.arxiv_2608_16144
