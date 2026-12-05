module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. G. Solodky, Y. A. Volynets, "Numerical
   differentiation of functions on the half-line in a weighted uniform metric",
   arXiv:2609.23833, https://arxiv.org/abs/2609.23833. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23833/README.md.
-/

public import Papers.arxiv_2609_23833.Preliminaries
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp

/-!
# Error Estimates for Numerical Differentiation in a Weighted Uniform Metric

Develops the canonical `C^r` representative on `(0, ∞)`, the three-term error decomposition,
componentwise upper bounds for truncation, regularization, and noise propagation, and the balanced
optimal recovery rate from Section 2 of Solodky and Volynets, *Numerical differentiation of
functions on the half-line in a weighted uniform metric* (`arXiv:2609.23833`).

## Main declarations

* **Canonical `C^r` representative on `(0, ∞)`**: `wienerSmoothRep`, `wienerSmoothRep_def`,
  `wienerSmoothRep_contDiffOn`, `wienerSmoothRep_ae_eq`,
  `iteratedDeriv_wienerSmoothRep_eq_tsum`, `wienerSmoothRep_zero`, `wienerSmoothRep_neg`,
  `wienerSmoothRep_smul`, and `wienerSmoothRep_add`.
* **Three-term error decomposition**: `fullError_decomp`.
* **Component error bounds**: `lemma_BoundT1` (Fourier–Laguerre tail truncation), `lemma_BoundT2`
  (summation-filter bias on `IsSummationClass θ Cν`), and `lemma_BoundT3` (`ℓ^p` noise
  propagation).
* **Balanced accuracy rate and uniform recovery complexity**: `Th_up` and `Cor1`.

## Source correspondence

* Section 2, `DifLag_20260920_en.tex`:
  - `(\ref{fullError})`: `fullError_decomp`.
  - : `wienerSmoothRep`, `wienerSmoothRep_contDiffOn`,
    `wienerSmoothRep_ae_eq`, `iteratedDeriv_wienerSmoothRep_eq_tsum`, `lemma_BoundT1`.
  - : `lemma_BoundT2`.
  - : `lemma_BoundT3`.
  - : `Th_up`.
  - : `Cor1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set
open scoped BigOperators ENNReal Nat Real Topology

namespace Papers.arxiv_2609_23833

/-! ### 1. Weighted Wiener Tail and Power-Growth Bounds -/

private lemma holderConjugate_toReal {s : ℝ≥0∞} (hs1 : 1 ≤ s) (hs_one : s ≠ 1) (hs_top : s ≠ ⊤) :
    Real.HolderConjugate s.toReal (s.toReal / (s.toReal - 1)) := by
  have hp : 1 < s.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hs_top).mpr (lt_of_le_of_ne hs1 hs_one.symm)
  refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
  have hp1 : s.toReal - 1 ≠ 0 := by linarith
  have hp0 : s.toReal ≠ 0 := by linarith
  field_simp [hp1, hp0]; ring

private lemma rpow_mul_abs_eq_wienerWeight {μ γ c : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ γ * |c| = (wienerWeight μ k * |c|) * (k : ℝ) ^ (γ - μ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [wienerWeight_eq_nat hk, mul_right_comm, ← Real.rpow_add hk_pos, show μ + (γ - μ) = γ by ring]

private lemma invExp_add_inv_conj {s : ℝ≥0∞} {q : ℝ} (hpq : Real.HolderConjugate s.toReal q) :
    invExp s + 1 / q = 1 := by
  rw [invExp_eq_inv_toReal, one_div]
  exact hpq.inv_add_inv_eq_inv.trans inv_one

private lemma wienerTerm_nonneg (α : ℝ) (hα : -1 < α) (μ : ℝ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) (k : ℕ) :
    0 ≤ wienerWeight μ k * |laguerreCoeff α hα f k| :=
  mul_nonneg (wienerWeight_pos μ k).le (abs_nonneg _)

private lemma summable_wiener_one {α : ℝ} {hα : -1 < α} {μ : ℝ}
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : InWienerSpace α hα 1 μ f) :
    Summable fun k : ℕ ↦ wienerWeight μ k * |laguerreCoeff α hα f k| := by
  simpa [ENNReal.toReal_one, Real.rpow_one] using
    (inWienerSpace_iff_summable α hα (s := 1) (by simp) μ f).mp hf

private lemma exists_wiener_tail_rpow_bound {α : ℝ} {hα : -1 < α} {s : ℝ≥0∞} (hs : 1 ≤ s)
    {μ γ : ℝ} (hγ : γ + 1 - invExp s < μ) :
    ∃ c > 0,
      (∀ f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α),
        InWienerSpace α hα s μ f →
        Summable fun k : ℕ ↦ (max (1 : ℝ) k) ^ γ * |laguerreCoeff α hα f k|) ∧
      (∀ f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α),
        InWienerSpace α hα s μ f → ∀ N : ℕ, 1 ≤ N →
        ∑' m : ℕ, ((m + N + 1 : ℕ) : ℝ) ^ γ * |laguerreCoeff α hα f (m + N + 1)| ≤
          c * wienerNorm α hα s μ f * (N : ℝ) ^ (γ + 1 - invExp s - μ)) := by
  rcases eq_or_ne s 1 with rfl | hs_one
  · rw [invExp_one] at hγ ⊢
    have hγμ : γ - μ < 0 := by linarith
    refine ⟨1, zero_lt_one, fun f hf ↦ ?_, fun f hf N hN ↦ ?_⟩
    · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (summable_wiener_one hf)
      have hk1 : (1 : ℝ) ≤ max (1 : ℝ) k := le_max_left 1 _
      have hle := Real.rpow_le_one_of_one_le_of_nonpos hk1 hγμ.le
      calc (max (1 : ℝ) k) ^ γ * |laguerreCoeff α hα f k|
          = (max (1 : ℝ) k) ^ (γ - μ) * (wienerWeight μ k * |laguerreCoeff α hα f k|) := by
            rw [wienerWeight_def, ← mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hk1)]
            congr 2; ring
        _ ≤ 1 * (wienerWeight μ k * |laguerreCoeff α hα f k|) :=
            mul_le_mul_of_nonneg_right hle (wienerTerm_nonneg α hα μ f k)
        _ = wienerWeight μ k * |laguerreCoeff α hα f k| := one_mul _
    · have hsum1 := summable_wiener_one hf
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
      have htail_le :
          (∑' m : ℕ, wienerWeight μ (m + N + 1) * |laguerreCoeff α hα f (m + N + 1)|) ≤
            wienerNorm α hα 1 μ f := by
        rw [wienerNorm_eq_tsum_one hf, ← hsum1.sum_add_tsum_nat_add (N + 1)]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ wienerTerm_nonneg α hα μ f k)
      have hterm : ∀ m : ℕ, ((m + N + 1 : ℕ) : ℝ) ^ γ * |laguerreCoeff α hα f (m + N + 1)| ≤
          (N : ℝ) ^ (γ - μ) *
            (wienerWeight μ (m + N + 1) * |laguerreCoeff α hα f (m + N + 1)|) := fun m ↦ by
        have hN_le : (N : ℝ) ≤ ((m + N + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show N ≤ m + N + 1 by omega)
        have hle := Real.rpow_le_rpow_of_nonpos hN_pos hN_le hγμ.le
        rw [rpow_mul_abs_eq_wienerWeight (μ := μ) (by omega : 1 ≤ m + N + 1), mul_comm]
        exact mul_le_mul_of_nonneg_right hle (wienerTerm_nonneg α hα μ f _)
      have hdom : Summable fun m : ℕ ↦
          (N : ℝ) ^ (γ - μ) * (wienerWeight μ (m + N + 1) * |laguerreCoeff α hα f (m + N + 1)|) :=
        ((summable_nat_add_iff (N + 1)).mpr hsum1).mul_left _
      calc ∑' m : ℕ, ((m + N + 1 : ℕ) : ℝ) ^ γ * |laguerreCoeff α hα f (m + N + 1)|
          ≤ ∑' m : ℕ, (N : ℝ) ^ (γ - μ) *
              (wienerWeight μ (m + N + 1) * |laguerreCoeff α hα f (m + N + 1)|) :=
            (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hdom).tsum_le_tsum hterm hdom
        _ = (N : ℝ) ^ (γ - μ) *
              ∑' m : ℕ, wienerWeight μ (m + N + 1) * |laguerreCoeff α hα f (m + N + 1)| :=
            tsum_mul_left
        _ ≤ (N : ℝ) ^ (γ - μ) * wienerNorm α hα 1 μ f :=
            mul_le_mul_of_nonneg_left htail_le (Real.rpow_nonneg hN_pos.le _)
        _ = 1 * wienerNorm α hα 1 μ f * (N : ℝ) ^ (γ + 1 - 1 - μ) := by
            rw [show γ + 1 - 1 - μ = γ - μ by ring]; ring
  rcases eq_or_ne s ⊤ with rfl | hs_top
  · rw [invExp_top] at hγ ⊢
    have hp : 1 < μ - γ := by linarith
    refine ⟨1 / (μ - γ - 1), by positivity, fun f hf ↦ ?_, fun f hf N hN ↦ ?_⟩
    · rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        ((summable_rpow_gt hp 0).mul_left (wienerNorm α hα ⊤ μ f))
      rw [max_eq_right (by exact_mod_cast (show 1 ≤ m + 1 by omega)),
        rpow_mul_abs_eq_wienerWeight (μ := μ) (by omega : 1 ≤ m + 1), show γ - μ = -(μ - γ) by ring]
      simpa using mul_le_mul_of_nonneg_right
        (wienerWeight_mul_abs_laguerreCoeff_le_wienerNorm hs hf (m + 1))
        (Real.rpow_nonneg (Nat.cast_nonneg (m + 1)) _)
    · have hdom := (summable_rpow_gt hp N).mul_left (wienerNorm α hα ⊤ μ f)
      have hterm : ∀ m : ℕ, ((m + N + 1 : ℕ) : ℝ) ^ γ * |laguerreCoeff α hα f (m + N + 1)| ≤
          wienerNorm α hα ⊤ μ f * ((m + N + 1 : ℕ) : ℝ) ^ (-(μ - γ)) := fun m ↦ by
        rw [rpow_mul_abs_eq_wienerWeight (μ := μ) (by omega : 1 ≤ m + N + 1),
          show γ - μ = -(μ - γ) by ring]
        exact mul_le_mul_of_nonneg_right
          (wienerWeight_mul_abs_laguerreCoeff_le_wienerNorm hs hf (m + N + 1))
          (Real.rpow_nonneg (Nat.cast_nonneg (m + N + 1)) _)
      calc ∑' m : ℕ, ((m + N + 1 : ℕ) : ℝ) ^ γ * |laguerreCoeff α hα f (m + N + 1)|
          ≤ ∑' m : ℕ, wienerNorm α hα ⊤ μ f * ((m + N + 1 : ℕ) : ℝ) ^ (-(μ - γ)) :=
            (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hdom).tsum_le_tsum hterm hdom
        _ = wienerNorm α hα ⊤ μ f * ∑' m : ℕ, ((m + N + 1 : ℕ) : ℝ) ^ (-(μ - γ)) :=
            tsum_mul_left
        _ ≤ wienerNorm α hα ⊤ μ f * ((N : ℝ) ^ (1 - (μ - γ)) / (μ - γ - 1)) :=
            mul_le_mul_of_nonneg_left (tsum_rpow_gt_le hp hN) (wienerNorm_nonneg α hα ⊤ μ f)
        _ = (1 / (μ - γ - 1)) * wienerNorm α hα ⊤ μ f * (N : ℝ) ^ (γ + 1 - 0 - μ) := by
            rw [show 1 - (μ - γ) = γ + 1 - 0 - μ by ring]; ring
  · have hpq := holderConjugate_toReal hs hs_one hs_top
    let q : ℝ := s.toReal / (s.toReal - 1)
    have hinv : invExp s + 1 / q = 1 := invExp_add_inv_conj hpq
    have hq_exp : 1 < (μ - γ) * q := by
      simpa using (div_lt_iff₀ hpq.symm.pos).mp (by linarith : 1 / q < μ - γ)
    have hq_sub_pos : 0 < (μ - γ) * q - 1 := sub_pos.mpr hq_exp
    refine ⟨((μ - γ) * q - 1)⁻¹ ^ (1 / q), Real.rpow_pos_of_pos (inv_pos.mpr hq_sub_pos) _,
      fun f hf ↦ ?_, fun f hf N hN ↦ ?_⟩
    · rw [← summable_nat_add_iff 1]
      have ha_sum := (summable_nat_add_iff 1).mpr
        ((inWienerSpace_iff_summable α hα hpq.pos μ f).mp hf)
      have hb_sum : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ (γ - μ)) ^ q :=
        (summable_rpow_gt hq_exp 0).congr fun m ↦ by
          rw [← Real.rpow_mul (Nat.cast_nonneg (m + 1)), show (γ - μ) * q = -((μ - γ) * q) by ring]
      refine (Real.summable_mul_of_Lp_Lq_of_nonneg hpq
        (fun m ↦ wienerTerm_nonneg α hα μ f (m + 1)) (fun _ ↦ by positivity) ha_sum hb_sum).congr
        fun m ↦ ?_
      rw [max_eq_right (by exact_mod_cast (show 1 ≤ m + 1 by omega)),
        rpow_mul_abs_eq_wienerWeight (μ := μ) (by omega : 1 ≤ m + 1)]
    · have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
      have ha_full := (inWienerSpace_iff_summable α hα hpq.pos μ f).mp hf
      have ha_sum := (summable_nat_add_iff (N + 1)).mpr ha_full
      have hb_sum : Summable fun m : ℕ ↦ (((m + N + 1 : ℕ) : ℝ) ^ (γ - μ)) ^ q :=
        (summable_rpow_gt hq_exp N).congr fun m ↦ by
          rw [← Real.rpow_mul (Nat.cast_nonneg (m + N + 1)),
            show (γ - μ) * q = -((μ - γ) * q) by ring]
      have ha_le : (∑' m : ℕ, (wienerWeight μ (m + N + 1) * |laguerreCoeff α hα f (m + N + 1)|) ^
          s.toReal) ^ (1 / s.toReal) ≤ wienerNorm α hα s μ f := by
        rw [wienerNorm_eq_tsum hs hs_top hf]
        refine Real.rpow_le_rpow
          (tsum_nonneg fun _ ↦ Real.rpow_nonneg (wienerTerm_nonneg α hα μ f _) _) ?_
          (by positivity)
        rw [← ha_full.sum_add_tsum_nat_add (N + 1)]
        exact le_add_of_nonneg_left
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (wienerTerm_nonneg α hα μ f _) _)
      have hb_le : (∑' m : ℕ, (((m + N + 1 : ℕ) : ℝ) ^ (γ - μ)) ^ q) ^ (1 / q) ≤
          ((μ - γ) * q - 1)⁻¹ ^ (1 / q) * (N : ℝ) ^ (γ + 1 - invExp s - μ) := by
        have hsum_eq : (∑' m : ℕ, (((m + N + 1 : ℕ) : ℝ) ^ (γ - μ)) ^ q) =
            ∑' m : ℕ, ((m + N + 1 : ℕ) : ℝ) ^ (-((μ - γ) * q)) := tsum_congr fun m ↦ by
          rw [← Real.rpow_mul (Nat.cast_nonneg (m + N + 1)),
            show (γ - μ) * q = -((μ - γ) * q) by ring]
        rw [hsum_eq]
        calc (∑' m : ℕ, ((m + N + 1 : ℕ) : ℝ) ^ (-((μ - γ) * q))) ^ (1 / q)
            ≤ ((N : ℝ) ^ (1 - (μ - γ) * q) / ((μ - γ) * q - 1)) ^ (1 / q) :=
              Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity)
                (tsum_rpow_gt_le hq_exp hN) (one_div_nonneg.mpr hpq.symm.pos.le)
          _ = ((μ - γ) * q - 1)⁻¹ ^ (1 / q) * ((N : ℝ) ^ (1 - (μ - γ) * q)) ^ (1 / q) := by
              rw [div_eq_inv_mul]
              exact Real.mul_rpow (inv_pos.mpr hq_sub_pos).le (Real.rpow_nonneg hN_pos.le _)
          _ = ((μ - γ) * q - 1)⁻¹ ^ (1 / q) * (N : ℝ) ^ (γ + 1 - invExp s - μ) := by
              rw [← Real.rpow_mul hN_pos.le]
              have hexp : (1 - (μ - γ) * q) * (1 / q) = γ + 1 - invExp s - μ := by
                have hq0 : q ≠ 0 := hpq.symm.pos.ne'
                calc (1 - (μ - γ) * q) * (1 / q) = 1 / q - (μ - γ) := by field_simp [hq0]
                  _ = γ + 1 - invExp s - μ := by linarith
              rw [hexp]
      rw [tsum_congr fun m ↦ rpow_mul_abs_eq_wienerWeight (μ := μ) (by omega : 1 ≤ m + N + 1)]
      calc ∑' m : ℕ, (wienerWeight μ (m + N + 1) * |laguerreCoeff α hα f (m + N + 1)|) *
              ((m + N + 1 : ℕ) : ℝ) ^ (γ - μ)
          ≤ (∑' m : ℕ, (wienerWeight μ (m + N + 1) * |laguerreCoeff α hα f (m + N + 1)|) ^
              s.toReal) ^ (1 / s.toReal) *
              (∑' m : ℕ, (((m + N + 1 : ℕ) : ℝ) ^ (γ - μ)) ^ q) ^ (1 / q) :=
            Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
              (fun m ↦ wienerTerm_nonneg α hα μ f (m + N + 1)) (fun _ ↦ by positivity)
              ha_sum hb_sum
        _ ≤ wienerNorm α hα s μ f *
              (((μ - γ) * q - 1)⁻¹ ^ (1 / q) * (N : ℝ) ^ (γ + 1 - invExp s - μ)) :=
            mul_le_mul ha_le hb_le (Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _)
              (wienerNorm_nonneg α hα s μ f)
        _ = ((μ - γ) * q - 1)⁻¹ ^ (1 / q) * wienerNorm α hα s μ f *
              (N : ℝ) ^ (γ + 1 - invExp s - μ) := by ring

private lemma exists_wiener_Icc_rpow_bound {α : ℝ} {hα : -1 < α} {s : ℝ≥0∞} (hs : 1 ≤ s)
    {μ β : ℝ} (hβ : invExp s - 1 < β - μ) :
    ∃ c > 0, ∀ (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)),
      InWienerSpace α hα s μ f → ∀ {r N : ℕ}, 1 ≤ r → r ≤ N →
      ∑ k ∈ Finset.Icc r N, (k : ℝ) ^ β * |laguerreCoeff α hα f k| ≤
        c * wienerNorm α hα s μ f * (N : ℝ) ^ (β + 1 - invExp s - μ) := by
  rcases eq_or_ne s 1 with rfl | hs_one
  · rw [invExp_one] at hβ ⊢
    have hβμ : 0 ≤ β - μ := by linarith
    refine ⟨1, zero_lt_one, fun f hf {r N} hr hrN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (hr.trans hrN)
    calc ∑ k ∈ Finset.Icc r N, (k : ℝ) ^ β * |laguerreCoeff α hα f k|
        ≤ ∑ k ∈ Finset.Icc r N,
            (N : ℝ) ^ (β - μ) * (wienerWeight μ k * |laguerreCoeff α hα f k|) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨hrk, hkN⟩ := Finset.mem_Icc.mp hk
          have hkN_real : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
          have hle := Real.rpow_le_rpow (Nat.cast_nonneg k) hkN_real hβμ
          rw [rpow_mul_abs_eq_wienerWeight (μ := μ) (hr.trans hrk), mul_comm]
          exact mul_le_mul_of_nonneg_right hle (wienerTerm_nonneg α hα μ f k)
      _ = (N : ℝ) ^ (β - μ) * ∑ k ∈ Finset.Icc r N,
            wienerWeight μ k * |laguerreCoeff α hα f k| := by rw [← Finset.mul_sum]
      _ ≤ (N : ℝ) ^ (β - μ) * wienerNorm α hα 1 μ f := by
          rw [wienerNorm_eq_tsum_one hf]
          exact mul_le_mul_of_nonneg_left ((summable_wiener_one hf).sum_le_tsum (Finset.Icc r N)
            fun k _ ↦ wienerTerm_nonneg α hα μ f k) (Real.rpow_nonneg hN_pos.le _)
      _ = 1 * wienerNorm α hα 1 μ f * (N : ℝ) ^ (β + 1 - 1 - μ) := by
          rw [show β + 1 - 1 - μ = β - μ by ring]; ring
  rcases eq_or_ne s ⊤ with rfl | hs_top
  · rw [invExp_top] at hβ ⊢
    have hlam : -1 < β - μ := by linarith
    refine ⟨(β - μ + 2) / (β - μ + 1), div_pos (by linarith) (by linarith),
      fun f hf {r N} hr hrN ↦ ?_⟩
    calc ∑ k ∈ Finset.Icc r N, (k : ℝ) ^ β * |laguerreCoeff α hα f k|
        ≤ ∑ k ∈ Finset.Icc r N, wienerNorm α hα ⊤ μ f * (k : ℝ) ^ (β - μ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [rpow_mul_abs_eq_wienerWeight (μ := μ) (hr.trans (Finset.mem_Icc.mp hk).1)]
          exact mul_le_mul_of_nonneg_right
            (wienerWeight_mul_abs_laguerreCoeff_le_wienerNorm hs hf k)
            (Real.rpow_nonneg (Nat.cast_nonneg k) _)
      _ = wienerNorm α hα ⊤ μ f * ∑ k ∈ Finset.Icc r N, (k : ℝ) ^ (β - μ) := by
          rw [← Finset.mul_sum]
      _ ≤ wienerNorm α hα ⊤ μ f * (((β - μ + 2) / (β - μ + 1)) * (N : ℝ) ^ (β - μ + 1)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_rpow_le hlam hr (hr.trans hrN))
            (wienerNorm_nonneg α hα ⊤ μ f)
      _ = ((β - μ + 2) / (β - μ + 1)) * wienerNorm α hα ⊤ μ f * (N : ℝ) ^ (β + 1 - 0 - μ) := by
          rw [show β + 1 - 0 - μ = β - μ + 1 by ring]; ring
  · have hpq := holderConjugate_toReal hs hs_one hs_top
    let q : ℝ := s.toReal / (s.toReal - 1)
    have hinv : invExp s + 1 / q = 1 := invExp_add_inv_conj hpq
    have hlam : -1 < (β - μ) * q := by
      have h2 : 0 < (β - μ) + 1 / q := by linarith
      have h3 : 0 < ((β - μ) + 1 / q) * q := mul_pos h2 hpq.symm.pos
      have h4 : ((β - μ) + 1 / q) * q = (β - μ) * q + 1 := by
        rw [add_mul, one_div_mul_cancel hpq.symm.pos.ne']
      linarith
    let lam : ℝ := (β - μ) * q
    have hlam_pos1 : 0 < lam + 1 := by dsimp [lam]; linarith
    have hlam_pos2 : 0 < lam + 2 := by dsimp [lam]; linarith
    refine ⟨((lam + 2) / (lam + 1)) ^ (1 / q),
      Real.rpow_pos_of_pos (div_pos hlam_pos2 hlam_pos1) _, fun f hf {r N} hr hrN ↦ ?_⟩
    have hN1 : 1 ≤ N := hr.trans hrN
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
    have ha_full := (inWienerSpace_iff_summable α hα hpq.pos μ f).mp hf
    have ha_le : (∑ k ∈ Finset.Icc r N, (wienerWeight μ k * |laguerreCoeff α hα f k|) ^ s.toReal) ^
        (1 / s.toReal) ≤ wienerNorm α hα s μ f := by
      rw [wienerNorm_eq_tsum hs hs_top hf]
      exact Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (wienerTerm_nonneg α hα μ f _) _)
        (ha_full.sum_le_tsum (Finset.Icc r N)
          fun _ _ ↦ Real.rpow_nonneg (wienerTerm_nonneg α hα μ f _) _) (by positivity)
    have hb_le : (∑ k ∈ Finset.Icc r N, ((k : ℝ) ^ (β - μ)) ^ q) ^ (1 / q) ≤
        ((lam + 2) / (lam + 1)) ^ (1 / q) * (N : ℝ) ^ (β + 1 - invExp s - μ) := by
      rw [Finset.sum_congr rfl fun k _ ↦ (Real.rpow_mul (Nat.cast_nonneg k) _ _).symm]
      calc (∑ k ∈ Finset.Icc r N, (k : ℝ) ^ lam) ^ (1 / q)
          ≤ (((lam + 2) / (lam + 1)) * (N : ℝ) ^ (lam + 1)) ^ (1 / q) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (sum_Icc_rpow_le hlam hr hN1) (one_div_nonneg.mpr hpq.symm.pos.le)
        _ = ((lam + 2) / (lam + 1)) ^ (1 / q) * ((N : ℝ) ^ (lam + 1)) ^ (1 / q) :=
            Real.mul_rpow (div_nonneg hlam_pos2.le hlam_pos1.le) (Real.rpow_nonneg hN_pos.le _)
        _ = ((lam + 2) / (lam + 1)) ^ (1 / q) * (N : ℝ) ^ (β + 1 - invExp s - μ) := by
            rw [← Real.rpow_mul hN_pos.le]
            have hexp : (lam + 1) * (1 / q) = β + 1 - invExp s - μ := by
              have hq0 : q ≠ 0 := hpq.symm.pos.ne'
              calc (lam + 1) * (1 / q) = (β - μ) + 1 / q := by dsimp [lam]; field_simp [hq0]
                _ = β + 1 - invExp s - μ := by linarith
            rw [hexp]
    rw [Finset.sum_congr rfl fun k hk ↦
      rpow_mul_abs_eq_wienerWeight (μ := μ) (hr.trans (Finset.mem_Icc.mp hk).1)]
    calc ∑ k ∈ Finset.Icc r N, (wienerWeight μ k * |laguerreCoeff α hα f k|) * (k : ℝ) ^ (β - μ)
        ≤ (∑ k ∈ Finset.Icc r N, (wienerWeight μ k * |laguerreCoeff α hα f k|) ^ s.toReal) ^
            (1 / s.toReal) * (∑ k ∈ Finset.Icc r N, ((k : ℝ) ^ (β - μ)) ^ q) ^ (1 / q) :=
          Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.Icc r N) hpq
            (fun k _ ↦ wienerTerm_nonneg α hα μ f k) (fun _ _ ↦ by positivity)
      _ ≤ wienerNorm α hα s μ f *
            (((lam + 2) / (lam + 1)) ^ (1 / q) * (N : ℝ) ^ (β + 1 - invExp s - μ)) :=
          mul_le_mul ha_le hb_le (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
            (wienerNorm_nonneg α hα s μ f)
      _ = ((lam + 2) / (lam + 1)) ^ (1 / q) * wienerNorm α hα s μ f *
            (N : ℝ) ^ (β + 1 - invExp s - μ) := by ring

/-! ### 2. Canonical `C^r` Representative on `(0, ∞)` -/

/-- Canonical pointwise Fourier–Laguerre series representative
`∑_{k = 0}^∞ ⟨f, ℓ_k^{(α)}⟩ ℓ_k^{(α)}(t)` of `f ∈ L²(laguerreMeasure α)`, which is of class `C^r`
on `(0, ∞)` and agrees with `f` almost everywhere when `f ∈ W_s^μ` (`μ > r + 1 - 1 / s`). -/
@[expose] def wienerSmoothRep (α : ℝ) (hα : -1 < α)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) : ℝ → ℝ :=
  fun t : ℝ ↦ ∑' k : ℕ, laguerreCoeff α hα f k * (Polynomial.unitLaguerrePoly α k).eval t

/-- Definitional unfolding of `wienerSmoothRep`. -/
theorem wienerSmoothRep_def (α : ℝ) (hα : -1 < α)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) :
    wienerSmoothRep α hα f =
      fun t : ℝ ↦ ∑' k : ℕ, laguerreCoeff α hα f k * (Polynomial.unitLaguerrePoly α k).eval t :=
  rfl

private lemma contDiff_eval_unitLaguerrePoly (α : ℝ) (k : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) := by
  induction Polynomial.unitLaguerrePoly α k using Polynomial.induction_on' with
  | add f g fc gc => simpa using fc.add gc
  | monomial m a => simpa using contDiff_const.mul (contDiff_id.pow m)

private lemma summable_wiener_series_on_Ioi {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ}
    {s : ℝ≥0∞} (hs : 1 ≤ s) {μ : ℝ} (hμ : (r : ℝ) + 1 - invExp s < μ)
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : InWienerSpace α hα s μ f) {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ ↦ laguerreCoeff α hα f k * (Polynomial.unitLaguerrePoly α k).eval t := by
  obtain ⟨_, _, hsum_r, _⟩ := exists_wiener_tail_rpow_bound (hα := hα) hs hμ
  obtain ⟨c₁, hc₁, hbd⟩ := laguerreFun_uniform_bound hα0
  have hw := Real.sqrt_pos.mpr (MeasureTheory.laguerreWeight_pos α ht)
  refine Summable.of_norm_bounded ((hsum_r f hf).mul_left (c₁ /
    Real.sqrt (MeasureTheory.laguerreWeight α t))) fun k ↦ ?_
  have hpoly : |(Polynomial.unitLaguerrePoly α k).eval t| ≤
      c₁ / Real.sqrt (MeasureTheory.laguerreWeight α t) :=
    (le_div_iff₀ hw).mpr ((weightedSupNorm_le_ofReal_iff _ _ hc₁.le).mp (hbd k) ⟨t, ht⟩)
  have hr_ge : (1 : ℝ) ≤ (max (1 : ℝ) k) ^ (r : ℝ) :=
    Real.one_le_rpow (le_max_left 1 _) (Nat.cast_nonneg r)
  rw [Real.norm_eq_abs, abs_mul]
  calc |laguerreCoeff α hα f k| * |(Polynomial.unitLaguerrePoly α k).eval t|
      ≤ |laguerreCoeff α hα f k| * (c₁ / Real.sqrt (MeasureTheory.laguerreWeight α t)) :=
        mul_le_mul_of_nonneg_left hpoly (abs_nonneg _)
    _ ≤ ((max (1 : ℝ) k) ^ (r : ℝ) * |laguerreCoeff α hα f k|) *
          (c₁ / Real.sqrt (MeasureTheory.laguerreWeight α t)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simpa using mul_le_mul_of_nonneg_right hr_ge (abs_nonneg (laguerreCoeff α hα f k))
    _ = c₁ / Real.sqrt (MeasureTheory.laguerreWeight α t) *
          ((max (1 : ℝ) k) ^ (r : ℝ) * |laguerreCoeff α hα f k|) := by ring

private lemma exists_cutoff_smooth_sum {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ}
    {s : ℝ≥0∞} (hs : 1 ≤ s) {μ : ℝ} (hμ : (r : ℝ) + 1 - invExp s < μ)
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : InWienerSpace α hα s μ f) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (h : ℕ → ℝ → ℝ) (v : ℕ → ℕ → ℝ),
      (∀ k, ContDiff ℝ r (h k)) ∧
      (∀ j ≤ r, Summable (v j)) ∧
      (∀ j ≤ r, ∀ k (x : ℝ), ‖iteratedFDeriv ℝ j (h k) x‖ ≤ v j k) ∧
      (∀ k {x : ℝ}, x ∈ Set.Ioo a b →
        h k x = laguerreCoeff α hα f k * (Polynomial.unitLaguerrePoly α k).eval x) := by
  let x₀ : ℝ := (a + b) / 2
  let rIn : ℝ := (b - a) / 2
  let rOut : ℝ := b / 2
  let bump : ContDiffBump x₀ :=
    ⟨rIn, rOut, by dsimp [rIn]; linarith, by dsimp [rIn, rOut]; linarith⟩
  let K : Set ℝ := Set.Icc (a / 2) (a / 2 + b)
  have hball_eq : Metric.closedBall x₀ rOut = K := by
    ext x
    simp only [K, Metric.mem_closedBall, Real.dist_eq, Set.mem_Icc, abs_le]
    dsimp [x₀, rOut]
    constructor <;> intro h <;> constructor <;> linarith
  have hK_sub : K ⊆ Set.Ioi 0 := fun x hx ↦ Set.mem_Ioi.mpr (by linarith [hx.1])
  have hw_cont : ContinuousOn (fun x : ℝ ↦ Real.sqrt (MeasureTheory.laguerreWeight α x)) K :=
    ((MeasureTheory.continuousOn_laguerreWeight α).mono hK_sub).sqrt
  obtain ⟨m₀, hm₀_mem, hm₀_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨a / 2, Set.left_mem_Icc.mpr (by linarith)⟩ hw_cont
  have hm₀_pos : 0 < Real.sqrt (MeasureTheory.laguerreWeight α m₀) :=
    Real.sqrt_pos.mpr (MeasureTheory.laguerreWeight_pos α (hK_sub hm₀_mem))
  have hbump_bound : ∀ i : ℕ, ∃ M > 0, i ≤ r → ∀ x ∈ K, ‖iteratedFDeriv ℝ i bump x‖ ≤ M := by
    intro i
    have hcont : ContinuousOn (fun x : ℝ ↦ ‖iteratedFDeriv ℝ i bump x‖) K :=
      ((bump.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv
        (by exact_mod_cast le_top)).norm.continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact ⟨max M 1, zero_lt_one.trans_le (le_max_right M 1),
      fun _ x hx ↦ ((norm_norm _).symm.trans_le (hM x hx)).trans (le_max_left M 1)⟩
  choose M_fn hM_pos hM_bd using hbump_bound
  obtain ⟨c_sc, hc_sc, hscale⟩ := lemma_scale_all hα0 r
  obtain ⟨_, _, hsum_r, _⟩ := exists_wiener_tail_rpow_bound (hα := hα) hs hμ
  let h : ℕ → ℝ → ℝ := fun k x ↦
    bump x * (laguerreCoeff α hα f k * (Polynomial.unitLaguerrePoly α k).eval x)
  let C_fn : ℕ → ℝ := fun j ↦
    (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M_fn i) *
      (c_sc / Real.sqrt (MeasureTheory.laguerreWeight α m₀))
  let v : ℕ → ℕ → ℝ := fun j k ↦
    C_fn j * ((max (1 : ℝ) k) ^ (r : ℝ) * |laguerreCoeff α hα f k|)
  refine ⟨h, v, fun k ↦ (bump.contDiff (n := (r : ℕ∞))).mul
    (contDiff_const.mul (contDiff_eval_unitLaguerrePoly α k r)),
    fun j _ ↦ (hsum_r f hf).mul_left (C_fn j), ?_, ?_⟩
  · intro j hj k x
    by_cases hxK : x ∈ K
    · have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (r : WithTop ℕ∞))
        (bump.contDiff (n := (r : ℕ∞)))
        ((contDiff_const (c := laguerreCoeff α hα f k)).mul
          (contDiff_eval_unitLaguerrePoly α k r)) x (mod_cast hj)
      have hterm : ∀ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i bump x‖ *
            ‖iteratedFDeriv ℝ (j - i)
              (fun y ↦ laguerreCoeff α hα f k * (Polynomial.unitLaguerrePoly α k).eval y) x‖ ≤
            ((j.choose i : ℝ) * M_fn i) *
              (c_sc / Real.sqrt (MeasureTheory.laguerreWeight α m₀)) *
              ((max (1 : ℝ) k) ^ (r : ℝ) * |laguerreCoeff α hα f k|) := by
        intro i hi
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 : ‖iteratedFDeriv ℝ i bump x‖ ≤ M_fn i := hM_bd i (hij.trans hj) x hxK
        have h2 : ‖iteratedFDeriv ℝ (j - i)
            (fun y ↦ laguerreCoeff α hα f k * (Polynomial.unitLaguerrePoly α k).eval y) x‖ ≤
            (c_sc / Real.sqrt (MeasureTheory.laguerreWeight α m₀)) *
              ((max (1 : ℝ) k) ^ (r : ℝ) * |laguerreCoeff α hα f k|) := by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
            iteratedDeriv_const_mul _ (contDiff_eval_unitLaguerrePoly α k (j - i)).contDiffAt,
            abs_mul]
          have hwt : Real.sqrt (MeasureTheory.laguerreWeight α m₀) ≤
              Real.sqrt (MeasureTheory.laguerreWeight α x) := hm₀_min hxK
          have hsc := (weightedSupNorm_le_ofReal_iff _ _ (by positivity)).mp
            (hscale (j - i) ((Nat.sub_le j i).trans hj) k) ⟨x, hK_sub hxK⟩
          rw [← Real.rpow_natCast (max (1 : ℝ) k) r] at hsc
          have hd : |iteratedDeriv (j - i) (fun y ↦ (Polynomial.unitLaguerrePoly α k).eval y) x| ≤
              c_sc * (max (1 : ℝ) k) ^ (r : ℝ) /
                Real.sqrt (MeasureTheory.laguerreWeight α m₀) :=
            ((le_div_iff₀ (hm₀_pos.trans_le hwt)).mpr hsc).trans
              (div_le_div_of_nonneg_left (by positivity) hm₀_pos hwt)
          calc |laguerreCoeff α hα f k| *
                |iteratedDeriv (j - i) (fun y ↦ (Polynomial.unitLaguerrePoly α k).eval y) x|
              ≤ |laguerreCoeff α hα f k| *
                  (c_sc * (max (1 : ℝ) k) ^ (r : ℝ) /
                    Real.sqrt (MeasureTheory.laguerreWeight α m₀)) :=
                mul_le_mul_of_nonneg_left hd (abs_nonneg _)
            _ = (c_sc / Real.sqrt (MeasureTheory.laguerreWeight α m₀)) *
                  ((max (1 : ℝ) k) ^ (r : ℝ) * |laguerreCoeff α hα f k|) := by ring
        calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i bump x‖ *
              ‖iteratedFDeriv ℝ (j - i)
                (fun y ↦ laguerreCoeff α hα f k * (Polynomial.unitLaguerrePoly α k).eval y) x‖
            ≤ ((j.choose i : ℝ) * M_fn i) *
                ((c_sc / Real.sqrt (MeasureTheory.laguerreWeight α m₀)) *
                  ((max (1 : ℝ) k) ^ (r : ℝ) * |laguerreCoeff α hα f k|)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hM_pos i).le)
          _ = ((j.choose i : ℝ) * M_fn i) *
                (c_sc / Real.sqrt (MeasureTheory.laguerreWeight α m₀)) *
                ((max (1 : ℝ) k) ^ (r : ℝ) * |laguerreCoeff α hα f k|) := by ring
      refine hleib.trans ((Finset.sum_le_sum hterm).trans_eq ?_)
      dsimp [v, C_fn]; rw [← Finset.sum_mul, ← Finset.sum_mul]
    · have hx_not_tsupp : x ∉ tsupport bump := by rwa [bump.tsupport_eq, hball_eq]
      have hzero : h k =ᶠ[𝓝 x] 0 :=
        Filter.Eventually.mono (notMem_tsupport_iff_eventuallyEq.mp hx_not_tsupp)
          fun y hy ↦ by simp [h, hy]
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Filter.EventuallyEq.iteratedDeriv_eq j hzero]
      simp only [iteratedDeriv_const_zero, norm_zero]
      have hC_nn : 0 ≤ C_fn j := mul_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg
        (Nat.cast_nonneg _) (hM_pos i).le) (by positivity)
      exact mul_nonneg hC_nn (by positivity)
  · intro k x hx
    have hx_in : x ∈ Metric.closedBall x₀ rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      rcases hx with ⟨hxa, hxb⟩; dsimp [x₀, rIn]; constructor <;> linarith
    simp [h, bump.one_of_mem_closedBall hx_in]

/-- The canonical Fourier–Laguerre series representative `wienerSmoothRep` is `C^r` on `(0, ∞)`
whenever `0 ≤ α`, `1 ≤ s`, `μ > r + 1 - 1 / s`, and `f ∈ W_s^μ`. -/
theorem wienerSmoothRep_contDiffOn {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ}
    {s : ℝ≥0∞} (hs : 1 ≤ s) {μ : ℝ} (hμ : (r : ℝ) + 1 - invExp s < μ)
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : InWienerSpace α hα s μ f) :
    ContDiffOn ℝ r (wienerSmoothRep α hα f) (Set.Ioi (0 : ℝ)) := by
  intro t ht
  have ht0 : 0 < t := Set.mem_Ioi.mp ht
  obtain ⟨h, v, hh_cd, hv_sum, hv_bd, hh_eq⟩ := exists_cutoff_smooth_sum hα0 hs hμ hf
    (a := t / 2) (b := 2 * t) (by linarith) (by linarith)
  have hsum_cd : ContDiff ℝ r fun x : ℝ ↦ ∑' k : ℕ, h k x :=
    contDiff_tsum (v := v) hh_cd (fun j hj ↦ hv_sum j (Nat.cast_le.mp hj))
      (fun j k x hj ↦ hv_bd j (Nat.cast_le.mp hj) k x)
  have hcongr : Set.EqOn (wienerSmoothRep α hα f)
      (fun x : ℝ ↦ ∑' k : ℕ, h k x) (Set.Ioo (t / 2) (2 * t)) := fun x hx ↦
    tsum_congr fun k ↦ (hh_eq k hx).symm
  exact (((hsum_cd.contDiffOn (s := Set.Ioo (t / 2) (2 * t))).congr hcongr).contDiffAt
    (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)).contDiffWithinAt

/-- Termwise `r`-th differentiation of `wienerSmoothRep` on `(0, ∞)`. -/
theorem iteratedDeriv_wienerSmoothRep_eq_tsum {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ}
    {s : ℝ≥0∞} (hs : 1 ≤ s) {μ : ℝ} (hμ : (r : ℝ) + 1 - invExp s < μ)
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : InWienerSpace α hα s μ f) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv r (wienerSmoothRep α hα f) t =
      ∑' k : ℕ, laguerreCoeff α hα f k *
        iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t := by
  obtain ⟨h, v, hh_cd, hv_sum, hv_bd, hh_eq⟩ := exists_cutoff_smooth_sum hα0 hs hμ hf
    (a := t / 2) (b := 2 * t) (by linarith) (by linarith)
  have ht_mem : t ∈ Set.Ioo (t / 2) (2 * t) := ⟨by linarith, by linarith⟩
  have heq_nhds : wienerSmoothRep α hα f =ᶠ[𝓝 t] fun x : ℝ ↦ ∑' k : ℕ, h k x :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_mem) fun x hx ↦
      tsum_congr fun k ↦ (hh_eq k hx).symm
  have hsum_fderiv : Summable fun k : ℕ ↦ iteratedFDeriv ℝ r (h k) t :=
    Summable.of_norm_bounded (hv_sum r le_rfl) fun k ↦ hv_bd r le_rfl k t
  have hterm_eq : ∀ k : ℕ, iteratedDeriv r (h k) t =
      laguerreCoeff α hα f k *
        iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t := by
    intro k
    have hk_nhds : h k =ᶠ[𝓝 t]
        fun x : ℝ ↦ laguerreCoeff α hα f k * (Polynomial.unitLaguerrePoly α k).eval x :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_mem) fun x hx ↦ hh_eq k hx
    rw [hk_nhds.iteratedDeriv_eq,
      iteratedDeriv_const_mul _ (contDiff_eval_unitLaguerrePoly α k r).contDiffAt]
  rw [heq_nhds.iteratedDeriv_eq, iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDeriv_tsum_apply (v := v) hh_cd (fun j hj ↦ hv_sum j (Nat.cast_le.mp hj))
      (fun j k x hj ↦ hv_bd j (Nat.cast_le.mp hj) k x) le_rfl t]
  change ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ ℝ) ℝ (fun _ ↦ 1)
      (∑' k : ℕ, iteratedFDeriv ℝ r (h k) t) = _
  rw [(ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ ℝ) ℝ (fun _ ↦ 1)).map_tsum hsum_fderiv]
  refine tsum_congr fun k ↦ ?_
  change ((iteratedFDeriv ℝ r (h k) t) fun _ : Fin r ↦ 1) = _
  rw [← iteratedDeriv_eq_iteratedFDeriv, hterm_eq k]

/-- Almost-everywhere agreement `wienerSmoothRep α hα f =ᵐ[laguerreMeasure α] f` via completeness
of `Polynomial.unitLaguerreHilbertBasis`. -/
theorem wienerSmoothRep_ae_eq {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ}
    {s : ℝ≥0∞} (hs : 1 ≤ s) {μ : ℝ} (hμ : (r : ℝ) + 1 - invExp s < μ)
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : InWienerSpace α hα s μ f) :
    wienerSmoothRep α hα f =ᵐ[MeasureTheory.laguerreMeasure α] f := by
  have hrepr : Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        laguerreCoeff α hα f k • Polynomial.unitLaguerreHilbertBasis α hα k)
      atTop (𝓝 f) :=
    ((Polynomial.unitLaguerreHilbertBasis α hα).hasSum_repr f).tendsto_sum_nat
  obtain ⟨ns, hns, hns_lim⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hrepr).exists_seq_tendsto_ae
  have hcoe_sum : ∀ᵐ t ∂MeasureTheory.laguerreMeasure α, ∀ N : ℕ,
      (⇑(∑ k ∈ Finset.range N,
        laguerreCoeff α hα f k • Polynomial.unitLaguerreHilbertBasis α hα k)) t =
        ∑ k ∈ Finset.range N,
          laguerreCoeff α hα f k * (Polynomial.unitLaguerrePoly α k).eval t := by
    rw [ae_all_iff]
    intro N
    have hterm : ∀ k ∈ Finset.range N,
        ⇑(laguerreCoeff α hα f k • Polynomial.unitLaguerreHilbertBasis α hα k)
          =ᵐ[MeasureTheory.laguerreMeasure α]
        fun t : ℝ ↦ laguerreCoeff α hα f k * (Polynomial.unitLaguerrePoly α k).eval t := by
      intro k _
      filter_upwards [Lp.coeFn_smul (laguerreCoeff α hα f k)
        (Polynomial.unitLaguerreHilbertBasis α hα k),
        Polynomial.coeFn_unitLaguerreHilbertBasis hα k] with t hsmul hb
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hb]
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N)
      (fun k ↦ laguerreCoeff α hα f k • Polynomial.unitLaguerreHilbertBasis α hα k),
      (ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr hterm] with t hsum hterms
    rw [hsum]
    exact Finset.sum_congr rfl fun k hk ↦ hterms k hk
  filter_upwards [MeasureTheory.ae_pos_laguerreMeasure hα, hcoe_sum, hns_lim] with t ht hsum hlim
  exact tendsto_nhds_unique
    (((summable_wiener_series_on_Ioi hα0 hs hμ hf ht).hasSum.tendsto_sum_nat).comp
      hns.tendsto_atTop)
    (hlim.congr fun i ↦ hsum (ns i))

/-- `wienerSmoothRep` of `0` vanishes identically. -/
theorem wienerSmoothRep_zero (α : ℝ) (hα : -1 < α) : wienerSmoothRep α hα 0 = 0 := by
  ext t; simp [wienerSmoothRep_def, laguerreCoeff_zero]

/-- Negation of `wienerSmoothRep`. -/
theorem wienerSmoothRep_neg (α : ℝ) (hα : -1 < α)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) :
    wienerSmoothRep α hα (-f) = -wienerSmoothRep α hα f := by
  ext t; simp [wienerSmoothRep_def, laguerreCoeff_neg, tsum_neg]

/-- Scalar homogeneity of `wienerSmoothRep`. -/
theorem wienerSmoothRep_smul (α : ℝ) (hα : -1 < α) (c : ℝ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) :
    wienerSmoothRep α hα (c • f) = c • wienerSmoothRep α hα f := by
  ext t
  simp only [wienerSmoothRep_def, Pi.smul_apply, smul_eq_mul, laguerreCoeff_smul, mul_assoc]
  exact tsum_mul_left

/-- Pointwise additivity of `wienerSmoothRep` on `(0, ∞)`. -/
theorem wienerSmoothRep_add {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ}
    {s : ℝ≥0∞} (hs : 1 ≤ s) {μ : ℝ} (hμ : (r : ℝ) + 1 - invExp s < μ)
    {f g : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : InWienerSpace α hα s μ f) (hg : InWienerSpace α hα s μ g) {t : ℝ} (ht : 0 < t) :
    wienerSmoothRep α hα (f + g) t = wienerSmoothRep α hα f t + wienerSmoothRep α hα g t := by
  simp only [wienerSmoothRep_def, laguerreCoeff_add, add_mul]
  exact (summable_wiener_series_on_Ioi hα0 hs hμ hf ht).tsum_add
    (summable_wiener_series_on_Ioi hα0 hs hμ hg ht)

/-! ### 3. Three-Term Error Decomposition and Component Estimates -/

/-- Exact three-term decomposition of `(f - S_N^ν f^δ)^{(r)}` into Fourier–Laguerre truncation
error, summation-method bias, and noise propagation. -/
theorem fullError_decomp (α : ℝ) (hα : -1 < α) (r : ℕ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α))
    (ν : ℕ → ℕ → ℝ) (N : ℕ) (ξ : ℕ → ℝ) (t : ℝ) :
    iteratedDeriv r (wienerSmoothRep α hα f) t -
        iteratedDeriv r (summationApprox α ν N (laguerreCoeff α hα f + ξ)) t =
      (iteratedDeriv r (wienerSmoothRep α hα f) t -
          iteratedDeriv r (summationApprox α fourierArray N (laguerreCoeff α hα f)) t) +
        (iteratedDeriv r (summationApprox α fourierArray N (laguerreCoeff α hα f)) t -
          iteratedDeriv r (summationApprox α ν N (laguerreCoeff α hα f)) t) +
        (iteratedDeriv r (summationApprox α ν N (laguerreCoeff α hα f)) t -
          iteratedDeriv r (summationApprox α ν N (laguerreCoeff α hα f + ξ)) t) := by
  ring

private lemma weightedSupNorm_Icc_laguerre_le {α c₁ : ℝ} (hc₁ : 0 < c₁) {r : ℕ}
    (hscale : ∀ k, r ≤ k →
      weightedSupNorm α (fun t ↦ iteratedDeriv r
        (fun x ↦ (Polynomial.unitLaguerrePoly α k).eval x) t.1) ≤
        ENNReal.ofReal (c₁ * (k : ℝ) ^ r))
    (N : ℕ) (a : ℕ → ℝ) :
    weightedSupNorm α (fun t ↦ ∑ k ∈ Finset.Icc r N,
        a k * iteratedDeriv r (fun x ↦ (Polynomial.unitLaguerrePoly α k).eval x) t.1) ≤
      ENNReal.ofReal (c₁ * ∑ k ∈ Finset.Icc r N, |a k| * (k : ℝ) ^ (r : ℝ)) := by
  rw [weightedSupNorm_le_ofReal_iff _ _ (by positivity)]
  intro t
  calc |∑ k ∈ Finset.Icc r N,
          a k * iteratedDeriv r (fun x ↦ (Polynomial.unitLaguerrePoly α k).eval x) t.1| *
        Real.sqrt (MeasureTheory.laguerreWeight α t.1)
      ≤ (∑ k ∈ Finset.Icc r N,
          |a k * iteratedDeriv r (fun x ↦ (Polynomial.unitLaguerrePoly α k).eval x) t.1|) *
        Real.sqrt (MeasureTheory.laguerreWeight α t.1) :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)
    _ = ∑ k ∈ Finset.Icc r N,
          |a k| * (|iteratedDeriv r (fun x ↦ (Polynomial.unitLaguerrePoly α k).eval x) t.1| *
            Real.sqrt (MeasureTheory.laguerreWeight α t.1)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, mul_assoc]
    _ ≤ ∑ k ∈ Finset.Icc r N, |a k| * (c₁ * (k : ℝ) ^ (r : ℝ)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hsc := (weightedSupNorm_le_ofReal_iff _ _ (by positivity)).mp
          (hscale k (Finset.mem_Icc.mp hk).1) t
        rw [Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left hsc (abs_nonneg _)
    _ = c₁ * ∑ k ∈ Finset.Icc r N, |a k| * (k : ℝ) ^ (r : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Fourier–Laguerre tail truncation estimate**: for `0 ≤ α`, `1 ≤ r`, `1 ≤ s`,
`μ > r + 1 - 1 / s`, and `f ∈ W_s^μ`, there exists `c > 0` independent of `f` and `N` such that
`‖(f - S_N f)^{(r)} √(w_α)‖_C ≤ c ‖f‖_{s, μ} N^{-(μ + 1 / s - 1 - r)}` for all `N ≥ r`. -/
theorem lemma_BoundT1 {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ} (hr : 1 ≤ r)
    {s : ℝ≥0∞} (hs : 1 ≤ s) {μ : ℝ} (hμ : (r : ℝ) + 1 - invExp s < μ) :
    ∃ c > 0, ∀ f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α),
      InWienerSpace α hα s μ f → ∀ N : ℕ, r ≤ N →
      weightedSupNorm α
          (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f) t.1 -
            iteratedDeriv r (summationApprox α fourierArray N (laguerreCoeff α hα f)) t.1) ≤
        ENNReal.ofReal (c * wienerNorm α hα s μ f * (N : ℝ) ^ (-accExp r s μ)) := by
  obtain ⟨c₁, hc₁, hscale⟩ := lemma_scale hα0 hr
  obtain ⟨c₂, hc₂, hsum_r, htail⟩ := exists_wiener_tail_rpow_bound (hα := hα) hs hμ
  obtain ⟨c_all, hc_all, hscale_all⟩ := lemma_scale_all hα0 r
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, fun f hf N hrN ↦ ?_⟩
  have hN1 : 1 ≤ N := hr.trans hrN
  let F : ℕ → Set.Ioi (0 : ℝ) → ℝ := fun m t ↦
    laguerreCoeff α hα f (m + N + 1) *
      iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α (m + N + 1)).eval x) t.1
  let u : ℕ → ℝ := fun m ↦
    c₁ * (((m + N + 1 : ℕ) : ℝ) ^ (r : ℝ) * |laguerreCoeff α hα f (m + N + 1)|)
  have hu_sum : Summable u := by
    refine (((summable_nat_add_iff (N + 1)).mpr (hsum_r f hf)).mul_left c₁).congr fun m ↦ ?_
    dsimp [u]
    rw [max_eq_right (by exact_mod_cast (show 1 ≤ m + N + 1 by omega)), Nat.add_assoc]
  have hbound : ∀ m (t : Set.Ioi (0 : ℝ)),
      |F m t| * Real.sqrt (MeasureTheory.laguerreWeight α t.1) ≤ u m := by
    intro m t
    have hsc := (weightedSupNorm_le_ofReal_iff _ _ (by positivity)).mp
      (hscale r hr le_rfl (m + N + 1) (by omega)) t
    rw [← Real.rpow_natCast ((m + N + 1 : ℕ) : ℝ) r] at hsc
    dsimp [F, u]
    rw [abs_mul, mul_assoc]
    calc |laguerreCoeff α hα f (m + N + 1)| *
          (|iteratedDeriv r (fun x ↦ (Polynomial.unitLaguerrePoly α (m + N + 1)).eval x) t.1| *
            Real.sqrt (MeasureTheory.laguerreWeight α t.1))
        ≤ |laguerreCoeff α hα f (m + N + 1)| * (c₁ * ((m + N + 1 : ℕ) : ℝ) ^ (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hsc (abs_nonneg _)
      _ = c₁ * (((m + N + 1 : ℕ) : ℝ) ^ (r : ℝ) * |laguerreCoeff α hα f (m + N + 1)|) := by ring
  have hdiff_eq : (fun t : Set.Ioi (0 : ℝ) ↦
      iteratedDeriv r (wienerSmoothRep α hα f) t.1 -
        iteratedDeriv r (summationApprox α fourierArray N (laguerreCoeff α hα f)) t.1) =
      fun t : Set.Ioi (0 : ℝ) ↦ ∑' m : ℕ, F m t := by
    ext t
    rw [iteratedDeriv_wienerSmoothRep_eq_tsum hα0 hs hμ hf t.2, iteratedDeriv_summationApprox]
    have hw := Real.sqrt_pos.mpr (MeasureTheory.laguerreWeight_pos α t.2)
    have hsum_full : Summable fun k : ℕ ↦ laguerreCoeff α hα f k *
        iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t.1 := by
      refine Summable.of_norm_bounded ((hsum_r f hf).mul_left
        (c_all / Real.sqrt (MeasureTheory.laguerreWeight α t.1))) fun k ↦ ?_
      have hsc := (weightedSupNorm_le_ofReal_iff _ _ (by positivity)).mp (hscale_all r le_rfl k) t
      rw [← Real.rpow_natCast (max (1 : ℝ) k) r] at hsc
      rw [Real.norm_eq_abs, abs_mul]
      calc |laguerreCoeff α hα f k| *
            |iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t.1|
          ≤ |laguerreCoeff α hα f k| *
              (c_all * (max (1 : ℝ) k) ^ (r : ℝ) /
                Real.sqrt (MeasureTheory.laguerreWeight α t.1)) :=
            mul_le_mul_of_nonneg_left ((le_div_iff₀ hw).mpr hsc) (abs_nonneg _)
        _ = c_all / Real.sqrt (MeasureTheory.laguerreWeight α t.1) *
              ((max (1 : ℝ) k) ^ (r : ℝ) * |laguerreCoeff α hα f k|) := by ring
    rw [← hsum_full.sum_add_tsum_nat_add (N + 1)]
    have hpart : ∑ k ∈ Finset.range (N + 1), laguerreCoeff α hα f k *
        iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t.1 =
        ∑ k ∈ Finset.range (N + 1), fourierArray N k * laguerreCoeff α hα f k *
          iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t.1 :=
      Finset.sum_congr rfl fun k _ ↦ by simp [fourierArray_apply]
    rw [hpart, add_sub_cancel_left]
    exact tsum_congr fun m ↦ by dsimp [F]; congr 1
  rw [hdiff_eq]
  refine (weightedSupNorm_tsum_le_of_le α F hu_sum hbound).trans (ENNReal.ofReal_le_ofReal ?_)
  dsimp [u]
  rw [tsum_mul_left]
  calc c₁ * ∑' m : ℕ, ((m + N + 1 : ℕ) : ℝ) ^ (r : ℝ) * |laguerreCoeff α hα f (m + N + 1)|
      ≤ c₁ * (c₂ * wienerNorm α hα s μ f * (N : ℝ) ^ ((r : ℝ) + 1 - invExp s - μ)) :=
        mul_le_mul_of_nonneg_left (htail f hf N hN1) hc₁.le
    _ = c₁ * c₂ * wienerNorm α hα s μ f * (N : ℝ) ^ (-accExp r s μ) := by
        rw [accExp_def, show -(μ + invExp s - 1 - (r : ℝ)) = (r : ℝ) + 1 - invExp s - μ by ring]
        ring

/-- **Summation-filter bias estimate**: for `0 ≤ α`, `1 ≤ r`, `1 ≤ s`, `0 < μ`,
`θ > μ + 1 / s - 1 - r`, and `0 < Cν`, there exists `c > 0` independent of `ν`, `f`, and `N`
such that for every `ν` in `IsSummationClass θ Cν`, `f ∈ W_s^μ`, and `N ≥ r`,
`‖(S_N f - S_N^ν f)^{(r)} √(w_α)‖_C ≤ c C(ν) ‖f‖_{s, μ} N^{-(μ + 1 / s - 1 - r)}`. -/
theorem lemma_BoundT2 {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ} (hr : 1 ≤ r)
    {s : ℝ≥0∞} (hs : 1 ≤ s) {μ θ Cν : ℝ} (hμ : 0 < μ) (hθ : accExp r s μ < θ) (hCν : 0 < Cν) :
    ∃ c > 0, ∀ ν : ℕ → ℕ → ℝ, IsSummationClass θ Cν ν →
      ∀ f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α),
      InWienerSpace α hα s μ f → ∀ N : ℕ, r ≤ N →
      weightedSupNorm α
          (fun t ↦ iteratedDeriv r (summationApprox α fourierArray N (laguerreCoeff α hα f)) t.1 -
            iteratedDeriv r (summationApprox α ν N (laguerreCoeff α hα f)) t.1) ≤
        ENNReal.ofReal (c * Cν * wienerNorm α hα s μ f * (N : ℝ) ^ (-accExp r s μ)) := by
  obtain ⟨c₁, hc₁, hscale⟩ := lemma_scale hα0 hr
  have hβ : invExp s - 1 < (θ + r) - μ := by rw [accExp_def] at hθ; linarith
  have h_exp_pos : invExp s - 1 < θ + r := lt_trans hβ (sub_lt_self (θ + r) hμ)
  obtain ⟨c₂, hc₂, hIcc⟩ := exists_wiener_Icc_rpow_bound (hα := hα) hs hβ
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, fun ν hν f hf N hrN ↦ ?_⟩
  have hN1 : 1 ≤ N := hr.trans hrN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hrew : (fun t : Set.Ioi (0 : ℝ) ↦
      iteratedDeriv r (summationApprox α fourierArray N (laguerreCoeff α hα f)) t.1 -
        iteratedDeriv r (summationApprox α ν N (laguerreCoeff α hα f)) t.1) =
      fun t : Set.Ioi (0 : ℝ) ↦ ∑ k ∈ Finset.Icc r N,
        ((1 - ν N k) * laguerreCoeff α hα f k) *
          iteratedDeriv r (fun x ↦ (Polynomial.unitLaguerrePoly α k).eval x) t.1 := by
    ext t
    rw [iteratedDeriv_summationApprox_eq_Icc, iteratedDeriv_summationApprox_eq_Icc,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fourierArray_apply]; ring
  rw [hrew]
  refine (weightedSupNorm_Icc_laguerre_le hc₁ (fun k hk ↦ hscale r hr le_rfl k hk) N _).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hsum_le : ∑ k ∈ Finset.Icc r N,
      |(1 - ν N k) * laguerreCoeff α hα f k| * (k : ℝ) ^ (r : ℝ) ≤
      Cν * (N : ℝ) ^ (-θ) *
        ∑ k ∈ Finset.Icc r N, (k : ℝ) ^ (θ + r) * |laguerreCoeff α hα f k| := by
    calc ∑ k ∈ Finset.Icc r N, |(1 - ν N k) * laguerreCoeff α hα f k| * (k : ℝ) ^ (r : ℝ)
        ≤ ∑ k ∈ Finset.Icc r N,
            (Cν * (N : ℝ) ^ (-θ) * (k : ℝ) ^ θ) * |laguerreCoeff α hα f k| * (k : ℝ) ^ (r : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨hrk, hkN⟩ := Finset.mem_Icc.mp hk
          have hk_pos : (0 : ℝ) < k := by exact_mod_cast (hr.trans hrk)
          have hqual : |1 - ν N k| ≤ Cν * (N : ℝ) ^ (-θ) * (k : ℝ) ^ θ := by
            calc |1 - ν N k| ≤ Cν * ((k : ℝ) / N) ^ θ := abs_sub_le_of_isSummationClass hν hN1 hkN
              _ = Cν * ((k : ℝ) ^ θ * (N : ℝ) ^ (-θ)) := by
                  rw [div_eq_mul_inv, Real.mul_rpow hk_pos.le (inv_nonneg.mpr hN_pos.le),
                    Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le]
              _ = Cν * (N : ℝ) ^ (-θ) * (k : ℝ) ^ θ := by ring
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hqual (abs_nonneg _)) (by positivity)
      _ = Cν * (N : ℝ) ^ (-θ) *
            ∑ k ∈ Finset.Icc r N, (k : ℝ) ^ (θ + r) * |laguerreCoeff α hα f k| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_pos : (0 : ℝ) < k := by exact_mod_cast (hr.trans (Finset.mem_Icc.mp hk).1)
          rw [Real.rpow_add hk_pos, Real.rpow_natCast]; ring
  calc c₁ * ∑ k ∈ Finset.Icc r N, |(1 - ν N k) * laguerreCoeff α hα f k| * (k : ℝ) ^ (r : ℝ)
      ≤ c₁ * (Cν * (N : ℝ) ^ (-θ) *
          (c₂ * wienerNorm α hα s μ f * (N : ℝ) ^ ((θ + r) + 1 - invExp s - μ))) :=
        mul_le_mul_of_nonneg_left
          (hsum_le.trans (mul_le_mul_of_nonneg_left (hIcc f hf hr hrN) (by positivity))) hc₁.le
    _ = c₁ * c₂ * Cν * wienerNorm α hα s μ f * (N : ℝ) ^ (-accExp r s μ) := by
        have hpow : (N : ℝ) ^ (-θ) * (N : ℝ) ^ ((θ + r) + 1 - invExp s - μ) =
            (N : ℝ) ^ (-accExp r s μ) := by
          rw [← Real.rpow_add hN_pos, accExp_def]; congr 1; ring
        calc c₁ * (Cν * (N : ℝ) ^ (-θ) *
              (c₂ * wienerNorm α hα s μ f * (N : ℝ) ^ ((θ + r) + 1 - invExp s - μ)))
            = c₁ * c₂ * Cν * wienerNorm α hα s μ f *
                ((N : ℝ) ^ (-θ) * (N : ℝ) ^ ((θ + r) + 1 - invExp s - μ)) := by ring
          _ = c₁ * c₂ * Cν * wienerNorm α hα s μ f * (N : ℝ) ^ (-accExp r s μ) := by rw [hpow]

/-- **Noise propagation estimate**: for `0 ≤ α`, `1 ≤ r`, `1 ≤ p`, `0 < θ`, and `0 < Cν`, there
exists `c > 0` independent of `ν`, `y`, `ξ`, `δ`, and `N` such that for every `ν` in
`IsSummationClass θ Cν`, `y : ℕ → ℝ`, `ξ ∈ ℓ^p` with `‖ξ‖ ≤ δ` (`0 < δ`), and `N ≥ r`,
`‖(S_N^ν y - S_N^ν (y + ξ))^{(r)} √(w_α)‖_C ≤ c δ N^{r + 1 - 1 / p}`. -/
theorem lemma_BoundT3 {α : ℝ} (hα0 : 0 ≤ α) {r : ℕ} (hr : 1 ≤ r)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {θ Cν : ℝ} (hθ : 0 < θ) (hCν : 0 < Cν) :
    ∃ c > 0, ∀ ν : ℕ → ℕ → ℝ, IsSummationClass θ Cν ν →
      ∀ (y : ℕ → ℝ) (ξ : lp (fun _ : ℕ ↦ ℝ) p) (δ : ℝ), 0 < δ → ‖ξ‖ ≤ δ →
      ∀ N : ℕ, r ≤ N →
      weightedSupNorm α
          (fun t ↦ iteratedDeriv r (summationApprox α ν N y) t.1 -
            iteratedDeriv r (summationApprox α ν N (y + ⇑ξ)) t.1) ≤
        ENNReal.ofReal (c * δ * (N : ℝ) ^ ((r : ℝ) + 1 - invExp p)) := by
  have instFact : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨c₁, hc₁, hscale⟩ := lemma_scale hα0 hr
  have hsum_bound : ∃ c₂ > 0, ∀ (ξ : lp (fun _ : ℕ ↦ ℝ) p) {δ : ℝ}, 0 < δ → ‖ξ‖ ≤ δ →
      ∀ {N : ℕ}, r ≤ N →
      ∑ k ∈ Finset.Icc r N, (k : ℝ) ^ (r : ℝ) * ‖ξ k‖ ≤
        c₂ * δ * (N : ℝ) ^ ((r : ℝ) + 1 - invExp p) := by
    rcases eq_or_ne p 1 with rfl | hp_one
    · rw [invExp_one]
      refine ⟨1, zero_lt_one, fun ξ {δ} _ hξ {N} hrN ↦ ?_⟩
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast (hr.trans hrN)
      have hsum1 : Summable fun k : ℕ ↦ ‖ξ k‖ := by
        simpa [ENNReal.toReal_one, Real.rpow_one] using
          (lp.hasSum_norm (p := 1) (by simp) ξ).summable
      have hnorm_eq : ∑' k : ℕ, ‖ξ k‖ = ‖ξ‖ := by
        simpa [ENNReal.toReal_one, Real.rpow_one] using
          (lp.norm_eq_tsum_rpow (p := 1) (by simp) ξ).symm
      calc ∑ k ∈ Finset.Icc r N, (k : ℝ) ^ (r : ℝ) * ‖ξ k‖
          ≤ ∑ k ∈ Finset.Icc r N, (N : ℝ) ^ (r : ℝ) * ‖ξ k‖ :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (Nat.cast_nonneg k)
                (by exact_mod_cast (Finset.mem_Icc.mp hk).2) (Nat.cast_nonneg r)) (norm_nonneg _)
        _ = (N : ℝ) ^ (r : ℝ) * ∑ k ∈ Finset.Icc r N, ‖ξ k‖ := by rw [← Finset.mul_sum]
        _ ≤ (N : ℝ) ^ (r : ℝ) * δ :=
            mul_le_mul_of_nonneg_left ((hsum1.sum_le_tsum (Finset.Icc r N)
              fun _ _ ↦ norm_nonneg _).trans (hnorm_eq.le.trans hξ)) (Real.rpow_nonneg hN_pos.le _)
        _ = 1 * δ * (N : ℝ) ^ ((r : ℝ) + 1 - 1) := by
            rw [show (r : ℝ) + 1 - 1 = (r : ℝ) by ring]; ring
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · rw [invExp_top]
      refine ⟨((r : ℝ) + 2) / ((r : ℝ) + 1), by positivity, fun ξ {δ} _ hξ {N} hrN ↦ ?_⟩
      calc ∑ k ∈ Finset.Icc r N, (k : ℝ) ^ (r : ℝ) * ‖ξ k‖
          ≤ ∑ k ∈ Finset.Icc r N, (k : ℝ) ^ (r : ℝ) * δ :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              ((lp.norm_apply_le_norm ENNReal.top_ne_zero ξ k).trans hξ)
              (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        _ = δ * ∑ k ∈ Finset.Icc r N, (k : ℝ) ^ (r : ℝ) := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ δ * ((((r : ℝ) + 2) / ((r : ℝ) + 1)) * (N : ℝ) ^ ((r : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left
              (sum_Icc_rpow_le (by linarith [Nat.cast_nonneg (α := ℝ) r]) hr (hr.trans hrN))
              ((norm_nonneg ξ).trans hξ)
        _ = (((r : ℝ) + 2) / ((r : ℝ) + 1)) * δ * (N : ℝ) ^ ((r : ℝ) + 1 - 0) := by
            rw [sub_zero]; ring
    · have hpq := holderConjugate_toReal hp hp_one hp_top
      let q₀ : ℝ := p.toReal / (p.toReal - 1)
      have hinv : invExp p + 1 / q₀ = 1 := invExp_add_inv_conj hpq
      have hlam : -1 < (r : ℝ) * q₀ := by
        have hpos : 0 < (r : ℝ) * q₀ := mul_pos (by exact_mod_cast hr) hpq.symm.pos
        linarith
      let lam : ℝ := (r : ℝ) * q₀
      have hlam_pos1 : 0 < lam + 1 := by dsimp [lam]; linarith
      have hlam_pos2 : 0 < lam + 2 := by dsimp [lam]; linarith
      refine ⟨((lam + 2) / (lam + 1)) ^ (1 / q₀),
        Real.rpow_pos_of_pos (div_pos hlam_pos2 hlam_pos1) _, fun ξ {δ} _ hξ {N} hrN ↦ ?_⟩
      have hN1 : 1 ≤ N := hr.trans hrN
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have ha_full := (lp.hasSum_norm hpq.pos ξ).summable
      have ha_le : (∑ k ∈ Finset.Icc r N, ‖ξ k‖ ^ p.toReal) ^ (1 / p.toReal) ≤ δ :=
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (ha_full.sum_le_tsum (Finset.Icc r N) fun _ _ ↦ by positivity)
          (by positivity)).trans ((lp.norm_eq_tsum_rpow hpq.pos ξ).symm.le.trans hξ)
      have hb_le : (∑ k ∈ Finset.Icc r N, ((k : ℝ) ^ (r : ℝ)) ^ q₀) ^ (1 / q₀) ≤
          ((lam + 2) / (lam + 1)) ^ (1 / q₀) * (N : ℝ) ^ ((r : ℝ) + 1 - invExp p) := by
        rw [Finset.sum_congr rfl fun k _ ↦ (Real.rpow_mul (Nat.cast_nonneg k) _ _).symm]
        calc (∑ k ∈ Finset.Icc r N, (k : ℝ) ^ lam) ^ (1 / q₀)
            ≤ (((lam + 2) / (lam + 1)) * (N : ℝ) ^ (lam + 1)) ^ (1 / q₀) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
                (sum_Icc_rpow_le hlam hr hN1) (one_div_nonneg.mpr hpq.symm.pos.le)
          _ = ((lam + 2) / (lam + 1)) ^ (1 / q₀) * ((N : ℝ) ^ (lam + 1)) ^ (1 / q₀) :=
              Real.mul_rpow (div_nonneg hlam_pos2.le hlam_pos1.le) (Real.rpow_nonneg hN_pos.le _)
          _ = ((lam + 2) / (lam + 1)) ^ (1 / q₀) * (N : ℝ) ^ ((r : ℝ) + 1 - invExp p) := by
              rw [← Real.rpow_mul hN_pos.le]
              have hexp : (lam + 1) * (1 / q₀) = (r : ℝ) + 1 - invExp p := by
                have hq0_ne : q₀ ≠ 0 := hpq.symm.pos.ne'
                calc (lam + 1) * (1 / q₀) = (r : ℝ) + 1 / q₀ := by
                      dsimp [lam]; field_simp [hq0_ne]
                  _ = (r : ℝ) + 1 - invExp p := by linarith
              rw [hexp]
      calc ∑ k ∈ Finset.Icc r N, (k : ℝ) ^ (r : ℝ) * ‖ξ k‖
          = ∑ k ∈ Finset.Icc r N, ‖ξ k‖ * (k : ℝ) ^ (r : ℝ) :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ (∑ k ∈ Finset.Icc r N, ‖ξ k‖ ^ p.toReal) ^ (1 / p.toReal) *
              (∑ k ∈ Finset.Icc r N, ((k : ℝ) ^ (r : ℝ)) ^ q₀) ^ (1 / q₀) :=
            Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.Icc r N) hpq
              (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ by positivity)
        _ ≤ δ * (((lam + 2) / (lam + 1)) ^ (1 / q₀) * (N : ℝ) ^ ((r : ℝ) + 1 - invExp p)) :=
            mul_le_mul ha_le hb_le (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
              ((norm_nonneg ξ).trans hξ)
        _ = ((lam + 2) / (lam + 1)) ^ (1 / q₀) * δ * (N : ℝ) ^ ((r : ℝ) + 1 - invExp p) := by ring
  obtain ⟨c₂, hc₂, hsum⟩ := hsum_bound
  have hθ_pos : 0 < θ + 1 := by linarith
  refine ⟨c₁ * (1 + Cν) * c₂, by positivity, fun ν hν y ξ δ hδ hξ N hrN ↦ ?_⟩
  have hN1 : 1 ≤ N := hr.trans hrN
  have hrew : (fun t : Set.Ioi (0 : ℝ) ↦
      iteratedDeriv r (summationApprox α ν N y) t.1 -
        iteratedDeriv r (summationApprox α ν N (y + ⇑ξ)) t.1) =
      fun t : Set.Ioi (0 : ℝ) ↦ ∑ k ∈ Finset.Icc r N,
        (ν N k * (-ξ k)) *
          iteratedDeriv r (fun x ↦ (Polynomial.unitLaguerrePoly α k).eval x) t.1 := by
    ext t
    rw [iteratedDeriv_summationApprox_eq_Icc, iteratedDeriv_summationApprox_eq_Icc,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.add_apply]; ring
  rw [hrew]
  refine (weightedSupNorm_Icc_laguerre_le hc₁ (fun k hk ↦ hscale r hr le_rfl k hk) N _).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hsum_le : ∑ k ∈ Finset.Icc r N, |ν N k * (-ξ k)| * (k : ℝ) ^ (r : ℝ) ≤
      (1 + Cν) * ∑ k ∈ Finset.Icc r N, (k : ℝ) ^ (r : ℝ) * ‖ξ k‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨_, hkN⟩ := Finset.mem_Icc.mp hk
    rw [abs_mul, abs_neg, ← Real.norm_eq_abs (ξ k)]
    calc |ν N k| * ‖ξ k‖ * (k : ℝ) ^ (r : ℝ)
        ≤ (1 + Cν) * ‖ξ k‖ * (k : ℝ) ^ (r : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (abs_le_one_add_of_isSummationClass hν hN1 hkN)
              (norm_nonneg _)) (by positivity)
      _ = (1 + Cν) * ((k : ℝ) ^ (r : ℝ) * ‖ξ k‖) := by ring
  calc c₁ * ∑ k ∈ Finset.Icc r N, |ν N k * (-ξ k)| * (k : ℝ) ^ (r : ℝ)
      ≤ c₁ * ((1 + Cν) * (c₂ * δ * (N : ℝ) ^ ((r : ℝ) + 1 - invExp p))) :=
        mul_le_mul_of_nonneg_left
          (hsum_le.trans (mul_le_mul_of_nonneg_left (hsum ξ hδ hξ hrN) (by positivity))) hc₁.le
    _ = c₁ * (1 + Cν) * c₂ * δ * (N : ℝ) ^ ((r : ℝ) + 1 - invExp p) := by ring

/-! ### 4. Balanced Convergence Rate and Uniform Recovery Complexity -/

/-- **Optimal upper accuracy bound**: for `0 ≤ α`, `1 ≤ r`, `1 ≤ s`, `1 ≤ p`,
`μ > r + 1 - 1 / s`, `θ > μ + 1 / s - 1 - r`, `0 < Cν`, `0 < a₁ ≤ a₂`, every `ν` in
`IsSummationClass θ Cν`, every `f` in the unit ball `wienerBall α hα s μ`, every noise `ξ ∈ ℓ^p`
with `‖ξ‖ ≤ δ` (`0 < δ < 1`), and every `N ≥ r` satisfying
`a₁ δ^{-1 / (μ + 1 / s - 1 / p)} ≤ N ≤ a₂ δ^{-1 / (μ + 1 / s - 1 / p)}`, the weighted uniform
derivative error satisfies `‖(f - S_N^ν f^δ)^{(r)} √(w_α)‖_C ≤ c δ^{optRate r s p μ}`. -/
theorem Th_up {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ} (hr : 1 ≤ r)
    {s p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p) {μ θ Cν a₁ a₂ : ℝ}
    (hμ : (r : ℝ) + 1 - invExp s < μ) (hθ : accExp r s μ < θ) (hCν : 0 < Cν)
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂) :
    ∃ c > 0, ∀ ν : ℕ → ℕ → ℝ, IsSummationClass θ Cν ν →
      ∀ f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α),
      f ∈ wienerBall α hα s μ → ∀ (ξ : lp (fun _ : ℕ ↦ ℝ) p) (δ : ℝ),
      0 < δ → δ < 1 → ‖ξ‖ ≤ δ → ∀ N : ℕ, r ≤ N →
      a₁ * δ ^ (-1 / balDenom s p μ) ≤ (N : ℝ) →
      (N : ℝ) ≤ a₂ * δ ^ (-1 / balDenom s p μ) →
      weightedSupNorm α
          (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f) t.1 -
            iteratedDeriv r (summationApprox α ν N (laguerreCoeff α hα f + ⇑ξ)) t.1) ≤
        ENNReal.ofReal (c * δ ^ optRate r s p μ) := by
  have ha_pos : 0 < accExp r s μ := (accExp_pos_iff r s μ).mpr hμ
  have hb_pos : 0 < balDenom s p μ := balDenom_pos hr s hp hμ
  have hθ_pos : 0 < θ := ha_pos.trans hθ
  have ha₂ : 0 < a₂ := ha₁.trans_le ha₁₂
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hμ_pos : 0 < μ := by linarith [invExp_le_one hs]
  have hρ_pos : 0 < (r : ℝ) + 1 - invExp p := by linarith [invExp_le_one hp]
  obtain ⟨c₁, hc₁, hT1⟩ := lemma_BoundT1 (hα := hα) hα0 hr hs hμ
  obtain ⟨c₂, hc₂, hT2⟩ := lemma_BoundT2 (hα := hα) hα0 hr hs hμ_pos hθ hCν
  obtain ⟨c₃, hc₃, hT3⟩ := lemma_BoundT3 hα0 hr hp hθ_pos hCν
  let a : ℝ := accExp r s μ
  let b : ℝ := balDenom s p μ
  let ρ : ℝ := (r : ℝ) + 1 - invExp p
  refine ⟨c₁ * a₁ ^ (-a) + c₂ * Cν * a₁ ^ (-a) + c₃ * a₂ ^ ρ, by positivity,
    fun ν hν f hf ξ δ hδ _ hξ N hrN hN_lo hN_hi ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (hr.trans hrN)
  have hlow_pos : 0 < a₁ * δ ^ (-1 / b) := mul_pos ha₁ (Real.rpow_pos_of_pos hδ _)
  have hpow_neg : (N : ℝ) ^ (-a) ≤ a₁ ^ (-a) * δ ^ optRate r s p μ := by
    calc (N : ℝ) ^ (-a) ≤ (a₁ * δ ^ (-1 / b)) ^ (-a) :=
          Real.rpow_le_rpow_of_nonpos hlow_pos hN_lo (by linarith)
      _ = a₁ ^ (-a) * (δ ^ (-1 / b)) ^ (-a) :=
          Real.mul_rpow ha₁.le (Real.rpow_nonneg hδ.le _)
      _ = a₁ ^ (-a) * δ ^ optRate r s p μ := by
          rw [← Real.rpow_mul hδ.le, optRate_def]; congr 2; ring
  have hpow_pos : δ * (N : ℝ) ^ ρ ≤ a₂ ^ ρ * δ ^ optRate r s p μ := by
    have hba : ρ = b - a := by
      dsimp [ρ, b, a]
      rw [balDenom_def, accExp_def]
      ring
    have hexp : 1 + (-1 / b) * ρ = a / b := by
      calc 1 + (-1 / b) * ρ = 1 - (b - a) / b := by rw [hba]; ring
        _ = 1 - (b / b - a / b) := by rw [sub_div]
        _ = 1 - (1 - a / b) := by rw [div_self hb_pos.ne']
        _ = a / b := by ring
    calc δ * (N : ℝ) ^ ρ ≤ δ * (a₂ * δ ^ (-1 / b)) ^ ρ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN_pos.le hN_hi hρ_pos.le) hδ.le
      _ = a₂ ^ ρ * (δ ^ (1 : ℝ) * δ ^ ((-1 / b) * ρ)) := by
          rw [Real.mul_rpow ha₂.le (Real.rpow_nonneg hδ.le _), Real.rpow_one,
            ← Real.rpow_mul hδ.le]; ring
      _ = a₂ ^ ρ * δ ^ optRate r s p μ := by
          rw [← Real.rpow_add hδ, hexp, optRate_def]
  have hdecomp :
      (fun t : Set.Ioi (0 : ℝ) ↦
        iteratedDeriv r (wienerSmoothRep α hα f) t.1 -
          iteratedDeriv r (summationApprox α ν N (laguerreCoeff α hα f + ⇑ξ)) t.1) =
      (fun t : Set.Ioi (0 : ℝ) ↦
        (iteratedDeriv r (wienerSmoothRep α hα f) t.1 -
            iteratedDeriv r (summationApprox α fourierArray N (laguerreCoeff α hα f)) t.1) +
          (iteratedDeriv r (summationApprox α fourierArray N (laguerreCoeff α hα f)) t.1 -
            iteratedDeriv r (summationApprox α ν N (laguerreCoeff α hα f)) t.1)) +
        (fun t : Set.Ioi (0 : ℝ) ↦
          iteratedDeriv r (summationApprox α ν N (laguerreCoeff α hα f)) t.1 -
            iteratedDeriv r (summationApprox α ν N (laguerreCoeff α hα f + ⇑ξ)) t.1) :=
    funext fun t ↦ fullError_decomp α hα r f ν N (⇑ξ) t.1
  have hb1 : weightedSupNorm α
      (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f) t.1 -
        iteratedDeriv r (summationApprox α fourierArray N (laguerreCoeff α hα f)) t.1) ≤
      ENNReal.ofReal (c₁ * a₁ ^ (-a) * δ ^ optRate r s p μ) := by
    refine (hT1 f hf.1 N hrN).trans (ENNReal.ofReal_le_ofReal ?_)
    calc c₁ * wienerNorm α hα s μ f * (N : ℝ) ^ (-a)
        ≤ (c₁ * 1) * (a₁ ^ (-a) * δ ^ optRate r s p μ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf.2 hc₁.le) hpow_neg
            (Real.rpow_nonneg hN_pos.le _) (mul_nonneg hc₁.le zero_le_one)
      _ = c₁ * a₁ ^ (-a) * δ ^ optRate r s p μ := by ring
  have hb2 : weightedSupNorm α
      (fun t ↦ iteratedDeriv r (summationApprox α fourierArray N (laguerreCoeff α hα f)) t.1 -
        iteratedDeriv r (summationApprox α ν N (laguerreCoeff α hα f)) t.1) ≤
      ENNReal.ofReal (c₂ * Cν * a₁ ^ (-a) * δ ^ optRate r s p μ) := by
    refine (hT2 ν hν f hf.1 N hrN).trans (ENNReal.ofReal_le_ofReal ?_)
    calc c₂ * Cν * wienerNorm α hα s μ f * (N : ℝ) ^ (-a)
        ≤ (c₂ * Cν * 1) * (a₁ ^ (-a) * δ ^ optRate r s p μ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf.2 (by positivity)) hpow_neg
            (Real.rpow_nonneg hN_pos.le _) (mul_nonneg (mul_nonneg hc₂.le hCν.le) zero_le_one)
      _ = c₂ * Cν * a₁ ^ (-a) * δ ^ optRate r s p μ := by ring
  have hb3 : weightedSupNorm α
      (fun t ↦ iteratedDeriv r (summationApprox α ν N (laguerreCoeff α hα f)) t.1 -
        iteratedDeriv r (summationApprox α ν N (laguerreCoeff α hα f + ⇑ξ)) t.1) ≤
      ENNReal.ofReal (c₃ * a₂ ^ ρ * δ ^ optRate r s p μ) := by
    refine (hT3 ν hν (laguerreCoeff α hα f) ξ δ hδ hξ N hrN).trans (ENNReal.ofReal_le_ofReal ?_)
    calc c₃ * δ * (N : ℝ) ^ ρ = c₃ * (δ * (N : ℝ) ^ ρ) := by ring
      _ ≤ c₃ * (a₂ ^ ρ * δ ^ optRate r s p μ) := mul_le_mul_of_nonneg_left hpow_pos hc₃.le
      _ = c₃ * a₂ ^ ρ * δ ^ optRate r s p μ := by ring
  have hsum_ofReal :
      (ENNReal.ofReal (c₁ * a₁ ^ (-a) * δ ^ optRate r s p μ) +
          ENNReal.ofReal (c₂ * Cν * a₁ ^ (-a) * δ ^ optRate r s p μ)) +
        ENNReal.ofReal (c₃ * a₂ ^ ρ * δ ^ optRate r s p μ) =
      ENNReal.ofReal ((c₁ * a₁ ^ (-a) + c₂ * Cν * a₁ ^ (-a) + c₃ * a₂ ^ ρ) *
        δ ^ optRate r s p μ) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, ← add_mul]
  rw [hdecomp]
  exact (weightedSupNorm_add_le α _ _).trans
    ((add_le_add (weightedSupNorm_add_le α _ _) le_rfl).trans
      ((add_le_add (add_le_add hb1 hb2) hb3).trans_eq hsum_ofReal))

/-- **Uniform recovery accuracy and active coefficient count**: under the assumptions of `Th_up`,
every summation method from `IsSummationClass θ Cν` at truncation level
`N ≍ δ^{-1 / balDenom s p μ}` (`N ≥ r`) recovers `f^{(r)}` uniformly over `f ∈ wienerBall α hα s μ`
and `‖ξ‖ ≤ δ` with accuracy `c δ^{optRate r s p μ}`, using `(Finset.Icc r N).card = N - r + 1`
active perturbed Fourier–Laguerre coefficients satisfying `card(Icc r N) ≤ N ≤ r * card(Icc r N)`.
-/
theorem Cor1 {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ} (hr : 1 ≤ r)
    {s p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p) {μ θ Cν a₁ a₂ : ℝ}
    (hμ : (r : ℝ) + 1 - invExp s < μ) (hθ : accExp r s μ < θ) (hCν : 0 < Cν)
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂) :
    ∃ c > 0, ∀ ν : ℕ → ℕ → ℝ, IsSummationClass θ Cν ν →
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ N : ℕ, r ≤ N →
      a₁ * δ ^ (-1 / balDenom s p μ) ≤ (N : ℝ) →
      (N : ℝ) ≤ a₂ * δ ^ (-1 / balDenom s p μ) →
      (Finset.Icc r N).card = N - r + 1 ∧
      ((Finset.Icc r N).card : ℝ) ≤ N ∧
      (N : ℝ) ≤ r * ((Finset.Icc r N).card : ℝ) ∧
      (⨆ (f : wienerBall α hα s μ) (ξ : {ξ : lp (fun _ : ℕ ↦ ℝ) p // ‖ξ‖ ≤ δ}),
        weightedSupNorm α
          (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f.1) t.1 -
            iteratedDeriv r (summationApprox α ν N (laguerreCoeff α hα f.1 + ⇑ξ.1)) t.1)) ≤
        ENNReal.ofReal (c * δ ^ optRate r s p μ) := by
  obtain ⟨c, hc, hup⟩ := Th_up (hα := hα) hα0 hr hs hp hμ hθ hCν ha₁ ha₁₂
  refine ⟨c, hc, fun ν hν δ hδ0 hδ1 N hrN hN_lo hN_hi ↦ ?_⟩
  have hcard : (Finset.Icc r N).card = N - r + 1 := by rw [Nat.card_Icc]; omega
  refine ⟨hcard, ?_, ?_, ?_⟩
  · rw [hcard]; exact_mod_cast (show N - r + 1 ≤ N by omega)
  · rw [hcard]
    have hnat : N ≤ r * (N - r + 1) := by
      calc N = r + (N - r) := by omega
        _ ≤ r + r * (N - r) := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hr) r
        _ = r * (N - r + 1) := by ring
    exact_mod_cast hnat
  · rw [iSup_le_iff]; intro f; rw [iSup_le_iff]; intro ξ
    exact hup ν hν f.1 f.2 ξ.1 δ hδ0 hδ1 ξ.2 N hrN hN_lo hN_hi

end Papers.arxiv_2609_23833
