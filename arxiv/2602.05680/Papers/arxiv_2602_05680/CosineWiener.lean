module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, David J. B. Lloyd,
   Daniel J. Ratliff, Patrick Sprenger, "Heteroclinic connections between finite-amplitude
   periodic orbits emerging from a codimension two singularity", arXiv:2602.05680,
   https://arxiv.org/abs/2602.05680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Weighted `ℓ¹(ℕ)` Cosine Wiener Space and Smooth Evaluation

Defines the weighted cosine Wiener space `CosWiener := lp (fun _ : ℕ ↦ ℝ) 1` and its
orthogonal complement `CosWienerPerp := lp (fun _ : {n : ℕ // n ≠ 1} ↦ ℝ) 1` relative to the
fundamental harmonic `n = 1`:
1. `evalCos a z := ∑' n : ℕ, a n * (1 / 2) ^ n * Real.cos (n * z)`: exponentially weighted
   `2π`-periodic even Fourier series, smooth in `z` and smooth in `(k, z)` whenever `k ↦ a k` is
   smooth (`contDiffOn_evalCos_comp`).
2. `wMul : CosWiener →L[ℝ] CosWiener →L[ℝ] CosWiener`: continuous bilinear multiplication
   compatible with `evalCos` (`evalCos_wMul`).
3. `diagCLM` and `diagPerpCLE`: bounded diagonal multipliers on `CosWiener` and
   `CosWienerPerp`.

All results are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

section CosineWienerSpace

/-- Exponentially weighted `ℓ¹(ℕ)` cosine series space, representing
`∑' n, a n * (1/2)^n * cos(n z)`. -/
abbrev CosWiener : Type := lp (fun _ : ℕ ↦ ℝ) 1

/-- Complement of mode `1` in `CosWiener`, representing
`∑' m : {n : ℕ // n ≠ 1}, b m * (1/2)^m.1 * cos(m.1 z)`. -/
abbrev CosWienerPerp : Type := lp (fun _ : {n : ℕ // n ≠ 1} ↦ ℝ) 1

/-- Evaluation of a weighted cosine series `a : CosWiener` at phase `z : ℝ`. -/
noncomputable def evalCos (a : CosWiener) (z : ℝ) : ℝ :=
  ∑' n : ℕ, a n * (1 / 2 : ℝ) ^ n * Real.cos (n * z)

theorem evalCos_def (a : CosWiener) :
    evalCos a = fun z ↦ ∑' n : ℕ, a n * (1 / 2 : ℝ) ^ n * Real.cos (n * z) := by rfl

@[simp] theorem evalCos_apply (a : CosWiener) (z : ℝ) :
    evalCos a z = ∑' n : ℕ, a n * (1 / 2 : ℝ) ^ n * Real.cos (n * z) := by rfl

/-- Evaluation of a complement cosine series `b : CosWienerPerp` at phase `z : ℝ`. -/
noncomputable def evalCosPerp (b : CosWienerPerp) (z : ℝ) : ℝ :=
  ∑' m : {n : ℕ // n ≠ 1}, b m * (1 / 2 : ℝ) ^ m.1 * Real.cos (m.1 * z)

theorem evalCosPerp_def (b : CosWienerPerp) :
    evalCosPerp b = fun z ↦
      ∑' m : {n : ℕ // n ≠ 1}, b m * (1 / 2 : ℝ) ^ m.1 * Real.cos (m.1 * z) := by rfl

@[simp] theorem evalCosPerp_apply (b : CosWienerPerp) (z : ℝ) :
    evalCosPerp b z =
      ∑' m : {n : ℕ // n ≠ 1}, b m * (1 / 2 : ℝ) ^ m.1 * Real.cos (m.1 * z) := by rfl

private lemma summable_cosWiener_term (a : CosWiener) (z : ℝ) :
    Summable fun n : ℕ ↦ a n * (1 / 2 : ℝ) ^ n * Real.cos (n * z) := by
  refine .of_norm_bounded (by simpa using a.2.summable) fun n ↦ ?_
  have hhalf : |(1 / 2 : ℝ) ^ n| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  calc
    ‖a n * (1 / 2 : ℝ) ^ n * Real.cos (n * z)‖
        = |a n| * |(1 / 2 : ℝ) ^ n| * |Real.cos (n * z)| := by
          simp only [Real.norm_eq_abs, abs_mul]
    _ ≤ |a n| * 1 * 1 := by
          gcongr
          exact Real.abs_cos_le_one _
    _ = ‖a n‖ := by simp

private lemma summable_cosWienerPerp_term (b : CosWienerPerp) (z : ℝ) :
    Summable fun m : {n : ℕ // n ≠ 1} ↦ b m * (1 / 2 : ℝ) ^ m.1 * Real.cos (m.1 * z) := by
  refine .of_norm_bounded (by simpa using b.2.summable) fun m ↦ ?_
  have hhalf : |(1 / 2 : ℝ) ^ m.1| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  calc
    ‖b m * (1 / 2 : ℝ) ^ m.1 * Real.cos (m.1 * z)‖
        = |b m| * |(1 / 2 : ℝ) ^ m.1| * |Real.cos (m.1 * z)| := by
          simp only [Real.norm_eq_abs, abs_mul]
    _ ≤ |b m| * 1 * 1 := by
          gcongr
          exact Real.abs_cos_le_one _
    _ = ‖b m‖ := by simp

private def natNeOneEquiv : ℕ ≃ {n : ℕ // n ≠ 1} where
  toFun n := if h : n = 0 then ⟨0, by omega⟩ else ⟨n + 1, by omega⟩
  invFun m := if m.1 = 0 then 0 else m.1 - 1
  left_inv n := by
    by_cases h : n = 0
    · simp [h]
    · simp [h]
  right_inv m := by
    obtain ⟨n, hn⟩ := m
    by_cases h : n = 0
    · subst h; simp
    · have hge : 2 ≤ n := by omega
      have h1 : n - 1 ≠ 0 := by omega
      simp [h, h1]
      omega

private lemma memℓp_perpToCosWiener (b : CosWienerPerp) :
    Memℓp (fun n : ℕ ↦ if h : n = 1 then (0 : ℝ) else b ⟨n, h⟩) 1 := by
  refine memℓp_gen ?_
  have hb : Summable fun m : {n : ℕ // n ≠ 1} ↦ ‖b m‖ := by simpa using b.2.summable
  let f : ℕ → ℝ := fun n ↦ ‖if h : n = 1 then (0 : ℝ) else b ⟨n, h⟩‖ ^ (1 : ℝ≥0∞).toReal
  have hf2 : Summable fun k : ℕ ↦ f (k + 2) := by
    have hsub : Summable fun k : ℕ ↦ ‖b ⟨k + 2, by omega⟩‖ :=
      hb.comp_injective fun x y hxy ↦ by simpa using Subtype.mk.inj hxy
    refine hsub.congr fun k ↦ ?_
    have hk : k + 2 ≠ 1 := by omega
    simp [f, hk]
  exact (summable_nat_add_iff 2).mp hf2

private noncomputable def perpToCosWienerLM : CosWienerPerp →ₗ[ℝ] CosWiener where
  toFun := fun b ↦ ⟨fun n ↦ if h : n = 1 then 0 else b ⟨n, h⟩, memℓp_perpToCosWiener b⟩
  map_add' := fun b₁ b₂ ↦ by
    ext n
    change (if h : n = 1 then (0 : ℝ) else (b₁ + b₂) ⟨n, h⟩) =
      (if h : n = 1 then (0 : ℝ) else b₁ ⟨n, h⟩) +
        (if h : n = 1 then (0 : ℝ) else b₂ ⟨n, h⟩)
    by_cases h : n = 1
    · simp [h]
    · simp [h]
  map_smul' := fun c b ↦ by
    ext n
    change (if h : n = 1 then (0 : ℝ) else (c • b) ⟨n, h⟩) =
      c * (if h : n = 1 then (0 : ℝ) else b ⟨n, h⟩)
    by_cases h : n = 1
    · simp [h]
    · simp [h]

/-- Canonical isometric embedding `CosWienerPerp →L[ℝ] CosWiener` inserting `0` at mode `1`. -/
noncomputable def perpToCosWiener : CosWienerPerp →L[ℝ] CosWiener :=
  LinearMap.mkContinuous perpToCosWienerLM 1 fun b ↦ by
    rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    have h1 : (1 : ℝ≥0∞).toReal = 1 := by simp
    simp only [h1, one_div, inv_one, Real.rpow_one]
    have hb : Summable fun m : {n : ℕ // n ≠ 1} ↦ ‖b m‖ := by simpa using b.2.summable
    let f : ℕ → ℝ := fun n ↦ ‖if h : n = 1 then (0 : ℝ) else b ⟨n, h⟩‖
    have hf2 : Summable fun k : ℕ ↦ f (k + 2) := by
      have hsub : Summable fun k : ℕ ↦ ‖b ⟨k + 2, by omega⟩‖ :=
        hb.comp_injective fun x y hxy ↦ by simpa using Subtype.mk.inj hxy
      refine hsub.congr fun k ↦ ?_
      have hk : k + 2 ≠ 1 := by omega
      simp [f, hk]
    have hf : Summable f := (summable_nat_add_iff 2).mp hf2
    change ∑' n : ℕ, f n ≤ ∑' m : {n : ℕ // n ≠ 1}, ‖b m‖
    rw [← (hf.sum_add_tsum_nat_add 2)]
    have hfsum : ∑ i ∈ Finset.range 2, f i = f 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hf1 : f 1 = 0 := by simp [f]
      rw [hf1, add_zero]
    have hbt : (∑' m : {n : ℕ // n ≠ 1}, ‖b m‖) =
        ‖b ⟨0, by omega⟩‖ + ∑' k : ℕ, ‖b ⟨k + 2, by omega⟩‖ := by
      rw [← natNeOneEquiv.tsum_eq]
      have hbn : Summable fun n : ℕ ↦ ‖b (natNeOneEquiv n)‖ :=
        (natNeOneEquiv.summable_iff).mpr hb
      rw [← hbn.sum_add_tsum_nat_add 1, Finset.sum_range_one]
      have h0 : ‖b (natNeOneEquiv 0)‖ = ‖b ⟨0, by omega⟩‖ := by
        simp [natNeOneEquiv]
      have ht : (∑' k : ℕ, ‖b (natNeOneEquiv (k + 1))‖) =
          ∑' k : ℕ, ‖b ⟨k + 2, by omega⟩‖ := by
        congr 1
      rw [h0, ht]
    rw [hfsum, hbt]
    have hf0 : f 0 = ‖b ⟨0, by omega⟩‖ := by simp [f]
    have hft : (∑' k : ℕ, f (k + 2)) = ∑' k : ℕ, ‖b ⟨k + 2, by omega⟩‖ := by
      congr 1
    rw [hf0, hft]

@[simp] theorem perpToCosWiener_apply_ne {b : CosWienerPerp} {n : ℕ} (hn : n ≠ 1) :
    perpToCosWiener b n = b ⟨n, hn⟩ := by
  change (if h : n = 1 then (0 : ℝ) else b ⟨n, h⟩) = b ⟨n, hn⟩
  rw [dite_eq_right hn]

@[simp] theorem perpToCosWiener_apply_one (b : CosWienerPerp) :
    perpToCosWiener b 1 = 0 := by
  change (if h : (1 : ℕ) = 1 then (0 : ℝ) else b ⟨1, h⟩) = 0
  rw [dite_eq_left rfl]

theorem evalCos_perpToCosWiener (b : CosWienerPerp) (z : ℝ) :
    evalCos (perpToCosWiener b) z = evalCosPerp b z := by
  rw [evalCos_apply, evalCosPerp_apply]
  have hsum := summable_cosWiener_term (perpToCosWiener b) z
  have h0 : perpToCosWiener b 0 * (1 / 2 : ℝ) ^ 0 * Real.cos ((0 : ℕ) * z) =
      b ⟨0, by omega⟩ * (1 / 2 : ℝ) ^ 0 * Real.cos ((0 : ℕ) * z) := by
    rw [perpToCosWiener_apply_ne (by omega)]
  have h1 : perpToCosWiener b 1 * (1 / 2 : ℝ) ^ 1 * Real.cos ((1 : ℕ) * z) = 0 := by
    rw [perpToCosWiener_apply_one]; ring
  rw [← hsum.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, add_zero]
  have hb := summable_cosWienerPerp_term b z
  rw [← natNeOneEquiv.tsum_eq]
  have hbn : Summable fun n : ℕ ↦
      b (natNeOneEquiv n) * (1 / 2 : ℝ) ^ (natNeOneEquiv n).1 *
        Real.cos ((natNeOneEquiv n).1 * z) :=
    (natNeOneEquiv.summable_iff).mpr hb
  rw [← hbn.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have hzero : b (natNeOneEquiv 0) * (1 / 2 : ℝ) ^ (natNeOneEquiv 0).1 *
      Real.cos (((natNeOneEquiv 0).1 : ℝ) * z) =
      b ⟨0, by omega⟩ * (1 / 2 : ℝ) ^ 0 * Real.cos ((0 : ℕ) * z) := by
    simp [natNeOneEquiv]
  rw [hzero]
  congr 1

private lemma memℓp_diag (d : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, |d n| ≤ C)
    (a : CosWiener) : Memℓp (fun n : ℕ ↦ d n * a n) 1 := by
  refine memℓp_gen ?_
  have ha : Summable fun n : ℕ ↦ ‖a n‖ := by simpa using a.2.summable
  simpa using (ha.mul_left C).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
    simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul (hd n) le_rfl (abs_nonneg _) hC

private noncomputable def diagLM (d : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, |d n| ≤ C) :
    CosWiener →ₗ[ℝ] CosWiener where
  toFun := fun a ↦ ⟨fun n ↦ d n * a n, memℓp_diag d C hC hd a⟩
  map_add' := fun a b ↦ by
    ext n
    change d n * (a n + b n) = d n * a n + d n * b n
    ring
  map_smul' := fun c a ↦ by
    ext n
    change d n * (c * a n) = c * (d n * a n)
    ring

/-- Bounded diagonal multiplier `(diagCLM d a) n = d n * a n` for `|d n| ≤ C`. -/
noncomputable def diagCLM (d : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, |d n| ≤ C) :
    CosWiener →L[ℝ] CosWiener :=
  LinearMap.mkContinuous (diagLM d C hC hd) C fun a ↦ by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    have h1 : (1 : ℝ≥0∞).toReal = 1 := by simp
    simp only [h1, one_div, inv_one, Real.rpow_one]
    have ha : Summable fun n : ℕ ↦ ‖a n‖ := by simpa using a.2.summable
    have hmul : Summable fun n : ℕ ↦ ‖diagLM d C hC hd a n‖ := by
      simpa using (diagLM d C hC hd a).2.summable
    rw [← Summable.tsum_mul_left C ha]
    refine hmul.tsum_le_tsum (fun n ↦ ?_) (ha.mul_left C)
    change |d n * a n| ≤ C * |a n|
    rw [abs_mul]
    exact mul_le_mul (hd n) le_rfl (abs_nonneg _) hC

@[simp] theorem diagCLM_apply (d : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, |d n| ≤ C)
    (a : CosWiener) (n : ℕ) :
    diagCLM d C hC hd a n = d n * a n := by
  change d n * a n = d n * a n
  rfl

private lemma memℓp_diagPerp (d : {n : ℕ // n ≠ 1} → ℝ) (c C : ℝ) (hc : 0 < c)
    (hd_lo : ∀ m, c ≤ d m) (hd_hi : ∀ m, d m ≤ C) (b : CosWienerPerp) :
    Memℓp (fun m ↦ d m * b m) 1 := by
  refine memℓp_gen ?_
  have hb : Summable fun m : {n : ℕ // n ≠ 1} ↦ ‖b m‖ := by simpa using b.2.summable
  simpa using (hb.mul_left C).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ by
    have hdm : 0 ≤ d m := hc.le.trans (hd_lo m)
    have hC : 0 ≤ C := hdm.trans (hd_hi m)
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdm] using
      mul_le_mul (hd_hi m) le_rfl (abs_nonneg _) hC

private lemma memℓp_diagPerpInv (d : {n : ℕ // n ≠ 1} → ℝ) (c : ℝ) (hc : 0 < c)
    (hd_lo : ∀ m, c ≤ d m) (b : CosWienerPerp) :
    Memℓp (fun m ↦ (d m)⁻¹ * b m) 1 := by
  refine memℓp_gen ?_
  have hb : Summable fun m : {n : ℕ // n ≠ 1} ↦ ‖b m‖ := by simpa using b.2.summable
  refine (hb.mul_left c⁻¹).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  have hdm : 0 < d m := hc.trans_le (hd_lo m)
  have h1 : (1 : ℝ≥0∞).toReal = 1 := by simp
  simp only [h1, Real.rpow_one, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hdm]
  exact mul_le_mul ((inv_le_inv₀ hdm hc).mpr (hd_lo m)) le_rfl (abs_nonneg _)
    (inv_nonneg.mpr hc.le)

private noncomputable def diagPerpLE (d : {n : ℕ // n ≠ 1} → ℝ) (c C : ℝ) (hc : 0 < c)
    (hd_lo : ∀ m, c ≤ d m) (hd_hi : ∀ m, d m ≤ C) :
    CosWienerPerp ≃ₗ[ℝ] CosWienerPerp where
  toFun := fun b ↦ ⟨fun m ↦ d m * b m, memℓp_diagPerp d c C hc hd_lo hd_hi b⟩
  invFun := fun b ↦ ⟨fun m ↦ (d m)⁻¹ * b m, memℓp_diagPerpInv d c hc hd_lo b⟩
  map_add' := fun a b ↦ by
    ext m
    change d m * (a m + b m) = d m * a m + d m * b m
    ring
  map_smul' := fun r a ↦ by
    ext m
    change d m * (r * a m) = r * (d m * a m)
    ring
  left_inv := fun b ↦ by
    ext m
    have hdm : d m ≠ 0 := (hc.trans_le (hd_lo m)).ne'
    change (d m)⁻¹ * (d m * b m) = b m
    rw [← mul_assoc, inv_mul_cancel₀ hdm, one_mul]
  right_inv := fun b ↦ by
    ext m
    have hdm : d m ≠ 0 := (hc.trans_le (hd_lo m)).ne'
    change d m * ((d m)⁻¹ * b m) = b m
    rw [← mul_assoc, mul_inv_cancel₀ hdm, one_mul]

/-- Bounded diagonal continuous linear equivalence on `CosWienerPerp` for `0 < c ≤ d m ≤ C`. -/
noncomputable def diagPerpCLE (d : {n : ℕ // n ≠ 1} → ℝ) (c C : ℝ) (hc : 0 < c)
    (hd_lo : ∀ m, c ≤ d m) (hd_hi : ∀ m, d m ≤ C) :
    CosWienerPerp ≃L[ℝ] CosWienerPerp :=
  (diagPerpLE d c C hc hd_lo hd_hi).toContinuousLinearEquivOfBounds C c⁻¹
    (fun b ↦ by
      rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      have h1 : (1 : ℝ≥0∞).toReal = 1 := by simp
      simp only [h1, one_div, inv_one, Real.rpow_one]
      have hb : Summable fun m : {n : ℕ // n ≠ 1} ↦ ‖b m‖ := by simpa using b.2.summable
      have hC0 : 0 ≤ C := hc.le.trans (hd_lo ⟨0, by omega⟩ |>.trans (hd_hi _))
      have hmul : Summable fun m : {n : ℕ // n ≠ 1} ↦
          ‖diagPerpLE d c C hc hd_lo hd_hi b m‖ := by
        simpa using (diagPerpLE d c C hc hd_lo hd_hi b).2.summable
      rw [← Summable.tsum_mul_left C hb]
      refine hmul.tsum_le_tsum (fun m ↦ ?_) (hb.mul_left C)
      change |d m * b m| ≤ C * |b m|
      rw [abs_mul, abs_of_pos (hc.trans_le (hd_lo m))]
      exact mul_le_mul (hd_hi m) le_rfl (abs_nonneg _) hC0)
    (fun b ↦ by
      rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      have h1 : (1 : ℝ≥0∞).toReal = 1 := by simp
      simp only [h1, one_div, inv_one, Real.rpow_one]
      have hb : Summable fun m : {n : ℕ // n ≠ 1} ↦ ‖b m‖ := by simpa using b.2.summable
      have hmul : Summable fun m : {n : ℕ // n ≠ 1} ↦
          ‖(diagPerpLE d c C hc hd_lo hd_hi).symm b m‖ := by
        simpa using ((diagPerpLE d c C hc hd_lo hd_hi).symm b).2.summable
      rw [← Summable.tsum_mul_left c⁻¹ hb]
      refine hmul.tsum_le_tsum (fun m ↦ ?_) (hb.mul_left c⁻¹)
      have hdm : 0 < d m := hc.trans_le (hd_lo m)
      change |(d m)⁻¹ * b m| ≤ c⁻¹ * |b m|
      rw [abs_mul, abs_of_pos (inv_pos.mpr hdm)]
      exact mul_le_mul ((inv_le_inv₀ hdm hc).mpr (hd_lo m)) le_rfl (abs_nonneg _)
        (inv_nonneg.mpr hc.le))

@[simp] theorem diagPerpCLE_apply (d : {n : ℕ // n ≠ 1} → ℝ) (c C : ℝ) (hc : 0 < c)
    (hd_lo : ∀ m, c ≤ d m) (hd_hi : ∀ m, d m ≤ C) (b : CosWienerPerp)
    (m : {n : ℕ // n ≠ 1}) :
    diagPerpCLE d c C hc hd_lo hd_hi b m = d m * b m := by
  change d m * b m = d m * b m
  rfl

/-! ### Continuous Bilinear Cosine Convolution Product -/

private noncomputable def wMulSingle (i j : ℕ) (x y : ℝ) : CosWiener :=
  if _ : i ≤ j then
    ((1 / 2 : ℝ) * x * y) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 (i + j) 1 +
      ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * i) * x * y) •
        lp.single (E := fun _ : ℕ ↦ ℝ) 1 (j - i) 1
  else
    ((1 / 2 : ℝ) * x * y) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 (i + j) 1 +
      ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * j) * x * y) •
        lp.single (E := fun _ : ℕ ↦ ℝ) 1 (i - j) 1

private lemma norm_wMulSingle_le (i j : ℕ) (x y : ℝ) :
    ‖wMulSingle i j x y‖ ≤ |x| * |y| := by
  have hn : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 (i + j) 1‖ = 1 := by
    rw [lp.norm_single (by norm_num)]; simp
  by_cases h : i ≤ j
  · have hn2 : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 (j - i) 1‖ = 1 := by
      rw [lp.norm_single (by norm_num)]; simp
    rw [wMulSingle, dite_eq_left h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hn, hn2, mul_one, mul_one]
    have hpow : |(1 / 2 : ℝ) ^ (2 * i)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    calc
      ‖(1 / 2 : ℝ) * x * y‖ + ‖(1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * i) * x * y‖
          = (1 / 2 : ℝ) * |x| * |y| + (1 / 2 : ℝ) * |(1 / 2 : ℝ) ^ (2 * i)| * |x| * |y| := by
            simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * |x| * |y| + (1 / 2 : ℝ) * 1 * |x| * |y| := by gcongr
      _ = |x| * |y| := by ring
  · have hn2 : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 (i - j) 1‖ = 1 := by
      rw [lp.norm_single (by norm_num)]; simp
    rw [wMulSingle, dite_eq_right h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hn, hn2, mul_one, mul_one]
    have hpow : |(1 / 2 : ℝ) ^ (2 * j)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    calc
      ‖(1 / 2 : ℝ) * x * y‖ + ‖(1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * j) * x * y‖
          = (1 / 2 : ℝ) * |x| * |y| + (1 / 2 : ℝ) * |(1 / 2 : ℝ) ^ (2 * j)| * |x| * |y| := by
            simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * |x| * |y| + (1 / 2 : ℝ) * 1 * |x| * |y| := by gcongr
      _ = |x| * |y| := by ring

private lemma evalCos_wMulSingle (i j : ℕ) (x y z : ℝ) :
    evalCos (wMulSingle i j x y) z =
      (x * (1 / 2 : ℝ) ^ i * Real.cos (i * z)) * (y * (1 / 2 : ℝ) ^ j * Real.cos (j * z)) := by
  have eval_single : ∀ k : ℕ, evalCos (lp.single (E := fun _ : ℕ ↦ ℝ) 1 k 1) z =
      (1 / 2 : ℝ) ^ k * Real.cos (k * z) := fun k ↦ by
    rw [evalCos_apply, tsum_eq_single k]
    · simp
    · intro n hn
      simp [hn]
  have eval_add : ∀ u v : CosWiener, evalCos (u + v) z = evalCos u z + evalCos v z := fun u v ↦ by
    simp only [evalCos_apply, lp.coeFn_add, Pi.add_apply, add_mul]
    exact (summable_cosWiener_term u z).tsum_add (summable_cosWiener_term v z)
  have eval_smul : ∀ (r : ℝ) (u : CosWiener), evalCos (r • u) z = r * evalCos u z := fun r u ↦ by
    simp only [evalCos_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hsm := (summable_cosWiener_term u z).tsum_const_smul r
    simp only [smul_eq_mul, mul_assoc] at hsm
    exact hsm
  by_cases h : i ≤ j
  · rw [wMulSingle, dite_eq_left h, eval_add, eval_smul, eval_smul, eval_single, eval_single]
    have hcos : Real.cos (i * z) * Real.cos (j * z) =
        (1 / 2 : ℝ) * (Real.cos ((i + j : ℕ) * z) + Real.cos ((j - i : ℕ) * z)) := by
      rw [Nat.cast_add, Nat.cast_sub h, add_mul, sub_mul, Real.cos_add, Real.cos_sub]
      ring
    have hpow :
        (1 / 2 : ℝ) ^ (2 * i) * (1 / 2 : ℝ) ^ (j - i) = (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j := by
      rw [← pow_add, ← pow_add, show 2 * i + (j - i) = i + j by omega]
    rw [pow_add]
    calc
      (1 / 2 : ℝ) * x * y * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j * Real.cos ((i + j : ℕ) * z)) +
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * i) * x * y *
          ((1 / 2 : ℝ) ^ (j - i) * Real.cos ((j - i : ℕ) * z))
          = x * y * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) *
              ((1 / 2 : ℝ) * (Real.cos ((i + j : ℕ) * z) + Real.cos ((j - i : ℕ) * z))) := by
            have heq : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * i) * x * y *
                ((1 / 2 : ℝ) ^ (j - i) * Real.cos ((j - i : ℕ) * z)) =
                x * y * ((1 / 2 : ℝ) ^ (2 * i) * (1 / 2 : ℝ) ^ (j - i)) *
                  ((1 / 2 : ℝ) * Real.cos ((j - i : ℕ) * z)) := by ring
            rw [heq, hpow]; ring
      _ = (x * (1 / 2 : ℝ) ^ i * Real.cos (i * z)) * (y * (1 / 2 : ℝ) ^ j * Real.cos (j * z)) := by
            rw [← hcos]; ring
  · have hij : j ≤ i := le_of_not_ge h
    rw [wMulSingle, dite_eq_right h, eval_add, eval_smul, eval_smul, eval_single, eval_single]
    have hcos : Real.cos (i * z) * Real.cos (j * z) =
        (1 / 2 : ℝ) * (Real.cos ((i + j : ℕ) * z) + Real.cos ((i - j : ℕ) * z)) := by
      rw [Nat.cast_add, Nat.cast_sub hij, add_mul, sub_mul, Real.cos_add, Real.cos_sub]
      ring
    have hpow :
        (1 / 2 : ℝ) ^ (2 * j) * (1 / 2 : ℝ) ^ (i - j) = (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j := by
      rw [← pow_add, ← pow_add, show 2 * j + (i - j) = i + j by omega]
    rw [pow_add]
    calc
      (1 / 2 : ℝ) * x * y * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j * Real.cos ((i + j : ℕ) * z)) +
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * j) * x * y *
          ((1 / 2 : ℝ) ^ (i - j) * Real.cos ((i - j : ℕ) * z))
          = x * y * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) *
              ((1 / 2 : ℝ) * (Real.cos ((i + j : ℕ) * z) + Real.cos ((i - j : ℕ) * z))) := by
            have heq : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * j) * x * y *
                ((1 / 2 : ℝ) ^ (i - j) * Real.cos ((i - j : ℕ) * z)) =
                x * y * ((1 / 2 : ℝ) ^ (2 * j) * (1 / 2 : ℝ) ^ (i - j)) *
                  ((1 / 2 : ℝ) * Real.cos ((i - j : ℕ) * z)) := by ring
            rw [heq, hpow]; ring
      _ = (x * (1 / 2 : ℝ) ^ i * Real.cos (i * z)) * (y * (1 / 2 : ℝ) ^ j * Real.cos (j * z)) := by
            rw [← hcos]; ring

private lemma wMulSingle_add_left (i j : ℕ) (x₁ x₂ y : ℝ) :
    wMulSingle i j (x₁ + x₂) y = wMulSingle i j x₁ y + wMulSingle i j x₂ y := by
  by_cases h : i ≤ j
  · simp only [wMulSingle, dite_eq_left h]
    rw [add_add_add_comm, ← add_smul, ← add_smul]
    congr 2 <;> ring
  · simp only [wMulSingle, dite_eq_right h]
    rw [add_add_add_comm, ← add_smul, ← add_smul]
    congr 2 <;> ring

private lemma wMulSingle_add_right (i j : ℕ) (x y₁ y₂ : ℝ) :
    wMulSingle i j x (y₁ + y₂) = wMulSingle i j x y₁ + wMulSingle i j x y₂ := by
  by_cases h : i ≤ j
  · simp only [wMulSingle, dite_eq_left h]
    rw [add_add_add_comm, ← add_smul, ← add_smul]
    congr 2 <;> ring
  · simp only [wMulSingle, dite_eq_right h]
    rw [add_add_add_comm, ← add_smul, ← add_smul]
    congr 2 <;> ring

private lemma wMulSingle_smul_left (i j : ℕ) (c x y : ℝ) :
    wMulSingle i j (c * x) y = c • wMulSingle i j x y := by
  by_cases h : i ≤ j
  · simp only [wMulSingle, dite_eq_left h, smul_add, smul_smul]
    congr 2 <;> ring
  · simp only [wMulSingle, dite_eq_right h, smul_add, smul_smul]
    congr 2 <;> ring

private lemma wMulSingle_smul_right (i j : ℕ) (c x y : ℝ) :
    wMulSingle i j x (c * y) = c • wMulSingle i j x y := by
  by_cases h : i ≤ j
  · simp only [wMulSingle, dite_eq_left h, smul_add, smul_smul]
    congr 2 <;> ring
  · simp only [wMulSingle, dite_eq_right h, smul_add, smul_smul]
    congr 2 <;> ring

private lemma summable_wMulSingle_prod (a b : CosWiener) :
    Summable fun p : ℕ × ℕ ↦ ‖wMulSingle p.1 p.2 (a p.1) (b p.2)‖ := by
  have ha : Summable fun i : ℕ ↦ |a i| := by simpa using a.2.summable
  have hb : Summable fun j : ℕ ↦ |b j| := by simpa using b.2.summable
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ norm_wMulSingle_le p.1 p.2 _ _) ?_
  exact ha.mul_of_nonneg hb (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)

private noncomputable def wMulLM : CosWiener →ₗ[ℝ] CosWiener →ₗ[ℝ] CosWiener where
  toFun := fun a ↦
    { toFun := fun b ↦ ∑' p : ℕ × ℕ, wMulSingle p.1 p.2 (a p.1) (b p.2)
      map_add' := fun b₁ b₂ ↦ by
        have h1 : Summable fun p : ℕ × ℕ ↦ wMulSingle p.1 p.2 (a p.1) (b₁ p.2) :=
          (summable_wMulSingle_prod a b₁).of_norm
        have h2 : Summable fun p : ℕ × ℕ ↦ wMulSingle p.1 p.2 (a p.1) (b₂ p.2) :=
          (summable_wMulSingle_prod a b₂).of_norm
        rw [← h1.tsum_add h2]
        refine tsum_congr fun p ↦ ?_
        exact wMulSingle_add_right p.1 p.2 (a p.1) (b₁ p.2) (b₂ p.2)
      map_smul' := fun c b ↦ by
        have h : Summable fun p : ℕ × ℕ ↦ wMulSingle p.1 p.2 (a p.1) (b p.2) :=
          (summable_wMulSingle_prod a b).of_norm
        rw [RingHom.id_apply, ← h.tsum_const_smul c]
        refine tsum_congr fun p ↦ ?_
        exact wMulSingle_smul_right p.1 p.2 c (a p.1) (b p.2) }
  map_add' := fun a₁ a₂ ↦ by
    ext b n
    have h1 : Summable fun p : ℕ × ℕ ↦ wMulSingle p.1 p.2 (a₁ p.1) (b p.2) :=
      (summable_wMulSingle_prod a₁ b).of_norm
    have h2 : Summable fun p : ℕ × ℕ ↦ wMulSingle p.1 p.2 (a₂ p.1) (b p.2) :=
      (summable_wMulSingle_prod a₂ b).of_norm
    change (∑' p : ℕ × ℕ, wMulSingle p.1 p.2 (a₁ p.1 + a₂ p.1) (b p.2)) n =
      ((∑' p : ℕ × ℕ, wMulSingle p.1 p.2 (a₁ p.1) (b p.2)) +
        (∑' p : ℕ × ℕ, wMulSingle p.1 p.2 (a₂ p.1) (b p.2))) n
    rw [show (fun p : ℕ × ℕ ↦ wMulSingle p.1 p.2 (a₁ p.1 + a₂ p.1) (b p.2)) =
        fun p : ℕ × ℕ ↦ wMulSingle p.1 p.2 (a₁ p.1) (b p.2) +
          wMulSingle p.1 p.2 (a₂ p.1) (b p.2) from
        funext fun p ↦ wMulSingle_add_left p.1 p.2 _ _ _,
      h1.tsum_add h2]
  map_smul' := fun c a ↦ by
    ext b n
    have h : Summable fun p : ℕ × ℕ ↦ wMulSingle p.1 p.2 (a p.1) (b p.2) :=
      (summable_wMulSingle_prod a b).of_norm
    change (∑' p : ℕ × ℕ, wMulSingle p.1 p.2 (c * a p.1) (b p.2)) n =
      (c • ∑' p : ℕ × ℕ, wMulSingle p.1 p.2 (a p.1) (b p.2)) n
    rw [show (fun p : ℕ × ℕ ↦ wMulSingle p.1 p.2 (c * a p.1) (b p.2)) =
        fun p : ℕ × ℕ ↦ c • wMulSingle p.1 p.2 (a p.1) (b p.2) from
        funext fun p ↦ wMulSingle_smul_left p.1 p.2 _ _ _,
      h.tsum_const_smul c]

/-- Continuous bilinear multiplication on `CosWiener` with `‖wMul a b‖ ≤ ‖a‖ * ‖b‖`. -/
noncomputable def wMul : CosWiener →L[ℝ] CosWiener →L[ℝ] CosWiener :=
  LinearMap.mkContinuous₂ wMulLM 1 fun a b ↦ by
    rw [one_mul]
    have ha : Summable fun i : ℕ ↦ |a i| := by simpa using a.2.summable
    have hb : Summable fun j : ℕ ↦ |b j| := by simpa using b.2.summable
    have hprod := summable_wMulSingle_prod a b
    have hmul : Summable fun p : ℕ × ℕ ↦ |a p.1| * |b p.2| :=
      ha.mul_of_nonneg hb (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    calc
      ‖wMulLM a b‖
          = ‖∑' p : ℕ × ℕ, wMulSingle p.1 p.2 (a p.1) (b p.2)‖ := rfl
      _ ≤ ∑' p : ℕ × ℕ, ‖wMulSingle p.1 p.2 (a p.1) (b p.2)‖ :=
            norm_tsum_le_tsum_norm hprod
      _ ≤ ∑' p : ℕ × ℕ, |a p.1| * |b p.2| :=
            hprod.tsum_le_tsum (fun p ↦ norm_wMulSingle_le p.1 p.2 _ _) hmul
      _ = (∑' i : ℕ, |a i|) * (∑' j : ℕ, |b j|) := by
            have han : Summable fun i : ℕ ↦ ‖|a i|‖ := ha.norm
            have hbn : Summable fun j : ℕ ↦ ‖|b j|‖ := hb.norm
            exact (tsum_mul_tsum_of_summable_norm han hbn).symm
      _ = ‖a‖ * ‖b‖ := by
            rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
            simp

private noncomputable def evalCosLM (z : ℝ) : CosWiener →ₗ[ℝ] ℝ where
  toFun := fun a ↦ evalCos a z
  map_add' := fun a b ↦ by
    simp only [evalCos_apply, lp.coeFn_add, Pi.add_apply, add_mul]
    exact (summable_cosWiener_term a z).tsum_add (summable_cosWiener_term b z)
  map_smul' := fun c a ↦ by
    simp only [evalCos_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hsm := (summable_cosWiener_term a z).tsum_const_smul c
    simp only [smul_eq_mul, mul_assoc] at hsm
    exact hsm

/-- Evaluation at phase `z : ℝ` as a continuous linear map `CosWiener →L[ℝ] ℝ`. -/
noncomputable def evalCosCLM (z : ℝ) : CosWiener →L[ℝ] ℝ :=
  LinearMap.mkContinuous (evalCosLM z) 1 fun a ↦ by
    rw [one_mul]
    change |evalCos a z| ≤ ‖a‖
    rw [evalCos_apply]
    calc
      |∑' n : ℕ, a n * (1 / 2 : ℝ) ^ n * Real.cos (n * z)|
          ≤ ∑' n : ℕ, ‖a n * (1 / 2 : ℝ) ^ n * Real.cos (n * z)‖ :=
            norm_tsum_le_tsum_norm (summable_cosWiener_term a z).norm
      _ ≤ ∑' n : ℕ, ‖a n‖ := by
            refine (summable_cosWiener_term a z).norm.tsum_le_tsum (fun n ↦ ?_)
              (by simpa using a.2.summable)
            have hhalf : |(1 / 2 : ℝ) ^ n| ≤ 1 := by
              rw [abs_of_nonneg (by positivity)]
              exact pow_le_one₀ (by norm_num) (by norm_num)
            calc
              ‖a n * (1 / 2 : ℝ) ^ n * Real.cos (n * z)‖
                  = |a n| * |(1 / 2 : ℝ) ^ n| * |Real.cos (n * z)| := by
                    simp only [Real.norm_eq_abs, abs_mul]
              _ ≤ |a n| * 1 * 1 := by gcongr; exact Real.abs_cos_le_one _
              _ = ‖a n‖ := by simp
      _ = ‖a‖ := by
            rw [lp.norm_eq_tsum_rpow (by norm_num)]
            simp

@[simp] theorem evalCosCLM_apply (z : ℝ) (a : CosWiener) : evalCosCLM z a = evalCos a z := by
  change evalCos a z = evalCos a z
  rfl

/-- `evalCos (wMul a b) z = evalCos a z * evalCos b z` for all `a b : CosWiener` and `z : ℝ`. -/
theorem evalCos_wMul (a b : CosWiener) (z : ℝ) :
    evalCos (wMul a b) z = evalCos a z * evalCos b z := by
  have hsum : Summable fun p : ℕ × ℕ ↦ wMulSingle p.1 p.2 (a p.1) (b p.2) :=
    (summable_wMulSingle_prod a b).of_norm
  have hw : wMul a b = ∑' p : ℕ × ℕ, wMulSingle p.1 p.2 (a p.1) (b p.2) := rfl
  rw [← evalCosCLM_apply z (wMul a b), hw, (evalCosCLM z).map_tsum hsum]
  have hterm : (fun p : ℕ × ℕ ↦ evalCosCLM z (wMulSingle p.1 p.2 (a p.1) (b p.2))) =
      fun p : ℕ × ℕ ↦ (a p.1 * (1 / 2 : ℝ) ^ p.1 * Real.cos (p.1 * z)) *
        (b p.2 * (1 / 2 : ℝ) ^ p.2 * Real.cos (p.2 * z)) :=
    funext fun p ↦ (evalCosCLM_apply z _).trans (evalCos_wMulSingle p.1 p.2 (a p.1) (b p.2) z)
  rw [hterm, evalCos_apply, evalCos_apply]
  exact (tsum_mul_tsum_of_summable_norm (summable_cosWiener_term a z).norm
    (summable_cosWiener_term b z).norm).symm

/-- Standard basis element `e_n = lp.single 1 n 1` in `CosWiener`. -/
noncomputable def basisCos (n : ℕ) : CosWiener :=
  lp.single 1 n 1

theorem basisCos_def (n : ℕ) : basisCos n = lp.single 1 n 1 := by
  change lp.single 1 n 1 = lp.single 1 n 1
  rfl

@[simp] theorem basisCos_apply (n m : ℕ) : basisCos n m = if m = n then 1 else 0 := by
  rw [basisCos_def, lp.single_apply, Pi.single_apply]

theorem evalCos_basisCos (n : ℕ) (z : ℝ) :
    evalCos (basisCos n) z = (1 / 2 : ℝ) ^ n * Real.cos (n * z) := by
  rw [evalCos_apply, tsum_eq_single n]
  · simp
  · intro m hm
    rw [basisCos_apply, ite_eq_right (fun h ↦ absurd h hm), zero_mul, zero_mul]

theorem evalCos_zero (z : ℝ) : evalCos 0 z = 0 := by
  simp [evalCos_apply]

theorem evalCos_add (a b : CosWiener) (z : ℝ) :
    evalCos (a + b) z = evalCos a z + evalCos b z :=
  (evalCosCLM z).map_add a b

theorem evalCos_sub (a b : CosWiener) (z : ℝ) :
    evalCos (a - b) z = evalCos a z - evalCos b z :=
  (evalCosCLM z).map_sub a b

theorem evalCos_smul (c : ℝ) (a : CosWiener) (z : ℝ) :
    evalCos (c • a) z = c * evalCos a z :=
  (evalCosCLM z).map_smul c a

/-- `evalCos a` is `2π`-periodic in `z`. -/
theorem evalCos_periodic (a : CosWiener) : Function.Periodic (evalCos a) (2 * Real.pi) := by
  intro z
  simp only [evalCos_apply]
  congr 1
  ext n
  have hcos : Real.cos ((n : ℝ) * (z + 2 * Real.pi)) = Real.cos ((n : ℝ) * z) := by
    rw [mul_add]
    exact Real.cos_add_nat_mul_two_pi ((n : ℝ) * z) n
  rw [hcos]

/-! ### Smoothness of `(k, z) ↦ evalCos (γ k) z` on `I ×ˢ Set.univ` -/

private lemma norm_iteratedFDeriv_cos_mul_le (n m : ℕ) (z : ℝ) :
    ‖iteratedFDeriv ℝ m (fun y : ℝ ↦ Real.cos (n * y)) z‖ ≤ (n : ℝ) ^ m := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have hf := congrFun (iteratedDeriv_comp_const_mul (n := m) Real.contDiff_cos (n : ℝ)) z
  rw [show (fun x ↦ Real.cos ((n : ℝ) * x)) = fun y : ℝ ↦ Real.cos (n * y) from rfl] at hf
  calc
    |iteratedDeriv m (fun y : ℝ ↦ Real.cos (n * y)) z|
        = |(n : ℝ) ^ m * iteratedDeriv m Real.cos (n * z)| := by rw [hf]
    _ = |(n : ℝ) ^ m| * |iteratedDeriv m Real.cos (n * z)| := abs_mul _ _
    _ = (n : ℝ) ^ m * |iteratedDeriv m Real.cos (n * z)| := by
          rw [abs_of_nonneg (by positivity)]
    _ ≤ (n : ℝ) ^ m * 1 := by
          gcongr
          exact Real.abs_iteratedDeriv_cos_le_one m _
    _ = (n : ℝ) ^ m := mul_one _

private lemma norm_iteratedFDeriv_evalCos_term_le {γ : ℝ → CosWiener}
    (hγ : ContDiff ℝ ∞ γ) (m : ℕ) (C : ℕ → ℝ) (hC0 : ∀ j, 0 ≤ C j)
    (hγ_bd : ∀ j ≤ m, ∀ k : ℝ, ‖iteratedFDeriv ℝ j γ k‖ ≤ C j)
    (n : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ m
        (fun q : ℝ × ℝ ↦ γ q.1 n * (1 / 2 : ℝ) ^ n * Real.cos (n * q.2)) p‖ ≤
      (1 / 2 : ℝ) ^ n *
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C i * (n : ℝ) ^ (m - i) := by
  let f : ℝ × ℝ → ℝ := fun q ↦ (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n) (γ q.1)
  let g : ℝ × ℝ → ℝ := fun q ↦ Real.cos (n * q.2)
  have hf_cd : ContDiff ℝ ∞ f :=
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n).contDiff.comp (hγ.comp contDiff_fst)
  have hg_cd : ContDiff ℝ ∞ g := Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  have heq : (fun q : ℝ × ℝ ↦ γ q.1 n * (1 / 2 : ℝ) ^ n * Real.cos (n * q.2)) =
      (1 / 2 : ℝ) ^ n • fun q ↦ f q * g q := funext fun q ↦ by
    change γ q.1 n * (1 / 2 : ℝ) ^ n * Real.cos (n * q.2) =
      (1 / 2 : ℝ) ^ n * ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n) (γ q.1) * Real.cos (n * q.2))
    have hev : (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n) (γ q.1) = γ q.1 n := rfl
    rw [hev]; ring
  rw [heq]
  have hfg_cd : ContDiffAt ℝ m (fun q ↦ f q * g q) p :=
    ((hf_cd.mul hg_cd).of_le (by simp)).contDiffAt
  have hsmul := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := (1 / 2 : ℝ) ^ n) hfg_cd
  rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hm_inf : (m : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by simp
  refine (norm_iteratedFDeriv_mul_le (hf_cd.of_le hm_inf) (hg_cd.of_le hm_inf) p le_rfl).trans ?_
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hCi0 : 0 ≤ (m.choose i : ℝ) * C i := mul_nonneg (Nat.cast_nonneg _) (hC0 i)
  have hf_bd : ‖iteratedFDeriv ℝ i f p‖ ≤ C i := by
    let eₙ := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n
    have heₙ : ‖eₙ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
      rw [one_mul]
      exact lp.norm_apply_le_norm one_ne_zero a n
    have hcomp1 : f = (eₙ ∘ γ) ∘ (ContinuousLinearMap.fst ℝ ℝ ℝ) := rfl
    rw [hcomp1, ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (eₙ.contDiff.comp hγ) p (by simp)]
    have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
      rw [one_mul]
      exact le_max_left _ _
    have hprod_fst : ∏ _ : Fin i, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hfst)
    calc
      ‖(iteratedFDeriv ℝ i (eₙ ∘ γ) p.1).compContinuousLinearMap
          (fun _ : Fin i ↦ ContinuousLinearMap.fst ℝ ℝ ℝ)‖
          ≤ ‖iteratedFDeriv ℝ i (eₙ ∘ γ) p.1‖ *
              ∏ _ : Fin i, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ (‖eₙ‖ * ‖iteratedFDeriv ℝ i γ p.1‖) * 1 := by
            refine mul_le_mul (eₙ.norm_iteratedFDeriv_comp_left hγ.contDiffAt (by simp))
              hprod_fst (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      _ ≤ (1 * C i) * 1 := by
            gcongr
            exact hγ_bd i him p.1
      _ = C i := by ring
  have hg_bd : ‖iteratedFDeriv ℝ (m - i) g p‖ ≤ (n : ℝ) ^ (m - i) := by
    let h₀ : ℝ → ℝ := fun y ↦ Real.cos (n * y)
    have hh₀ : ContDiff ℝ ∞ h₀ := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have hg_eq : g = h₀ ∘ (ContinuousLinearMap.snd ℝ ℝ ℝ) := rfl
    rw [hg_eq, ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.snd ℝ ℝ ℝ)
      hh₀ p (by simp)]
    have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
      rw [one_mul]
      exact le_max_right _ _
    have hprod_snd : ∏ _ : Fin (m - i), ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hsnd)
    calc
      ‖(iteratedFDeriv ℝ (m - i) h₀ p.2).compContinuousLinearMap
          (fun _ : Fin (m - i) ↦ ContinuousLinearMap.snd ℝ ℝ ℝ)‖
          ≤ ‖iteratedFDeriv ℝ (m - i) h₀ p.2‖ *
              ∏ _ : Fin (m - i), ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ (n : ℝ) ^ (m - i) * 1 := by
            refine mul_le_mul (norm_iteratedFDeriv_cos_mul_le n (m - i) p.2)
              hprod_snd (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      _ = (n : ℝ) ^ (m - i) := mul_one _
  calc
    (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f p‖ * ‖iteratedFDeriv ℝ (m - i) g p‖
        ≤ (m.choose i : ℝ) * C i * (n : ℝ) ^ (m - i) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf_bd (Nat.cast_nonneg _))
            hg_bd (norm_nonneg _) hCi0

private lemma contDiffAt_evalCos_term_of_contDiff {γ : ℝ → CosWiener}
    (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ γ p.1) (n : ℕ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ ↦
      γ p.1 n * (1 / 2 : ℝ) ^ n * Real.cos (n * p.2) := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n) (γ p.1) :=
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n).contDiff.comp hγ
  exact (hc.mul contDiff_const).mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))

/-- Smoothness of `(k, z) ↦ evalCos (γ k) z` on `I ×ˢ Set.univ` whenever `γ` is smooth on open
`I`, established by cutoff with a `ContDiffBump` and `contDiff_tsum`. -/
theorem contDiffOn_evalCos_comp {I : Set ℝ} (hI : IsOpen I) {γ : ℝ → CosWiener}
    (hγ : ContDiffOn ℝ ∞ γ I) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ evalCos (γ p.1) p.2) (I ×ˢ Set.univ) := by
  intro p hp
  rcases p with ⟨k₀, z₀⟩
  rcases hp with ⟨hk₀, _⟩
  refine ContDiffAt.contDiffWithinAt ?_
  have hI_nhds : I ∈ 𝓝 k₀ := hI.mem_nhds hk₀
  obtain ⟨r, hr0, hball⟩ := Metric.mem_nhds_iff.mp hI_nhds
  let χ : ContDiffBump k₀ := ⟨r / 3, r / 2, by positivity, by linarith⟩
  have hχcd : ContDiff ℝ ∞ (fun k : ℝ ↦ χ k) := χ.contDiff
  let gammaCut : ℝ → CosWiener := fun k ↦ χ k • γ k
  have hgammaCut_cd : ContDiff ℝ ∞ gammaCut := by
    rw [contDiff_iff_contDiffAt]
    intro k
    by_cases hk : k ∈ Metric.ball k₀ (2 * r / 3)
    · have hk_dist : dist k k₀ < r := by
        rw [Metric.mem_ball] at hk
        linarith
      have hkI : k ∈ I := hball hk_dist
      exact hχcd.contDiffAt.smul (hγ.contDiffAt (hI.mem_nhds hkI))
    · have hev : gammaCut =ᶠ[𝓝 k] 0 := by
        have hopen : IsOpen (Metric.closedBall k₀ (r / 2))ᶜ :=
          Metric.isClosed_closedBall.isOpen_compl
        have hkmem : k ∈ (Metric.closedBall k₀ (r / 2))ᶜ := by
          rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le]
          rw [Metric.mem_ball, not_lt] at hk
          linarith
        filter_upwards [hopen.mem_nhds hkmem] with y hy
        rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hy
        simp [gammaCut, χ.zero_of_le_dist hy.le]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hev_eq : (fun p : ℝ × ℝ ↦ evalCos (γ p.1) p.2) =ᶠ[𝓝 (k₀, z₀)]
      fun p : ℝ × ℝ ↦ evalCos (gammaCut p.1) p.2 := by
    have hopen : IsOpen (Metric.ball k₀ (r / 3) ×ˢ (Set.univ : Set ℝ)) :=
      Metric.isOpen_ball.prod isOpen_univ
    filter_upwards [hopen.mem_nhds ⟨Metric.mem_ball_self (by positivity), Set.mem_univ z₀⟩]
      with q hq
    have h1 : χ q.1 = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hq.1)
    simp [gammaCut, h1]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev_eq
  refine ContDiff.contDiffAt ?_
  have hsupp : HasCompactSupport gammaCut :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall k₀ (r / 2)) fun k hk ↦ by
      by_contra hkK
      rw [Metric.mem_closedBall, not_le] at hkK
      apply hk
      simp [gammaCut, χ.zero_of_le_dist hkK.le]
  have hbound : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, ‖iteratedFDeriv ℝ m gammaCut k‖ ≤ C :=
    fun m ↦ by
      obtain ⟨C, hC0, hCbd⟩ := hsupp.exists_bound_iteratedFDeriv hgammaCut_cd m
      exact ⟨C, hC0, fun k ↦ hCbd m le_rfl k⟩
  choose C hC0 hCbd using hbound
  let v : ℕ → ℕ → ℝ := fun m n ↦
    (1 / 2 : ℝ) ^ n * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C i * (n : ℝ) ^ (m - i)
  have htsum : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ ↦
      ∑' n : ℕ, gammaCut p.1 n * (1 / 2 : ℝ) ^ n * Real.cos (n * p.2) := by
    refine contDiff_tsum (v := v) (N := (⊤ : ℕ∞))
      (fun n ↦ contDiffAt_evalCos_term_of_contDiff (hgammaCut_cd.comp contDiff_fst) n)
      (fun m _ ↦ ?_) (fun m n p _ ↦ ?_)
    · simp only [v, Finset.mul_sum]
      refine summable_sum fun i _ ↦ ?_
      have hsum : Summable fun n : ℕ ↦ (n : ℝ) ^ (m - i) * (1 / 2 : ℝ) ^ n :=
        summable_pow_mul_geometric_of_norm_lt_one (m - i) (by norm_num)
      have heq : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * ((m.choose i : ℝ) * C i * (n : ℝ) ^ (m - i))) =
          fun n : ℕ ↦ ((m.choose i : ℝ) * C i) * ((n : ℝ) ^ (m - i) * (1 / 2 : ℝ) ^ n) :=
        funext fun n ↦ by ring
      rw [heq]
      exact hsum.mul_left _
    · exact norm_iteratedFDeriv_evalCos_term_le hgammaCut_cd m C hC0 (fun j _ ↦ hCbd j) n p
  exact htsum.of_le (by simp)

end CosineWienerSpace

end Papers.arxiv_2602_05680
