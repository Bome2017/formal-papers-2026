/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Dittrich, Oliver Potocki, Philipp
   Grohs, "The Information-Theoretic Benefit of Shared Representations under Orthogonality
   Constraints", arXiv:2606.16028 (v1), https://arxiv.org/abs/2606.16028v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Papers.arxiv_2606_16028.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Positivity

/-!
# Rademacher–Haar Wavelet Series and Sawtooth–Walsh Functions

Defines the Rademacher–Haar wavelet family `\mathcal{G}`, its truncations `\mathcal{G}_L`,
and the Sawtooth–Walsh readout functions `(f_0, ..., f_{M-1})` and orthogonal target class
`\mathcal{F}` from `arXiv:2606.16028v1`.

## Main declarations

* `Papers.arxiv_2606_16028.haarMother`, `Papers.arxiv_2606_16028.haarChild`: mother and child
  Haar wavelets on `[0, 1)`.
* `Papers.arxiv_2606_16028.SignSeq`, `Papers.arxiv_2606_16028.signVal`: Rademacher parameter
  space `\mathfrak{B}`.
* `Papers.arxiv_2606_16028.waveletLevel`, `Papers.arxiv_2606_16028.waveletPartial`,
  `Papers.arxiv_2606_16028.waveletSeries`: level terms, partial sums `g_{N-1}`, and infinite
  wavelet series `g(·; b)`.
* `Papers.arxiv_2606_16028.radHaarLp`, `Papers.arxiv_2606_16028.radHaarPartialLp`,
  `Papers.arxiv_2606_16028.radHaarClass`, `Papers.arxiv_2606_16028.radHaarPartialClass`:
  `L^∞([0, 1])` realizations `\mathcal{G}` and `\mathcal{G}_{N-1}`.
* `Papers.arxiv_2606_16028.psiZero`, `Papers.arxiv_2606_16028.sawtoothFactor`,
  `Papers.arxiv_2606_16028.walshUnit`, `Papers.arxiv_2606_16028.walshStretched`,
  `Papers.arxiv_2606_16028.sawtoothWalsh`, `Papers.arxiv_2606_16028.targetLevel`,
  `Papers.arxiv_2606_16028.orthTargetElem`, `Papers.arxiv_2606_16028.orthTargetClass`:
  Sawtooth–Walsh functions and orthogonal target class `\mathcal{F}`.

## Source correspondence

* `main.tex` (Section 3, lines 378–452): Rademacher–Haar
  wavelet series and Sawtooth–Walsh functions.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_16028

open MeasureTheory Set

/-! ### 1. Rademacher–Haar Wavelet Series (`\mathcal{G}` and `\mathcal{G}_L`) -/

/-- Mother Haar wavelet `φ = χ_{[0, 1/2)} - χ_{[1/2, 1)}`. -/
noncomputable def haarMother (x : ℝ) : ℝ :=
  if x ∈ Set.Ico (0 : ℝ) (1 / 2) then 1
  else if x ∈ Set.Ico (1 / 2 : ℝ) 1 then -1
  else 0

lemma haarMother_def (x : ℝ) :
    haarMother x =
      if x ∈ Set.Ico (0 : ℝ) (1 / 2) then 1
      else if x ∈ Set.Ico (1 / 2 : ℝ) 1 then -1
      else 0 := by
  rw [haarMother]

lemma abs_haarMother_le_one (x : ℝ) : |haarMother x| ≤ 1 := by
  rw [haarMother_def]
  split_ifs <;> norm_num

lemma haarMother_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Set.Ico (0 : ℝ) 1) : haarMother x = 0 := by
  rw [haarMother_def]
  have h1 : x ∉ Set.Ico (0 : ℝ) (1 / 2) := fun h ↦ hx ⟨h.1, h.2.trans (by norm_num)⟩
  have h2 : x ∉ Set.Ico (1 / 2 : ℝ) 1 := fun h ↦ hx ⟨(by linarith [h.1] : 0 ≤ x), h.2⟩
  simp only [h1, h2, ↓reduceIte]

lemma measurable_haarMother : Measurable haarMother := by
  unfold haarMother
  exact Measurable.ite measurableSet_Ico measurable_const
    (Measurable.ite measurableSet_Ico measurable_const measurable_const)

/-- Child Haar wavelet `φ_i^{(k)}(x) = 2^{-k-1} φ(2^k x - i)`. -/
noncomputable def haarChild (k i : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (-((k : ℤ) + 1)) * haarMother ((2 : ℝ) ^ k * x - i)

lemma haarChild_def (k i : ℕ) (x : ℝ) :
    haarChild k i x = (2 : ℝ) ^ (-((k : ℤ) + 1)) * haarMother ((2 : ℝ) ^ k * x - i) := by
  rw [haarChild]

lemma mem_Ico_shift_iff {k i : ℕ} {x : ℝ} :
    (2 : ℝ) ^ k * x - i ∈ Set.Ico (0 : ℝ) 1 ↔ x ∈ dyadicU k i := by
  rw [mem_dyadicU, mem_Ico]
  have hpow : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [hpow]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [← div_eq_mul_inv, div_le_iff₀ hpos]; linarith
    · rw [← div_eq_mul_inv, lt_div_iff₀ hpos]; linarith
  · rintro ⟨h1, h2⟩
    constructor
    · rw [← div_eq_mul_inv, div_le_iff₀ hpos] at h1; linarith
    · rw [← div_eq_mul_inv, lt_div_iff₀ hpos] at h2; linarith

lemma haarChild_eq_zero_of_notMem {k i : ℕ} {x : ℝ} (hx : x ∉ dyadicU k i) :
    haarChild k i x = 0 := by
  rw [haarChild_def, haarMother_eq_zero_of_notMem (mt mem_Ico_shift_iff.mp hx), mul_zero]

lemma haarChild_on_left {k i : ℕ} {x : ℝ} (hx : x ∈ dyadicU (k + 1) (2 * i)) :
    haarChild k i x = (2 : ℝ) ^ (-((k : ℤ) + 1)) := by
  rw [mem_dyadicU] at hx
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpow : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = ((2 : ℝ) ^ k * 2)⁻¹ := by
    push_cast; rw [zpow_neg, zpow_add₀ (by norm_num), zpow_natCast, zpow_one]
  rw [hpow] at hx
  have hmem : (2 : ℝ) ^ k * x - i ∈ Set.Ico (0 : ℝ) (1 / 2) := by
    constructor
    · have h1 : ((2 * i : ℕ) : ℝ) * ((2 : ℝ) ^ k * 2)⁻¹ ≤ x := hx.1
      push_cast at h1
      have : (i : ℝ) ≤ (2 : ℝ) ^ k * x := by
        calc (i : ℝ) = ((2 * (i : ℝ)) * ((2 : ℝ) ^ k * 2)⁻¹) * (2 : ℝ) ^ k := by
              field_simp
          _ ≤ x * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right h1 hpos.le
          _ = (2 : ℝ) ^ k * x := mul_comm _ _
      linarith
    · have h2 : x < (((2 * i : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ k * 2)⁻¹ := hx.2
      push_cast at h2
      have : (2 : ℝ) ^ k * x < (i : ℝ) + 1 / 2 := by
        calc (2 : ℝ) ^ k * x = x * (2 : ℝ) ^ k := mul_comm _ _
          _ < ((2 * (i : ℝ) + 1) * ((2 : ℝ) ^ k * 2)⁻¹) * (2 : ℝ) ^ k :=
              mul_lt_mul_of_pos_right h2 hpos
          _ = (i : ℝ) + 1 / 2 := by field_simp
      linarith
  rw [haarChild_def, haarMother_def]
  simp only [hmem, ↓reduceIte, mul_one]

lemma haarChild_on_right {k i : ℕ} {x : ℝ} (hx : x ∈ dyadicU (k + 1) (2 * i + 1)) :
    haarChild k i x = -((2 : ℝ) ^ (-((k : ℤ) + 1))) := by
  rw [mem_dyadicU] at hx
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpow : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = ((2 : ℝ) ^ k * 2)⁻¹ := by
    push_cast; rw [zpow_neg, zpow_add₀ (by norm_num), zpow_natCast, zpow_one]
  rw [hpow] at hx
  have hmem : (2 : ℝ) ^ k * x - i ∈ Set.Ico (1 / 2 : ℝ) 1 := by
    constructor
    · have h1 : (((2 * i + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ k * 2)⁻¹ ≤ x := hx.1
      push_cast at h1
      have : (i : ℝ) + 1 / 2 ≤ (2 : ℝ) ^ k * x := by
        calc (i : ℝ) + 1 / 2 = ((2 * (i : ℝ) + 1) * ((2 : ℝ) ^ k * 2)⁻¹) * (2 : ℝ) ^ k := by
              field_simp
          _ ≤ x * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right h1 hpos.le
          _ = (2 : ℝ) ^ k * x := mul_comm _ _
      linarith
    · have h2 : x < (((2 * i + 1 : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ k * 2)⁻¹ := hx.2
      push_cast at h2
      have : (2 : ℝ) ^ k * x < (i : ℝ) + 1 := by
        calc (2 : ℝ) ^ k * x = x * (2 : ℝ) ^ k := mul_comm _ _
          _ < ((2 * (i : ℝ) + 1 + 1) * ((2 : ℝ) ^ k * 2)⁻¹) * (2 : ℝ) ^ k :=
              mul_lt_mul_of_pos_right h2 hpos
          _ = (i : ℝ) + 1 := by field_simp; ring
      linarith
  have hnot : (2 : ℝ) ^ k * x - i ∉ Set.Ico (0 : ℝ) (1 / 2) := fun h ↦ by linarith [hmem.1, h.2]
  rw [haarChild_def, haarMother_def]
  simp only [hnot, hmem, ↓reduceIte, mul_neg_one]

lemma measurable_haarChild (k i : ℕ) : Measurable (haarChild k i) := by
  unfold haarChild
  exact measurable_const.mul
    (measurable_haarMother.comp ((measurable_const.mul measurable_id).sub measurable_const))

/-- Parameter space `\mathfrak{B} = \prod_{l=0}^\infty \{\pm 1\}^{2^l}` represented via `Bool`. -/
abbrev SignSeq : Type := (l : ℕ) → Fin (2 ^ l) → Bool

/-- Sign value `1` for `true` and `-1` for `false`. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma signVal_true : signVal true = 1 := by rw [signVal]; rfl
@[simp] lemma signVal_false : signVal false = -1 := by rw [signVal]; rfl
@[simp] lemma abs_signVal (b : Bool) : |signVal b| = 1 := by cases b <;> simp
@[simp] lemma signVal_sq (b : Bool) : signVal b ^ 2 = 1 := by cases b <;> simp

/-- Level-`k` component `h_k(x; b) = \sum_{m=0}^{2^k-1} b_m^{(k)} φ_m^{(k)}(x)`. -/
noncomputable def waveletLevel (k : ℕ) (b : SignSeq) (x : ℝ) : ℝ :=
  ∑ m : Fin (2 ^ k), signVal (b k m) * haarChild k m.val x

lemma waveletLevel_def (k : ℕ) (b : SignSeq) (x : ℝ) :
    waveletLevel k b x = ∑ m : Fin (2 ^ k), signVal (b k m) * haarChild k m.val x := by
  rw [waveletLevel]

lemma abs_waveletLevel_le (k : ℕ) (b : SignSeq) (x : ℝ) :
    |waveletLevel k b x| ≤ (2 : ℝ) ^ (-((k : ℤ) + 1)) := by
  by_cases hx : ∃ m : Fin (2 ^ k), x ∈ dyadicU k m.val
  · rcases hx with ⟨m₀, hm₀⟩
    have huniq : ∀ m : Fin (2 ^ k), m ≠ m₀ → haarChild k m.val x = 0 := fun m hm ↦
      haarChild_eq_zero_of_notMem fun hxm ↦
        (Set.disjoint_left.mp (dyadicU_disjoint (Fin.val_ne_of_ne hm)) hxm hm₀)
    rw [waveletLevel_def, Finset.sum_eq_single m₀
      (fun m _ hm ↦ by rw [huniq m hm, mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [abs_mul, abs_signVal, one_mul, haarChild_def, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-((k : ℤ) + 1)))]
    exact mul_le_of_le_one_right (by positivity) (abs_haarMother_le_one _)
  · push Not at hx
    have h0 : waveletLevel k b x = 0 := by
      rw [waveletLevel_def]
      exact Finset.sum_eq_zero fun m _ ↦ by rw [haarChild_eq_zero_of_notMem (hx m), mul_zero]
    rw [h0, abs_zero]
    positivity

lemma measurable_waveletLevel (k : ℕ) (b : SignSeq) : Measurable (waveletLevel k b) := by
  unfold waveletLevel
  exact Finset.measurable_sum _ fun m _ ↦ measurable_const.mul (measurable_haarChild k m.val)

/-- Partial sum `g_{N-1}(x; b) = \sum_{l=0}^{N-1} h_l(x; b)` (`N = 0` gives `g_{-1} = 0`). -/
noncomputable def waveletPartial (N : ℕ) (b : SignSeq) (x : ℝ) : ℝ :=
  ∑ l ∈ Finset.range N, waveletLevel l b x

@[simp] lemma waveletPartial_zero (b : SignSeq) (x : ℝ) : waveletPartial 0 b x = 0 := by
  simp [waveletPartial]

lemma waveletPartial_succ (N : ℕ) (b : SignSeq) (x : ℝ) :
    waveletPartial (N + 1) b x = waveletPartial N b x + waveletLevel N b x := by
  simp [waveletPartial, Finset.sum_range_succ]

lemma measurable_waveletPartial (N : ℕ) (b : SignSeq) : Measurable (waveletPartial N b) := by
  unfold waveletPartial
  exact Finset.measurable_sum _ fun l _ ↦ measurable_waveletLevel l b

/-- Full Rademacher–Haar wavelet series `g(x; b) = \sum_{l=0}^\infty h_l(x; b)`. -/
noncomputable def waveletSeries (b : SignSeq) (x : ℝ) : ℝ :=
  ∑' l : ℕ, waveletLevel l b x

private lemma two_zpow_neg_succ (k : ℕ) :
    (2 : ℝ) ^ (-((k : ℤ) + 1)) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
  rw [zpow_neg, zpow_add₀ (by norm_num), zpow_natCast, zpow_one, mul_inv, one_div, inv_pow]
  ring

private lemma two_zpow_neg_add_succ (N r : ℕ) :
    (2 : ℝ) ^ (-(((N + r : ℕ) : ℤ) + 1)) =
      (2 : ℝ) ^ (-((N : ℤ) + 1)) * (1 / 2 : ℝ) ^ r := by
  rw [show (-(((N + r : ℕ) : ℤ) + 1)) = -((N : ℤ) + 1) + -(r : ℤ) by push_cast; ring,
    zpow_add₀ (by norm_num)]
  simp [zpow_neg, one_div]

lemma summable_waveletLevel (b : SignSeq) (x : ℝ) :
    Summable (fun l : ℕ ↦ waveletLevel l b x) := by
  refine Summable.of_norm_bounded (g := fun l : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ l) ?_ ?_
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  · intro l
    rw [Real.norm_eq_abs, ← two_zpow_neg_succ l]
    exact abs_waveletLevel_le l b x

lemma waveletSeries_sub_waveletPartial (N : ℕ) (b : SignSeq) (x : ℝ) :
    waveletSeries b x - waveletPartial N b x = ∑' r : ℕ, waveletLevel (N + r) b x := by
  rw [waveletSeries, waveletPartial, ← (summable_waveletLevel b x).sum_add_tsum_nat_add N]
  rw [tsum_congr fun r ↦ by rw [add_comm]]
  ring

lemma abs_waveletSeries_sub_waveletPartial_le (N : ℕ) (b : SignSeq) (x : ℝ) :
    |waveletSeries b x - waveletPartial N b x| ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
  rw [waveletSeries_sub_waveletPartial]
  have hsum : Summable (fun r : ℕ ↦ (2 : ℝ) ^ (-(((N + r : ℕ) : ℤ) + 1))) := by
    simp_rw [two_zpow_neg_add_succ]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum : Summable (fun r : ℕ ↦ waveletLevel (N + r) b x) :=
    (summable_waveletLevel b x).comp_injective (fun _ _ h ↦ by omega)
  calc |∑' r : ℕ, waveletLevel (N + r) b x|
      ≤ ∑' r : ℕ, |waveletLevel (N + r) b x| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htsum.norm
    _ ≤ ∑' r : ℕ, (2 : ℝ) ^ (-(((N + r : ℕ) : ℤ) + 1)) :=
        htsum.abs.tsum_le_tsum (fun r ↦ abs_waveletLevel_le (N + r) b x) hsum
    _ = (2 : ℝ) ^ (-(N : ℤ)) := by
        simp_rw [two_zpow_neg_add_succ]
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        have : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
        rw [this, zpow_neg, zpow_add₀ (by norm_num), zpow_one, zpow_neg]
        ring

lemma abs_waveletSeries_le_one (b : SignSeq) (x : ℝ) : |waveletSeries b x| ≤ 1 := by
  simpa using abs_waveletSeries_sub_waveletPartial_le 0 b x

lemma measurable_waveletSeries (b : SignSeq) : Measurable (waveletSeries b) :=
  Measurable.tsum (fun l ↦ measurable_waveletLevel l b)

lemma memLp_waveletSeries (b : SignSeq) : MemLp (waveletSeries b) ⊤ unitMeasure :=
  memLp_top_of_bound (measurable_waveletSeries b).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using abs_waveletSeries_le_one b x)

lemma memLp_waveletPartial (N : ℕ) (b : SignSeq) : MemLp (waveletPartial N b) ⊤ unitMeasure :=
  memLp_top_of_bound (measurable_waveletPartial N b).aestronglyMeasurable (N : ℝ)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, waveletPartial]
      calc |∑ l ∈ Finset.range N, waveletLevel l b x|
          ≤ ∑ l ∈ Finset.range N, |waveletLevel l b x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun l _ ↦
            (abs_waveletLevel_le l b x).trans (by
              rw [two_zpow_neg_succ]
              have hle : (1 / 2 : ℝ) ^ l ≤ 1 :=
                pow_le_one₀ (by norm_num) (by norm_num)
              linarith)
        _ = N := by simp)

/-- Realization `g(·; b)` in `L^∞([0, 1])`. -/
noncomputable def radHaarLp (b : SignSeq) : Lp ℝ ⊤ unitMeasure :=
  (memLp_waveletSeries b).toLp (waveletSeries b)

/-- Truncated realization `g_{N-1}(·; b)` in `L^∞([0, 1])` (`N = 0` gives `0`). -/
noncomputable def radHaarPartialLp (N : ℕ) (b : SignSeq) : Lp ℝ ⊤ unitMeasure :=
  (memLp_waveletPartial N b).toLp (waveletPartial N b)

lemma radHaarLp_ae_eq (b : SignSeq) :
    (radHaarLp b : ℝ → ℝ) =ᵐ[unitMeasure] waveletSeries b := by
  rw [radHaarLp]
  exact MemLp.coeFn_toLp _

lemma radHaarPartialLp_ae_eq (N : ℕ) (b : SignSeq) :
    (radHaarPartialLp N b : ℝ → ℝ) =ᵐ[unitMeasure] waveletPartial N b := by
  rw [radHaarPartialLp]
  exact MemLp.coeFn_toLp _

/-- Class `\mathcal{G}` of Rademacher–Haar wavelet series in `L^∞([0, 1])`. -/
noncomputable def radHaarClass : Set (Lp ℝ ⊤ unitMeasure) := Set.range radHaarLp

/-- Class `\mathcal{G}_{N-1}` of `(N - 1)`-level truncated Rademacher–Haar wavelet series. -/
noncomputable def radHaarPartialClass (N : ℕ) : Set (Lp ℝ ⊤ unitMeasure) :=
  Set.range (radHaarPartialLp N)

lemma radHaarPartialClass_finite (N : ℕ) : (radHaarPartialClass N).Finite := by
  have hsub : radHaarPartialClass N = Set.range (fun p : (l : Fin N) → Fin (2 ^ l.val) → Bool ↦
      radHaarPartialLp N (fun l m ↦ if h : l < N then p ⟨l, h⟩ m else false)) := by
    ext g
    simp only [radHaarPartialClass, Set.mem_range]
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨fun l m ↦ b l.val m, ?_⟩
      apply Lp.ext
      filter_upwards [radHaarPartialLp_ae_eq N _, radHaarPartialLp_ae_eq N _] with x hx1 hx2
      rw [hx1, hx2]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      simp [waveletLevel_def, hl]
    · rintro ⟨p, rfl⟩
      exact ⟨_, rfl⟩
  rw [hsub]
  exact Set.finite_range _

/-! ### 2. Sawtooth–Walsh Functions and Orthogonal Target Class `\mathcal{F}` -/

/-- Centered fractional part `ψ_0(x) = x - ⌊x⌋ - 1/2`. -/
noncomputable def psiZero (x : ℝ) : ℝ := x - (⌊x⌋ : ℝ) - 1 / 2

lemma psiZero_def (x : ℝ) : psiZero x = x - (⌊x⌋ : ℝ) - 1 / 2 := by
  rw [psiZero]

lemma abs_psiZero_le_half (x : ℝ) : |psiZero x| ≤ 1 / 2 := by
  rw [psiZero_def, abs_le]
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

/-- Order-`L` sawtooth scaling factor `φ^{(L)}(x) = 2√3 ψ_0(2^L (x + 1) / 2)`. -/
noncomputable def sawtoothFactor (L : ℕ) (x : ℝ) : ℝ :=
  2 * Real.sqrt 3 * psiZero ((2 : ℝ) ^ L * (x + 1) / 2)

lemma sawtoothFactor_def (L : ℕ) (x : ℝ) :
    sawtoothFactor L x = 2 * Real.sqrt 3 * psiZero ((2 : ℝ) ^ L * (x + 1) / 2) := by
  rw [sawtoothFactor]

lemma abs_sawtoothFactor_le (L : ℕ) (x : ℝ) : |sawtoothFactor L x| ≤ Real.sqrt 3 := by
  rw [sawtoothFactor_def, abs_mul, abs_of_nonneg (by positivity)]
  calc 2 * Real.sqrt 3 * |psiZero ((2 : ℝ) ^ L * (x + 1) / 2)|
      ≤ 2 * Real.sqrt 3 * (1 / 2) :=
        mul_le_mul_of_nonneg_left (abs_psiZero_le_half _) (by positivity)
    _ = Real.sqrt 3 := by ring

lemma measurable_sawtoothFactor (L : ℕ) : Measurable (sawtoothFactor L) := by
  unfold sawtoothFactor psiZero
  have hm : Measurable (fun x : ℝ ↦ (2 : ℝ) ^ L * (x + 1) / 2) :=
    (measurable_const.mul (measurable_id.add measurable_const)).div_const 2
  have hfl : Measurable (fun x : ℝ ↦ ((⌊(2 : ℝ) ^ L * (x + 1) / 2⌋ : ℤ) : ℝ)) :=
    (measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp hm)
  exact measurable_const.mul ((hm.sub hfl).sub measurable_const)

/-- Walsh function `\bar{ω}_i^{(L)}` on `[0, 1)` induced by a `2^L × 2^L` Hadamard matrix `W`. -/
noncomputable def walshUnit (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (x : ℝ) : ℝ :=
  if x ∈ Set.Ico (0 : ℝ) 1 then
    if h : ⌊(2 : ℝ) ^ L * x⌋.toNat < 2 ^ L then W ⟨⌊(2 : ℝ) ^ L * x⌋.toNat, h⟩ i
    else 0
  else 0

lemma walshUnit_on_dyadicU {L : ℕ} (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i j : Fin (2 ^ L)) {x : ℝ} (hx : x ∈ dyadicU L j.val) :
    walshUnit L W i x = W j i := by
  have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := dyadicU_subset_Ico j.isLt hx
  rw [mem_dyadicU] at hx
  have hpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hpow : (2 : ℝ) ^ (-(L : ℤ)) = ((2 : ℝ) ^ L)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [hpow] at hx
  have hlo : (j.val : ℝ) ≤ (2 : ℝ) ^ L * x := by
    calc (j.val : ℝ) = ((j.val : ℝ) * ((2 : ℝ) ^ L)⁻¹) * (2 : ℝ) ^ L := by field_simp
      _ ≤ x * (2 : ℝ) ^ L := mul_le_mul_of_nonneg_right hx.1 hpos.le
      _ = (2 : ℝ) ^ L * x := mul_comm _ _
  have hhi : (2 : ℝ) ^ L * x < (j.val : ℝ) + 1 := by
    calc (2 : ℝ) ^ L * x = x * (2 : ℝ) ^ L := mul_comm _ _
      _ < (((j.val : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹) * (2 : ℝ) ^ L :=
          mul_lt_mul_of_pos_right hx.2 hpos
      _ = (j.val : ℝ) + 1 := by field_simp
  have hfl : ⌊(2 : ℝ) ^ L * x⌋ = (j.val : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hnat : ⌊(2 : ℝ) ^ L * x⌋.toNat = j.val := by rw [hfl]; simp
  simp [walshUnit, hxIco, hnat, j.isLt]

lemma abs_walshUnit_le_one {L : ℕ} {W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ}
    (hW : W.IsHadamard) (i : Fin (2 ^ L)) (x : ℝ) : |walshUnit L W i x| ≤ 1 := by
  rw [walshUnit]
  split_ifs with hx hlt
  · have hmem : W ⟨⌊(2 : ℝ) ^ L * x⌋.toNat, hlt⟩ i ∈ unitary ℝ := hW.apply_mem _ _
    rw [Unitary.mem_iff, star_trivial, mul_self_eq_one_iff] at hmem
    rcases hmem with h1 | h1 <;> simp [h1]
  · simp
  · simp

lemma measurable_walshUnit {L : ℕ} (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) : Measurable (walshUnit L W i) := by
  have heq : walshUnit L W i = fun x ↦
      ∑ j : Fin (2 ^ L), (dyadicU L j.val).indicator (fun _ ↦ W j i) x := by
    ext x
    by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
    · have hpart : ∃ j : Fin (2 ^ L), x ∈ dyadicU L j.val := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
        have hmul0 : 0 ≤ (2 : ℝ) ^ L * x := mul_nonneg hpos.le hx.1
        have hmul1 : (2 : ℝ) ^ L * x < (2 : ℝ) ^ L := by
          simpa using mul_lt_mul_of_pos_left hx.2 hpos
        have hfl0 : (0 : ℤ) ≤ ⌊(2 : ℝ) ^ L * x⌋ := Int.floor_nonneg.mpr hmul0
        have hlt : ⌊(2 : ℝ) ^ L * x⌋.toNat < 2 ^ L := by
          have hfl : (⌊(2 : ℝ) ^ L * x⌋ : ℝ) < (2 : ℝ) ^ L := (Int.floor_le _).trans_lt hmul1
          have hfl2 : (⌊(2 : ℝ) ^ L * x⌋.toNat : ℝ) < ((2 ^ L : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Int.cast_natCast, Int.toNat_of_nonneg hfl0]
            exact hfl
          exact_mod_cast hfl2
        refine ⟨⟨⌊(2 : ℝ) ^ L * x⌋.toNat, hlt⟩, ?_⟩
        rw [mem_dyadicU, zpow_neg, zpow_natCast]
        have hcast : ((⌊(2 : ℝ) ^ L * x⌋.toNat : ℕ) : ℝ) = (⌊(2 : ℝ) ^ L * x⌋ : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl0]
        rw [hcast]
        constructor
        · rw [← div_eq_mul_inv, div_le_iff₀ hpos, mul_comm]; exact Int.floor_le _
        · rw [← div_eq_mul_inv, lt_div_iff₀ hpos, mul_comm]; exact Int.lt_floor_add_one _
      rcases hpart with ⟨j₀, hj₀⟩
      rw [walshUnit_on_dyadicU W i j₀ hj₀]
      rw [Finset.sum_eq_single j₀
        (fun j _ hj ↦ by
          rw [Set.indicator_of_notMem (fun hxj ↦
            Set.disjoint_left.mp (dyadicU_disjoint (Fin.val_ne_of_ne hj)) hxj hj₀)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Set.indicator_of_mem hj₀]
    · have hnot : ∀ j : Fin (2 ^ L), x ∉ dyadicU L j.val :=
        fun j hxj ↦ hx (dyadicU_subset_Ico j.isLt hxj)
      rw [walshUnit]
      simp only [hx, ↓reduceIte]
      symm
      exact Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hnot j) _
  rw [heq]
  exact Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator (measurableSet_dyadicU L j.val)

/-- Stretched Walsh function `ω_i^{(L)}(x) = \bar{ω}_i^{(L)}((x + 1) / 2)` on `[-1, 1)`. -/
noncomputable def walshStretched (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (x : ℝ) : ℝ :=
  walshUnit L W i ((x + 1) / 2)

lemma walshStretched_on_dyadicV {L : ℕ} (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i j : Fin (2 ^ L)) {x : ℝ} (hx : x ∈ dyadicV L j.val) :
    walshStretched L W i x = W j i :=
  walshUnit_on_dyadicU W i j (mem_dyadicV.mp hx)

lemma abs_walshStretched_le_one {L : ℕ} {W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ}
    (hW : W.IsHadamard) (i : Fin (2 ^ L)) (x : ℝ) : |walshStretched L W i x| ≤ 1 :=
  abs_walshUnit_le_one hW i ((x + 1) / 2)

lemma measurable_walshStretched {L : ℕ} (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) : Measurable (walshStretched L W i) :=
  (measurable_walshUnit W i).comp ((measurable_id.add measurable_const).div_const 2)

/-- Sawtooth–Walsh readout function `f_i = φ^{(L)} · ω_i^{(L)}`. -/
noncomputable def sawtoothWalsh (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (x : ℝ) : ℝ :=
  sawtoothFactor L x * walshStretched L W i x

lemma sawtoothWalsh_def (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (x : ℝ) :
    sawtoothWalsh L W i x = sawtoothFactor L x * walshStretched L W i x := by
  rw [sawtoothWalsh]

lemma abs_sawtoothWalsh_le {L : ℕ} {W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ}
    (hW : W.IsHadamard) (i : Fin (2 ^ L)) (x : ℝ) :
    |sawtoothWalsh L W i x| ≤ Real.sqrt 3 := by
  rw [sawtoothWalsh_def, abs_mul]
  calc |sawtoothFactor L x| * |walshStretched L W i x|
      ≤ Real.sqrt 3 * 1 :=
        mul_le_mul (abs_sawtoothFactor_le L x) (abs_walshStretched_le_one hW i x)
          (abs_nonneg _) (by positivity)
    _ = Real.sqrt 3 := mul_one _

lemma measurable_sawtoothWalsh {L : ℕ} (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) : Measurable (sawtoothWalsh L W i) :=
  (measurable_sawtoothFactor L).mul (measurable_walshStretched W i)

/-- Bit-level `L = ⌈log_2 M⌉ = Nat.clog 2 M`. -/
def targetLevel (M : ℕ) : ℕ := Nat.clog 2 M

lemma le_two_pow_targetLevel (M : ℕ) : M ≤ 2 ^ targetLevel M :=
  Nat.le_pow_clog (by norm_num) M

lemma two_pow_targetLevel_lt_two_mul {M : ℕ} (hM : 0 < M) :
    2 ^ targetLevel M < 2 * M := by
  by_cases hM1 : M = 1
  · subst hM1; simp [targetLevel]
  · have hlt : 1 < M := lt_of_le_of_ne hM (Ne.symm hM1)
    have hpos : 0 < targetLevel M := Nat.clog_pos (by norm_num) hlt
    have hprev : 2 ^ (targetLevel M - 1) < M := by
      have h1 : targetLevel M - 1 < targetLevel M := Nat.sub_lt hpos zero_lt_one
      exact (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp h1
    calc 2 ^ targetLevel M = 2 ^ (targetLevel M - 1 + 1) := by congr 1; omega
      _ = 2 * 2 ^ (targetLevel M - 1) := by ring
      _ < 2 * M := Nat.mul_lt_mul_of_pos_left hprev (by norm_num)

lemma memLp_sawtoothWalsh_comp {L : ℕ} {W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ}
    (hW : W.IsHadamard) (i : Fin (2 ^ L)) (b : SignSeq) :
    MemLp (fun x ↦ sawtoothWalsh L W i (waveletSeries b x)) ⊤ unitMeasure :=
  memLp_top_of_bound
    ((measurable_sawtoothWalsh W i).comp (measurable_waveletSeries b)).aestronglyMeasurable
    (Real.sqrt 3) (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_sawtoothWalsh_le hW i (waveletSeries b x))

/-- An orthogonal target vector `(f_0 ∘ g, ..., f_{M-1} ∘ g)` in `L^∞([0, 1]; ℝ^M)`. -/
noncomputable def orthTargetElem (M : ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (b : SignSeq) : Lp (Fin M → ℝ) ⊤ unitMeasure :=
  vecOfCoords fun j ↦
    let idx : Fin (2 ^ targetLevel M) := Fin.castLE (le_two_pow_targetLevel M) j
    (memLp_sawtoothWalsh_comp hW idx b).toLp
      (fun x ↦ sawtoothWalsh (targetLevel M) W idx (waveletSeries b x))

/-- Orthogonal target class `\mathcal{F} = \{(f_0 ∘ g, ..., f_{M-1} ∘ g) | g ∈ \mathcal{G}\}`. -/
noncomputable def orthTargetClass (M : ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) : Set (Lp (Fin M → ℝ) ⊤ unitMeasure) :=
  Set.range (orthTargetElem M W hW)

end Papers.arxiv_2606_16028
