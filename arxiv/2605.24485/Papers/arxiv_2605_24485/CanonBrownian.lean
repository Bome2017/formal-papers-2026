/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2605_24485.ControlledDiffusionDefs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Independence.InfinitePi

/-!
# Canonical Continuous `d`-Dimensional Filtered Brownian Motion

Constructs a canonical continuous `d`-dimensional filtered Brownian motion on `ℝ≥0` via the
Lévy–Ciesielski Haar/Schauder expansion on `[0, 1]`, countable independent gluing to `ℝ≥0`, and
finite `d`-fold product measure, using only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) over `Mathlib` and `TauCeti`.

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:
* `SingleCanonSpace`, `singleCanonMeasure`, `singleCanonBM`, `measurable_singleCanonBM`,
  `stronglyMeasurable_singleCanonBM`, `isPreBrownianReal_singleCanonBM`: canonical 1D continuous
  Brownian motion on `ℝ≥0`.
* `CanonWienerSpace`, `canonWienerMeasure`, `canonBrownian`, `canonWienerFiltration`: canonical
  `d`-dimensional product Wiener space, measure, continuous coordinate Brownian motions, and joint
  natural filtration.
* `isProbabilityMeasure_canonWienerMeasure`, `continuous_canonBrownian`, `canonBrownian_zero`,
  `measurable_canonBrownian`, `isIndepFilteredBrownian_canonBrownian`: verification of
  `IsIndepFilteredBrownian`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Section 1: Schauder Hat Functions and Elementary Parseval Identity -/

private def schauder0 (t : ℝ) : ℝ := max 0 (min 1 t)
private def schauderHat (n k : ℕ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ (-((n : ℝ) + 2) / 2) * max 0 (1 - |(2 : ℝ) ^ (n + 1) * t - (2 * (k : ℝ) + 1)|)
private def dyadicFrac (N j : ℕ) (s : ℝ) : ℝ := schauder0 ((2 : ℝ) ^ N * s - (j : ℝ))
private def schauderCovPartial (N : ℕ) (s t : ℝ) : ℝ :=
  s * t + ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), schauderHat n k s * schauderHat n k t

private lemma schauder0_eq_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : schauder0 t = t := by
  simp only [schauder0, min_eq_right ht.2, max_eq_right ht.1]

private lemma schauder0_eq_zero_of_le {t : ℝ} (ht : t ≤ 0) : schauder0 t = 0 := by
  simp only [schauder0, min_eq_right (by linarith : t ≤ 1), max_eq_left ht]

private lemma schauder0_eq_one_of_le {t : ℝ} (ht : 1 ≤ t) : schauder0 t = 1 := by
  simp only [schauder0, min_eq_left ht, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

private lemma schauder0_mem_Icc (t : ℝ) : schauder0 t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma schauderHat_zero (n k : ℕ) : schauderHat n k 0 = 0 := by
  have hk : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  simp only [schauderHat, mul_zero, zero_sub, abs_neg]
  rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), mul_zero]

private lemma schauderHat_disjoint {n k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) (t : ℝ) :
    schauderHat n k₁ t = 0 ∨ schauderHat n k₂ t = 0 := by
  by_contra h; push Not at h
  have hlt : ∀ k, schauderHat n k t ≠ 0 → |(2 : ℝ) ^ (n + 1) * t - (2 * (k : ℝ) + 1)| < 1 := by
    intro k hk; by_contra hge; push Not at hge
    exact hk (by unfold schauderHat; rw [max_eq_left (by linarith), mul_zero])
  have h1 := abs_lt.mp (hlt k₁ h.1); have h2 := abs_lt.mp (hlt k₂ h.2)
  rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
  · have : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast hlt'
    linarith
  · have : (k₂ : ℝ) + 1 ≤ k₁ := by exact_mod_cast hgt'
    linarith

private lemma abs_schauderHat_le (n k : ℕ) (t : ℝ) :
    |schauderHat n k t| ≤ (2 : ℝ) ^ (-((n : ℝ) + 2) / 2) := by
  unfold schauderHat
  rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (le_max_left _ _)]
  have hle : max (0 : ℝ) (1 - |(2 : ℝ) ^ (n + 1) * t - (2 * (k : ℝ) + 1)|) ≤ 1 :=
    max_le (by norm_num) (by linarith [abs_nonneg ((2 : ℝ) ^ (n + 1) * t - (2 * (k : ℝ) + 1))])
  simpa using mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤
    (2 : ℝ) ^ (-((n : ℝ) + 2) / 2))

private lemma clamp_avg_and_diff (u : ℝ) :
    schauder0 (u / 2) = (schauder0 u + schauder0 (u - 1)) / 2 ∧
    max (0 : ℝ) (1 - |u - 1|) = schauder0 u - schauder0 (u - 1) := by
  by_cases h0 : u ≤ 0
  · rw [schauder0_eq_zero_of_le (by linarith), schauder0_eq_zero_of_le h0,
      schauder0_eq_zero_of_le (by linarith), abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    constructor <;> ring
  · by_cases h1 : u ≤ 1
    · rw [schauder0_eq_of_mem_Icc ⟨by linarith, by linarith⟩,
        schauder0_eq_of_mem_Icc ⟨by linarith, h1⟩, schauder0_eq_zero_of_le (by linarith),
        abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      constructor <;> ring
    · by_cases h2 : u ≤ 2
      · rw [schauder0_eq_of_mem_Icc ⟨by linarith, by linarith⟩,
        schauder0_eq_one_of_le (by linarith),
          schauder0_eq_of_mem_Icc ⟨by linarith, by linarith⟩, abs_of_nonneg (by linarith),
          max_eq_right (by linarith)]
        constructor <;> ring
      · rw [schauder0_eq_one_of_le (by linarith), schauder0_eq_one_of_le (by linarith),
          schauder0_eq_one_of_le (by linarith), abs_of_nonneg (by linarith),
          max_eq_left (by linarith)]
        constructor <;> ring

private lemma dyadicFrac_and_hat_split (N j : ℕ) (s : ℝ) :
    dyadicFrac N j s = (dyadicFrac (N + 1) (2 * j) s + dyadicFrac (N + 1) (2 * j + 1) s) / 2 ∧
    schauderHat N j s = (2 : ℝ) ^ (-((N : ℝ) + 2) / 2) *
      (dyadicFrac (N + 1) (2 * j) s - dyadicFrac (N + 1) (2 * j + 1) s) := by
  set u : ℝ := (2 : ℝ) ^ (N + 1) * s - 2 * (j : ℝ)
  have h1 : (2 : ℝ) ^ N * s - (j : ℝ) = u / 2 := by simp only [u, pow_succ']; ring
  have h2 : (2 : ℝ) ^ (N + 1) * s - ((2 * j : ℕ) : ℝ) = u := by simp [u]
  have h3 : (2 : ℝ) ^ (N + 1) * s - ((2 * j + 1 : ℕ) : ℝ) = u - 1 := by
    simp only [u]; push_cast; ring
  have h4 : (2 : ℝ) ^ (N + 1) * s - (2 * (j : ℝ) + 1) = u - 1 := by simp only [u]; ring
  simp only [dyadicFrac, schauderHat, h1, h2, h3, h4, (clamp_avg_and_diff u).1,
    (clamp_avg_and_diff u).2, and_self]

private lemma sum_range_two_mul (f : ℕ → ℝ) :
    ∀ m : ℕ, ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) = ∑ j ∈ Finset.range (2 * m), f j
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_two_mul f m, Nat.mul_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]; ring

private lemma two_rpow_neg_succ (N : ℕ) :
    (2 : ℝ) ^ (-((N + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(N : ℝ)) / 2 := by
  rw [show -((N + 1 : ℕ) : ℝ) = -(N : ℝ) + (-1 : ℝ) by push_cast; ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  norm_num; ring

private lemma schauderCovPartial_eq_dyadic (N : ℕ) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    schauderCovPartial N s t = (2 : ℝ) ^ (-(N : ℝ)) *
      ∑ j ∈ Finset.range (2 ^ N), dyadicFrac N j s * dyadicFrac N j t := by
  induction N with
  | zero =>
    simp [schauderCovPartial, dyadicFrac, schauder0_eq_of_mem_Icc hs, schauder0_eq_of_mem_Icc ht]
  | succ N ih =>
    have hstep : schauderCovPartial (N + 1) s t = schauderCovPartial N s t +
        ∑ j ∈ Finset.range (2 ^ N), schauderHat N j s * schauderHat N j t := by
      simp only [schauderCovPartial, Finset.sum_range_succ]; ring
    have hpow2 : (2 : ℝ) ^ (-((N : ℝ) + 2) / 2) * (2 : ℝ) ^ (-((N : ℝ) + 2) / 2) =
        (2 : ℝ) ^ (-(N : ℝ)) / 4 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show -((N : ℝ) + 2) / 2 + -((N : ℝ) + 2) / 2 = -(N : ℝ) + (-2 : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num; ring
    rw [hstep, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ j, (2 : ℝ) ^ (-(N : ℝ)) * (dyadicFrac N j s * dyadicFrac N j t) +
        schauderHat N j s * schauderHat N j t = (2 : ℝ) ^ (-((N + 1 : ℕ) : ℝ)) *
          (dyadicFrac (N + 1) (2 * j) s * dyadicFrac (N + 1) (2 * j) t +
           dyadicFrac (N + 1) (2 * j + 1) s * dyadicFrac (N + 1) (2 * j + 1) t) := fun j ↦ by
      rw [(dyadicFrac_and_hat_split N j s).1, (dyadicFrac_and_hat_split N j t).1,
        (dyadicFrac_and_hat_split N j s).2, (dyadicFrac_and_hat_split N j t).2, two_rpow_neg_succ]
      set a := dyadicFrac (N + 1) (2 * j) s; set b := dyadicFrac (N + 1) (2 * j + 1) s
      set c := dyadicFrac (N + 1) (2 * j) t; set d := dyadicFrac (N + 1) (2 * j + 1) t
      calc
        _ = (2 : ℝ) ^ (-(N : ℝ)) * ((a + b) * (c + d) / 4) +
            ((2 : ℝ) ^ (-((N : ℝ) + 2) / 2) * (2 : ℝ) ^ (-((N : ℝ) + 2) / 2)) *
              ((a - b) * (c - d)) := by ring
        _ = (2 : ℝ) ^ (-(N : ℝ)) / 2 * (a * c + b * d) := by rw [hpow2]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum,
      sum_range_two_mul (fun j ↦ dyadicFrac (N + 1) j s * dyadicFrac (N + 1) j t), ← pow_succ']

private lemma dyadicFrac_sum_eq (N : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (2 : ℝ) ^ (-(N : ℝ)) * ∑ j ∈ Finset.range (2 ^ N), dyadicFrac N j s = s := by
  induction N with
  | zero => simpa [dyadicFrac] using schauder0_eq_of_mem_Icc hs
  | succ N ih =>
    rw [pow_succ', ← sum_range_two_mul, two_rpow_neg_succ]
    conv_rhs => rw [← ih]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(dyadicFrac_and_hat_split N j s).1]; ring

private lemma abs_schauderCovPartial_sub_min_le (N : ℕ) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |schauderCovPartial N s t - min s t| ≤ (2 : ℝ) ^ (-(N : ℝ)) := by
  wlog hst : s ≤ t generalizing s t
  · rw [show schauderCovPartial N s t = schauderCovPartial N t s by
      simp only [schauderCovPartial, mul_comm], min_comm]
    exact this ht hs (le_of_not_ge hst)
  rw [min_eq_left hst, schauderCovPartial_eq_dyadic N hs ht]
  have hdiff : s - (2 : ℝ) ^ (-(N : ℝ)) *
      ∑ j ∈ Finset.range (2 ^ N), dyadicFrac N j s * dyadicFrac N j t =
      (2 : ℝ) ^ (-(N : ℝ)) *
        ∑ j ∈ Finset.range (2 ^ N), dyadicFrac N j s * (1 - dyadicFrac N j t) := by
    conv_lhs => arg 1; rw [← dyadicFrac_sum_eq N hs]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  set k0 : ℕ := ⌊(2 : ℝ) ^ N * s⌋₊
  have hzero : ∀ j ∈ Finset.range (2 ^ N), j ≠ k0 →
      dyadicFrac N j s * (1 - dyadicFrac N j t) = 0 := fun j _ hne ↦ by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (j : ℝ) + 1 ≤ k0 := by exact_mod_cast hlt
      have h2 : (k0 : ℝ) ≤ (2 : ℝ) ^ N * s := Nat.floor_le (mul_nonneg (by positivity) hs.1)
      have h3 : (2 : ℝ) ^ N * s ≤ (2 : ℝ) ^ N * t := by gcongr
      simp [dyadicFrac, schauder0_eq_one_of_le (by linarith : 1 ≤ (2 : ℝ) ^ N * t - j)]
    · have h1 : (2 : ℝ) ^ N * s < (k0 : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (k0 : ℝ) + 1 ≤ j := by exact_mod_cast hgt
      simp [dyadicFrac, schauder0_eq_zero_of_le (by linarith : (2 : ℝ) ^ N * s - j ≤ 0)]
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range (2 ^ N), dyadicFrac N j s * (1 - dyadicFrac N j t) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (schauder0_mem_Icc _).1 (by have :=
        (schauder0_mem_Icc ((2 : ℝ) ^ N * t - j)).2; exact sub_nonneg.mpr this)
  have hle1 : ∑ j ∈ Finset.range (2 ^ N), dyadicFrac N j s * (1 - dyadicFrac N j t) ≤ 1 := by
    by_cases hk : k0 ∈ Finset.range (2 ^ N)
    · rw [Finset.sum_eq_single k0 hzero (fun h ↦ absurd hk h)]
      have h1 : dyadicFrac N k0 s ∈ Icc (0 : ℝ) 1 := schauder0_mem_Icc _
      have h2 : dyadicFrac N k0 t ∈ Icc (0 : ℝ) 1 := schauder0_mem_Icc _
      simpa using mul_le_mul h1.2 (by linarith [h2.1]) (by linarith [h2.2]) (by norm_num : (0 : ℝ) ≤
        1)
    · rw [Finset.sum_eq_zero fun j hj ↦ hzero j hj (fun heq ↦ hk (heq ▸ hj))]; norm_num
  rw [abs_sub_comm, hdiff, abs_of_nonneg (mul_nonneg (by positivity) hnonneg)]
  simpa using mul_le_mul_of_nonneg_left hle1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(N : ℝ)))

private lemma tendsto_schauderCovPartial {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun N ↦ schauderCovPartial N s t) atTop (𝓝 (min s t)) := by
  have h0 : Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ (-(N : ℝ))) atTop (𝓝 0) := by
    have : (fun N : ℕ ↦ (2 : ℝ) ^ (-(N : ℝ))) = fun N : ℕ ↦ ((2 : ℝ)⁻¹) ^ N := by
      ext N; rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
    rw [this]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm
    (fun N ↦ by simpa [Real.norm_eq_abs] using abs_schauderCovPartial_sub_min_le N hs ht) h0)

/-! ### Section 2: Continuous Unit-Interval Brownian Motion on `ℕ → ℝ` -/

private abbrev UnitWienerSpace : Type := ℕ → ℝ
private def unitWienerMeasure : Measure UnitWienerSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
private def levyBlock (n : ℕ) (ω : UnitWienerSpace) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), ω (2 ^ n + k) * schauderHat n k t
private def levyPartial (N : ℕ) (ω : UnitWienerSpace) (t : ℝ) : ℝ :=
  ω 0 * schauder0 t + ∑ n ∈ Finset.range N, levyBlock n ω t
private def goodLevyEvent : Set UnitWienerSpace :=
  {ω | ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ k < 2 ^ n, |ω (2 ^ n + k)| ≤ (n : ℝ) + 1}

private lemma isProbabilityMeasure_unitWienerMeasure : IsProbabilityMeasure unitWienerMeasure := by
  dsimp only [unitWienerMeasure]; infer_instance

private lemma measurableSet_goodLevyEvent : MeasurableSet goodLevyEvent := by
  rw [show goodLevyEvent = ⋃ N₀ : ℕ, ⋂ n ≥ N₀, ⋂ k : ℕ, ⋂ (_ : k < 2 ^ n),
      {ω : UnitWienerSpace | |ω (2 ^ n + k)| ≤ (n : ℝ) + 1} by ext ω; simp [goodLevyEvent]]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_pi_apply (2 ^ n + k)).norm measurable_const

private lemma gaussianReal_tail_le {c : ℝ} (hc : 0 ≤ c) :
    gaussianReal 0 1 {x : ℝ | c < |x|} ≤ ENNReal.ofReal (2 * Real.exp (-c ^ 2 / 2)) := by
  have hsg : HasSubgaussianMGF id 1 (gaussianReal 0 1) :=
    ⟨integrable_exp_mul_gaussianReal, fun t ↦ by
      rw [congr_fun (mgf_id_gaussianReal (μ := 0) (v := 1)) t]; simp⟩
  have h1 : (gaussianReal 0 1) {x : ℝ | c ≤ x} ≤ ENNReal.ofReal (Real.exp (-c ^ 2 / 2)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hsg.measure_ge_le hc)
  have h2 : (gaussianReal 0 1) {x : ℝ | c ≤ -x} ≤ ENNReal.ofReal (Real.exp (-c ^ 2 / 2)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hsg.neg.measure_ge_le hc)
  have hsub : {x : ℝ | c < |x|} ⊆ {x : ℝ | c ≤ x} ∪ {x : ℝ | c ≤ -x} := fun x hx ↦ by
    simp only [mem_ofPred_eq, mem_union] at hx ⊢
    rcases lt_abs.mp hx with h | h; exacts [Or.inl h.le, Or.inr h.le]
  calc
    gaussianReal 0 1 {x : ℝ | c < |x|}
      ≤ gaussianReal 0 1 {x : ℝ | c ≤ x} + gaussianReal 0 1 {x : ℝ | c ≤ -x} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-c ^ 2 / 2)) + ENNReal.ofReal (Real.exp (-c ^ 2 / 2)) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (2 * Real.exp (-c ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

private lemma unitWienerMeasure_goodLevyEvent : unitWienerMeasure goodLevyEvent = 1 := by
  have := isProbabilityMeasure_unitWienerMeasure
  set bad : ℕ → Set UnitWienerSpace := fun n ↦
    ⋃ k ∈ Finset.range (2 ^ n), {ω : UnitWienerSpace | (n : ℝ) + 1 < |ω (2 ^ n + k)|}
  have hcompl : (limsup bad atTop)ᶜ = goodLevyEvent := by
    ext ω
    simp only [mem_compl_iff, limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion,
      mem_iInter, mem_iUnion, bad, Finset.mem_range, mem_ofPred_eq, goodLevyEvent]
    push Not; rfl
  have hbound : ∀ n : ℕ, unitWienerMeasure (bad n) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) :=
    fun n ↦ by
    have h2 : ∀ k ∈ Finset.range (2 ^ n),
        unitWienerMeasure {ω : UnitWienerSpace | (n : ℝ) + 1 < |ω (2 ^ n + k)|} =
          gaussianReal 0 1 {x : ℝ | (n : ℝ) + 1 < |x|} := fun k _ ↦ by
      have hm : MeasurableSet {x : ℝ | (n : ℝ) + 1 < |x|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) (2 ^ n + k),
        Measure.map_apply (measurable_pi_apply (2 ^ n + k)) hm]; rfl
    have hexp_le : (2 : ℝ) ^ n * (2 * Real.exp (-((n : ℝ) + 1) ^ 2 / 2)) ≤
        2 * (1 / 2 : ℝ) ^ n := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : (2 : ℝ) ^ n * (2 : ℝ) ^ n ≤ Real.exp (2 * (n : ℝ)) := by
        calc
          (2 : ℝ) ^ n * (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n * (Real.exp 1) ^ n := by gcongr
          _ = Real.exp (2 * (n : ℝ)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      have hprod : (2 : ℝ) ^ n * (2 : ℝ) ^ n * Real.exp (-((n : ℝ) + 1) ^ 2 / 2) ≤ 1 := by
        calc
          _ ≤ Real.exp (2 * (n : ℝ)) * Real.exp (-((n : ℝ) + 1) ^ 2 / 2) := by gcongr
          _ = Real.exp (2 * (n : ℝ) + -((n : ℝ) + 1) ^ 2 / 2) := (Real.exp_add _ _).symm
          _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ((n : ℝ) - 1)])
          _ = 1 := Real.exp_zero
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      calc
        _ = 2 * ((2 : ℝ) ^ n * (2 : ℝ) ^ n * Real.exp (-((n : ℝ) + 1) ^ 2 / 2)) *
              (1 / 2 : ℝ) ^ n := by rw [one_div_pow]; field_simp
        _ ≤ 2 * 1 * (1 / 2 : ℝ) ^ n := by gcongr
        _ = 2 * (1 / 2 : ℝ) ^ n := by ring
    have htail := gaussianReal_tail_le (c := (n : ℝ) + 1) (by positivity)
    calc
      unitWienerMeasure (bad n)
        ≤ ∑ k ∈ Finset.range (2 ^ n),
            unitWienerMeasure {ω : UnitWienerSpace | (n : ℝ) + 1 < |ω (2 ^ n + k)|} :=
          measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal ((2 : ℝ) ^ n) * gaussianReal 0 1 {x : ℝ | (n : ℝ) + 1 < |x|} := by
          rw [Finset.sum_congr rfl h2]; simp
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n) *
            ENNReal.ofReal (2 * Real.exp (-((n : ℝ) + 1) ^ 2 / 2)) := by gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * (2 * Real.exp (-((n : ℝ) + 1) ^ 2 / 2))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) := ENNReal.ofReal_le_ofReal hexp_le
  have hsum_ne_top : ∑' n : ℕ, unitWienerMeasure (bad n) ≠ ∞ :=
    ne_top_of_le_ne_top (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_geometric_two.mul_left 2)]
      exact ENNReal.ofReal_ne_top) (tsum_le_tsum hbound)
  rw [← hcompl, prob_compl_eq_one_sub (by
    rw [← compl_compl (limsup bad atTop), hcompl]; exact measurableSet_goodLevyEvent.compl),
    measure_limsup_atTop_eq_zero hsum_ne_top, tsub_zero]

private lemma abs_levyBlock_le {n : ℕ} {ω : UnitWienerSpace} {C : ℝ} (hC : 0 ≤ C)
    (hω : ∀ k < 2 ^ n, |ω (2 ^ n + k)| ≤ C) (t : ℝ) :
    |levyBlock n ω t| ≤ C * (2 : ℝ) ^ (-((n : ℝ) + 2) / 2) := by
  by_cases hall : ∀ k ∈ Finset.range (2 ^ n), schauderHat n k t = 0
  · rw [show levyBlock n ω t = 0 from Finset.sum_eq_zero fun k hk ↦ by rw [hall k hk, mul_zero],
      abs_zero]; positivity
  · push Not at hall; obtain ⟨k0, hk0, hne0⟩ := hall
    rw [show levyBlock n ω t = ω (2 ^ n + k0) * schauderHat n k0 t from
      Finset.sum_eq_single k0 (fun k _ hne ↦ by
        rcases schauderHat_disjoint hne t with h0 | h0
        · rw [h0, mul_zero]
        · exact absurd h0 hne0) (fun h ↦ absurd hk0 h), abs_mul]
    exact mul_le_mul (hω k0 (Finset.mem_range.mp hk0)) (abs_schauderHat_le n k0 t) (abs_nonneg _) hC

private lemma summable_levyMajorant :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * (2 : ℝ) ^ (-((n : ℝ) + 2) / 2)) := by
  have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) * (2 : ℝ) ^ (-((n : ℝ) + 2) / 2)) =
      fun n : ℕ ↦ (1 / 2 : ℝ) * (((n : ℝ) + 1) * ((Real.sqrt 2)⁻¹) ^ n) := by
    ext n
    have hpow : (2 : ℝ) ^ (-((n : ℝ) + 2) / 2) = (1 / 2 : ℝ) * ((Real.sqrt 2)⁻¹) ^ n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by
          norm_num, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [hpow]; ring
  rw [heq]
  have hr : ‖(Real.sqrt 2)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * ((Real.sqrt 2)⁻¹) ^ n) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h3 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * ((Real.sqrt 2)⁻¹) ^ n) := by
    simpa [add_mul, one_mul] using h1.add (summable_geometric_of_norm_lt_one hr)
  exact h3.mul_left (1 / 2)

private def unitBM (t : ℝ) (ω : UnitWienerSpace) : ℝ := by
  classical
  exact if ω ∈ goodLevyEvent then ω 0 * schauder0 t + ∑' n : ℕ, levyBlock n ω t else 0

private lemma levyBlock_bound_of_good {ω : UnitWienerSpace} (hω : ω ∈ goodLevyEvent) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n t, ‖levyBlock n ω t‖ ≤ u n := by
  obtain ⟨N₀, hN₀⟩ := hω
  let u : ℕ → ℝ := fun n ↦ if n < N₀ then
    (∑ k ∈ Finset.range (2 ^ n), |ω (2 ^ n + k)|) * (2 : ℝ) ^ (-((n : ℝ) + 2) / 2)
    else ((n : ℝ) + 1) * (2 : ℝ) ^ (-((n : ℝ) + 2) / 2)
  refine ⟨u, summable_levyMajorant.congr_cofinite (by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn; simp [u, not_lt.mpr hn]),
      fun n t ↦ ?_⟩
  rw [Real.norm_eq_abs]
  by_cases hlt : n < N₀
  · simp only [u, hlt, ↓reduceIte]
    exact abs_levyBlock_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (fun k hk ↦ Finset.single_le_sum (f := fun k ↦ |ω (2 ^ n + k)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hk)) t
  · simp only [u, hlt, ↓reduceIte]
    exact abs_levyBlock_le (by positivity) (hN₀ n (not_lt.mp hlt)) t

private lemma continuous_unitBM (ω : UnitWienerSpace) : Continuous (fun t ↦ unitBM t ω) := by
  by_cases hω : ω ∈ goodLevyEvent
  · simp only [unitBM, hω, ↓reduceIte]
    obtain ⟨u, hu_sum, hu_bound⟩ := levyBlock_bound_of_good hω
    exact (continuous_const.mul (continuous_const.max (continuous_const.min continuous_id))).add
      (continuous_tsum (fun n ↦ continuous_sum_finset _ fun k _ ↦ by
        unfold schauderHat; fun_prop) hu_sum hu_bound)
  · simp only [unitBM, hω, ↓reduceIte]; exact continuous_const

private lemma unitBM_zero (ω : UnitWienerSpace) : unitBM 0 ω = 0 := by
  by_cases hω : ω ∈ goodLevyEvent
  · have hblk : ∀ n, levyBlock n ω 0 = 0 := fun n ↦
      Finset.sum_eq_zero fun k _ ↦ by rw [schauderHat_zero, mul_zero]
    simp [unitBM, hω, schauder0, hblk]
  · simp [unitBM, hω]

private lemma tendsto_levyPartial_unitBM (t : ℝ) {ω : UnitWienerSpace} (hω : ω ∈ goodLevyEvent) :
    Tendsto (fun N ↦ levyPartial N ω t) atTop (𝓝 (unitBM t ω)) := by
  obtain ⟨u, hu_sum, hu_bound⟩ := levyBlock_bound_of_good hω
  simp only [unitBM, hω, ↓reduceIte, levyPartial]
  exact tendsto_const_nhds.add
    (Summable.of_norm_bounded hu_sum (fun n ↦ hu_bound n t)).hasSum.tendsto_sum_nat

private lemma measurable_levyPartial (N : ℕ) (t : ℝ) : Measurable (fun ω ↦ levyPartial N ω t) :=
  ((measurable_pi_apply 0).mul measurable_const).add
    (Finset.measurable_sum _ fun n _ ↦ Finset.measurable_sum _ fun k _ ↦
      (measurable_pi_apply (2 ^ n + k)).mul measurable_const)

private lemma measurable_unitBM (t : ℝ) : Measurable (unitBM t) := by
  classical
  refine measurable_of_tendsto_metrizable
    (f := fun N ω ↦ if ω ∈ goodLevyEvent then levyPartial N ω t else 0)
    (fun N ↦ (measurable_levyPartial N t).ite measurableSet_goodLevyEvent measurable_const)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ goodLevyEvent
  · simpa [hω] using tendsto_levyPartial_unitBM t hω
  · simp [unitBM, hω]

private lemma hasLaw_sum_infinitePi {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (S : Finset ℕ) (Y : ℕ → α → ℝ) (v : ℕ → ℝ≥0)
    (hYm : ∀ m ∈ S, Measurable (Y m))
    (hY : ∀ m ∈ S, HasLaw (Y m) (gaussianReal 0 (v m)) P) :
    HasLaw (fun ω : ℕ → α ↦ ∑ m ∈ S, Y m (ω m))
      (gaussianReal 0 (∑ m ∈ S, v m)) (Measure.infinitePi fun _ : ℕ ↦ P) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨measurable_const.aemeasurable, by simp [Measure.map_const]⟩
  | @insert m S hm ih =>
    have hsplit : (fun ω : ℕ → α ↦ ∑ j ∈ insert m S, Y j (ω j)) =
        (fun ω ↦ Y m (ω m)) + (fun ω ↦ ∑ j ∈ S, Y j (ω j)) := by
      ext ω; simp [Finset.sum_insert hm]
    have hm_law : HasLaw (fun ω : ℕ → α ↦ Y m (ω m)) (gaussianReal 0 (v m))
        (Measure.infinitePi fun _ : ℕ ↦ P) :=
      (hY m (Finset.mem_insert_self m S)).comp
        ⟨(measurable_pi_apply m).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) m⟩
    have ih' := ih (fun j hj ↦ hYm j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hY j (Finset.mem_insert_of_mem hj))
    have hind : IndepFun (fun ω : ℕ → α ↦ Y m (ω m)) (fun ω : ℕ → α ↦ ∑ j ∈ S, Y j (ω j))
        (Measure.infinitePi fun _ : ℕ ↦ P) := by
      have hbase := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ P)
        (by simpa [Set.disjoint_singleton_left] using hm : Disjoint ({m} : Set ℕ) (S : Set ℕ))
      have hf : Measurable (fun x : ↥({m} : Set ℕ) → α ↦ Y m (x ⟨m, mem_singleton m⟩)) :=
        (hYm m (Finset.mem_insert_self m S)).comp (measurable_pi_apply _)
      have hg : Measurable (fun x : ↥(S : Set ℕ) → α ↦ ∑ j ∈ S.attach, Y j.1 (x ⟨j.1, j.2⟩)) :=
        Finset.measurable_sum _ fun j _ ↦
          (hYm j.1 (Finset.mem_insert_of_mem j.2)).comp (measurable_pi_apply _)
      exact (hbase.comp hf hg).congr (ae_of_all _ fun _ ↦ rfl)
        (ae_of_all _ fun ω ↦ Finset.sum_attach S (fun j ↦ Y j (ω j)))
    rw [hsplit]
    exact ⟨hm_law.aemeasurable.add ih'.aemeasurable, by
      simpa [Finset.sum_insert hm] using gaussianReal_add_gaussianReal_of_indepFun hind hm_law ih'⟩

private def levyWeight {ι : Type*} [Fintype ι] (t : ι → ℝ) (c : ι → ℝ) : ℕ → ℝ
  | 0 => ∑ i, c i * schauder0 (t i)
  | m + 1 => ∑ i, c i * schauderHat (Nat.log 2 (m + 1)) (m + 1 - 2 ^ Nat.log 2 (m + 1)) (t i)

private lemma levyWeight_pow_add {ι : Type*} [Fintype ι] (t : ι → ℝ) (c : ι → ℝ)
    {n k : ℕ} (hk : k < 2 ^ n) :
    levyWeight t c (2 ^ n + k) = ∑ i, c i * schauderHat n k (t i) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 ^ n + k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  have hlog : Nat.log 2 (2 ^ n + k) = n :=
    Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) (by rw [pow_succ']; omega)
  rw [hm]; dsimp only [levyWeight]; rw [← hm, hlog, Nat.add_sub_cancel_left]

private lemma linearComb_levyPartial_eq_sum {ι : Type*} [Fintype ι] (t : ι → ℝ) (c : ι → ℝ)
    (N : ℕ) (ω : UnitWienerSpace) :
    ∑ i, c i * levyPartial N ω (t i) = ∑ m ∈ Finset.range (2 ^ N), levyWeight t c m * ω m := by
  induction N with
  | zero =>
    simp only [levyPartial, Finset.range_zero, Finset.sum_empty, add_zero, pow_zero,
      Finset.range_one, Finset.sum_singleton, levyWeight, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  | succ N ih =>
    have hsplit : ∑ i, c i * levyPartial (N + 1) ω (t i) =
        (∑ i, c i * levyPartial N ω (t i)) + ∑ i, c i * levyBlock N ω (t i) := by
      simp only [levyPartial, Finset.sum_range_succ, mul_add, Finset.sum_add_distrib]; ring
    rw [hsplit, ih, pow_succ', two_mul, Finset.sum_range_add]
    congr 1; simp only [levyBlock, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [levyWeight_pow_add t c (Finset.mem_range.mp hk), Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_sq_levyWeight_eq_cov {ι : Type*} [Fintype ι] {t : ι → ℝ}
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) (c : ι → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (2 ^ N), (levyWeight t c m) ^ 2 =
      ∑ i, ∑ j, c i * c j * schauderCovPartial N (t i) (t j) := by
  induction N with
  | zero =>
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, levyWeight, schauderCovPartial,
      Finset.range_zero, Finset.sum_empty, add_zero, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [schauder0_eq_of_mem_Icc (ht i), schauder0_eq_of_mem_Icc (ht j)]; ring
  | succ N ih =>
    rw [pow_succ', two_mul, Finset.sum_range_add, ih]
    have hblk : ∑ k ∈ Finset.range (2 ^ N), (levyWeight t c (2 ^ N + k)) ^ 2 =
        ∑ i, ∑ j, c i * c j *
          ∑ k ∈ Finset.range (2 ^ N), schauderHat N k (t i) * schauderHat N k (t j) := by
      have h1 : ∀ k ∈ Finset.range (2 ^ N), (levyWeight t c (2 ^ N + k)) ^ 2 =
          ∑ i, ∑ j, c i * c j * (schauderHat N k (t i) * schauderHat N k (t j)) := fun k hk ↦ by
        rw [levyWeight_pow_add t c (Finset.mem_range.mp hk), sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
    rw [hblk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [schauderCovPartial, Finset.sum_range_succ]; ring

private lemma hasLaw_linearComb_unitBM {ι : Type*} [Fintype ι] {t : ι → ℝ}
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) (c : ι → ℝ) :
    (0 ≤ ∑ i, ∑ j, c i * c j * min (t i) (t j)) ∧
      HasLaw (fun ω ↦ ∑ i, c i * unitBM (t i) ω)
        (gaussianReal 0 (∑ i, ∑ j, c i * c j * min (t i) (t j)).toNNReal)
        unitWienerMeasure := by
  have := isProbabilityMeasure_unitWienerMeasure
  set v : ℝ := ∑ i, ∑ j, c i * c j * min (t i) (t j)
  set vN : ℕ → ℝ := fun N ↦ ∑ i, ∑ j, c i * c j * schauderCovPartial N (t i) (t j)
  have hvN_nonneg : ∀ N, 0 ≤ vN N := fun N ↦ by
    dsimp only [vN]; rw [← sum_sq_levyWeight_eq_cov ht c N]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hvN_tendsto : Tendsto vN atTop (𝓝 v) :=
    tendsto_sum_finset _ fun i _ ↦ tendsto_sum_finset _ fun j _ ↦
      tendsto_const_nhds.mul (tendsto_schauderCovPartial (ht i) (ht j))
  have hv : 0 ≤ v := ge_of_tendsto hvN_tendsto (Eventually.of_forall hvN_nonneg)
  refine ⟨hv, ?_⟩
  set S : UnitWienerSpace → ℝ := fun ω ↦ ∑ i, c i * unitBM (t i) ω
  have hS_meas : Measurable S :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_unitBM (t i))
  refine ⟨hS_meas.aemeasurable, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
  have hSN_law : ∀ N, HasLaw (fun ω ↦ ∑ i, c i * levyPartial N ω (t i))
      (gaussianReal 0 (vN N).toNNReal) unitWienerMeasure := fun N ↦ by
    have h0 := hasLaw_sum_infinitePi (gaussianReal 0 1) (Finset.range (2 ^ N))
      (fun m x ↦ levyWeight t c m * x) (fun m ↦ ((levyWeight t c m) ^ 2).toNNReal)
      (fun m _ ↦ measurable_const.mul measurable_id) (fun m _ ↦ by
        have hmul := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (levyWeight t c m)
        have hvv : NNReal.mk ((levyWeight t c m) ^ 2) (sq_nonneg _) * 1 =
            ((levyWeight t c m) ^ 2).toNNReal := by ext; simp [Real.coe_toNNReal _ (sq_nonneg _)]
        simpa only [mul_zero, hvv, id_eq] using hmul)
    have hfun : (fun ω ↦ ∑ m ∈ Finset.range (2 ^ N), levyWeight t c m * ω m) =
        fun ω ↦ ∑ i, c i * levyPartial N ω (t i) :=
      funext fun ω ↦ (linearComb_levyPartial_eq_sum t c N ω).symm
    have hveq : ∑ m ∈ Finset.range (2 ^ N), ((levyWeight t c m) ^ 2).toNNReal =
        (vN N).toNNReal := by
      ext; rw [NNReal.coe_sum, Real.coe_toNNReal _ (hvN_nonneg N)]
      dsimp only [vN]; rw [← sum_sq_levyWeight_eq_cov ht c N]
      exact Finset.sum_congr rfl fun _ _ ↦ Real.coe_toNNReal _ (sq_nonneg _)
    rwa [hfun, hveq] at h0
  have hcf_rhs : Tendsto (fun N ↦ charFun (gaussianReal 0 (vN N).toNNReal) u)
      atTop (𝓝 (charFun (gaussianReal 0 v.toNNReal) u)) := by
    have hcoeN : ∀ N, (((vN N).toNNReal : ℝ≥0) : ℝ) = vN N :=
      fun N ↦ Real.coe_toNNReal _ (hvN_nonneg N)
    simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
      hcoeN, Real.coe_toNNReal _ hv]
    exact ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (-((x : ℂ) * (u : ℂ) ^ 2 / 2))).tendsto v).comp hvN_tendsto
  have hcf_lhs : Tendsto (fun N ↦ charFun (gaussianReal 0 (vN N).toNNReal) u)
      atTop (𝓝 (charFun (unitWienerMeasure.map S) u)) := by
    have hcont : Continuous (fun x : ℝ ↦ Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    have hrewrite : ∀ N, charFun (gaussianReal 0 (vN N).toNNReal) u =
        ∫ ω, Complex.exp ((u * ∑ i, c i * levyPartial N ω (t i) : ℝ) * Complex.I)
          ∂unitWienerMeasure := fun N ↦ by
      rw [← (hSN_law N).map_eq, charFun_apply_real,
        integral_map (hSN_law N).aemeasurable (by fun_prop)]
      congr 1; ext ω; push_cast; ring_nf
    have hS_cf : charFun (unitWienerMeasure.map S) u =
        ∫ ω, Complex.exp ((u * S ω : ℝ) * Complex.I) ∂unitWienerMeasure := by
      rw [charFun_apply_real, integral_map hS_meas.aemeasurable (by fun_prop)]
      congr 1; ext ω; push_cast; ring_nf
    simp_rw [hrewrite]; rw [hS_cf]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (hcont.measurable.comp (Finset.measurable_sum _ fun i _ ↦
        measurable_const.mul (measurable_levyPartial N (t i)))).aestronglyMeasurable)
      (integrable_const 1) (fun _ ↦ ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le) ?_
    have hae : ∀ᵐ ω ∂unitWienerMeasure, ω ∈ goodLevyEvent := by
      rw [ae_iff]; change unitWienerMeasure goodLevyEventᶜ = 0
      rw [prob_compl_eq_one_sub measurableSet_goodLevyEvent,
        unitWienerMeasure_goodLevyEvent, tsub_self]
    filter_upwards [hae] with ω hω
    exact (hcont.tendsto (S ω)).comp
      (tendsto_sum_finset _ fun i _ ↦ tendsto_const_nhds.mul (tendsto_levyPartial_unitBM (t i) hω))
  exact tendsto_nhds_unique hcf_lhs hcf_rhs

/-! ### Section 3: Glued Continuous Brownian Motion on `ℝ≥0` and `d`-Dimensional Product -/

/-- Canonical 1D path-encoding probability space `ℕ → ℕ → ℝ` for glued Lévy–Ciesielski Brownian
motion on `ℝ≥0`. -/
abbrev SingleCanonSpace : Type := ℕ → ℕ → ℝ

/-- Infinite product measure on `SingleCanonSpace` of independent unit-interval Wiener copies. -/
def singleCanonMeasure : Measure SingleCanonSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ unitWienerMeasure)

private lemma isProbabilityMeasure_singleCanonMeasure :
    IsProbabilityMeasure singleCanonMeasure := by
  have := isProbabilityMeasure_unitWienerMeasure
  dsimp only [singleCanonMeasure]; infer_instance

/-- Canonical 1D continuous Brownian motion on `ℝ≥0`, obtained by gluing independent Lévy–Ciesielski
copies on `[m, m + 1]` for `m : ℕ`. -/
def singleCanonBM (r : ℝ≥0) (ω : SingleCanonSpace) : ℝ :=
  (∑ m ∈ Finset.range ⌊(r : ℝ)⌋₊, unitBM 1 (ω m)) +
    unitBM ((r : ℝ) - (⌊(r : ℝ)⌋₊ : ℝ)) (ω ⌊(r : ℝ)⌋₊)

private lemma sum_range_floor_split (f : ℕ → ℝ → ℝ) (hf0 : ∀ m, f m 0 = 0)
    (r : ℝ≥0) {M : ℕ} (hM : ⌊(r : ℝ)⌋₊ < M) :
    ∑ m ∈ Finset.range M, f m (schauder0 ((r : ℝ) - (m : ℝ))) =
      (∑ m ∈ Finset.range ⌊(r : ℝ)⌋₊, f m 1) + f ⌊(r : ℝ)⌋₊ ((r : ℝ) - (⌊(r : ℝ)⌋₊ : ℝ)) := by
  set k := ⌊(r : ℝ)⌋₊
  have hk_le : (k : ℝ) ≤ (r : ℝ) := Nat.floor_le r.coe_nonneg
  have hk_lt : (r : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one (r : ℝ)
  have hsplit : Finset.range M = Finset.range (k + 1) ∪ Finset.Ico (k + 1) M := by
    ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) M) :=
    Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have htail : ∑ m ∈ Finset.Ico (k + 1) M, f m (schauder0 ((r : ℝ) - (m : ℝ))) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      have : (k : ℝ) + 1 ≤ m := by exact_mod_cast (Finset.mem_Ico.mp hm).1
      rw [schauder0_eq_zero_of_le (by linarith), hf0 m]
  rw [hsplit, Finset.sum_union hdisj, htail, add_zero, Finset.sum_range_succ,
    schauder0_eq_of_mem_Icc ⟨by linarith, by linarith⟩]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have : (m : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.mp hm
  rw [schauder0_eq_one_of_le (by linarith)]

private lemma singleCanonBM_eq_sum (r : ℝ≥0) (ω : SingleCanonSpace) {M : ℕ}
    (hM : ⌊(r : ℝ)⌋₊ < M) :
    singleCanonBM r ω = ∑ m ∈ Finset.range M, unitBM (schauder0 ((r : ℝ) - (m : ℝ))) (ω m) :=
  (sum_range_floor_split (fun m t ↦ unitBM t (ω m)) (fun m ↦ unitBM_zero (ω m)) r hM).symm

private lemma continuous_singleCanonBM (ω : SingleCanonSpace) :
    Continuous (fun r : ℝ≥0 ↦ singleCanonBM r ω) := by
  rw [continuous_iff_continuousAt]
  intro r₀; set M : ℕ := ⌊(r₀ : ℝ)⌋₊ + 1
  have hr₀ : r₀ ∈ Iio (M : ℝ≥0) := by
    change (r₀ : ℝ) < (M : ℝ); simpa [M] using Nat.lt_floor_add_one (r₀ : ℝ)
  have hcont : Continuous (fun r : ℝ≥0 ↦
      ∑ m ∈ Finset.range M, unitBM (schauder0 ((r : ℝ) - (m : ℝ))) (ω m)) :=
    continuous_sum_finset _ fun m _ ↦ (continuous_unitBM (ω m)).comp
      ((continuous_const.max (continuous_const.min continuous_id)).comp
        (NNReal.continuous_coe.sub continuous_const))
  refine hcont.continuousAt.congr ?_
  filter_upwards [isOpen_Iio.mem_nhds hr₀] with r hr
  exact (singleCanonBM_eq_sum r ω ((Nat.floor_lt r.coe_nonneg).mpr hr)).symm

/-- `singleCanonBM r` is measurable for every `r : ℝ≥0`. -/
theorem measurable_singleCanonBM (r : ℝ≥0) : Measurable (singleCanonBM r) := by
  rw [show singleCanonBM r = fun ω ↦ ∑ m ∈ Finset.range (⌊(r : ℝ)⌋₊ + 1),
      unitBM (schauder0 ((r : ℝ) - (m : ℝ))) (ω m) from
    funext fun ω ↦ singleCanonBM_eq_sum r ω (Nat.lt_succ_self _)]
  exact Finset.measurable_sum _ fun m _ ↦ (measurable_unitBM _).comp (measurable_pi_apply m)

/-- `singleCanonBM r` is strongly measurable for every `r : ℝ≥0`. -/
theorem stronglyMeasurable_singleCanonBM (r : ℝ≥0) : StronglyMeasurable (singleCanonBM r) :=
  (measurable_singleCanonBM r).stronglyMeasurable

private lemma sum_min_schauder0_eq {s t : ℝ≥0} {M : ℕ}
    (hs : ⌊(s : ℝ)⌋₊ < M) (ht : ⌊(t : ℝ)⌋₊ < M) :
    ∑ m ∈ Finset.range M, min (schauder0 ((s : ℝ) - (m : ℝ))) (schauder0 ((t : ℝ) - (m : ℝ))) =
      min (s : ℝ) (t : ℝ) := by
  wlog hst : s ≤ t generalizing s t
  · simp_rw [min_comm (schauder0 ((s : ℝ) - _))]; rw [min_comm]
    exact this ht hs (le_of_not_ge hst)
  have hst' : (s : ℝ) ≤ (t : ℝ) := hst
  rw [min_eq_left hst']
  simp_rw [show ∀ m : ℕ, min (schauder0 ((s : ℝ) - m)) (schauder0 ((t : ℝ) - m)) =
      schauder0 ((s : ℝ) - m) from fun m ↦
    min_eq_left (max_le_max_left 0 (min_le_min_left 1 (by linarith)))]
  rw [sum_range_floor_split (fun _ x ↦ x) (fun _ ↦ rfl) s hs]; simp

private lemma hasLaw_linearComb_singleCanonBM {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) (c : ι → ℝ) :
    (0 ≤ ∑ i, ∑ j, c i * c j * min (r i : ℝ) (r j : ℝ)) ∧
      HasLaw (fun ω ↦ ∑ i, c i * singleCanonBM (r i) ω)
        (gaussianReal 0 (∑ i, ∑ j, c i * c j * min (r i : ℝ) (r j : ℝ)).toNNReal)
        singleCanonMeasure := by
  have := isProbabilityMeasure_unitWienerMeasure
  set M : ℕ := Finset.univ.sup (fun i ↦ ⌊(r i : ℝ)⌋₊) + 1
  have hM : ∀ i : ι, ⌊(r i : ℝ)⌋₊ < M := fun i ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i ↦ ⌊(r i : ℝ)⌋₊) (Finset.mem_univ i))
  have hblock := fun m : ℕ ↦
    hasLaw_linearComb_unitBM (t := fun i ↦ schauder0 ((r i : ℝ) - m))
      (fun i ↦ schauder0_mem_Icc _) c
  let vm : ℕ → ℝ≥0 := fun m ↦
    (∑ i, ∑ j, c i * c j * min (schauder0 ((r i : ℝ) - m)) (schauder0 ((r j : ℝ) - m))).toNNReal
  have hsum_v : ((∑ m ∈ Finset.range M, vm m : ℝ≥0) : ℝ) =
      ∑ i, ∑ j, c i * c j * min (r i : ℝ) (r j : ℝ) := by
    rw [NNReal.coe_sum, Finset.sum_congr rfl fun m _ ↦ Real.coe_toNNReal _ (hblock m).1,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, sum_min_schauder0_eq (hM i) (hM j)]
  have hv : 0 ≤ ∑ i, ∑ j, c i * c j * min (r i : ℝ) (r j : ℝ) := hsum_v ▸ NNReal.coe_nonneg _
  refine ⟨hv, ?_⟩
  have hsum_law := hasLaw_sum_infinitePi unitWienerMeasure (Finset.range M)
    (fun m x ↦ ∑ i, c i * unitBM (schauder0 ((r i : ℝ) - m)) x) vm
    (fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (measurable_unitBM _))
    (fun m _ ↦ (hblock m).2)
  have hfun : (fun ω : SingleCanonSpace ↦
      ∑ m ∈ Finset.range M, ∑ i, c i * unitBM (schauder0 ((r i : ℝ) - m)) (ω m)) =
      fun ω ↦ ∑ i, c i * singleCanonBM (r i) ω := funext fun ω ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.mul_sum, ← singleCanonBM_eq_sum (r i) ω (hM i)]
  have hveq : ∑ m ∈ Finset.range M, vm m =
      (∑ i, ∑ j, c i * c j * min (r i : ℝ) (r j : ℝ)).toNNReal := by
    ext; rw [hsum_v, Real.coe_toNNReal _ hv]
  rwa [hfun, hveq] at hsum_law

/-- `singleCanonBM` is a pre-Brownian motion under `singleCanonMeasure`. -/
theorem isPreBrownianReal_singleCanonBM :
    IsPreBrownianReal singleCanonBM singleCanonMeasure := by
  have := isProbabilityMeasure_singleCanonMeasure
  have hgauss : IsGaussianProcess singleCanonBM singleCanonMeasure :=
    ⟨fun I ↦ ⟨(Measurable.of_eval fun i : I ↦ measurable_singleCanonBM i.1).aemeasurable,
      isGaussian_of_map_eq_gaussianReal fun L ↦ by
        set c : I → ℝ := fun i ↦ L (Pi.single i 1)
        obtain ⟨_, hlaw⟩ := hasLaw_linearComb_singleCanonBM (fun i : I ↦ i.1) c
        refine ⟨0, (∑ i, ∑ j, c i * c j * min (i.1 : ℝ) (j.1 : ℝ)).toNNReal, ?_⟩
        rw [Measure.map_map L.continuous.measurable
          (Measurable.of_eval (f := fun ω ↦ I.restrict (singleCanonBM · ω))
            fun i : I ↦ measurable_singleCanonBM i.1)]
        have hcomp : L ∘ (fun ω ↦ I.restrict (singleCanonBM · ω)) =
            fun ω ↦ ∑ i : I, c i * singleCanonBM i.1 ω := funext fun ω ↦ by
          have hvec : I.restrict (singleCanonBM · ω) =
              ∑ i : I, singleCanonBM i.1 ω • Pi.single i (1 : ℝ) := by
            ext j; simp [Pi.single_apply]
          change L (I.restrict (singleCanonBM · ω)) = _
          rw [hvec, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
        rw [hcomp]; exact hlaw.map_eq⟩⟩
  have heval : ∀ t : ℝ≥0, HasLaw (singleCanonBM t) (gaussianReal 0 t) singleCanonMeasure :=
    fun t ↦ by
    obtain ⟨_, hlaw⟩ := hasLaw_linearComb_singleCanonBM (fun _ : Unit ↦ t) (fun _ ↦ (1 : ℝ))
    have hfun : (fun ω ↦ ∑ _ : Unit, (1 : ℝ) * singleCanonBM t ω) = singleCanonBM t := by
      ext ω; simp
    rw [hfun, show (∑ _ : Unit, ∑ _ : Unit, (1 : ℝ) * 1 * min (t : ℝ) (t : ℝ)).toNNReal = t by
      ext; simp] at hlaw
    exact hlaw
  refine hgauss.isPreBrownianReal_of_covariance
    (fun t ↦ by rw [(heval t).integral_eq, integral_id_gaussianReal]) (fun s t hst ↦ ?_)
  obtain ⟨hv, hsub⟩ := hasLaw_linearComb_singleCanonBM (fun i : Fin 2 ↦ if i = 0 then s else t)
    (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else (-1 : ℝ))
  have hfun : (fun ω ↦ ∑ i : Fin 2, (if i = 0 then (1 : ℝ) else -1) *
      singleCanonBM (if i = 0 then s else t) ω) =
      fun ω ↦ singleCanonBM s ω - singleCanonBM t ω := by
    ext ω; simp [Fin.sum_univ_two, sub_eq_add_neg]
  rw [hfun] at hsub
  have hvar_sub : Var[fun ω ↦ singleCanonBM s ω - singleCanonBM t ω; singleCanonMeasure] =
      (t : ℝ) - (s : ℝ) := by
    rw [hsub.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hv]
    simp only [Fin.sum_univ_two, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, mul_one,
      mul_neg, neg_mul, neg_neg, min_self, min_eq_left (show (s : ℝ) ≤ t from hst),
      min_eq_right (show (s : ℝ) ≤ t from hst)]
    ring
  have hvar_exp := variance_fun_sub (heval s).hasGaussianLaw.memLp_two
    (heval t).hasGaussianLaw.memLp_two
  have hvs : Var[singleCanonBM s; singleCanonMeasure] = (s : ℝ) := by
    rw [(heval s).variance_eq, variance_id_gaussianReal]
  have hvt : Var[singleCanonBM t; singleCanonMeasure] = (t : ℝ) := by
    rw [(heval t).variance_eq, variance_id_gaussianReal]
  linarith

/-- Canonical `d`-dimensional Wiener space `Fin d → SingleCanonSpace`. -/
abbrev CanonWienerSpace (d : ℕ) : Type := Fin d → SingleCanonSpace

/-- Canonical `d`-dimensional Wiener product measure on `CanonWienerSpace d`. -/
def canonWienerMeasure (d : ℕ) : Measure (CanonWienerSpace d) :=
  Measure.pi (fun _ : Fin d ↦ singleCanonMeasure)

/-- Defining equation for `canonWienerMeasure`. -/
theorem canonWienerMeasure_def (d : ℕ) :
    canonWienerMeasure d = Measure.pi (fun _ : Fin d ↦ singleCanonMeasure) := by
  delta canonWienerMeasure; rfl

/-- `canonWienerMeasure d` is a probability measure. -/
theorem isProbabilityMeasure_canonWienerMeasure (d : ℕ) :
    IsProbabilityMeasure (canonWienerMeasure d) := by
  have := isProbabilityMeasure_singleCanonMeasure
  dsimp only [canonWienerMeasure]; infer_instance

/-- Coordinate `i` of the canonical `d`-dimensional continuous Brownian motion. -/
def canonBrownian {d : ℕ} (i : Fin d) (r : ℝ≥0) (ω : CanonWienerSpace d) : ℝ :=
  singleCanonBM r (ω i)

/-- Defining equation for `canonBrownian`. -/
theorem canonBrownian_def {d : ℕ} (i : Fin d) (r : ℝ≥0) (ω : CanonWienerSpace d) :
    canonBrownian i r ω = singleCanonBM r (ω i) := by
  delta canonBrownian; rfl

/-- Every coordinate path of `canonBrownian` is continuous everywhere. -/
theorem continuous_canonBrownian {d : ℕ} (i : Fin d) (ω : CanonWienerSpace d) :
    Continuous (fun r ↦ canonBrownian i r ω) :=
  continuous_singleCanonBM (ω i)

/-- Every coordinate of `canonBrownian` starts at `0`. -/
@[simp]
theorem canonBrownian_zero {d : ℕ} (i : Fin d) (ω : CanonWienerSpace d) :
    canonBrownian i 0 ω = 0 := by
  simp [canonBrownian, singleCanonBM, unitBM_zero]

/-- `canonBrownian i r` is measurable for every coordinate `i` and time `r`. -/
theorem measurable_canonBrownian {d : ℕ} (i : Fin d) (r : ℝ≥0) :
    Measurable (canonBrownian i r) :=
  (measurable_singleCanonBM r).comp (measurable_pi_apply i)

/-- Joint natural filtration of the `d` independent coordinates on `CanonWienerSpace d`. -/
def canonWienerFiltration (d : ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (CanonWienerSpace d)) where
  seq s := ⨆ i : Fin d,
    (Filtration.natural singleCanonBM stronglyMeasurable_singleCanonBM s).comap (fun ω ↦ ω i)
  mono' _ _ hst := iSup_mono fun _ ↦ MeasurableSpace.comap_mono
    ((Filtration.natural singleCanonBM stronglyMeasurable_singleCanonBM).mono hst)
  le' s := iSup_le fun i ↦
    (MeasurableSpace.comap_mono
      ((Filtration.natural singleCanonBM stronglyMeasurable_singleCanonBM).le s)).trans
      (measurable_pi_apply i).comap_le

/-- Defining equation for `canonWienerFiltration`. -/
theorem canonWienerFiltration_def (d : ℕ) (s : ℝ≥0) :
    canonWienerFiltration d s = ⨆ i : Fin d,
      (Filtration.natural singleCanonBM stronglyMeasurable_singleCanonBM s).comap
        (fun ω ↦ ω i) := by
  delta canonWienerFiltration; rfl

private lemma indep_iSup_comap_pi {d : ℕ} {α : Type*} [mα : MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P]
    (m₁ m₂ : MeasurableSpace α) (hm₁ : m₁ ≤ mα) (hm₂ : m₂ ≤ mα) (hind : Indep m₁ m₂ P) :
    @Indep (Fin d → α) (⨆ i : Fin d, m₁.comap (fun ω : Fin d → α ↦ ω i))
      (⨆ i : Fin d, m₂.comap (fun ω : Fin d → α ↦ ω i))
      (@MeasurableSpace.pi (Fin d) (fun _ ↦ α) (fun _ ↦ mα))
      (@Measure.pi (Fin d) (fun _ ↦ α) _ (fun _ ↦ mα) (fun _ ↦ P)) := by
  let : MeasurableSpace α := mα
  let S : MeasurableSpace α → Set (Set (Fin d → α)) := fun m ↦
    {E | ∃ A : Fin d → Set α, (∀ i, MeasurableSet[m] (A i)) ∧ E = Set.univ.pi A}
  have hpi : ∀ m, IsPiSystem (S m) := fun m ↦ by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨A', hA', rfl⟩ _
    exact ⟨fun i ↦ A i ∩ A' i, fun i ↦ (hA i).inter (hA' i), by ext x; simp [forall_and]⟩
  have hgen : ∀ m, (⨆ i : Fin d, m.comap (fun ω : Fin d → α ↦ ω i)) =
      MeasurableSpace.generateFrom (S m) := fun m ↦ le_antisymm
    (iSup_le fun i ↦ by
      rintro _ ⟨E, hE, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨fun j ↦ if j = i then E else Set.univ,
          fun j ↦ by dsimp only; split_ifs; exacts [hE, MeasurableSet.univ], ?_⟩
      ext x; simp only [mem_preimage, mem_univ_pi]
      exact ⟨fun hx j ↦ by split_ifs with h; exacts [h ▸ hx, trivial],
        fun hx ↦ by simpa using hx i⟩)
    (MeasurableSpace.generateFrom_le (by
      rintro _ ⟨A, hA, rfl⟩
      rw [show Set.univ.pi A = ⋂ i : Fin d, (fun ω : Fin d → α ↦ ω i) ⁻¹' A i by ext x; simp]
      exact MeasurableSet.iInter fun i ↦
        le_iSup (fun j : Fin d ↦ m.comap (fun ω : Fin d → α ↦ ω j)) i _ ⟨A i, hA i, rfl⟩))
  have hle : ∀ m, m ≤ mα → (⨆ i : Fin d, m.comap (fun ω : Fin d → α ↦ ω i)) ≤
      @MeasurableSpace.pi (Fin d) (fun _ ↦ α) (fun _ ↦ mα) := fun m hm ↦
    iSup_le fun i ↦ (MeasurableSpace.comap_mono hm).trans
      (@measurable_pi_apply (Fin d) (fun _ ↦ α) (fun _ ↦ mα) i).comap_le
  refine IndepSets.indep (_mΩ := @MeasurableSpace.pi (Fin d) (fun _ ↦ α) (fun _ ↦ mα))
    (μ := @Measure.pi (Fin d) (fun _ ↦ α) _ (fun _ ↦ mα) (fun _ ↦ P))
    (hle m₁ hm₁) (hle m₂ hm₂) (hpi m₁) (hpi m₂) (hgen m₁) (hgen m₂) ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  rw [show Set.univ.pi A ∩ Set.univ.pi B = Set.univ.pi (fun i ↦ A i ∩ B i) by
      ext x; simp [forall_and],
    Measure.pi_pi, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (Indep_iff _ _ _).mp hind (A i) (B i) (hA i) (hB i)

/-- The canonical `d`-dimensional Brownian motion satisfies `IsIndepFilteredBrownian` relative to
`canonWienerFiltration d` and `canonWienerMeasure d`. -/
theorem isIndepFilteredBrownian_canonBrownian (d : ℕ) :
    IsIndepFilteredBrownian (canonWienerFiltration d) (canonBrownian (d := d))
      (canonWienerMeasure d) := by
  have := isProbabilityMeasure_singleCanonMeasure
  have := isProbabilityMeasure_canonWienerMeasure d
  have h1d := isPreBrownianReal_singleCanonBM.isFilteredPreBrownianReal_natural
    stronglyMeasurable_singleCanonBM
  have hind_vec : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (⨆ i : Fin d, MeasurableSpace.comap
          (fun ω : CanonWienerSpace d ↦ canonBrownian i t ω - canonBrownian i s ω) inferInstance)
        (canonWienerFiltration d s) (canonWienerMeasure d) := fun s t hst ↦ by
    have h0 := indep_iSup_comap_pi (d := d) singleCanonMeasure
      (MeasurableSpace.comap (singleCanonBM t - singleCanonBM s) inferInstance)
      (Filtration.natural singleCanonBM stronglyMeasurable_singleCanonBM s)
      ((measurable_singleCanonBM t).sub (measurable_singleCanonBM s)).comap_le
      ((Filtration.natural singleCanonBM stronglyMeasurable_singleCanonBM).le s)
      (h1d.indep_sub hst)
    have hEq : (⨆ i : Fin d, MeasurableSpace.comap
          (fun ω : CanonWienerSpace d ↦ canonBrownian i t ω - canonBrownian i s ω) inferInstance) =
        ⨆ i : Fin d, (MeasurableSpace.comap (singleCanonBM t - singleCanonBM s) inferInstance).comap
          (fun ω : CanonWienerSpace d ↦ ω i) :=
      iSup_congr fun i ↦ by rw [MeasurableSpace.comap_comp]; rfl
    rwa [hEq]
  refine
    { isProbability := isProbabilityMeasure_canonWienerMeasure d
      coord := fun i ↦
        { hasLaw := fun I ↦
            (isPreBrownianReal_singleCanonBM.hasLaw I).comp
              (measurePreserving_eval (fun _ : Fin d ↦ singleCanonMeasure) i).hasLaw
          adapted := fun s ↦
            ((h1d.adapted s).comp (comap_measurable (fun ω : CanonWienerSpace d ↦ ω i))).mono
              (le_iSup (fun j : Fin d ↦
                (Filtration.natural singleCanonBM stronglyMeasurable_singleCanonBM s).comap
                  (fun ω : CanonWienerSpace d ↦ ω j)) i) le_rfl
          indep_sub := fun s t hst ↦
            indep_of_indep_of_le_left (hind_vec hst)
              (le_iSup (fun j : Fin d ↦ MeasurableSpace.comap
                (fun ω : CanonWienerSpace d ↦ canonBrownian j t ω - canonBrownian j s ω)
                inferInstance) i) }
      ae_continuous := fun i ↦ ae_of_all _ (continuous_canonBrownian i)
      iIndep_sub := fun s t _ ↦
        iIndepFun_pi (μ := fun _ : Fin d ↦ singleCanonMeasure)
          (X := fun _ x ↦ singleCanonBM t x - singleCanonBM s x)
          (fun _ ↦ ((measurable_singleCanonBM t).sub (measurable_singleCanonBM s)).aemeasurable)
      indep_sub_past := fun s t hst ↦ by
        refine indep_of_indep_of_le_left (hind_vec hst) ?_
        let mVec : MeasurableSpace (CanonWienerSpace d) :=
          ⨆ i : Fin d, MeasurableSpace.comap
            (fun ω : CanonWienerSpace d ↦ canonBrownian i t ω - canonBrownian i s ω) inferInstance
        exact ((@measurable_pi_iff _ _ _ mVec _ _).mpr fun i ↦
          (comap_measurable
            (fun ω : CanonWienerSpace d ↦ canonBrownian i t ω - canonBrownian i s ω)).mono
            (le_iSup (fun j : Fin d ↦ MeasurableSpace.comap
              (fun ω : CanonWienerSpace d ↦ canonBrownian j t ω - canonBrownian j s ω)
              inferInstance) i) le_rfl).comap_le }

end Papers.arxiv_2605_24485

end
