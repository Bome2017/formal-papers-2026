module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, Edgar Dobriban, Eric
   Tchetgen Tchetgen, "Sharp Minimax Theory for Randomized Experiments", arXiv:2608.13822,
   https://arxiv.org/abs/2608.13822. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13822.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Rademacher Sum Distribution and Binomial Identities

Support, symmetry, binomial representation, recursion identities, and first/second moment
formulas for `rademacherSumPMF` and the shifted binomial kernel `radProb`, used to prove the
discrete Van Trees inequality in `Papers/arxiv_2608_13822/DiscreteVanTrees.lean`.

## Source correspondence

* `main.tex`:
  - `lemma:discrete_van_trees` (lines 775–821): binomial probabilities `P_k(j)` (`radProb`),
    recursion identity `radProb_succ_identity`, centered moments `radProb_mean_centered` and
    `radProb_second_moment`, and Rademacher symmetry `rademacherSumPMF_neg`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_13822

/-! ### Rademacher Sum Evaluation, Symmetry, and Second Moment -/

/-- One-step recursion for the real probability weights of `rademacherSumPMF`. -/
theorem rademacherSumPMF_succ_apply (r : ℕ) (u : ℤ) :
    (rademacherSumPMF (r + 1) u).toReal =
      2⁻¹ * (rademacherSumPMF r (u - 1)).toReal +
        2⁻¹ * (rademacherSumPMF r (u + 1)).toReal := by
  rw [rademacherSumPMF_succ, PMF.bind_apply]
  have hterm : ∀ v : ℤ,
      rademacherSumPMF r v * (rademacherStepPMF.map fun e ↦ v + e) u =
        if v = u - 1 then rademacherSumPMF r (u - 1) * (2 : ℝ≥0∞)⁻¹
        else if v = u + 1 then rademacherSumPMF r (u + 1) * (2 : ℝ≥0∞)⁻¹
        else 0 := fun v ↦ by
    have hmap : (rademacherStepPMF.map fun e ↦ v + e) u = rademacherStepPMF (u - v) := by
      rw [PMF.map_apply, tsum_eq_single (u - v)]
      · split_ifs with h
        · rfl
        · exact absurd (by omega) h
      · intro e he
        split_ifs with h
        · exact absurd (by omega) he
        · rfl
    rw [hmap, rademacherStepPMF_apply]
    by_cases h1 : v = u - 1
    · subst h1
      have hsub : u - (u - 1) = 1 := by omega
      simp [hsub]
    · by_cases h2 : v = u + 1
      · subst h2
        have hsub : u - (u + 1) = -1 := by omega
        simp [h1, hsub]
      · have hne1 : u - v ≠ 1 := by omega
        have hne2 : u - v ≠ -1 := by omega
        simp [h1, h2, hne1, hne2]
  have htsum :
      (∑' v : ℤ, rademacherSumPMF r v * (rademacherStepPMF.map fun e ↦ v + e) u) =
        ∑ v ∈ ({u - 1, u + 1} : Finset ℤ),
          rademacherSumPMF r v * (rademacherStepPMF.map fun e ↦ v + e) u := by
    rw [tsum_eq_sum (s := ({u - 1, u + 1} : Finset ℤ))]
    intro v hv
    rw [hterm v]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [hv.1, hv.2]
  rw [htsum, Finset.sum_pair (by omega), hterm (u - 1), hterm (u + 1)]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hfin1 : rademacherSumPMF r (u - 1) * (2 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by simp)
  have hfin2 : rademacherSumPMF r (u + 1) * (2 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by simp)
  rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num
  ring

/-- Symmetry of `rademacherSumPMF` under sign reversal. -/
theorem rademacherSumPMF_neg (r : ℕ) (u : ℤ) :
    (rademacherSumPMF r (-u)).toReal = (rademacherSumPMF r u).toReal := by
  induction r generalizing u with
  | zero =>
    by_cases hu : u = 0 <;> simp [rademacherSumPMF_zero, PMF.pure_apply, hu]
  | succ r ih =>
    rw [rademacherSumPMF_succ_apply, rademacherSumPMF_succ_apply]
    have h1 : -u - 1 = -(u + 1) := by omega
    have h2 : -u + 1 = -(u - 1) := by omega
    rw [h1, h2, ih (u + 1), ih (u - 1)]
    ring

/-- Explicit binomial sum representation of `(rademacherSumPMF r u).toReal`. -/
theorem rademacherSumPMF_toReal_eq (r : ℕ) (u : ℤ) :
    (rademacherSumPMF r u).toReal =
      ∑ j ∈ Finset.range (r + 1),
        if u = (r : ℤ) - 2 * (j : ℤ) then (2 : ℝ) ^ (-(r : ℤ)) * (r.choose j : ℝ) else 0 := by
  induction r generalizing u with
  | zero =>
    rw [rademacherSumPMF_zero, PMF.pure_apply]
    by_cases hu : u = 0 <;> simp [hu]
  | succ r ih =>
    rw [rademacherSumPMF_succ_apply, ih (u - 1), ih (u + 1)]
    rw [Finset.mul_sum, Finset.mul_sum]
    have hpow_half : (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(r : ℤ)) = (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ (by norm_num)]
      congr 1; omega
    have hs1 :
        (∑ j ∈ Finset.range (r + 1),
            2⁻¹ * (if u - 1 = (r : ℤ) - 2 * (j : ℤ) then
              (2 : ℝ) ^ (-(r : ℤ)) * (r.choose j : ℝ) else 0)) =
          ∑ j ∈ Finset.range (r + 2),
            if u = ((r + 1 : ℕ) : ℤ) - 2 * (j : ℤ) then
              (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) * (r.choose j : ℝ) else 0 := by
      rw [Finset.sum_range_succ (n := r + 1)]
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r), Nat.cast_zero, mul_zero, ite_self,
        add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq :
          (u - 1 = (r : ℤ) - 2 * (j : ℤ)) ↔ (u = ((r + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) := by
        omega
      by_cases h : u - 1 = (r : ℤ) - 2 * (j : ℤ)
      · have h' : u = ((r + 1 : ℕ) : ℤ) - 2 * (j : ℤ) := heq.mp h
        rw [ite_eq_left_iff.mpr (fun hne ↦ absurd h hne),
          ite_eq_left_iff.mpr (fun hne ↦ absurd h' hne), ← mul_assoc, hpow_half]
      · have h' : ¬ u = ((r + 1 : ℕ) : ℤ) - 2 * (j : ℤ) := fun hu ↦ h (heq.mpr hu)
        rw [ite_eq_right_iff.mpr (fun he ↦ absurd he h),
          ite_eq_right_iff.mpr (fun he ↦ absurd he h'), mul_zero]
    have hs2 :
        (∑ j ∈ Finset.range (r + 1),
            2⁻¹ * (if u + 1 = (r : ℤ) - 2 * (j : ℤ) then
              (2 : ℝ) ^ (-(r : ℤ)) * (r.choose j : ℝ) else 0)) =
          ∑ j ∈ Finset.range (r + 2),
            if u = ((r + 1 : ℕ) : ℤ) - 2 * (j : ℤ) then
              (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) *
                (if 1 ≤ j then (r.choose (j - 1) : ℝ) else 0) else 0 := by
      rw [Finset.sum_range_succ' (n := r + 1)]
      have hzero :
          (if u = ((r + 1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) then
              (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) *
                (if 1 ≤ (0 : ℕ) then (r.choose (0 - 1) : ℝ) else 0)
            else 0) = 0 := by
        split_ifs with h1 h2
        · exact absurd h2 (Nat.not_succ_le_zero 0)
        · simp
        · rfl
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq : (u + 1 = (r : ℤ) - 2 * (j : ℤ)) ↔
          (u = ((r + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) := by
        omega
      by_cases h : u + 1 = (r : ℤ) - 2 * (j : ℤ)
      · have h' : u = ((r + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ) := heq.mp h
        rw [ite_eq_left_iff.mpr (fun hne ↦ absurd h hne),
          ite_eq_left_iff.mpr (fun hne ↦ absurd h' hne),
          ite_eq_left_iff.mpr (fun hne ↦ absurd (Nat.le_add_left 1 j) hne),
          Nat.add_sub_cancel, ← mul_assoc, hpow_half]
      · have h' : ¬ u = ((r + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ) := fun hu ↦ h (heq.mpr hu)
        rw [ite_eq_right_iff.mpr (fun he ↦ absurd he h),
          ite_eq_right_iff.mpr (fun he ↦ absurd he h'), mul_zero]
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hu : u = ((r + 1 : ℕ) : ℤ) - 2 * (j : ℤ)
    · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hu hne),
        ite_eq_left_iff.mpr (fun hne ↦ absurd hu hne),
        ite_eq_left_iff.mpr (fun hne ↦ absurd hu hne)]
      cases j with
      | zero => simp
      | succ j =>
        simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
        rw [Nat.choose_succ_succ']
        push_cast
        ring
    · rw [ite_eq_right_iff.mpr (fun he ↦ absurd he hu),
        ite_eq_right_iff.mpr (fun he ↦ absurd he hu),
        ite_eq_right_iff.mpr (fun he ↦ absurd he hu), add_zero]

/-- Vanishing of `(rademacherSumPMF r u).toReal` outside `[-r, r]`. -/
theorem rademacherSumPMF_toReal_eq_zero_of_not_mem (r : ℕ) {u : ℤ}
    (hu : u ∉ Finset.Icc (-(r : ℤ)) r) : (rademacherSumPMF r u).toReal = 0 := by
  rw [rademacherSumPMF_toReal_eq]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [ite_eq_right_iff]
  intro heq
  exfalso
  apply hu
  rw [Finset.mem_Icc]
  omega

/-- Second moment of `rademacherSumPMF r` written as a finite sum over `[-r, r]`. -/
theorem rademacherSumPMF_second_moment_Icc (r : ℕ) :
    ∑ u ∈ Finset.Icc (-(r : ℤ)) r, (rademacherSumPMF r u).toReal * (u : ℝ) ^ 2 = (r : ℝ) := by
  induction r with
  | zero => simp [rademacherSumPMF_zero]
  | succ r ih =>
    have hsplit :
        (∑ u ∈ Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ),
            (rademacherSumPMF (r + 1) u).toReal * (u : ℝ) ^ 2) =
          (2⁻¹ * ∑ u ∈ Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ),
              (rademacherSumPMF r (u - 1)).toReal * (u : ℝ) ^ 2) +
            (2⁻¹ * ∑ u ∈ Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ),
              (rademacherSumPMF r (u + 1)).toReal * (u : ℝ) ^ 2) := by
      simp_rw [rademacherSumPMF_succ_apply, add_mul, Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum]
    have hshift1 :
        ∑ u ∈ Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ),
            (rademacherSumPMF r (u - 1)).toReal * (u : ℝ) ^ 2 =
          ∑ v ∈ Finset.Icc (-(r : ℤ)) r,
            (rademacherSumPMF r v).toReal * ((v : ℝ) + 1) ^ 2 := by
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
        Finset.Icc (-(r : ℤ) + 1) ((r : ℤ) + 1) ⊆
          Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ))]
      · refine Finset.sum_bij (fun u _ ↦ u - 1) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_)
          (fun v hv ↦ ⟨v + 1, ?_, by omega⟩) (fun u _ ↦ ?_)
        · simp only [Finset.mem_Icc] at hu ⊢; omega
        · omega
        · simp only [Finset.mem_Icc] at hv ⊢; omega
        · have : ((u : ℤ) : ℝ) = (((u - 1 : ℤ) : ℝ) + 1) := by push_cast; ring
          rw [this]
      · intro u _ hu
        have hzero := rademacherSumPMF_toReal_eq_zero_of_not_mem r (u := u - 1) (by
          simp only [Finset.mem_Icc] at hu ⊢; omega)
        simp [hzero]
    have hshift2 :
        ∑ u ∈ Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ),
            (rademacherSumPMF r (u + 1)).toReal * (u : ℝ) ^ 2 =
          ∑ v ∈ Finset.Icc (-(r : ℤ)) r,
            (rademacherSumPMF r v).toReal * ((v : ℝ) - 1) ^ 2 := by
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
        Finset.Icc (-(r : ℤ) - 1) ((r : ℤ) - 1) ⊆
          Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ))]
      · refine Finset.sum_bij (fun u _ ↦ u + 1) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_)
          (fun v hv ↦ ⟨v - 1, ?_, by omega⟩) (fun u _ ↦ ?_)
        · simp only [Finset.mem_Icc] at hu ⊢; omega
        · omega
        · simp only [Finset.mem_Icc] at hv ⊢; omega
        · have : ((u : ℤ) : ℝ) = (((u + 1 : ℤ) : ℝ) - 1) := by push_cast; ring
          rw [this]
      · intro u _ hu
        have hzero := rademacherSumPMF_toReal_eq_zero_of_not_mem r (u := u + 1) (by
          simp only [Finset.mem_Icc] at hu ⊢; omega)
        simp [hzero]
    have hprob : ∑ v ∈ Finset.Icc (-(r : ℤ)) r, (rademacherSumPMF r v).toReal = 1 := by
      have hts : (∑' v : ℤ, rademacherSumPMF r v) =
          ∑ v ∈ Finset.Icc (-(r : ℤ)) r, rademacherSumPMF r v := by
        refine tsum_eq_sum fun v hv ↦ ?_
        by_contra hne
        have htr : (rademacherSumPMF r v).toReal ≠ 0 :=
          ENNReal.toReal_ne_zero.mpr ⟨hne, PMF.apply_ne_top _ _⟩
        exact htr (rademacherSumPMF_toReal_eq_zero_of_not_mem r hv)
      have hsum_enn : ∑ v ∈ Finset.Icc (-(r : ℤ)) r, rademacherSumPMF r v = 1 := by
        rw [← hts]
        exact PMF.tsum_coe _
      rw [← ENNReal.toReal_sum (fun v _ ↦ PMF.apply_ne_top _ _), hsum_enn, ENNReal.toReal_one]
    rw [hsplit, hshift1, hshift2]
    have hcomb :
        2⁻¹ * (∑ v ∈ Finset.Icc (-(r : ℤ)) r, (rademacherSumPMF r v).toReal * ((v : ℝ) + 1) ^ 2) +
          2⁻¹ * (∑ v ∈ Finset.Icc (-(r : ℤ)) r,
            (rademacherSumPMF r v).toReal * ((v : ℝ) - 1) ^ 2) =
          ∑ v ∈ Finset.Icc (-(r : ℤ)) r,
            (rademacherSumPMF r v).toReal * ((v : ℝ) ^ 2 + 1) := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hcomb]
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, ih, hprob]
    push_cast
    ring

/-! ### Shifted Binomial Kernel `radProb` and Moment Identities -/

/-- Binomial probability `P_k(j) = 2^{-(n - k)} \binom{n - k}{j}` on `0 ≤ j ≤ n - k`,
extended by `0` for `j > n - k`. -/
def radProb (n k j : ℕ) : ℝ :=
  if j ≤ n - k then (2 : ℝ) ^ (-((n - k : ℕ) : ℤ)) * ((n - k).choose j : ℝ) else 0

/-- Definitional unfolding of `radProb`. -/
lemma radProb_def (n k j : ℕ) :
    radProb n k j =
      if j ≤ n - k then (2 : ℝ) ^ (-((n - k : ℕ) : ℤ)) * ((n - k).choose j : ℝ) else 0 := by
  simp only [radProb]

/-- Evaluation of `radProb` on its support `j ≤ n - k`. -/
lemma radProb_eq_of_le {n k j : ℕ} (hj : j ≤ n - k) :
    radProb n k j = (2 : ℝ) ^ (-((n - k : ℕ) : ℤ)) * ((n - k).choose j : ℝ) := by
  rw [radProb_def, ite_eq_left_iff.mpr fun h ↦ absurd hj h]

/-- Vanishing of `radProb` outside `j ≤ n - k`. -/
lemma radProb_eq_zero_of_lt {n k j : ℕ} (hj : n - k < j) : radProb n k j = 0 := by
  rw [radProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hj)]

/-- Nonnegativity of `radProb`. -/
theorem radProb_nonneg (n k j : ℕ) : 0 ≤ radProb n k j := by
  rw [radProb_def]
  split_ifs <;> positivity

/-- Positivity characterization of `radProb`. -/
theorem radProb_pos_iff {n k j : ℕ} : 0 < radProb n k j ↔ j ≤ n - k := by
  rw [radProb_def]
  split_ifs with hj
  · exact iff_of_true (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos hj))) hj
  · exact iff_of_false (lt_irrefl 0) hj

/-- Total mass identity `∑_{j=0}^n P_k(j) = 1` for `k ≤ n`. -/
theorem radProb_sum_eq_one {n k : ℕ} (hk : k ≤ n) :
    ∑ j ∈ Finset.range (n + 1), radProb n k j = 1 := by
  have hsub : Finset.range (n - k + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub fun j hj1 hj2 ↦ by
    simp only [Finset.mem_range] at hj1 hj2
    exact radProb_eq_zero_of_lt (by omega)]
  have h1 : ∑ j ∈ Finset.range (n - k + 1), radProb n k j =
      (2 : ℝ) ^ (-((n - k : ℕ) : ℤ)) * ∑ j ∈ Finset.range (n - k + 1), ((n - k).choose j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    exact radProb_eq_of_le (by omega)
  rw [h1, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat, zpow_neg,
    zpow_natCast]
  exact inv_mul_cancel₀ (by positivity)

/-- Binomial ratio identity `(n - k) P_{k+1}(j) = 2 (n - k - j) P_k(j)` for `k < n`. -/
theorem radProb_succ_identity {n k j : ℕ} (hk : k < n) :
    ((n - k : ℕ) : ℝ) * radProb n (k + 1) j =
      2 * (((n - k : ℕ) : ℝ) - (j : ℝ)) * radProb n k j := by
  rw [radProb_def, radProb_def]
  set m := n - (k + 1)
  have hm : n - k = m + 1 := by omega
  rw [hm]
  by_cases hj : j ≤ m
  · have hj2 : j ≤ m + 1 := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hj2 h)]
    have hch : m.choose j * (m + 1) = (m + 1).choose j * (m + 1 - j) :=
      Nat.choose_mul_succ_eq m j
    have hchR : (m.choose j : ℝ) * ((m + 1 : ℕ) : ℝ) =
        ((m + 1).choose j : ℝ) * ((m + 1 : ℕ) - (j : ℝ)) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hch
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj2] at hcast
      exact hcast
    have hpow : (2 : ℝ) ^ (-(m : ℤ)) = 2 * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
      rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    calc ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (-(m : ℤ)) * (m.choose j : ℝ))
        = (2 : ℝ) ^ (-(m : ℤ)) * ((m.choose j : ℝ) * ((m + 1 : ℕ) : ℝ)) := by ring
      _ = (2 * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) *
            (((m + 1).choose j : ℝ) * ((m + 1 : ℕ) - (j : ℝ))) := by rw [hpow, hchR]
      _ = 2 * (((m + 1 : ℕ) : ℝ) - (j : ℝ)) *
            ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * ((m + 1).choose j : ℝ)) := by ring
  · by_cases hj2 : j ≤ m + 1
    · have hjeq : j = m + 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
        ite_eq_left_iff.mpr (fun h ↦ absurd hj2 h), hjeq]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj2)]
      ring

/-- Centered first moment `E[r - 2 J] = 0` for `J ~ Bin(r, 1/2)`. -/
theorem radProb_mean_centered (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1),
        ((2 : ℝ) ^ (-(r : ℤ)) * (r.choose j : ℝ)) * ((r : ℝ) - 2 * (j : ℝ)) = 0 := by
  let S := ∑ j ∈ Finset.range (r + 1),
    ((2 : ℝ) ^ (-(r : ℤ)) * (r.choose j : ℝ)) * ((r : ℝ) - 2 * (j : ℝ))
  have hS : S = -S := by
    change S = -∑ j ∈ Finset.range (r + 1),
      ((2 : ℝ) ^ (-(r : ℤ)) * (r.choose j : ℝ)) * ((r : ℝ) - 2 * (j : ℝ))
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ r - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun j hj ↦ ⟨r - j, ?_, ?_⟩) (fun j hj ↦ ?_)
    · simp only [Finset.mem_range] at hj ⊢; omega
    · simp only [Finset.mem_range] at hj₁ hj₂; omega
    · simp only [Finset.mem_range] at hj ⊢; omega
    · simp only [Finset.mem_range] at hj; omega
    · simp only [Finset.mem_range] at hj
      have hjr : j ≤ r := by omega
      rw [Nat.choose_symm hjr]
      have hcast : ((r - j : ℕ) : ℝ) = (r : ℝ) - (j : ℝ) := Nat.cast_sub hjr
      rw [hcast]
      ring
  linarith

/-- Centered second moment `E[(r - 2 J)^2] = r` for `J ~ Bin(r, 1/2)`. -/
theorem radProb_second_moment (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1),
        ((2 : ℝ) ^ (-(r : ℤ)) * (r.choose j : ℝ)) * ((r : ℝ) - 2 * (j : ℝ)) ^ 2 = (r : ℝ) := by
  have h1 :
      ∑ j ∈ Finset.range (r + 1),
          ((2 : ℝ) ^ (-(r : ℤ)) * (r.choose j : ℝ)) * ((r : ℝ) - 2 * (j : ℝ)) ^ 2 =
        ∑ u ∈ Finset.Icc (-(r : ℤ)) r, (rademacherSumPMF r u).toReal * (u : ℝ) ^ 2 := by
    symm
    simp_rw [rademacherSumPMF_toReal_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hmem : (r : ℤ) - 2 * (j : ℤ) ∈ Finset.Icc (-(r : ℤ)) r := by
      rw [Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single ((r : ℤ) - 2 * (j : ℤ))]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      push_cast
      ring
    · intro u _ hu
      rw [ite_eq_right_iff.mpr (fun he ↦ absurd he hu), zero_mul]
    · intro hnot
      exact absurd hmem hnot
  exact h1.trans (rademacherSumPMF_second_moment_Icc r)

end Papers.arxiv_2608_13822
