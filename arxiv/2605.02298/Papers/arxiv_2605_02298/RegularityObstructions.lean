module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, "On the approximation of
   permutons", arXiv:2605.02298 (v1), https://arxiv.org/abs/2605.02298. Original paper copyright
   (c) 2026 Balázs Maga, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.PNat.Defs
public import Papers.arxiv_2605_02298.BrownianLipschitz
public import Papers.arxiv_2605_02298.Defs
public import Papers.arxiv_2605_02298.InflationApprox
public import Papers.arxiv_2605_02298.InflationLimit
public import Papers.arxiv_2605_02298.MonotoneCurveApprox
public import Papers.arxiv_2605_02298.UniversalApprox

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.Real

/-!
# Regularity Obstructions, Monotone Curve `Θ(1/n)` Bound, and Brownian Lower Bound

This module formalizes Theorem 1.3 parts (1)–(2), the full Theorem 1.1(3) `Θ(1 / n)` equivalence
and unified Theorem 1.1 and Theorem 1.3 assemblies, together with Theorem 1.5 of Balázs Maga,
*"On the approximation of permutons"*, `arXiv:2605.02298v1`, all proved under standard Lean axioms
using the discrepancy and Maazoun Brownian-separable-permuton theorems in `PaperLib`:

1. **Local Schmidt lower bound and subsequence oscillation (Theorem 1.3(1))**:
   - `rectDist_empiricalPermuton_mul_ge` proves that refining any `π₀ ∈ Sym(n)` to any permutation
     `π ∈ Sym(l * n)` incurs rectangular error at least `c₁ * log l / (l * n)` for `l ≥ L₀` by
     localizing to a single base square of `π₀` and applying Schmidt's 2D star-discrepancy theorem.
   - `exists_subseq_superlinear_lower_of_subseq_littleO` and `regular_not_approximable_part1`
     deduce that if `D_n(μ) = o(1 / n)` along a strictly increasing subsequence, then
     `D_n(μ) = ω(1 / n)` along another strictly increasing subsequence.
   - `exists_inv_le_permApproxError_of_upper` deduces that if `D_n(μ) = O(1 / n)` for all `n ≥ 1`
     and `D_n(μ) > 0` for every `n ≥ 1`, then `D_n(μ) = Ω(1 / n)`.
2. **Pointwise Hölder and Lipschitz obstructions (Theorem 1.3(2))**:
   - `isPointwiseHolderAt_one_iff_isPointwiseLipschitzAt` identifies `1`-Hölder continuity at `x`
     with pointwise Lipschitz continuity at `x`.
   - `regular_not_approximable_holder` (and `regular_not_approximable_holder_of_measurePreserving`)
     proves the two-sided Hölder-cusp avoidance lower bound `D_n(μ_f) ≥ c * n ^ (-1 / α)` whenever
     `f` is pointwise `α`-Hölder (`0 < α ≤ 1`) at some `x ∈ [0, 1]`.
   - `regular_not_approximable_lipschitz` specializes to `α = 1`, ruling out superlinear
     approximation along any subsequence when `f` has a pointwise Lipschitz point.
3. **Biased Brownian separable permuton lower bound (Theorem 1.5)**:
   - `brownian_separable_permApproxError_omega` combines Lemma 1.4
     (`ae_exists_lipschitzAt_brownianSeparable`) with `regular_not_approximable_lipschitz` to show
     that almost surely `D_n(μ^p) = Ω(1 / n)` for every bias `p ∈ [0, 1]`.
4. **Full `Θ(1 / n)` monotone curve bound and unified Theorems 1.1 and 1.3**:
   - `hasFiniteMonotoneCurveCover_id` verifies non-vacuity of `HasFiniteMonotoneCurveCover` on
     `ProbabilityTheory.Permuton.id`.
   - `monotoneCurveCover_permApproxError_theta` combines the monotone-curve `O(1 / n)` upper bound
     and positivity with `exists_inv_le_permApproxError_of_upper` to establish `D_n(μ) = Θ(1 / n)`.
   - `universal_approximability` and `regular_not_approximable` assemble Theorems 1.1 and 1.3.

## Main declarations

* `Papers.«arxiv-2605.02298».rectDist_empiricalPermuton_mul_ge`,
  `Papers.«arxiv-2605.02298».exists_subseq_superlinear_lower_of_subseq_littleO`,
  `Papers.«arxiv-2605.02298».regular_not_approximable_part1`,
  `Papers.«arxiv-2605.02298».regular_not_approximable_part1_isLittleO`,
  `Papers.«arxiv-2605.02298».exists_inv_le_permApproxError_of_upper`.
* `Papers.«arxiv-2605.02298».isPointwiseHolderAt_one_iff_isPointwiseLipschitzAt`,
  `Papers.«arxiv-2605.02298».regular_not_approximable_holder_of_measurePreserving`,
  `Papers.«arxiv-2605.02298».regular_not_approximable_holder`,
  `Papers.«arxiv-2605.02298».regular_not_approximable_lipschitz`.
* `Papers.«arxiv-2605.02298».brownian_separable_permApproxError_omega`.
* `Papers.«arxiv-2605.02298».hasFiniteMonotoneCurveCover_id`,
  `Papers.«arxiv-2605.02298».monotoneCurveCover_permApproxError_theta`,
  `Papers.«arxiv-2605.02298».universal_approximability`,
  `Papers.«arxiv-2605.02298».regular_not_approximable`.

## Source correspondence

* Section 1.1, Theorem 1.1 (`\label{thm:universal_approximability}`):
  `hasFiniteMonotoneCurveCover_id`, `monotoneCurveCover_permApproxError_theta`,
  `universal_approximability`.
* Section 1.1, Theorem 1.3 (`\label{thm:regular_not_approximable}`) and Section 5 proof:
  `rectDist_empiricalPermuton_mul_ge`, `exists_subseq_superlinear_lower_of_subseq_littleO`,
  `regular_not_approximable_part1`, `regular_not_approximable_part1_isLittleO`,
  `exists_inv_le_permApproxError_of_upper`, `isPointwiseHolderAt_one_iff_isPointwiseLipschitzAt`,
  `regular_not_approximable_holder_of_measurePreserving`, `regular_not_approximable_holder`,
  `regular_not_approximable_lipschitz`, `regular_not_approximable`.
* Section 1.1, Theorem 1.5 (`\label{thm:brownian_approx}`):
  `brownian_separable_permApproxError_omega`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2605_02298

/-! ### 1. Local Schmidt Lower Bound and Theorem 1.3(1) -/

private lemma finset_sum_measure_apply_reg {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private lemma volume_toReal_Icc_inter_Icc (a₁ b₁ a₂ b₂ : ℝ) :
    (volume (Set.Icc a₁ b₁ ∩ Set.Icc a₂ b₂)).toReal =
      max 0 (min b₁ b₂ - max a₁ a₂) := by
  rw [Set.Icc_inter_Icc, Real.volume_Icc]
  rcases le_or_gt (max a₁ a₂) (min b₁ b₂) with hle | hgt
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hle), max_eq_right (sub_nonneg.mpr hle)]
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hgt.le), ENNReal.toReal_zero,
      max_eq_left (sub_nonpos.mpr hgt.le)]

private lemma empiricalPermuton_measureReal_Icc_prod {m : ℕ} [NeZero m]
    (σ : Equiv.Perm (Fin m)) (a b c d : ℝ) :
    (empiricalPermuton σ).toMeasure.real (Set.Icc a b ×ˢ Set.Icc c d) =
      (m : ℝ) * ∑ r : Fin m,
        max 0 (min b (((r : ℝ) + 1) / (m : ℝ)) - max a ((r : ℝ) / (m : ℝ))) *
          max 0 (min d (((σ r : ℝ) + 1) / (m : ℝ)) - max c ((σ r : ℝ) / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [measureReal_def, toMeasure_empiricalPermuton, empiricalPermutonMeasure_def,
    finset_sum_measure_apply_reg]
  have hfin : ∀ r ∈ (Finset.univ : Finset (Fin m)),
      (ENNReal.ofReal (m : ℝ) • volume.restrict (empiricalCell m r (σ r)))
        (Set.Icc a b ×ˢ Set.Icc c d) ≠ ⊤ := fun r _ ↦ by
    rw [smul_apply, smul_eq_mul]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc)]
    refine (lt_of_le_of_lt (measure_mono Set.inter_subset_right) ?_).ne
    rw [volume_empiricalCell m r (σ r)]
    exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).lt_top
  rw [ENNReal.toReal_sum hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hm_pos,
    Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc), empiricalCell_def]
  have hinter : (Set.Icc a b ×ˢ Set.Icc c d) ∩
      (Set.Icc ((r : ℝ) / (m : ℝ)) (((r : ℝ) + 1) / (m : ℝ)) ×ˢ
        Set.Icc ((σ r : ℝ) / (m : ℝ)) (((σ r : ℝ) + 1) / (m : ℝ))) =
      (Set.Icc a b ∩ Set.Icc ((r : ℝ) / (m : ℝ)) (((r : ℝ) + 1) / (m : ℝ))) ×ˢ
        (Set.Icc c d ∩ Set.Icc ((σ r : ℝ) / (m : ℝ)) (((σ r : ℝ) + 1) / (m : ℝ))) :=
    Set.prod_inter_prod
  rw [hinter, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
    volume_toReal_Icc_inter_Icc, volume_toReal_Icc_inter_Icc]

private lemma log_sq_le_four_mul {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 4 * x := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hle : Real.log x / 2 ≤ Real.exp (Real.log x / 2) :=
    (by linarith : Real.log x / 2 ≤ Real.log x / 2 + 1).trans (Real.add_one_le_exp _)
  have hsq : (Real.log x / 2) ^ 2 ≤ (Real.exp (Real.log x / 2)) ^ 2 :=
    sq_le_sq' (by linarith [Real.exp_pos (Real.log x / 2)]) hle
  have hexp : (Real.exp (Real.log x / 2)) ^ 2 = x := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log hx_pos]
  rw [hexp] at hsq
  nlinarith

private lemma baseSquare_pi0_measureReal {n : ℕ} [NeZero n] (π₀ : Equiv.Perm (Fin n))
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    let hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    let j₀ : Fin n := π₀ ⟨0, hn⟩
    (empiricalPermuton π₀).toMeasure.real
      (Set.Icc 0 (u / (n : ℝ)) ×ˢ
        Set.Icc ((j₀ : ℝ) / (n : ℝ)) (((j₀ : ℝ) + v) / (n : ℝ))) =
      u * v / (n : ℝ) := by
  intro hn j₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [empiricalPermuton_measureReal_Icc_prod]
  let i₀ : Fin n := ⟨0, hn⟩
  rw [Finset.sum_eq_single i₀]
  · have hi₀ : (i₀ : ℝ) = 0 := by simp [i₀]
    have hπi₀ : π₀ i₀ = j₀ := rfl
    rw [hi₀, hπi₀, zero_div, zero_add, max_self, sub_zero,
      min_eq_left (div_le_div_of_nonneg_right hu.2 hn_pos.le),
      max_eq_right (div_nonneg hu.1 hn_pos.le),
      max_self,
      min_eq_left (div_le_div_of_nonneg_right (by linarith [hv.2]) hn_pos.le)]
    have hsub : ((j₀ : ℝ) + v) / (n : ℝ) - (j₀ : ℝ) / (n : ℝ) = v / (n : ℝ) := by
      field_simp [hn_ne]; ring
    rw [hsub, max_eq_right (div_nonneg hv.1 hn_pos.le)]
    field_simp [hn_ne]
  · intro i _ hi_ne
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by
      have : 1 ≤ i.1 := Nat.pos_of_ne_zero fun h0 ↦ hi_ne (Fin.ext h0)
      exact_mod_cast this
    have hle : min (u / (n : ℝ)) (((i : ℝ) + 1) / (n : ℝ)) ≤ max 0 ((i : ℝ) / (n : ℝ)) := by
      refine (min_le_left _ _).trans ?_
      refine (div_le_div_of_nonneg_right (hu.2.trans hi1) hn_pos.le).trans ?_
      exact le_max_right _ _
    rw [max_eq_left (sub_nonpos.mpr hle), zero_mul]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private def clampUnit (z : ℝ) : ℝ := max 0 (min z 1)

private lemma clampUnit_mem_Icc (z : ℝ) : clampUnit z ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [clampUnit]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private lemma clampUnit_of_nonpos {z : ℝ} (hz : z ≤ 0) : clampUnit z = 0 := by
  dsimp [clampUnit]; rw [min_eq_left (hz.trans zero_le_one), max_eq_left hz]

private lemma clampUnit_of_one_le {z : ℝ} (hz : 1 ≤ z) : clampUnit z = 1 := by
  dsimp [clampUnit]; rw [min_eq_right hz, max_eq_right zero_le_one]

private def localSqIndices {n l : ℕ} [NeZero n] (π₀ : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin (l * n))) : Finset (Fin (l * n)) :=
  let hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let j₀ : Fin n := π₀ ⟨0, hn⟩
  Finset.univ.filter fun r ↦ r.1 < l ∧ l * j₀.1 ≤ (π r).1 ∧ (π r).1 < l * (j₀.1 + 1)

private lemma fine_measureReal_subrect_baseSquare {n l : ℕ} [NeZero n] (hl : 1 ≤ l)
    (π₀ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin (l * n)))
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    let hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    let _ : NeZero (l * n) := ⟨(Nat.mul_pos (by omega) hn).ne'⟩
    let j₀ : Fin n := π₀ ⟨0, hn⟩
    (empiricalPermuton π).toMeasure.real
      (Set.Icc 0 (u / (n : ℝ)) ×ˢ
        Set.Icc ((j₀ : ℝ) / (n : ℝ)) (((j₀ : ℝ) + v) / (n : ℝ))) =
      (∑ r ∈ localSqIndices π₀ π,
        clampUnit ((l : ℝ) * u - (r.1 : ℝ)) *
          clampUnit ((l : ℝ) * v - (((π r).1 - l * j₀.1 : ℕ) : ℝ))) /
        ((l * n : ℕ) : ℝ) := by
  intro hn _ j₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hln_pos : (0 : ℝ) < ((l * n : ℕ) : ℝ) := by rw [Nat.cast_mul]; positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hl_ne : (l : ℝ) ≠ 0 := hl_pos.ne'
  have hln_ne : ((l * n : ℕ) : ℝ) ≠ 0 := hln_pos.ne'
  rw [empiricalPermuton_measureReal_Icc_prod]
  have hterm_zero : ∀ r : Fin (l * n), r ∉ localSqIndices π₀ π →
      max 0 (min (u / (n : ℝ)) (((r : ℝ) + 1) / ((l * n : ℕ) : ℝ)) -
          max 0 ((r : ℝ) / ((l * n : ℕ) : ℝ))) *
        max 0 (min (((j₀ : ℝ) + v) / (n : ℝ)) (((π r : ℝ) + 1) / ((l * n : ℕ) : ℝ)) -
          max ((j₀ : ℝ) / (n : ℝ)) ((π r : ℝ) / ((l * n : ℕ) : ℝ))) = 0 := by
    intro r hrS
    simp only [localSqIndices, Finset.mem_filter, Finset.mem_univ, true_and,
      not_and_or, not_lt, not_le] at hrS
    rcases hrS with hrl | hlow | hhigh
    · have h1 : u / (n : ℝ) ≤ (r : ℝ) / ((l * n : ℕ) : ℝ) := by
        rw [Nat.cast_mul, div_le_div_iff₀ hn_pos (mul_pos hl_pos hn_pos)]
        have hr_cast : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrl
        calc u * ((l : ℝ) * (n : ℝ))
            ≤ 1 * ((l : ℝ) * (n : ℝ)) := mul_le_mul_of_nonneg_right hu.2 (by positivity)
          _ = (l : ℝ) * (n : ℝ) := one_mul _
          _ ≤ (r : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hr_cast hn_pos.le
      have hle : min (u / (n : ℝ)) (((r : ℝ) + 1) / ((l * n : ℕ) : ℝ)) ≤
          max 0 ((r : ℝ) / ((l * n : ℕ) : ℝ)) :=
        (min_le_left _ _).trans (h1.trans (le_max_right _ _))
      rw [max_eq_left (sub_nonpos.mpr hle), zero_mul]
    · have h1 : ((π r : ℝ) + 1) / ((l * n : ℕ) : ℝ) ≤ (j₀ : ℝ) / (n : ℝ) := by
        rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos hl_pos hn_pos) hn_pos]
        have hp_cast : (π r : ℝ) + 1 ≤ (l : ℝ) * (j₀ : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hlow
        nlinarith
      have hle : min (((j₀ : ℝ) + v) / (n : ℝ)) (((π r : ℝ) + 1) / ((l * n : ℕ) : ℝ)) ≤
          max ((j₀ : ℝ) / (n : ℝ)) ((π r : ℝ) / ((l * n : ℕ) : ℝ)) :=
        (min_le_right _ _).trans (h1.trans (le_max_left _ _))
      rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
    · have h1 : ((j₀ : ℝ) + v) / (n : ℝ) ≤ (π r : ℝ) / ((l * n : ℕ) : ℝ) := by
        rw [Nat.cast_mul, div_le_div_iff₀ hn_pos (mul_pos hl_pos hn_pos)]
        have hp_cast : (l : ℝ) * ((j₀ : ℝ) + 1) ≤ (π r : ℝ) := by exact_mod_cast hhigh
        calc ((j₀ : ℝ) + v) * ((l : ℝ) * (n : ℝ))
            = ((l : ℝ) * ((j₀ : ℝ) + v)) * (n : ℝ) := by ring
          _ ≤ ((l : ℝ) * ((j₀ : ℝ) + 1)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith [hv.2]) hl_pos.le) hn_pos.le
          _ ≤ (π r : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hp_cast hn_pos.le
      have hle : min (((j₀ : ℝ) + v) / (n : ℝ)) (((π r : ℝ) + 1) / ((l * n : ℕ) : ℝ)) ≤
          max ((j₀ : ℝ) / (n : ℝ)) ((π r : ℝ) / ((l * n : ℕ) : ℝ)) :=
        (min_le_left _ _).trans (h1.trans (le_max_right _ _))
      rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (localSqIndices π₀ π)) (fun r _ hr ↦ hterm_zero r hr)]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  obtain ⟨_, hrl, hlow, hhigh⟩ := Finset.mem_filter.mp hr
  have hx_eq : max 0 (min (u / (n : ℝ)) (((r : ℝ) + 1) / ((l * n : ℕ) : ℝ)) -
      max 0 ((r : ℝ) / ((l * n : ℕ) : ℝ))) =
      clampUnit ((l : ℝ) * u - (r.1 : ℝ)) / ((l * n : ℕ) : ℝ) := by
    rw [max_eq_right (by positivity : (0 : ℝ) ≤ (r : ℝ) / ((l * n : ℕ) : ℝ))]
    have hu_scale : u / (n : ℝ) = ((l : ℝ) * u) / ((l * n : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; field_simp [hl_ne, hn_ne]
    rw [hu_scale, min_div_div_right hln_pos.le, ← sub_div, ← zero_div ((l * n : ℕ) : ℝ),
      max_div_div_right hln_pos.le]
    congr 1
    dsimp [clampUnit]
    rw [← min_sub_sub_right]
    congr 2; ring
  have hsub_cast : (((π r).1 - l * j₀.1 : ℕ) : ℝ) = (π r : ℝ) - (l : ℝ) * (j₀ : ℝ) := by
    rw [Nat.cast_sub hlow, Nat.cast_mul]
  have hy_eq : max 0 (min (((j₀ : ℝ) + v) / (n : ℝ)) (((π r : ℝ) + 1) / ((l * n : ℕ) : ℝ)) -
      max ((j₀ : ℝ) / (n : ℝ)) ((π r : ℝ) / ((l * n : ℕ) : ℝ))) =
      clampUnit ((l : ℝ) * v - (((π r).1 - l * j₀.1 : ℕ) : ℝ)) / ((l * n : ℕ) : ℝ) := by
    have hmax_y : max ((j₀ : ℝ) / (n : ℝ)) ((π r : ℝ) / ((l * n : ℕ) : ℝ)) =
        (π r : ℝ) / ((l * n : ℕ) : ℝ) := by
      refine max_eq_right ?_
      rw [Nat.cast_mul, div_le_div_iff₀ hn_pos (mul_pos hl_pos hn_pos)]
      have hp_cast : (l : ℝ) * (j₀ : ℝ) ≤ (π r : ℝ) := by exact_mod_cast hlow
      calc (j₀ : ℝ) * ((l : ℝ) * (n : ℝ))
          = ((l : ℝ) * (j₀ : ℝ)) * (n : ℝ) := by ring
        _ ≤ (π r : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hp_cast hn_pos.le
    have hv_scale : ((j₀ : ℝ) + v) / (n : ℝ) =
        ((l : ℝ) * (j₀ : ℝ) + (l : ℝ) * v) / ((l * n : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; field_simp [hl_ne, hn_ne]
    rw [hmax_y, hv_scale, min_div_div_right hln_pos.le, ← sub_div,
      ← zero_div ((l * n : ℕ) : ℝ), max_div_div_right hln_pos.le, hsub_cast]
    congr 1
    dsimp [clampUnit]
    rw [← min_sub_sub_right]
    congr 2 <;> ring
  rw [hx_eq, hy_eq]
  field_simp [hln_ne]

/-- **Local Schmidt lower bound between empirical permutons at scales `n` and `l * n`**:
there exist constants `c₁ > 0` and `L₀ ≥ 2` such that for every `n ≥ 1`, `π₀ ∈ Sym(n)`, `l ≥ L₀`,
and `π ∈ Sym(l * n)`, the rectangular distance between `π̂` and `π̂₀` is at least
`c₁ * log l / (l * n)`. -/
theorem rectDist_empiricalPermuton_mul_ge :
    ∃ (c₁ : ℝ) (_ : 0 < c₁) (L₀ : ℕ) (hL₀ : 2 ≤ L₀),
      ∀ (n : ℕ) [NeZero n] (π₀ : Equiv.Perm (Fin n)) (l : ℕ) (hl : L₀ ≤ l)
        (π : Equiv.Perm (Fin (l * n))),
          let _ : NeZero (l * n) :=
            ⟨(Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (NeZero.ne n))).ne'⟩
          c₁ * Real.log (l : ℝ) / ((l * n : ℕ) : ℝ) ≤
            rectDist (empiricalPermuton π).toMeasure (empiricalPermuton π₀).toMeasure := by
  obtain ⟨c_sch, hc_sch, hsch⟩ := schmidt_starDist_ge
  let B_log : ℝ := max (32 / c_sch) (4 * c_sch + 8)
  let L₀ : ℕ := max 4 (⌈Real.exp B_log⌉₊ + 1)
  refine ⟨c_sch / 8, by positivity, L₀, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro n _ π₀ l hl π
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let _ : NeZero (l * n) := ⟨(Nat.mul_pos (by omega) hn).ne'⟩
  have hl_ge4 : 4 ≤ l := (le_max_left 4 _).trans hl
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hln_pos : (0 : ℝ) < ((l * n : ℕ) : ℝ) := by rw [Nat.cast_mul]; positivity
  have hexp_le : Real.exp B_log ≤ (l : ℝ) := by
    have hceil : ⌈Real.exp B_log⌉₊ < l := lt_of_lt_of_le (Nat.lt_succ_self _)
      ((le_max_right 4 _).trans hl)
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil.le)
  have hlog_ge_B : B_log ≤ Real.log (l : ℝ) := by
    rw [← Real.log_exp B_log]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hlog_ge1 : 32 / c_sch ≤ Real.log (l : ℝ) := (le_max_left _ _).trans hlog_ge_B
  have hlog_ge2 : 4 * c_sch + 8 ≤ Real.log (l : ℝ) := (le_max_right _ _).trans hlog_ge_B
  have hc_log_ge4 : 4 ≤ (c_sch / 8) * Real.log (l : ℝ) := by
    have := (div_le_iff₀ hc_sch).mp hlog_ge1
    linarith
  have hc_log_le_l : c_sch * Real.log (l : ℝ) ≤ (l : ℝ) := by
    have hsq := log_sq_le_four_mul (by exact_mod_cast (by omega : 1 ≤ l) : (1 : ℝ) ≤ (l : ℝ))
    have hlog_pos : 0 < Real.log (l : ℝ) := by linarith [hlog_ge2, hc_sch]
    nlinarith
  let j₀ : Fin n := π₀ ⟨0, hn⟩
  let S : Finset (Fin (l * n)) := localSqIndices π₀ π
  by_cases hcase : (c_sch / 8) * Real.log (l : ℝ) ≤ |(S.card : ℝ) - (l : ℝ)|
  · -- Case 1: The base square Q itself witnesses large discrepancy.
    have hQ_pi0 := baseSquare_pi0_measureReal π₀ ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
    have hQ_pi := fine_measureReal_subrect_baseSquare (by omega : 1 ≤ l) π₀ π
      ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
    have hsum_one : (∑ r ∈ S,
        clampUnit ((l : ℝ) * 1 - (r.1 : ℝ)) *
          clampUnit ((l : ℝ) * 1 - (((π r).1 - l * j₀.1 : ℕ) : ℝ))) = (S.card : ℝ) := by
      have hterm : ∀ r ∈ S,
          clampUnit ((l : ℝ) * 1 - (r.1 : ℝ)) *
            clampUnit ((l : ℝ) * 1 - (((π r).1 - l * j₀.1 : ℕ) : ℝ)) = 1 := by
        intro r hr
        obtain ⟨_, hrl, hlow, hhigh⟩ := Finset.mem_filter.mp hr
        have h1 : 1 ≤ (l : ℝ) * 1 - (r.1 : ℝ) := by
          have : (r.1 : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hrl
          linarith
        have h2 : 1 ≤ (l : ℝ) * 1 - (((π r).1 - l * j₀.1 : ℕ) : ℝ) := by
          have hq_lt : (π r).1 - l * j₀.1 < l := by
            dsimp [j₀]
            exact Nat.sub_lt_left_of_lt_add hlow
              (by simpa [Nat.mul_add, Nat.mul_one, add_comm] using hhigh)
          have : (((π r).1 - l * j₀.1 : ℕ) : ℝ) + 1 ≤ (l : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hq_lt
          linarith
        rw [clampUnit_of_one_le h1, clampUnit_of_one_le h2, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have ha_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hb_mem : (1 : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hn)⟩
    have hc_mem : (j₀ : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (le_trans (by exact_mod_cast j₀.isLt.le) le_rfl)⟩
    have hd_mem : ((j₀ : ℝ) + 1) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt j₀.isLt)⟩
    have hrect_le := abs_measureReal_rect_sub_le_rectDist
      (empiricalPermuton π).toMeasure (empiricalPermuton π₀).toMeasure
      ha_mem hb_mem hc_mem hd_mem (by positivity)
      (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
    refine le_trans ?_ hrect_le
    dsimp only at hQ_pi0 hQ_pi
    rw [hQ_pi, hQ_pi0]
    change |((∑ r ∈ S, clampUnit ((l : ℝ) * 1 - (r.1 : ℝ)) *
        clampUnit ((l : ℝ) * 1 - (((π r).1 - l * j₀.1 : ℕ) : ℝ))) / ((l * n : ℕ) : ℝ)) -
        1 * 1 / (n : ℝ)| ≥ _
    rw [hsum_one]
    have h1n : (1 : ℝ) * 1 / (n : ℝ) = (l : ℝ) / ((l * n : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; field_simp [hl_pos.ne', hn_pos.ne']
    rw [h1n, ← sub_div, abs_div, abs_of_pos hln_pos]
    exact div_le_div_of_nonneg_right hcase hln_pos.le
  · -- Case 2: |(S.card : ℝ) - l| < (c_sch / 8) * log l; apply Schmidt's bound to S inside Q.
    push Not at hcase
    let s : ℕ := S.card
    have hs_real_ge : (7 / 8 : ℝ) * (l : ℝ) ≤ (s : ℝ) := by
      have h1 := (abs_lt.mp hcase).1
      change -((c_sch / 8) * Real.log (l : ℝ)) < (s : ℝ) - (l : ℝ) at h1
      linarith [hc_log_le_l]
    have hs_ge2 : 2 ≤ s := by
      have : (3 : ℝ) < (s : ℝ) := by
        have hl4 : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_ge4
        linarith
      have hlt : 3 < s := by exact_mod_cast this
      omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    have hlog_s : (1 / 2 : ℝ) * Real.log (l : ℝ) ≤ Real.log (s : ℝ) := by
      have hhalf : (l : ℝ) / 2 ≤ (s : ℝ) := by linarith
      have hlog_le := Real.log_le_log (by positivity) hhalf
      rw [Real.log_div hl_pos.ne' two_ne_zero] at hlog_le
      have hlog2 : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        simpa using Real.log_le_log zero_lt_two h2e
      linarith
    obtain ⟨u, hu, v, hv, cnt, hcnt_diff, hcnt_eq⟩ :
        ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1, ∃ cnt : ℝ,
          (3 / 4 : ℝ) * c_sch * Real.log (s : ℝ) ≤ |cnt - (s : ℝ) * (u * v)| ∧
          cnt = ∑ r ∈ S,
            (if ((r.1 : ℝ) + 1) ≤ (l : ℝ) * u ∧
                ((((π r).1 - l * j₀.1 : ℕ) : ℝ) + 1) ≤ (l : ℝ) * v
              then (1 : ℝ) else 0) := by
      classical
      let eS : Fin s ≃ S := (S.equivFin).symm
      let P' : Fin s → ℝ × ℝ := fun k ↦
        ((((eS k).1.1 : ℝ) + 1) / (l : ℝ),
          (((((π (eS k).1).1 - l * j₀.1 : ℕ) : ℝ) + 1) / (l : ℝ)))
      have hsch_P' := hsch s (by omega) P'
      have hlogs_pos : 0 < Real.log (s : ℝ) := by linarith [hlog_ge2, hc_sch]
      have hlt_star : (3 / 4 : ℝ) * c_sch * Real.log (s : ℝ) / (s : ℝ) <
          starDist (pointConfigMeasure P') unitSquareMeasure := by
        have hstrict : (3 / 4 : ℝ) * c_sch * Real.log (s : ℝ) / (s : ℝ) <
            c_sch * Real.log (s : ℝ) / (s : ℝ) :=
          div_lt_div_of_pos_right (by nlinarith) hs_pos
        exact hstrict.trans_le hsch_P'
      rw [starDist_def] at hlt_star
      have hset_ne : {r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1,
          r = |(pointConfigMeasure P').real (Set.Icc 0 x ×ˢ Set.Icc 0 y) -
            unitSquareMeasure.real (Set.Icc 0 x ×ˢ Set.Icc 0 y)|}.Nonempty :=
        ⟨_, 0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      have hset_bdd : BddAbove {r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1,
          r = |(pointConfigMeasure P').real (Set.Icc 0 x ×ˢ Set.Icc 0 y) -
            unitSquareMeasure.real (Set.Icc 0 x ×ˢ Set.Icc 0 y)|} := by
        refine ⟨2, ?_⟩
        rintro _ ⟨x, _, y, _, rfl⟩
        let _ : NeZero s := ⟨by omega⟩
        calc |(pointConfigMeasure P').real (Set.Icc 0 x ×ˢ Set.Icc 0 y) -
              unitSquareMeasure.real (Set.Icc 0 x ×ˢ Set.Icc 0 y)|
            ≤ (pointConfigMeasure P').real (Set.Icc 0 x ×ˢ Set.Icc 0 y) +
                unitSquareMeasure.real (Set.Icc 0 x ×ˢ Set.Icc 0 y) :=
              (abs_sub _ _).trans (by rw [abs_of_nonneg measureReal_nonneg,
                abs_of_nonneg measureReal_nonneg])
          _ ≤ 1 + 1 := add_le_add measureReal_le_one measureReal_le_one
          _ = 2 := by norm_num
      obtain ⟨_, ⟨u, hu, v, hv, rfl⟩, huv_gt⟩ := (lt_csSup_iff hset_bdd hset_ne).mp hlt_star
      have hunit_uv : unitSquareMeasure.real (Set.Icc 0 u ×ˢ Set.Icc 0 v) = u * v := by
        have h01 : ∀ {w : ℝ}, w ∈ Set.Icc (0 : ℝ) 1 →
            (unitUniformMeasure (Set.Icc 0 w)).toReal = w := fun {w} hw ↦ by
          rw [unitUniformMeasure_def, Measure.restrict_apply measurableSet_Icc,
            Set.inter_eq_left.mpr (Set.Icc_subset_Icc le_rfl hw.2), Real.volume_Icc,
            sub_zero, ENNReal.toReal_ofReal hw.1]
        rw [measureReal_def, unitSquareMeasure_def, Measure.prod_prod, ENNReal.toReal_mul,
          h01 hu, h01 hv]
      rw [pointConfigMeasure_real_apply P' (measurableSet_Icc.prod measurableSet_Icc),
        hunit_uv] at huv_gt
      let cnt₀ : ℝ := ((Finset.univ.filter fun k : Fin s ↦
        P' k ∈ Set.Icc 0 u ×ˢ Set.Icc 0 v).card : ℝ)
      refine ⟨u, hu, v, hv, cnt₀, ?_, ?_⟩
      · have hmul := (mul_lt_mul_of_pos_right huv_gt hs_pos).le
        have h1 : (cnt₀ / (s : ℝ) - u * v) * (s : ℝ) = cnt₀ - (s : ℝ) * (u * v) := by
          field_simp [hs_pos.ne']
        have h2 : |cnt₀ / (s : ℝ) - u * v| * (s : ℝ) = |cnt₀ - (s : ℝ) * (u * v)| := by
          calc |cnt₀ / (s : ℝ) - u * v| * (s : ℝ)
              = |cnt₀ / (s : ℝ) - u * v| * |(s : ℝ)| := by rw [abs_of_pos hs_pos]
            _ = |(cnt₀ / (s : ℝ) - u * v) * (s : ℝ)| := (abs_mul _ _).symm
            _ = |cnt₀ - (s : ℝ) * (u * v)| := by rw [h1]
        have h3 : (3 / 4 : ℝ) * c_sch * Real.log (s : ℝ) / (s : ℝ) * (s : ℝ) =
            (3 / 4 : ℝ) * c_sch * Real.log (s : ℝ) := div_mul_cancel₀ _ hs_pos.ne'
        linarith only [hmul, h2, h3]
      · have hmem_iff : ∀ k : Fin s,
            P' k ∈ Set.Icc 0 u ×ˢ Set.Icc 0 v ↔
              (((eS k).1.1 : ℝ) + 1) ≤ (l : ℝ) * u ∧
                (((((π (eS k).1).1 - l * j₀.1 : ℕ) : ℝ) + 1) ≤ (l : ℝ) * v) := fun k ↦ by
          simp only [P', Set.mem_prod, Set.mem_Icc]
          have hpos1 : 0 ≤ (((eS k).1.1 : ℝ) + 1) / (l : ℝ) := by positivity
          have hpos2 : 0 ≤ (((((π (eS k).1).1 - l * j₀.1 : ℕ) : ℝ) + 1) / (l : ℝ)) := by positivity
          rw [and_iff_right hpos1, and_iff_right hpos2, div_le_iff₀ hl_pos, div_le_iff₀ hl_pos,
            mul_comm u, mul_comm v]
        dsimp [cnt₀]
        rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_attach S]
        refine Fintype.sum_equiv eS _ _ fun k ↦ ?_
        by_cases hk : P' k ∈ Set.Icc 0 u ×ˢ Set.Icc 0 v
        · have hk' := (hmem_iff k).mp hk
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot, Nat.cast_one,
            ite_eq_left_iff.mpr fun hnot ↦ absurd hk' hnot]
        · have hk' : ¬ ((((eS k).1.1 : ℝ) + 1) ≤ (l : ℝ) * u ∧
              (((((π (eS k).1).1 - l * j₀.1 : ℕ) : ℝ) + 1) ≤ (l : ℝ) * v)) :=
            fun h ↦ hk ((hmem_iff k).mpr h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, Nat.cast_zero,
            ite_eq_right_iff.mpr fun h ↦ absurd h hk']
    -- Bound the difference between the continuous `clampUnit` sum and `∑ r ∈ S, indS r` by `2`.
    let indS : Fin (l * n) → ℝ := fun r ↦
      if ((r.1 : ℝ) + 1) ≤ (l : ℝ) * u ∧
          ((((π r).1 - l * j₀.1 : ℕ) : ℝ) + 1) ≤ (l : ℝ) * v
      then 1 else 0
    let contS : Fin (l * n) → ℝ := fun r ↦
      clampUnit ((l : ℝ) * u - (r.1 : ℝ)) *
        clampUnit ((l : ℝ) * v - (((π r).1 - l * j₀.1 : ℕ) : ℝ))
    let Ex : Finset (Fin (l * n)) := S.filter fun r ↦
      (r.1 : ℝ) < (l : ℝ) * u ∧ (l : ℝ) * u < (r.1 : ℝ) + 1
    let Ey : Finset (Fin (l * n)) := S.filter fun r ↦
      (((π r).1 - l * j₀.1 : ℕ) : ℝ) < (l : ℝ) * v ∧
        (l : ℝ) * v < (((π r).1 - l * j₀.1 : ℕ) : ℝ) + 1
    have hEx_card : Ex.card ≤ 1 := Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦ by
      have h1 := (Finset.mem_filter.mp hr₁).2
      have h2 := (Finset.mem_filter.mp hr₂).2
      have hlt1 : (r₁.1 : ℝ) < (r₂.1 : ℝ) + 1 := by linarith
      have hlt2 : (r₂.1 : ℝ) < (r₁.1 : ℝ) + 1 := by linarith
      have hn1 : r₁.1 < r₂.1 + 1 := by exact_mod_cast hlt1
      have hn2 : r₂.1 < r₁.1 + 1 := by exact_mod_cast hlt2
      exact Fin.ext (by omega)
    have hEy_card : Ey.card ≤ 1 := Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦ by
      obtain ⟨hS1, hy1⟩ := Finset.mem_filter.mp hr₁
      obtain ⟨hS2, hy2⟩ := Finset.mem_filter.mp hr₂
      have hlow1 : l * j₀.1 ≤ (π r₁).1 := (Finset.mem_filter.mp hS1).2.2.1
      have hlow2 : l * j₀.1 ≤ (π r₂).1 := (Finset.mem_filter.mp hS2).2.2.1
      have hlt1 : (((π r₁).1 - l * j₀.1 : ℕ) : ℝ) < (((π r₂).1 - l * j₀.1 : ℕ) : ℝ) + 1 := by
        linarith
      have hlt2 : (((π r₂).1 - l * j₀.1 : ℕ) : ℝ) < (((π r₁).1 - l * j₀.1 : ℕ) : ℝ) + 1 := by
        linarith
      have hn1 : (π r₁).1 - l * j₀.1 < (π r₂).1 - l * j₀.1 + 1 := by exact_mod_cast hlt1
      have hn2 : (π r₂).1 - l * j₀.1 < (π r₁).1 - l * j₀.1 + 1 := by exact_mod_cast hlt2
      have hpeq : π r₁ = π r₂ := Fin.ext (by omega)
      exact π.injective hpeq
    have hdiff_le2 : |(∑ r ∈ S, contS r) - cnt| ≤ 2 := by
      have hcnt_eq' : cnt = ∑ r ∈ S, indS r := hcnt_eq
      rw [hcnt_eq', ← Finset.sum_sub_distrib]
      have hzero_off : ∀ r ∈ S, r ∉ Ex ∪ Ey → contS r - indS r = 0 := by
        intro r hrS hnot
        rw [Finset.mem_union, not_or] at hnot
        have hnx : ¬ ((r.1 : ℝ) < (l : ℝ) * u ∧ (l : ℝ) * u < (r.1 : ℝ) + 1) :=
          fun hx ↦ hnot.1 (Finset.mem_filter.mpr ⟨hrS, hx⟩)
        have hny : ¬ ((((π r).1 - l * j₀.1 : ℕ) : ℝ) < (l : ℝ) * v ∧
            (l : ℝ) * v < (((π r).1 - l * j₀.1 : ℕ) : ℝ) + 1) :=
          fun hy ↦ hnot.2 (Finset.mem_filter.mpr ⟨hrS, hy⟩)
        rcases le_or_gt ((l : ℝ) * u) (r.1 : ℝ) with hux | hux
        · have hc0 : clampUnit ((l : ℝ) * u - (r.1 : ℝ)) = 0 :=
            clampUnit_of_nonpos (by linarith)
          have hi0 : indS r = 0 := by
            dsimp [indS]; exact ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ by linarith
          dsimp [contS]; rw [hc0, zero_mul, hi0, sub_self]
        · have hux1 : (r.1 : ℝ) + 1 ≤ (l : ℝ) * u :=
            not_lt.mp fun hlt ↦ hnx ⟨hux, hlt⟩
          rcases le_or_gt ((l : ℝ) * v) ((((π r).1 - l * j₀.1 : ℕ) : ℝ)) with hvy | hvy
          · have hc0 : clampUnit ((l : ℝ) * v - (((π r).1 - l * j₀.1 : ℕ) : ℝ)) = 0 :=
              clampUnit_of_nonpos (by linarith)
            have hi0 : indS r = 0 := by
              dsimp [indS]; exact ite_eq_right_iff.mpr fun ⟨_, h2⟩ ↦ by linarith
            dsimp [contS]; rw [hc0, mul_zero, hi0, sub_self]
          · have hvy1 : ((((π r).1 - l * j₀.1 : ℕ) : ℝ) + 1) ≤ (l : ℝ) * v :=
              not_lt.mp fun hlt ↦ hny ⟨hvy, hlt⟩
            have hc1 : clampUnit ((l : ℝ) * u - (r.1 : ℝ)) = 1 :=
              clampUnit_of_one_le (by linarith)
            have hc2 : clampUnit ((l : ℝ) * v - (((π r).1 - l * j₀.1 : ℕ) : ℝ)) = 1 :=
              clampUnit_of_one_le (by linarith)
            have hi1 : indS r = 1 := by
              dsimp [indS]; exact ite_eq_left_iff.mpr fun hnot' ↦ (hnot' ⟨hux1, hvy1⟩).elim
            dsimp [contS]; rw [hc1, hc2, mul_one, hi1, sub_self]
      have hsub_S : Ex ∪ Ey ⊆ S :=
        Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S)
      rw [← Finset.sum_subset hsub_S hzero_off]
      have hterm_le1 : ∀ r ∈ Ex ∪ Ey, |contS r - indS r| ≤ 1 := fun r _ ↦ by
        have hc1 := clampUnit_mem_Icc ((l : ℝ) * u - (r.1 : ℝ))
        have hc2 := clampUnit_mem_Icc ((l : ℝ) * v - (((π r).1 - l * j₀.1 : ℕ) : ℝ))
        have hc_mem : contS r ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hc1.1 hc2.1, by dsimp [contS]; nlinarith [hc1.1, hc1.2, hc2.1, hc2.2]⟩
        have hi_mem : indS r ∈ Set.Icc (0 : ℝ) 1 := by
          dsimp [indS]; split_ifs <;> constructor <;> norm_num
        exact abs_le.mpr ⟨by linarith [hc_mem.1, hi_mem.2], by linarith [hc_mem.2, hi_mem.1]⟩
      calc |∑ r ∈ Ex ∪ Ey, (contS r - indS r)|
          ≤ ∑ r ∈ Ex ∪ Ey, |contS r - indS r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Ex ∪ Ey, (1 : ℝ) := Finset.sum_le_sum hterm_le1
        _ = ((Ex ∪ Ey).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ((Ex.card + Ey.card : ℕ) : ℝ) := by exact_mod_cast Finset.card_union_le Ex Ey
        _ ≤ 2 := by exact_mod_cast Nat.add_le_add hEx_card hEy_card
    -- Combine on the subrectangle `R_{u, v}` inside `Q`.
    have hR_pi0 := baseSquare_pi0_measureReal π₀ hu hv
    have hR_pi := fine_measureReal_subrect_baseSquare (by omega : 1 ≤ l) π₀ π hu hv
    have ha_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hb_mem : u / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hu.1 hn_pos.le, (div_le_one hn_pos).mpr (hu.2.trans (by exact_mod_cast hn))⟩
    have hc_mem : (j₀ : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (le_trans (by exact_mod_cast j₀.isLt.le) le_rfl)⟩
    have hd_mem : ((j₀ : ℝ) + v) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hv.1) hn_pos.le,
        (div_le_one hn_pos).mpr
          ((by linarith [hv.2] : (j₀ : ℝ) + v ≤ (j₀ : ℝ) + 1).trans
            (by exact_mod_cast Nat.succ_le_of_lt j₀.isLt))⟩
    have hrect_le := abs_measureReal_rect_sub_le_rectDist
      (empiricalPermuton π).toMeasure (empiricalPermuton π₀).toMeasure
      ha_mem hb_mem hc_mem hd_mem (div_nonneg hu.1 hn_pos.le)
      (div_le_div_of_nonneg_right (by linarith [hv.1]) hn_pos.le)
    refine le_trans ?_ hrect_le
    dsimp only at hR_pi0 hR_pi
    rw [hR_pi, hR_pi0]
    have huv_scale : u * v / (n : ℝ) = ((l : ℝ) * (u * v)) / ((l * n : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; field_simp [hl_pos.ne', hn_pos.ne']
    rw [huv_scale, ← sub_div, abs_div, abs_of_pos hln_pos]
    refine div_le_div_of_nonneg_right ?_ hln_pos.le
    have hsl_uv : |(s : ℝ) * (u * v) - (l : ℝ) * (u * v)| ≤ (c_sch / 8) * Real.log (l : ℝ) := by
      have huv_le1 : u * v ≤ 1 := by nlinarith only [hu.1, hu.2, hv.1, hv.2]
      have huv_nn : 0 ≤ u * v := mul_nonneg hu.1 hv.1
      rw [← sub_mul, abs_mul, abs_of_nonneg huv_nn]
      calc |(s : ℝ) - (l : ℝ)| * (u * v)
          ≤ |(s : ℝ) - (l : ℝ)| * 1 := mul_le_mul_of_nonneg_left huv_le1 (abs_nonneg _)
        _ ≤ (c_sch / 8) * Real.log (l : ℝ) := by linarith only [hcase]
    have hcnt_log_l : (3 / 8 : ℝ) * c_sch * Real.log (l : ℝ) ≤ |cnt - (s : ℝ) * (u * v)| :=
      (by nlinarith only [hc_sch, hlog_s] : (3 / 8 : ℝ) * c_sch * Real.log (l : ℝ) ≤
        (3 / 4 : ℝ) * c_sch * Real.log (s : ℝ)).trans hcnt_diff
    let sumC : ℝ := ∑ r ∈ S, contS r
    have hsum_eq : (∑ r ∈ localSqIndices π₀ π,
        clampUnit ((l : ℝ) * u - (r.1 : ℝ)) *
          clampUnit ((l : ℝ) * v - (((π r).1 - l * j₀.1 : ℕ) : ℝ))) = sumC := rfl
    rw [hsum_eq]
    have hdiff_le2' : |sumC - cnt| ≤ 2 := hdiff_le2
    have htri : |cnt - (s : ℝ) * (u * v)| ≤
        |sumC - (l : ℝ) * (u * v)| + |sumC - cnt| + |(s : ℝ) * (u * v) - (l : ℝ) * (u * v)| := by
      have h1 := abs_add_le (cnt - sumC)
        ((sumC - (l : ℝ) * (u * v)) + ((l : ℝ) * (u * v) - (s : ℝ) * (u * v)))
      have h2 := abs_add_le (sumC - (l : ℝ) * (u * v))
        ((l : ℝ) * (u * v) - (s : ℝ) * (u * v))
      have heq : cnt - (s : ℝ) * (u * v) =
          (cnt - sumC) + ((sumC - (l : ℝ) * (u * v)) +
            ((l : ℝ) * (u * v) - (s : ℝ) * (u * v))) := by ring
      rw [heq]
      rw [abs_sub_comm cnt] at h1
      rw [abs_sub_comm ((l : ℝ) * (u * v))] at h2
      linarith only [h1, h2]
    linarith only [hcnt_log_l, htri, hdiff_le2', hsl_uv, hc_log_ge4]

/-- **Subsequence oscillation from superlinear upper approximation**:
for *any* permuton `μ`, if `D_{n_k}(μ) = o(1 / n_k)` along a strictly increasing sequence `ns`
(`1 ≤ ns 0`), then there exists another strictly increasing sequence `ms` (`1 ≤ ms 0`) along which
`m_j * D_{m_j}(μ) → +∞` (`D_{m_j}(μ) = ω(1 / m_j)`). -/
theorem exists_subseq_superlinear_lower_of_subseq_littleO (μ : Permuton)
    {ns : ℕ → ℕ} (hns_mono : StrictMono ns) (hns0 : 1 ≤ ns 0)
    (hlittle : Tendsto (fun k : ℕ ↦
      (ns k : ℝ) * @permApproxError (ns k) ⟨(lt_of_lt_of_le Nat.zero_lt_one
        (hns0.trans (hns_mono.monotone (Nat.zero_le k)))).ne'⟩ μ) atTop (𝓝 0)) :
    ∃ (ms : ℕ → ℕ) (hms_mono : StrictMono ms) (hms0 : 1 ≤ ms 0),
      Tendsto (fun j : ℕ ↦ (ms j : ℝ) * @permApproxError (ms j)
        ⟨(lt_of_lt_of_le Nat.zero_lt_one (hms0.trans (hms_mono.monotone (Nat.zero_le j)))).ne'⟩
        μ) atTop atTop := by
  obtain ⟨c₁, hc₁, L₀, hL₀, hsch_mul⟩ := rectDist_empiricalPermuton_mul_ge
  have hns_pos : ∀ k : ℕ, 0 < ns k := fun k ↦
    lt_of_lt_of_le Nat.zero_lt_one (hns0.trans (hns_mono.monotone (Nat.zero_le k)))
  let α : ℕ → ℝ := fun k ↦ (ns k : ℝ) * @permApproxError (ns k) ⟨(hns_pos k).ne'⟩ μ
  let ls : ℕ → ℕ := fun j ↦ max L₀ (⌈Real.exp (((j : ℝ) + 2) / c₁)⌉₊ + 1)
  have hls_ge : ∀ j, L₀ ≤ ls j := fun j ↦ le_max_left _ _
  have hls_mono : Monotone ls := fun i j hij ↦ by
    refine max_le_max le_rfl (Nat.add_le_add_right (Nat.ceil_mono ?_) 1)
    exact Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 2) hc₁.le)
  have hexists_k : ∀ (j bound : ℕ), ∃ k : ℕ, bound < k ∧ (ls j : ℝ) * α k ≤ 1 := by
    intro j bound
    have hmul0 : Tendsto (fun k : ℕ ↦ (ls j : ℝ) * α k) atTop (𝓝 0) := by
      simpa using hlittle.const_mul (ls j : ℝ)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hmul0.eventually (gt_mem_nhds zero_lt_one))
    exact ⟨max (bound + 1) K, lt_of_lt_of_le (Nat.lt_succ_self bound) (le_max_left _ _),
      (hK _ (le_max_right _ _)).le⟩
  let ks : ℕ → ℕ := fun j ↦
    Nat.rec (Classical.choose (hexists_k 0 0))
      (fun j' prev ↦ Classical.choose (hexists_k (j' + 1) prev)) j
  have hks_step : ∀ j : ℕ, ks j < ks (j + 1) := fun j ↦
    (Classical.choose_spec (hexists_k (j + 1) (ks j))).1
  have hks_mono : StrictMono ks := strictMono_nat_of_lt_succ hks_step
  have hks_small : ∀ j : ℕ, (ls j : ℝ) * α (ks j) ≤ 1 := fun j ↦ by
    cases j with
    | zero => exact (Classical.choose_spec (hexists_k 0 0)).2
    | succ j' => exact (Classical.choose_spec (hexists_k (j' + 1) (ks j'))).2
  let ms : ℕ → ℕ := fun j ↦ ls j * ns (ks j)
  have hms_mono : StrictMono ms := fun i j hij ↦ by
    have hls_ij : ls i ≤ ls j := hls_mono hij.le
    have hls_pos : 0 < ls j := lt_of_lt_of_le (by omega : 0 < L₀) (hls_ge j)
    have hns_ij : ns (ks i) < ns (ks j) := hns_mono (hks_mono hij)
    calc ls i * ns (ks i)
        ≤ ls j * ns (ks i) := Nat.mul_le_mul_right _ hls_ij
      _ < ls j * ns (ks j) := Nat.mul_lt_mul_of_pos_left hns_ij hls_pos
  have hms0 : 1 ≤ ms 0 := by
    have h1 : 1 ≤ ls 0 := le_trans (by omega : 1 ≤ L₀) (hls_ge 0)
    have h2 : 1 ≤ ns (ks 0) := hns_pos (ks 0)
    exact Nat.mul_le_mul h1 h2
  refine ⟨ms, hms_mono, hms0, ?_⟩
  refine tendsto_atTop_mono (f := fun j : ℕ ↦ (j : ℝ) + 1) (fun j ↦ ?_)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let _ : NeZero (ns (ks j)) := ⟨(hns_pos (ks j)).ne'⟩
  have hms_nz : NeZero (ms j) :=
    ⟨(lt_of_lt_of_le Nat.zero_lt_one (hms0.trans (hms_mono.monotone (Nat.zero_le j)))).ne'⟩
  let _ : NeZero (ms j) := hms_nz
  obtain ⟨π₀, hπ₀⟩ := exists_perm_eq_permApproxError (ns (ks j)) μ
  obtain ⟨π, hπ⟩ := exists_perm_eq_permApproxError (ms j) μ
  have hsch_j := hsch_mul (ns (ks j)) π₀ (ls j) (hls_ge j) π
  have htri : rectDist (empiricalPermuton π).toMeasure (empiricalPermuton π₀).toMeasure ≤
      rectDist μ.toMeasure (empiricalPermuton π).toMeasure +
        rectDist μ.toMeasure (empiricalPermuton π₀).toMeasure := by
    rw [rectDist_comm μ.toMeasure (empiricalPermuton π).toMeasure]
    exact rectDist_triangle _ μ.toMeasure _
  rw [hπ, hπ₀] at htri
  have hms_pos : (0 : ℝ) < (ms j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hms_nz.ne)
  have hmul_tri := mul_le_mul_of_nonneg_left (hsch_j.trans htri) hms_pos.le
  have hlhs : (ms j : ℝ) * (c₁ * Real.log (ls j : ℝ) / (ms j : ℝ)) =
      c₁ * Real.log (ls j : ℝ) := mul_div_cancel₀ _ hms_pos.ne'
  have hrhs : (ms j : ℝ) * (@permApproxError (ms j) hms_nz μ +
      @permApproxError (ns (ks j)) ⟨(hns_pos (ks j)).ne'⟩ μ) =
      (ms j : ℝ) * @permApproxError (ms j) hms_nz μ + (ls j : ℝ) * α (ks j) := by
    dsimp [ms, α]
    rw [Nat.cast_mul]
    ring
  change c₁ * Real.log (ls j : ℝ) / (ms j : ℝ) ≤ _ at hsch_j
  rw [hlhs, hrhs] at hmul_tri
  have hexp_le : Real.exp (((j : ℝ) + 2) / c₁) ≤ (ls j : ℝ) := by
    have hlt : ⌈Real.exp (((j : ℝ) + 2) / c₁)⌉₊ < ls j :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast hlt.le)
  have hlog_ge : ((j : ℝ) + 2) / c₁ ≤ Real.log (ls j : ℝ) := by
    rw [← Real.log_exp (((j : ℝ) + 2) / c₁)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hc₁_log : (j : ℝ) + 2 ≤ c₁ * Real.log (ls j : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog_ge hc₁.le
    rwa [mul_div_cancel₀ _ hc₁.ne'] at this
  have hsmall := hks_small j
  linarith

/-- **Theorem 1.3(1) (`\label{thm:regular_not_approximable}`, part 1)**:
for any almost-everywhere defined measure-preserving bijection `f` with graph permuton `μ = μ_f`,
if `D_{n_k}(μ) = o(1 / n_k)` along a strictly increasing subsequence `ns` (`1 ≤ ns 0`), then there
exists another strictly increasing subsequence `ms` (`1 ≤ ms 0`) along which
`D_{m_j}(μ) = ω(1 / m_j)` (`m_j * D_{m_j}(μ) → +∞`). -/
theorem regular_not_approximable_part1 {f : ℝ → ℝ} (hf : IsAEMeasurePreservingBijection f)
    {ns : ℕ → ℕ} (hns_mono : StrictMono ns) (hns0 : 1 ≤ ns 0)
    (hlittle : Tendsto (fun k : ℕ ↦
      (ns k : ℝ) * @permApproxError (ns k) ⟨(lt_of_lt_of_le Nat.zero_lt_one
        (hns0.trans (hns_mono.monotone (Nat.zero_le k)))).ne'⟩
          (Permuton.ofMeasurePreserving f hf.measurePreserving)) atTop (𝓝 0)) :
    ∃ (ms : ℕ → ℕ) (hms_mono : StrictMono ms) (hms0 : 1 ≤ ms 0),
      Tendsto (fun j : ℕ ↦
        (ms j : ℝ) * @permApproxError (ms j)
          ⟨(lt_of_lt_of_le Nat.zero_lt_one (hms0.trans (hms_mono.monotone (Nat.zero_le j)))).ne'⟩
          (Permuton.ofMeasurePreserving f hf.measurePreserving)) atTop atTop :=
  exists_subseq_superlinear_lower_of_subseq_littleO
    (Permuton.ofMeasurePreserving f hf.measurePreserving) hns_mono hns0 hlittle

/-- **Theorem 1.3(1) (`Asymptotics.IsLittleO` formulation on `ℕ+`)**:
if `D_{n_k}(μ_f) = o(1 / n_k)` along a strictly increasing sequence `ns : ℕ → ℕ+`, then there
exists a strictly increasing sequence `ms : ℕ → ℕ+` along which `(1 / m_j) = o(D_{m_j}(μ_f))`. -/
theorem regular_not_approximable_part1_isLittleO {f : ℝ → ℝ}
    (hf : IsAEMeasurePreservingBijection f)
    {ns : ℕ → ℕ+} (hns_mono : StrictMono ns)
    (hlittle : (fun k : ℕ ↦ permApproxError (ns k : ℕ)
        (Permuton.ofMeasurePreserving f hf.measurePreserving)) =o[atTop]
      (fun k : ℕ ↦ 1 / ((ns k : ℕ) : ℝ))) :
    ∃ ms : ℕ → ℕ+, StrictMono ms ∧
      (fun j : ℕ ↦ 1 / ((ms j : ℕ) : ℝ)) =o[atTop]
        (fun j : ℕ ↦ permApproxError (ms j : ℕ)
          (Permuton.ofMeasurePreserving f hf.measurePreserving)) := by
  let μ := Permuton.ofMeasurePreserving f hf.measurePreserving
  have hns_val_mono : StrictMono (fun k : ℕ ↦ (ns k : ℕ)) := fun a b hab ↦ hns_mono hab
  have hns0 : 1 ≤ (ns 0 : ℕ) := (ns 0).pos
  have htend0 : Tendsto (fun k : ℕ ↦ ((ns k : ℕ) : ℝ) * permApproxError (ns k : ℕ) μ)
      atTop (𝓝 0) := by
    have hnorm := hlittle.tendsto_div_nhds_zero
    refine (tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_norm_zero.comp hnorm)).congr fun k ↦ ?_
    have hpos : (0 : ℝ) < ((ns k : ℕ) : ℝ) := Nat.cast_pos.mpr (ns k).pos
    dsimp [μ]
    field_simp [hpos.ne']
  obtain ⟨ms_nat, hms_mono, hms0, htend_atTop⟩ :=
    exists_subseq_superlinear_lower_of_subseq_littleO μ hns_val_mono hns0 htend0
  have hms_pos : ∀ j : ℕ, 0 < ms_nat j := fun j ↦
    lt_of_lt_of_le Nat.zero_lt_one (hms0.trans (hms_mono.monotone (Nat.zero_le j)))
  let ms : ℕ → ℕ+ := fun j ↦ ⟨ms_nat j, hms_pos j⟩
  have hms_pnat_mono : StrictMono ms := fun a b hab ↦ hms_mono hab
  refine ⟨ms, hms_pnat_mono, Asymptotics.isLittleO_iff_tendsto' ?_ |>.mpr ?_⟩
  · obtain ⟨J, hJ⟩ := eventually_atTop.mp (htend_atTop.eventually_gt_atTop 0)
    filter_upwards [eventually_ge_atTop J] with j hj hzero
    have := hJ j hj
    dsimp [ms, μ] at hzero this
    rw [hzero, mul_zero] at this
    exact (lt_irrefl (0 : ℝ) this).elim
  · have hinv0 : Tendsto (fun j : ℕ ↦ ((ms_nat j : ℝ) * @permApproxError (ms_nat j)
        ⟨(hms_pos j).ne'⟩ μ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp htend_atTop
    refine hinv0.congr' ?_
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (htend_atTop.eventually_gt_atTop 0)
    filter_upwards [eventually_ge_atTop J] with j _
    have hm_ne : ((ms j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hms_pos j).ne'
    dsimp [ms, μ]
    field_simp [hm_ne]

/-- **Full-sequence `O(1 / n)` to `Ω(1 / n)` lower-bound bridge (Theorem 1.1(3) deduction)**:
for any permuton `μ`, if `D_n(μ) ≤ C / n` for all `n ≥ 1` and `D_n(μ) > 0` for every `n ≥ 1`
(i.e. `μ` is not itself an empirical permutation step permuton), then `D_n(μ) ≥ c / n` for some
`c > 0` and all `n ≥ 1`. -/
theorem exists_inv_le_permApproxError_of_upper (μ : Permuton)
    (hupper : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], permApproxError n μ ≤ C / (n : ℝ))
    (hpos : ∀ (n : ℕ) [NeZero n], 0 < permApproxError n μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n], c / (n : ℝ) ≤ permApproxError n μ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨C, _, hC⟩ := hupper
  have hex_lt : ∀ (N : ℕ) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (hn : N < n),
        (n : ℝ) * @permApproxError n ⟨(lt_of_le_of_lt (Nat.zero_le N) hn).ne'⟩ μ < ε := by
    intro N ε hε
    let S : Finset ℕ := Finset.Icc 1 N
    let bound : ℝ :=
      if hS : S.Nonempty then
        min ε ((S.attach.image fun m ↦
          (m.1 : ℝ) * @permApproxError m.1 ⟨by have := (Finset.mem_Icc.mp m.2).1; omega⟩ μ).min'
          (hS.attach.image _))
      else ε
    have hbound_pos : 0 < bound := by
      dsimp [bound]
      split_ifs with hS
      · refine lt_min hε ((Finset.lt_min'_iff _ _).mpr fun y hy ↦ ?_)
        rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
        have hm1 : 1 ≤ m.1 := (Finset.mem_Icc.mp m.2).1
        have hm_pos : (0 : ℝ) < (m.1 : ℝ) := by positivity
        exact mul_pos hm_pos (@hpos m.1 ⟨by omega⟩)
      · exact hε
    obtain ⟨n, hn_nz, hn_lt⟩ := hnot bound hbound_pos
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn_nz.ne
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hprod_lt : (n : ℝ) * @permApproxError n hn_nz μ < bound := by
      have := mul_lt_mul_of_pos_left hn_lt hn_rpos
      rwa [mul_div_cancel₀ _ hn_rpos.ne'] at this
    have hn_gt_N : N < n := by
      by_contra hle
      push Not at hle
      have hnS : n ∈ S := Finset.mem_Icc.mpr ⟨hn1, hle⟩
      have hS : S.Nonempty := ⟨n, hnS⟩
      have hmin_le : bound ≤ (n : ℝ) * @permApproxError n hn_nz μ := by
        dsimp [bound]
        rw [dite_eq_left_of_eq_true (eq_true hS)]
        refine (min_le_right _ _).trans ?_
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_attach S ⟨n, hnS⟩))
      exact hprod_lt.not_ge hmin_le
    refine ⟨n, hn_gt_N, hprod_lt.trans_le ?_⟩
    dsimp [bound]
    split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  let ns : ℕ → ℕ :=
    Nat.rec (motive := fun _ ↦ ℕ) (Classical.choose (hex_lt 0 1 zero_lt_one))
      (fun k' prev ↦ Classical.choose
        (hex_lt prev (1 / ((k' : ℝ) + 2)) (by positivity)))
  have hns0 : 1 ≤ ns 0 := by
    have h0 : 0 < ns 0 := (Classical.choose_spec (hex_lt 0 1 zero_lt_one)).1
    omega
  have hns_mono : StrictMono ns := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec
      (hex_lt (ns k) (1 / ((k : ℝ) + 2)) (by positivity))).1
  have hns_pos : ∀ k : ℕ, 0 < ns k := fun k ↦
    lt_of_lt_of_le Nat.zero_lt_one (hns0.trans (hns_mono.monotone (Nat.zero_le k)))
  have hlittle : Tendsto (fun k : ℕ ↦
      (Nat.cast (ns k) : ℝ) * @permApproxError (ns k) ⟨(hns_pos k).ne'⟩ μ) atTop (𝓝 (0 : ℝ)) := by
    refine squeeze_zero' (Eventually.of_forall fun k ↦
        mul_nonneg (Nat.cast_nonneg _) (@permApproxError_nonneg (ns k) ⟨(hns_pos k).ne'⟩ μ))
      (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) ?_
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨_, hspec⟩ := Classical.choose_spec
      (hex_lt (ns k') (1 / ((k' : ℝ) + 2)) (by positivity))
    have hcast : ((k' + 1 : ℕ) : ℝ) + 1 = (k' : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    exact hspec.le
  obtain ⟨ms, hms_mono, hms0, hatTop⟩ :=
    exists_subseq_superlinear_lower_of_subseq_littleO μ hns_mono hns0 hlittle
  have hms_pos : ∀ j : ℕ, 0 < ms j := fun j ↦
    lt_of_lt_of_le Nat.zero_lt_one (hms0.trans (hms_mono.monotone (Nat.zero_le j)))
  obtain ⟨j, hj⟩ := eventually_atTop.mp (hatTop.eventually_gt_atTop C)
  let _ : NeZero (ms j) := ⟨(hms_pos j).ne'⟩
  have hm_pos : (0 : ℝ) < (ms j : ℝ) := Nat.cast_pos.mpr (hms_pos j)
  have hle_C : (ms j : ℝ) * permApproxError (ms j) μ ≤ C := by
    have := mul_le_mul_of_nonneg_left (hC (ms j)) hm_pos.le
    rwa [mul_div_cancel₀ _ hm_pos.ne'] at this
  exact (hj j le_rfl).not_ge hle_C

/-! ### 2. Pointwise Hölder and Lipschitz Obstructions (Theorem 1.3(2)) -/

/-- Equivalence between `1`-Hölder continuity at `x` and pointwise Lipschitz continuity at `x`. -/
@[simp, grind =]
theorem isPointwiseHolderAt_one_iff_isPointwiseLipschitzAt (f : ℝ → ℝ) (x : ℝ) :
    IsPointwiseHolderAt f 1 x ↔ IsPointwiseLipschitzAt f x := by
  simp only [isPointwiseHolderAt_def, isPointwiseLipschitzAt_def, Real.rpow_one]

/-- **Theorem 1.3(2) for general measure-preserving maps (`\label{thm:regular_not_approximable}`,
part 2)**: if `f : ℝ → ℝ` preserves `unitUniformMeasure` and is pointwise `α`-Hölder (`0 < α ≤ 1`)
at some `x ∈ [0, 1]`, then `D_n(μ_f) = Ω(n ^ (-1 / α))`. -/
theorem regular_not_approximable_holder_of_measurePreserving {f : ℝ → ℝ}
    (hf : MeasurePreserving f unitUniformMeasure unitUniformMeasure) {α x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hhold : IsPointwiseHolderAt f α x) :
    let μ := Permuton.ofMeasurePreserving f hf
    (∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n], c * (n : ℝ) ^ (-1 / α) ≤ permApproxError n μ) ∧
      ((fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (-1 / α)) =O[atTop]
        (fun n : ℕ+ ↦ permApproxError (n : ℕ) μ)) := by
  intro μ
  obtain ⟨C, hC_pos, hC⟩ := hhold
  let C' : ℝ := max C 1
  have hC'_ge1 : 1 ≤ C' := le_max_right C 1
  have hC_le : C ≤ C' := le_max_left C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one hC'_ge1
  let c : ℝ := (8 * C') ^ (-1 / α) / 4
  have hc_pos : 0 < c := by
    dsimp [c]
    have hpos : 0 < (8 * C') ^ (-1 / α) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  have hmain : ∀ (n : ℕ) [NeZero n], c * (n : ℝ) ^ (-1 / α) ≤ permApproxError n μ := by
    intro n _
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    obtain ⟨π, hπ⟩ := exists_perm_eq_permApproxError n μ
    rw [← hπ]
    let i : Fin n := clampedGridIndex n hn x
    let j : Fin n := π i
    let a₀ : ℝ := (i : ℝ) / (n : ℝ)
    let b₀ : ℝ := ((i : ℝ) + 1) / (n : ℝ)
    let c₀ : ℝ := (j : ℝ) / (n : ℝ)
    let d₀ : ℝ := ((j : ℝ) + 1) / (n : ℝ)
    have hx_cell : x ∈ Set.Icc a₀ b₀ := mem_gridInterval_clampedGridIndex hn hx
    have hab₀ : b₀ - a₀ = 1 / (n : ℝ) := by
      dsimp [a₀, b₀]; field_simp [hn_pos.ne']; ring
    have hcd₀ : d₀ - c₀ = 1 / (n : ℝ) := by
      dsimp [c₀, d₀]; field_simp [hn_pos.ne']; ring
    have ha₀_01 : a₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (le_trans (by exact_mod_cast i.isLt.le) le_rfl)⟩
    have hb₀_01 : b₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt)⟩
    have hc₀_01 : c₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (le_trans (by exact_mod_cast j.isLt.le) le_rfl)⟩
    have hd₀_01 : d₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt j.isLt)⟩
    let base : ℝ := (8 * C' * (n : ℝ))⁻¹
    have hbase_pos : 0 < base := by dsimp [base]; positivity
    have hbase_lt : base < 1 / (2 * (n : ℝ)) := by
      dsimp [base]
      rw [← one_div]
      refine div_lt_div_of_pos_left zero_lt_one (by positivity) ?_
      nlinarith
    have hbase_le1 : base ≤ 1 := hbase_lt.le.trans (by
      rw [div_le_one (by positivity)]
      linarith)
    let t : ℝ := base ^ (1 / α)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hbase_pos _
    have ht_le_base : t ≤ base := by
      have hexp_ge1 : 1 ≤ 1 / α := (one_le_div hα0).mpr hα1
      calc base ^ (1 / α)
          ≤ base ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1 hexp_ge1
        _ = base := Real.rpow_one base
    have ht_lt_half : t < 1 / (2 * (n : ℝ)) := ht_le_base.trans_lt hbase_lt
    have ht_alpha : C' * t ^ α = 1 / (8 * (n : ℝ)) := by
      dsimp [t]
      rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
      dsimp [base]
      field_simp [hC'_pos.ne', hn_pos.ne']
    have ht_eq_c : t / 4 = c * (n : ℝ) ^ (-1 / α) := by
      have h1 : base ^ (1 / α) = (8 * C' * (n : ℝ)) ^ (-1 / α) := by
        dsimp [base]
        rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_div]
      rw [show t = base ^ (1 / α) from rfl, h1,
        Real.mul_rpow (by positivity : (0 : ℝ) ≤ 8 * C') hn_pos.le]
      dsimp [c]
      ring
    -- Construct horizontal subinterval `[a₁, b₁] ⊆ [a₀, b₀]` of length `t` with `|u - x| ≤ t`.
    let a₁ : ℝ := if x ≤ (a₀ + b₀) / 2 then x else x - t
    let b₁ : ℝ := if x ≤ (a₀ + b₀) / 2 then x + t else x
    have hab₁_sub : Set.Icc a₁ b₁ ⊆ Set.Icc a₀ b₀ ∧ b₁ - a₁ = t ∧
        ∀ u ∈ Set.Icc a₁ b₁, |u - x| ≤ t := by
      have hhalf_n : 2 * (1 / (2 * (n : ℝ))) = 1 / (n : ℝ) := by
        field_simp [hn_pos.ne']
      dsimp [a₁, b₁]
      split_ifs with hx_mid
      · refine ⟨fun u hu ↦ ⟨hx_cell.1.trans hu.1,
            hu.2.trans (by linarith [hab₀, ht_lt_half, hhalf_n])⟩,
          by ring, fun u hu ↦ abs_le.mpr ⟨by linarith [hu.1, ht_pos], by linarith [hu.2]⟩⟩
      · push Not at hx_mid
        refine ⟨fun u hu ↦ ⟨(by linarith [hab₀, ht_lt_half, hhalf_n] : a₀ ≤ x - t).trans hu.1,
          hu.2.trans hx_cell.2⟩, by ring,
          fun u hu ↦ abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2, ht_pos]⟩⟩
    -- Construct vertical subinterval `[c₁, d₁] ⊆ [c₀, d₀]` of length `1 / (4 * n)` avoiding cusp.
    let c₁ : ℝ := if f x ≤ (c₀ + d₀) / 2 then d₀ - 1 / (4 * (n : ℝ)) else c₀
    let d₁ : ℝ := if f x ≤ (c₀ + d₀) / 2 then d₀ else c₀ + 1 / (4 * (n : ℝ))
    have hcd₁_sub : Set.Icc c₁ d₁ ⊆ Set.Icc c₀ d₀ ∧ d₁ - c₁ = 1 / (4 * (n : ℝ)) ∧
        ∀ y ∈ Set.Icc c₁ d₁, 1 / (4 * (n : ℝ)) ≤ |y - f x| := by
      have hquarter_pos : (0 : ℝ) < 1 / (4 * (n : ℝ)) := by positivity
      have hhalf_eq : 2 * (1 / (4 * (n : ℝ))) = (1 / (n : ℝ)) / 2 := by
        field_simp [hn_pos.ne']; ring
      dsimp [c₁, d₁]
      split_ifs with hfx_mid
      · refine ⟨fun y hy ↦ ⟨(by linarith [hcd₀, hhalf_eq] : c₀ ≤ d₀ - 1 / (4 * (n : ℝ))).trans hy.1,
          hy.2⟩, by ring, fun y hy ↦ ?_⟩
        have hy_gt : 1 / (4 * (n : ℝ)) ≤ y - f x := by linarith [hy.1, hcd₀, hhalf_eq]
        exact hy_gt.trans (le_abs_self _)
      · push Not at hfx_mid
        refine ⟨fun y hy ↦ ⟨hy.1,
          hy.2.trans (by linarith [hcd₀, hhalf_eq] : c₀ + 1 / (4 * (n : ℝ)) ≤ d₀)⟩,
          by ring, fun y hy ↦ ?_⟩
        have hy_gt : 1 / (4 * (n : ℝ)) ≤ f x - y := by linarith [hy.2, hcd₀, hhalf_eq]
        rw [abs_sub_comm]
        exact hy_gt.trans (le_abs_self _)
    -- Check `μ_f(R_t) = 0`.
    let R : Set (ℝ × ℝ) := Set.Icc a₁ b₁ ×ˢ Set.Icc c₁ d₁
    have ha₁_le_b₁ : a₁ ≤ b₁ := by linarith [hab₁_sub.2.1, ht_pos]
    have hc₁_le_d₁ : c₁ ≤ d₁ := by
      have : (0 : ℝ) < 1 / (4 * (n : ℝ)) := by positivity
      linarith [hcd₁_sub.2.1]
    have ha₁_01 : a₁ ∈ Set.Icc (0 : ℝ) 1 := by
      have h := hab₁_sub.1 ⟨le_rfl, ha₁_le_b₁⟩
      exact ⟨ha₀_01.1.trans h.1, h.2.trans hb₀_01.2⟩
    have hb₁_01 : b₁ ∈ Set.Icc (0 : ℝ) 1 := by
      have h := hab₁_sub.1 ⟨ha₁_le_b₁, le_rfl⟩
      exact ⟨ha₀_01.1.trans h.1, h.2.trans hb₀_01.2⟩
    have hc₁_01 : c₁ ∈ Set.Icc (0 : ℝ) 1 := by
      have h := hcd₁_sub.1 ⟨le_rfl, hc₁_le_d₁⟩
      exact ⟨hc₀_01.1.trans h.1, h.2.trans hd₀_01.2⟩
    have hd₁_01 : d₁ ∈ Set.Icc (0 : ℝ) 1 := by
      have h := hcd₁_sub.1 ⟨hc₁_le_d₁, le_rfl⟩
      exact ⟨hc₀_01.1.trans h.1, h.2.trans hd₀_01.2⟩
    have hμ_zero : μ.toMeasure.real R = 0 := by
      have hnull : μ.toMeasure R = 0 := by
        dsimp [μ, R]
        rw [Permuton.toMeasure_ofMeasurePreserving, graphMeasure_def,
          Measure.map_apply (by have := hf.measurable; fun_prop)
            (measurableSet_Icc.prod measurableSet_Icc)]
        have hemp : (fun u : ℝ ↦ (u, f u)) ⁻¹' (Set.Icc a₁ b₁ ×ˢ Set.Icc c₁ d₁) = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun u ⟨hu_x, hu_y⟩ ↦ ?_
          have hu_01 : u ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨ha₁_01.1.trans hu_x.1, hu_x.2.trans hb₁_01.2⟩
          have hhold_u : |f u - f x| ≤ C * |u - x| ^ α := hC u hu_01
          have hrpow_u : |u - x| ^ α ≤ t ^ α :=
            Real.rpow_le_rpow (abs_nonneg _) (hab₁_sub.2.2 u hu_x) hα0.le
          have hupper_u : |f u - f x| ≤ 1 / (8 * (n : ℝ)) := calc
            |f u - f x| ≤ C * |u - x| ^ α := hhold_u
            _ ≤ C' * t ^ α := mul_le_mul hC_le hrpow_u (by positivity) hC'_pos.le
            _ = 1 / (8 * (n : ℝ)) := ht_alpha
          have hlower_u : 1 / (4 * (n : ℝ)) ≤ |f u - f x| := hcd₁_sub.2.2 (f u) hu_y
          have hlt_frac : 1 / (8 * (n : ℝ)) < 1 / (4 * (n : ℝ)) :=
            div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
          linarith
        rw [hemp, measure_empty]
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
    -- Check `(empiricalPermuton π).toMeasure.real R ≥ t / 4`.
    have hπ_ge : t / 4 ≤ (empiricalPermuton π).toMeasure.real R := by
      dsimp [R]
      rw [empiricalPermuton_measureReal_Icc_prod]
      have hi_term : t * (1 / (4 * (n : ℝ))) ≤
          max 0 (min b₁ (((i : ℝ) + 1) / (n : ℝ)) - max a₁ ((i : ℝ) / (n : ℝ))) *
            max 0 (min d₁ (((π i : ℝ) + 1) / (n : ℝ)) - max c₁ ((π i : ℝ) / (n : ℝ))) := by
        have hx_sub1 := hab₁_sub.1 ⟨le_rfl, ha₁_le_b₁⟩
        have hx_sub2 := hab₁_sub.1 ⟨ha₁_le_b₁, le_rfl⟩
        have hy_sub1 := hcd₁_sub.1 ⟨le_rfl, hc₁_le_d₁⟩
        have hy_sub2 := hcd₁_sub.1 ⟨hc₁_le_d₁, le_rfl⟩
        change a₀ ≤ a₁ ∧ a₁ ≤ b₀ at hx_sub1
        change a₀ ≤ b₁ ∧ b₁ ≤ b₀ at hx_sub2
        change c₀ ≤ c₁ ∧ c₁ ≤ d₀ at hy_sub1
        change c₀ ≤ d₁ ∧ d₁ ≤ d₀ at hy_sub2
        have hmin_x : min b₁ (((i : ℝ) + 1) / (n : ℝ)) = b₁ := min_eq_left hx_sub2.2
        have hmax_x : max a₁ ((i : ℝ) / (n : ℝ)) = a₁ := max_eq_left hx_sub1.1
        have hmin_y : min d₁ (((π i : ℝ) + 1) / (n : ℝ)) = d₁ := min_eq_left hy_sub2.2
        have hmax_y : max c₁ ((π i : ℝ) / (n : ℝ)) = c₁ := max_eq_left hy_sub1.1
        rw [hmin_x, hmax_x, hab₁_sub.2.1, max_eq_right ht_pos.le,
          hmin_y, hmax_y, hcd₁_sub.2.1, max_eq_right (by positivity)]
      have hsum_ge := Finset.single_le_sum
        (f := fun r : Fin n ↦
          max 0 (min b₁ (((r : ℝ) + 1) / (n : ℝ)) - max a₁ ((r : ℝ) / (n : ℝ))) *
            max 0 (min d₁ (((π r : ℝ) + 1) / (n : ℝ)) - max c₁ ((π r : ℝ) / (n : ℝ))))
        (fun _ _ ↦ mul_nonneg (le_max_left _ _) (le_max_left _ _)) (Finset.mem_univ i)
      calc t / 4
          = (n : ℝ) * (t * (1 / (4 * (n : ℝ)))) := by field_simp [hn_pos.ne']
        _ ≤ (n : ℝ) * _ := mul_le_mul_of_nonneg_left (hi_term.trans hsum_ge) hn_pos.le
    have hrect_le := abs_measureReal_rect_sub_le_rectDist
      μ.toMeasure (empiricalPermuton π).toMeasure
      ha₁_01 hb₁_01 hc₁_01 hd₁_01 ha₁_le_b₁ hc₁_le_d₁
    calc c * (n : ℝ) ^ (-1 / α)
        = t / 4 := ht_eq_c.symm
      _ ≤ (empiricalPermuton π).toMeasure.real R := hπ_ge
      _ = |μ.toMeasure.real R - (empiricalPermuton π).toMeasure.real R| := by
          rw [hμ_zero, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg]
      _ ≤ rectDist μ.toMeasure (empiricalPermuton π).toMeasure := hrect_le
  refine ⟨⟨c, hc_pos, hmain⟩, ?_⟩
  refine Asymptotics.IsBigO.of_bound (1 / c) (Eventually.of_forall fun n ↦ ?_)
  have hn_bound := hmain (n : ℕ)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (permApproxError_nonneg (n : ℕ) μ)]
  calc ((n : ℕ) : ℝ) ^ (-1 / α)
      = (1 / c) * (c * ((n : ℕ) : ℝ) ^ (-1 / α)) := by field_simp [hc_pos.ne']
    _ ≤ (1 / c) * permApproxError (n : ℕ) μ :=
        mul_le_mul_of_nonneg_left hn_bound (by positivity)

/-- **Theorem 1.3(2) (`\label{thm:regular_not_approximable}`, part 2, Hölder case)**:
for an almost-everywhere defined measure-preserving bijection `f` that is pointwise `α`-Hölder at
some `x ∈ [0, 1]` (`0 < α ≤ 1`), `D_n(μ_f) = Ω(n ^ (-1 / α))`. -/
theorem regular_not_approximable_holder {f : ℝ → ℝ} (hf : IsAEMeasurePreservingBijection f)
    {α x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hhold : IsPointwiseHolderAt f α x) :
    let μ := Permuton.ofMeasurePreserving f hf.measurePreserving
    (∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n], c * (n : ℝ) ^ (-1 / α) ≤ permApproxError n μ) ∧
      ((fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (-1 / α)) =O[atTop]
        (fun n : ℕ+ ↦ permApproxError (n : ℕ) μ)) :=
  regular_not_approximable_holder_of_measurePreserving hf.measurePreserving hx hα0 hα1 hhold

/-- **Theorem 1.3(2) (`\label{thm:regular_not_approximable}`, part 2, Lipschitz specialization)**:
if an almost-everywhere defined measure-preserving bijection `f` is pointwise Lipschitz at some
`x ∈ [0, 1]`, then `D_n(μ_f) = Ω(1 / n)` (`c / n ≤ D_n(μ_f)` for all `n ≥ 1`), so no superlinear
approximation along any strictly increasing subsequence is possible. -/
theorem regular_not_approximable_lipschitz {f : ℝ → ℝ} (hf : IsAEMeasurePreservingBijection f)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hlip : IsPointwiseLipschitzAt f x) :
    let μ := Permuton.ofMeasurePreserving f hf.measurePreserving
    (∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n], c / (n : ℝ) ≤ permApproxError n μ) ∧
      ((fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ)) =O[atTop]
        (fun n : ℕ+ ↦ permApproxError (n : ℕ) μ)) ∧
      (¬ ∃ (ns : ℕ → ℕ) (hns_mono : StrictMono ns) (hns0 : 1 ≤ ns 0),
        Tendsto (fun k : ℕ ↦
          (ns k : ℝ) * @permApproxError (ns k)
            ⟨(lt_of_lt_of_le Nat.zero_lt_one (hns0.trans (hns_mono.monotone (Nat.zero_le k)))).ne'⟩
            μ) atTop (𝓝 0)) := by
  intro μ
  have hhold1 : IsPointwiseHolderAt f 1 x :=
    (isPointwiseHolderAt_one_iff_isPointwiseLipschitzAt f x).mpr hlip
  obtain ⟨⟨c, hc_pos, hc_le⟩, _⟩ :=
    regular_not_approximable_holder hf hx zero_lt_one le_rfl hhold1
  have hdiv_le : ∀ (n : ℕ) [NeZero n], c / (n : ℝ) ≤ permApproxError n μ := by
    intro n _
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have hpow : (n : ℝ) ^ (-1 / (1 : ℝ)) = (n : ℝ)⁻¹ := by
      rw [div_one, Real.rpow_neg_one]
    calc c / (n : ℝ)
        = c * (n : ℝ) ^ (-1 / (1 : ℝ)) := by rw [hpow, div_eq_mul_inv]
      _ ≤ permApproxError n μ := hc_le n
  have hbigO : (fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ)) =O[atTop]
      (fun n : ℕ+ ↦ permApproxError (n : ℕ) μ) := by
    refine Asymptotics.IsBigO.of_bound (1 / c) (Eventually.of_forall fun n ↦ ?_)
    have hn_bound := hdiv_le (n : ℕ)
    have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.pos
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (permApproxError_nonneg (n : ℕ) μ)]
    calc 1 / ((n : ℕ) : ℝ)
        = (1 / c) * (c / ((n : ℕ) : ℝ)) := by field_simp [hc_pos.ne']
      _ ≤ (1 / c) * permApproxError (n : ℕ) μ :=
          mul_le_mul_of_nonneg_left hn_bound (by positivity)
  refine ⟨⟨c, hc_pos, hdiv_le⟩, hbigO, ?_⟩
  rintro ⟨ns, hns_mono, hns0, htend0⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htend0.eventually (gt_mem_nhds hc_pos))
  have hns_pos : 0 < ns K :=
    lt_of_lt_of_le Nat.zero_lt_one (hns0.trans (hns_mono.monotone (Nat.zero_le K)))
  let _ : NeZero (ns K) := ⟨hns_pos.ne'⟩
  have hns_rpos : (0 : ℝ) < (ns K : ℝ) := Nat.cast_pos.mpr hns_pos
  have hge_c : c ≤ (ns K : ℝ) * permApproxError (ns K) μ := by
    have := mul_le_mul_of_nonneg_left (hdiv_le (ns K)) hns_rpos.le
    rwa [mul_div_cancel₀ _ hns_rpos.ne'] at this
  exact (hK K le_rfl).not_ge hge_c

/-! ### 3. Biased Brownian Separable Permuton Lower Bound (Theorem 1.5) -/

/-- **Theorem 1.5 (`\label{thm:brownian_approx}`)**:
for every bias `p ∈ [0, 1]`, almost surely with respect to `biasedBrownianSeparablePermutonLaw p`,
the biased Brownian separable permuton `μ` satisfies `D_n(μ) = Ω(1 / n)`. -/
theorem brownian_separable_permApproxError_omega (p : unitInterval) :
    ∀ᵐ μ ∂(biasedBrownianSeparablePermutonLaw p),
      (∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n], c / (n : ℝ) ≤ permApproxError n μ) ∧
      ((fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ)) =O[atTop]
        (fun n : ℕ+ ↦ permApproxError (n : ℕ) μ)) := by
  filter_upwards [ae_exists_lipschitzAt_brownianSeparable p] with μ ⟨f, hf, hμ, x₀, hx₀, hlip⟩
  obtain ⟨hc, hbigO, _⟩ := regular_not_approximable_lipschitz hf hx₀ hlip
  rw [hμ]
  exact ⟨hc, hbigO⟩

/-! ### 4. Monotone Curve `Θ(1/n)` Bound and Unified Main Theorems -/

/-- Non-vacuity witness for `HasFiniteMonotoneCurveCover`: `Permuton.id` is supported on the
single coordinatewise monotone curve `t ↦ (t, t)` (`t ∈ [0, 1]`). -/
theorem hasFiniteMonotoneCurveCover_id :
    HasFiniteMonotoneCurveCover ProbabilityTheory.Permuton.id := by
  rw [hasFiniteMonotoneCurveCover_def]
  refine ⟨1, fun _ ↦ 0, fun _ ↦ 1, fun _ t ↦ (t, t), fun _ ↦ ?_, ?_⟩
  · exact (isCoordMonotoneCurve_def 0 1 (fun t : ℝ ↦ (t, t))).mpr
      ⟨zero_le_one, by fun_prop, Or.inl fun x _ y _ h ↦ h, Or.inl fun x _ y _ h ↦ h⟩
  · have hcomp : IsCompact ((fun t : ℝ ↦ (t, t)) '' Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.image (continuous_id.prodMk continuous_id)
    have hnull :
        Permuton.id.toMeasure ((fun t : ℝ ↦ (t, t)) '' Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [Permuton.id_def,
        Measure.map_apply (by fun_prop) hcomp.isClosed.measurableSet.compl]
      have hsub :
          (fun u : ℝ ↦ (u, u)) ⁻¹' ((fun t : ℝ ↦ (t, t)) '' Set.Icc (0 : ℝ) 1)ᶜ ⊆
            (Set.Icc (0 : ℝ) 1)ᶜ :=
        fun u hu huIcc ↦ hu ⟨u, huIcc, rfl⟩
      refine measure_mono_null hsub ?_
      rw [← Permuton.fst_toMeasure Permuton.id, Measure.fst,
        Measure.map_apply measurable_fst measurableSet_Icc.compl]
      exact measure_mono_null (t := (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ)
        (fun p hp hmem ↦ hp hmem.1)
        Permuton.id.isPermuton.measure_compl_Icc_prod_Icc
    exact (Measure.support_subset_of_isClosed hcomp.isClosed hnull).trans
      (fun p hp ↦ Set.mem_iUnion.mpr ⟨0, hp⟩)

/-- Full `Θ(1 / n)` approximation rate for permutons supported on finitely many coordinatewise
monotone curves: whenever `HasFiniteMonotoneCurveCover μ` holds, there exist `0 < c` and `0 < C`
such that `c / n ≤ D_n(μ) ≤ C / n` for all `n ≥ 1`, and `D_n(μ)` and `1 / n` are mutually
`Asymptotics.IsBigO` along `atTop` on `ℕ+`. -/
theorem monotoneCurveCover_permApproxError_theta {μ : Permuton}
    (hcov : HasFiniteMonotoneCurveCover μ) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      c / (n : ℝ) ≤ permApproxError n μ ∧ permApproxError n μ ≤ C / (n : ℝ)) ∧
      ((fun n : ℕ+ ↦ permApproxError (n : ℕ) μ) =O[atTop]
        (fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ))) ∧
      ((fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ)) =O[atTop]
        (fun n : ℕ+ ↦ permApproxError (n : ℕ) μ)) := by
  obtain ⟨C, hC_pos, hC⟩ := monotoneCurveCover_permApproxError_le hcov
  have hpos : ∀ (n : ℕ) [NeZero n], 0 < permApproxError n μ :=
    fun n _ ↦ monotoneCurveCover_permApproxError_pos hcov n
  obtain ⟨c, hc_pos, hc⟩ := exists_inv_le_permApproxError_of_upper μ ⟨C, hC_pos, hC⟩ hpos
  refine ⟨⟨c, C, hc_pos, hC_pos, fun n _ ↦ ⟨hc n, hC n⟩⟩,
    isBigO_monotoneCurveCover_permApproxError hcov, ?_⟩
  refine Asymptotics.IsBigO.of_bound (1 / c) (Eventually.of_forall fun n ↦ ?_)
  have hn_bound := hc (n : ℕ)
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (permApproxError_nonneg (n : ℕ) μ)]
  calc 1 / ((n : ℕ) : ℝ)
      = (1 / c) * (c / ((n : ℕ) : ℝ)) := by field_simp [hc_pos.ne']
    _ ≤ (1 / c) * permApproxError (n : ℕ) μ :=
        mul_le_mul_of_nonneg_left hn_bound (by positivity)

/-- Unified universal permuton approximability theorem:
(1) uniformly across all permutons `μ`, `D_n(μ) = O((log n)^{3 / 2} / n)`;
(2) for every absolutely continuous permuton `μ`, `D_n(μ) = Ω((log n)^{1 / 2} / n)`;
(3) for every permuton `μ` whose support is covered by finitely many coordinatewise monotone
curves, `D_n(μ) = Θ(1 / n)`. -/
theorem universal_approximability :
    (∃ C : ℝ, 0 < C ∧ ∀ (μ : Permuton) (n : ℕ) [NeZero n], 2 ≤ n →
        permApproxError n μ ≤ C * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / (n : ℝ)) ∧
      (∀ μ : Permuton,
        (fun n : ℕ+ ↦ permApproxError (n : ℕ) μ) =O[atTop]
          (fun n : ℕ+ ↦ (Real.log ((n : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) / ((n : ℕ) : ℝ))) ∧
      (∀ μ : Permuton, μ.toMeasure ≪ volume →
        (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) [NeZero n], N₀ ≤ n →
          c * Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ≤ permApproxError n μ) ∧
        ((fun n : ℕ+ ↦ (Real.log ((n : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) / ((n : ℕ) : ℝ)) =O[atTop]
          (fun n : ℕ+ ↦ permApproxError (n : ℕ) μ))) ∧
      (∀ μ : Permuton, HasFiniteMonotoneCurveCover μ →
        (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) [NeZero n],
          c / (n : ℝ) ≤ permApproxError n μ ∧ permApproxError n μ ≤ C / (n : ℝ)) ∧
        ((fun n : ℕ+ ↦ permApproxError (n : ℕ) μ) =O[atTop]
          (fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ))) ∧
        ((fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ)) =O[atTop]
          (fun n : ℕ+ ↦ permApproxError (n : ℕ) μ))) :=
  ⟨universal_approximability_upper, isBigO_permApproxError_universal,
    fun μ hac ↦ ⟨universal_approximability_absCont_lower μ hac,
      isBigO_absCont_permApproxError μ hac⟩,
    fun _ hcov ↦ monotoneCurveCover_permApproxError_theta hcov⟩

/-- Unified regularity-obstruction theorem for permutons `μ_f` supported on graphs of
almost-everywhere defined measure-preserving bijections `f`:
(1) if `D_{n_k}(μ_f) = o(1 / n_k)` along a strictly increasing subsequence, then
`D_{m_j}(μ_f) = ω(1 / m_j)` along another strictly increasing subsequence;
(2) if `f` is pointwise `α`-Hölder (`0 < α ≤ 1`) at some `x ∈ [0, 1]`, then
`D_n(μ_f) = Ω(n ^ (-1 / α))`, and pointwise Lipschitz continuity at `x` rules out superlinear
approximation along any subsequence;
(3) for every `0 < α ≤ 1`, there exist an almost-everywhere defined measure-preserving bijection
`f` and a subsequence `Ns` such that `f` is pointwise `α`-Hölder on a dense Hausdorff-dimension-`1`
subset of `[0, 1]` while `D_{Ns k}(μ_f) = O(log (Ns k) / (Ns k) ^ (1 / α))`. -/
theorem regular_not_approximable :
    (∀ {f : ℝ → ℝ} (hf : IsAEMeasurePreservingBijection f)
        {ns : ℕ → ℕ} (hns_mono : StrictMono ns) (hns0 : 1 ≤ ns 0),
      Tendsto (fun k : ℕ ↦
        (ns k : ℝ) * @permApproxError (ns k)
          ⟨(lt_of_lt_of_le Nat.zero_lt_one
            (hns0.trans (hns_mono.monotone (Nat.zero_le k)))).ne'⟩
          (Permuton.ofMeasurePreserving f hf.measurePreserving)) atTop (𝓝 0) →
      ∃ (ms : ℕ → ℕ) (hms_mono : StrictMono ms) (hms0 : 1 ≤ ms 0),
        Tendsto (fun j : ℕ ↦
          (ms j : ℝ) * @permApproxError (ms j)
            ⟨(lt_of_lt_of_le Nat.zero_lt_one
              (hms0.trans (hms_mono.monotone (Nat.zero_le j)))).ne'⟩
            (Permuton.ofMeasurePreserving f hf.measurePreserving)) atTop atTop) ∧
    (∀ {f : ℝ → ℝ} (hf : IsAEMeasurePreservingBijection f) {α x : ℝ},
      x ∈ Set.Icc (0 : ℝ) 1 → 0 < α → α ≤ 1 → IsPointwiseHolderAt f α x →
      let μ := Permuton.ofMeasurePreserving f hf.measurePreserving
      (∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n], c * (n : ℝ) ^ (-1 / α) ≤ permApproxError n μ) ∧
        ((fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (-1 / α)) =O[atTop]
          (fun n : ℕ+ ↦ permApproxError (n : ℕ) μ))) ∧
    (∀ {f : ℝ → ℝ} (hf : IsAEMeasurePreservingBijection f) {x : ℝ},
      x ∈ Set.Icc (0 : ℝ) 1 → IsPointwiseLipschitzAt f x →
      let μ := Permuton.ofMeasurePreserving f hf.measurePreserving
      (∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n], c / (n : ℝ) ≤ permApproxError n μ) ∧
        ((fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ)) =O[atTop]
          (fun n : ℕ+ ↦ permApproxError (n : ℕ) μ)) ∧
        (¬ ∃ (ns : ℕ → ℕ) (hns_mono : StrictMono ns) (hns0 : 1 ≤ ns 0),
          Tendsto (fun k : ℕ ↦
            (ns k : ℝ) * @permApproxError (ns k)
              ⟨(lt_of_lt_of_le Nat.zero_lt_one
                (hns0.trans (hns_mono.monotone (Nat.zero_le k)))).ne'⟩
              μ) atTop (𝓝 0))) ∧
    (∀ {α : ℝ}, 0 < α → α ≤ 1 →
      ∃ (f : ℝ → ℝ) (hf : IsAEMeasurePreservingBijection f) (Ns : ℕ → ℕ)
        (_ : StrictMono Ns) (hNs2 : ∀ k : ℕ, 2 ≤ Ns k),
        closure {x ∈ Set.Icc (0 : ℝ) 1 | IsPointwiseHolderAt f α x} = Set.Icc (0 : ℝ) 1 ∧
        dimH {x ∈ Set.Icc (0 : ℝ) 1 | IsPointwiseHolderAt f α x} = 1 ∧
        (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
          @permApproxError (Ns k)
            ⟨(lt_of_lt_of_le (by norm_num : 0 < 2) (hNs2 k)).ne'⟩
            (Permuton.ofMeasurePreserving f hf.measurePreserving) ≤
            C * Real.log (Ns k : ℝ) / (Ns k : ℝ) ^ (1 / α)) ∧
        ((fun k : ℕ ↦
            @permApproxError (Ns k)
              ⟨(lt_of_lt_of_le (by norm_num : 0 < 2) (hNs2 k)).ne'⟩
              (Permuton.ofMeasurePreserving f hf.measurePreserving)) =O[atTop]
          (fun k : ℕ ↦ Real.log (Ns k : ℝ) / (Ns k : ℝ) ^ (1 / α)))) :=
  ⟨fun hf ↦ regular_not_approximable_part1 hf,
    fun hf ↦ regular_not_approximable_holder hf,
    fun hf ↦ regular_not_approximable_lipschitz hf,
    fun hα0 hα1 ↦ regular_not_approximable_part3 hα0 hα1⟩

end Papers.arxiv_2605_02298
