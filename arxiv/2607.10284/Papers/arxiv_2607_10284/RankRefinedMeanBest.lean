module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sing-Yun Wu, Sheng Yun Wu, I-Min Chiang,
   Tai-Yue Li, "Rank-Refined Quantum-Behaved Particle Swarm Optimization for Quantum Molecular
   Generation", arXiv:2607.10284, https://arxiv.org/abs/2607.10284. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2607_10284.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic, Convex-Hull, Directional, and Harmonic Analysis of RR Mean-Best

This module establishes the mathematical structure of the Rank-Refined (RR) mean-best update
`m_RR^t` defined in Eq. (9) of Sing-Yun Wu, Sheng Yun Wu, I-Min Chiang, and Tai-Yue Li,
*Rank-Refined Quantum-Behaved Particle Swarm Optimization for Quantum Molecular Generation*
(`arXiv:2607.10284`, `main.tex`, Section 3.3, lines 148–163).
All results hold unconditionally under standard Lean axioms.

## Main results

* `rrMeanBest_eq_weighted_sum`, `sum_rrWeight_eq_one`, `rrMeanBest_eq_affineCombination`:
  exact weighted-sum and affine-combination representations of `m_RR^t`.
* `rrMeanBest_map_affine`, `rrMeanBest_const`, `rrMeanBest_zero_rho`:
  affine equivariance, fixed-point preservation, and reduction to standard QPSO at `ρ = 0`.
* `rrWeight_strictAnti`, `rrWeight_nonneg_iff`:
  strict rank-monotonicity of weights for `ρ > 0` and exact positivity threshold `ρ ≤ 1 / M`.
* `rrMeanBest_mem_convexHull`, `rrMeanBest_extrapolates_of_gt_inv`:
  sharp characterization of when `m_RR^t` stays inside `convexHull ℝ (Set.range pSorted)` versus
  extrapolates beyond it, with specializations to the paper's `ρ = 0.015` across
  `M ∈ {16, 32, 48, 64}` (`M ≤ 66`, convex) and `M ∈ {96, 128}` (`M ≥ 67`, extrapolative).
* `inner_rrCorrection_nonneg_of_antitone`, `inner_rrMeanBest_gt_meanBest_of_strict_gap`:
  directional separation theorem formalizing `main.tex`, line 163.
* `norm_rrMeanBest_sub_meanBest_le`, `norm_rrMeanBest_sub_meanBest_sharp`:
  exact harmonic-number deviation bound `|ρ| * H_{⌊M/2⌋} * R` and matching sharpness witness.
-/

public section

namespace Papers.arxiv_2607_10284

open scoped BigOperators RealInnerProductSpace

/-! ### Closed-Form Rank-Weight Representation and Affine Equivariance -/

private lemma rrWeight_decomp (M : ℕ) (ρ : ℝ) (j : Fin M) :
    rrWeight M ρ j =
      (M : ℝ)⁻¹ +
        (if j.val < M / 2 then ρ / ((j.val + 1 : ℕ) : ℝ) else 0) -
        (if M - M / 2 ≤ j.val then ρ / ((M - j.val : ℕ) : ℝ) else 0) := by
  by_cases h1 : j.val < M / 2
  · have h2 : ¬ M - M / 2 ≤ j.val := by omega
    rw [rrWeight_of_lt_half h1]
    simp [h1, h2]
  · by_cases h2 : M - M / 2 ≤ j.val
    · rw [rrWeight_of_ge_sub_half h2]
      simp [h1, h2]
    · rw [rrWeight_of_middle h1 h2]
      simp [h1, h2]

private lemma sum_filter_lt_half {E : Type*} [AddCommMonoid E] (M : ℕ) (f : Fin M → E) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < M / 2), f j =
      ∑ k : Fin (M / 2), f ⟨k.val, by omega⟩ := by
  symm
  refine Finset.sum_bij (fun k _ ↦ (⟨k.val, by omega⟩ : Fin M)) ?_ ?_ ?_ ?_
  · intro k _
    simp [k.isLt]
  · intro k₁ _ k₂ _ h
    exact Fin.ext (congrArg (Fin.val : Fin M → ℕ) h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _; rfl

private lemma sum_filter_ge_sub_half {E : Type*} [AddCommMonoid E] (M : ℕ) (f : Fin M → E) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ M - M / 2 ≤ j.val), f j =
      ∑ k : Fin (M / 2), f ⟨M - 1 - k.val, by omega⟩ := by
  symm
  refine Finset.sum_bij (fun k _ ↦ (⟨M - 1 - k.val, by omega⟩ : Fin M)) ?_ ?_ ?_ ?_
  · intro k _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro k₁ _ k₂ _ h
    have hv : M - 1 - k₁.val = M - 1 - k₂.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨M - 1 - j.val, by omega⟩, Finset.mem_univ _, ?_⟩
    ext
    dsimp
    omega
  · intro _ _; rfl

/-- Closed-form weighted-sum representation of `rrMeanBest`: Eq. (9) equals the linear combination
`∑ j : Fin M, rrWeight M ρ j • pSorted j`. -/
theorem rrMeanBest_eq_weighted_sum {D M : ℕ} (ρ : ℝ)
    (pSorted : Fin M → EuclideanSpace ℝ (Fin D)) :
    rrMeanBest ρ pSorted = ∑ j : Fin M, rrWeight M ρ j • pSorted j := by
  have hdecomp :
      ∑ j : Fin M, rrWeight M ρ j • pSorted j =
        (∑ j : Fin M, (M : ℝ)⁻¹ • pSorted j) +
          (∑ j : Fin M, (if j.val < M / 2 then ρ / ((j.val + 1 : ℕ) : ℝ) else 0) • pSorted j) -
          (∑ j : Fin M, (if M - M / 2 ≤ j.val then ρ / ((M - j.val : ℕ) : ℝ) else 0) •
            pSorted j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rrWeight_decomp M ρ j, sub_smul, add_smul]
  rw [hdecomp, ← Finset.smul_sum]
  have htop :
      (∑ j : Fin M, (if j.val < M / 2 then ρ / ((j.val + 1 : ℕ) : ℝ) else 0) • pSorted j) =
        ρ • ∑ k : Fin (M / 2), (((k.val + 1 : ℕ) : ℝ)⁻¹) • pSorted ⟨k.val, by omega⟩ := by
    have hite :
        (∑ j : Fin M, (if j.val < M / 2 then ρ / ((j.val + 1 : ℕ) : ℝ) else 0) • pSorted j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < M / 2),
            (ρ / ((j.val + 1 : ℕ) : ℝ)) • pSorted j := by
      simp_rw [ite_smul, zero_smul]
      rw [← Finset.sum_filter]
    rw [hite, sum_filter_lt_half, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, div_eq_mul_inv]
  have hbot :
      (∑ j : Fin M, (if M - M / 2 ≤ j.val then ρ / ((M - j.val : ℕ) : ℝ) else 0) • pSorted j) =
        ρ • ∑ k : Fin (M / 2),
          (((k.val + 1 : ℕ) : ℝ)⁻¹) • pSorted ⟨M - 1 - k.val, by omega⟩ := by
    have hite :
        (∑ j : Fin M, (if M - M / 2 ≤ j.val then ρ / ((M - j.val : ℕ) : ℝ) else 0) • pSorted j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ M - M / 2 ≤ j.val),
            (ρ / ((M - j.val : ℕ) : ℝ)) • pSorted j := by
      simp_rw [ite_smul, zero_smul]
      rw [← Finset.sum_filter]
    rw [hite, sum_filter_ge_sub_half, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : M - (M - 1 - k.val) = k.val + 1 := by omega
    rw [hsub, smul_smul, div_eq_mul_inv]
  rw [htop, hbot, rrMeanBest_eq, meanBest_eq, rrCorrection_eq, add_sub_assoc, ← smul_sub,
    ← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_sub]

/-- For every nonempty swarm (`0 < M`) and any correction strength `ρ`, the RR rank weights sum
identically to `1`. -/
theorem sum_rrWeight_eq_one {M : ℕ} (hM : 0 < M) (ρ : ℝ) :
    ∑ j : Fin M, rrWeight M ρ j = 1 := by
  have hdecomp :
      ∑ j : Fin M, rrWeight M ρ j =
        (∑ _ : Fin M, (M : ℝ)⁻¹) +
          (∑ j : Fin M, if j.val < M / 2 then ρ / ((j.val + 1 : ℕ) : ℝ) else 0) -
          (∑ j : Fin M, if M - M / 2 ≤ j.val then ρ / ((M - j.val : ℕ) : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ rrWeight_decomp M ρ j
  rw [hdecomp]
  have hbase : (∑ _ : Fin M, (M : ℝ)⁻¹) = 1 := by
    have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
    simp [hM']
  have htop :
      (∑ j : Fin M, if j.val < M / 2 then ρ / ((j.val + 1 : ℕ) : ℝ) else 0) =
        ∑ k : Fin (M / 2), ρ / ((k.val + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_filter, sum_filter_lt_half]
  have hbot :
      (∑ j : Fin M, if M - M / 2 ≤ j.val then ρ / ((M - j.val : ℕ) : ℝ) else 0) =
        ∑ k : Fin (M / 2), ρ / ((k.val + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_filter, sum_filter_ge_sub_half]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : M - (M - 1 - k.val) = k.val + 1 := by omega
    rw [hsub]
  rw [hbase, htop, hbot, add_sub_cancel_right]

/-- `rrMeanBest` is an exact affine combination of the sorted personal-best positions for every
`0 < M`. -/
theorem rrMeanBest_eq_affineCombination {D M : ℕ} (hM : 0 < M) (ρ : ℝ)
    (pSorted : Fin M → EuclideanSpace ℝ (Fin D)) :
    rrMeanBest ρ pSorted = Finset.univ.affineCombination ℝ pSorted (rrWeight M ρ) := by
  rw [Finset.affineCombination_eq_linear_combination Finset.univ pSorted (rrWeight M ρ)
    (sum_rrWeight_eq_one hM ρ), rrMeanBest_eq_weighted_sum]

/-- Affine equivariance of `rrMeanBest`: for any affine map `f : ℝ^D →ᵃ[ℝ] ℝ^{D'}` and `0 < M`,
`rrMeanBest ρ (f ∘ pSorted) = f (rrMeanBest ρ pSorted)`. -/
theorem rrMeanBest_map_affine {D D' M : ℕ} (hM : 0 < M) (ρ : ℝ)
    (f : EuclideanSpace ℝ (Fin D) →ᵃ[ℝ] EuclideanSpace ℝ (Fin D'))
    (pSorted : Fin M → EuclideanSpace ℝ (Fin D)) :
    rrMeanBest ρ (f ∘ pSorted) = f (rrMeanBest ρ pSorted) := by
  rw [rrMeanBest_eq_weighted_sum, rrMeanBest_eq_weighted_sum]
  have hf : ∀ x : EuclideanSpace ℝ (Fin D), f x = f.linear x + f 0 := fun x ↦ by
    simpa [vadd_eq_add] using f.map_vadd (0 : EuclideanSpace ℝ (Fin D)) x
  rw [hf, map_sum]
  have h1 : (∑ j : Fin M, rrWeight M ρ j • (f ∘ pSorted) j) =
      (∑ j : Fin M, rrWeight M ρ j • f.linear (pSorted j)) +
        (∑ j : Fin M, rrWeight M ρ j • f 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Function.comp_apply, hf (pSorted j), smul_add]
  rw [h1, ← Finset.sum_smul, sum_rrWeight_eq_one hM ρ, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]

/-- Fixed-point preservation: if all personal bests coincide with `c`, then `rrMeanBest ρ = c`. -/
theorem rrMeanBest_const {D M : ℕ} (hM : 0 < M) (ρ : ℝ) (c : EuclideanSpace ℝ (Fin D)) :
    rrMeanBest ρ (fun _ : Fin M ↦ c) = c := by
  rw [rrMeanBest_eq_weighted_sum, ← Finset.sum_smul, sum_rrWeight_eq_one hM ρ, one_smul]

/-- Reduction to standard QPSO: setting `ρ = 0` recovers the ordinary mean-best `meanBest`
(`main.tex`, Section 3.3, lines 148–163). -/
theorem rrMeanBest_zero_rho {D M : ℕ} (pSorted : Fin M → EuclideanSpace ℝ (Fin D)) :
    rrMeanBest 0 pSorted = meanBest pSorted := by
  rw [rrMeanBest_eq, zero_smul, add_zero]

/-- Permutation invariance of the standard mean-best baseline `meanBest`. -/
theorem meanBest_comp_equiv {D M : ℕ} (σ : Equiv.Perm (Fin M))
    (p : Fin M → EuclideanSpace ℝ (Fin D)) :
    meanBest (p ∘ σ) = meanBest p := by
  rw [meanBest_eq, meanBest_eq]
  congr 1
  exact Equiv.sum_comp σ p

/-! ### Rank-Weight Monotonicity and Sharp Convex-Hull Threshold -/

/-- Strict rank-monotonicity of RR weights: for `ρ > 0`, higher-ranked (smaller index) personal
bests receive strictly larger weights than lower-ranked ones. -/
theorem rrWeight_strictAnti {M : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    StrictAnti (rrWeight M ρ) := by
  intro j₁ j₂ hlt
  have hjlt : j₁.val < j₂.val := hlt
  by_cases h1 : j₁.val < M / 2
  · rw [rrWeight_of_lt_half h1]
    by_cases h2 : j₂.val < M / 2
    · rw [rrWeight_of_lt_half h2]
      have hden : ((j₁.val + 1 : ℕ) : ℝ) < ((j₂.val + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_lt_add_right hjlt 1
      have hpos : (0 : ℝ) < ((j₁.val + 1 : ℕ) : ℝ) := by positivity
      have hdiv : ρ / ((j₂.val + 1 : ℕ) : ℝ) < ρ / ((j₁.val + 1 : ℕ) : ℝ) :=
        div_lt_div_of_pos_left hρ hpos hden
      linarith
    · by_cases h2b : M - M / 2 ≤ j₂.val
      · rw [rrWeight_of_ge_sub_half h2b]
        have hp1 : 0 < ρ / ((j₁.val + 1 : ℕ) : ℝ) := by positivity
        have hp2 : 0 < ρ / ((M - j₂.val : ℕ) : ℝ) := by
          have : 0 < M - j₂.val := by omega
          positivity
        linarith
      · rw [rrWeight_of_middle h2 h2b]
        have hp1 : 0 < ρ / ((j₁.val + 1 : ℕ) : ℝ) := by positivity
        linarith
  · by_cases h1b : M - M / 2 ≤ j₁.val
    · have h2b : M - M / 2 ≤ j₂.val := by omega
      rw [rrWeight_of_ge_sub_half h1b, rrWeight_of_ge_sub_half h2b]
      have hden : ((M - j₂.val : ℕ) : ℝ) < ((M - j₁.val : ℕ) : ℝ) := by
        exact_mod_cast (show M - j₂.val < M - j₁.val by omega)
      have hpos : (0 : ℝ) < ((M - j₂.val : ℕ) : ℝ) := by
        have : 0 < M - j₂.val := by omega
        positivity
      have hdiv : ρ / ((M - j₁.val : ℕ) : ℝ) < ρ / ((M - j₂.val : ℕ) : ℝ) :=
        div_lt_div_of_pos_left hρ hpos hden
      linarith
    · have h2b : M - M / 2 ≤ j₂.val := by omega
      rw [rrWeight_of_middle h1 h1b, rrWeight_of_ge_sub_half h2b]
      have hp2 : 0 < ρ / ((M - j₂.val : ℕ) : ℝ) := by
        have : 0 < M - j₂.val := by omega
        positivity
      linarith

/-- Non-strict rank antitonicity of RR weights for all `ρ ≥ 0`. -/
theorem rrWeight_antitone {M : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Antitone (rrWeight M ρ) := by
  rcases hρ.eq_or_lt with rfl | hpos
  · intro j₁ j₂ _
    have hconst : ∀ j : Fin M, rrWeight M 0 j = (M : ℝ)⁻¹ := by
      intro j
      rw [rrWeight_decomp]
      simp
    rw [hconst j₁, hconst j₂]
  · exact (rrWeight_strictAnti hpos).antitone

/-- Exact value of the minimum rank weight (assigned to the lowest-ranked particle `M - 1`) for
`M ≥ 2`. -/
theorem rrWeight_last {M : ℕ} (hM : 2 ≤ M) (ρ : ℝ) :
    rrWeight M ρ ⟨M - 1, by omega⟩ = (M : ℝ)⁻¹ - ρ := by
  have hge : M - M / 2 ≤ M - 1 := by omega
  rw [rrWeight_of_ge_sub_half hge]
  have hsub : M - (M - 1) = 1 := by omega
  simp [hsub]

/-- Exact threshold for nonnegativity of all RR weights (`M ≥ 2`, `ρ ≥ 0`):
all weights are nonnegative if and only if `ρ ≤ 1 / M`. -/
theorem rrWeight_nonneg_iff {M : ℕ} (hM : 2 ≤ M) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ j : Fin M, 0 ≤ rrWeight M ρ j) ↔ ρ ≤ (M : ℝ)⁻¹ := by
  constructor
  · intro h
    have hlast := h ⟨M - 1, by omega⟩
    rw [rrWeight_last hM ρ] at hlast
    linarith
  · intro hle j
    have hanti := rrWeight_antitone hρ (show j ≤ ⟨M - 1, by omega⟩ by
      change j.val ≤ M - 1; omega)
    rw [rrWeight_last hM ρ] at hanti
    linarith

/-- Convex-hull invariance: whenever `0 < M`, `0 ≤ ρ`, and `M ≤ 1 ∨ ρ ≤ 1 / M`, the RR mean-best
lies in `convexHull ℝ (Set.range pSorted)`. -/
theorem rrMeanBest_mem_convexHull {D M : ℕ} (hM : 0 < M) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hreg : M ≤ 1 ∨ ρ ≤ (M : ℝ)⁻¹) (pSorted : Fin M → EuclideanSpace ℝ (Fin D)) :
    rrMeanBest ρ pSorted ∈ convexHull ℝ (Set.range pSorted) := by
  have hw0 : ∀ j ∈ (Finset.univ : Finset (Fin M)), 0 ≤ rrWeight M ρ j := by
    intro j _
    rcases hreg with hle1 | hleInv
    · have hM1 : M = 1 := by omega
      subst hM1
      have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hj, rrWeight_decomp]
      norm_num
    · by_cases hM2 : 2 ≤ M
      · exact (rrWeight_nonneg_iff hM2 hρ).mpr hleInv j
      · have hM1 : M = 1 := by omega
        subst hM1
        have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hj, rrWeight_decomp]
        norm_num
  have hwsum : ∑ j ∈ (Finset.univ : Finset (Fin M)), rrWeight M ρ j = 1 :=
    sum_rrWeight_eq_one hM ρ
  have hcm : Finset.univ.centerMass (rrWeight M ρ) pSorted = rrMeanBest ρ pSorted := by
    rw [Finset.centerMass, hwsum, inv_one, one_smul, rrMeanBest_eq_weighted_sum]
  rw [← hcm]
  exact Finset.centerMass_mem_convexHull Finset.univ hw0 (by linarith) (fun j _ ↦ ⟨j, rfl⟩)

/-- Box invariance in the convex regime: if all personal bests lie in `B` and `ρ ≤ 1 / M`
(or `M = 1`), then `rrMeanBest ρ pSorted` lies in `B`. -/
theorem rrMeanBest_mem_box {D M : ℕ} (B : ParamBox D) (hM : 0 < M) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hreg : M ≤ 1 ∨ ρ ≤ (M : ℝ)⁻¹) {pSorted : Fin M → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ j : Fin M, B.mem (pSorted j)) :
    B.mem (rrMeanBest ρ pSorted) := by
  have hconv : Convex ℝ B.toSet := by
    intro x hx y hy a b ha hb hab
    rw [ParamBox.mem_toSet, ParamBox.mem_iff] at hx hy ⊢
    intro d
    obtain ⟨hxl, hxu⟩ := hx d
    obtain ⟨hyl, hyu⟩ := hy d
    change B.lower d ≤ a * x d + b * y d ∧ a * x d + b * y d ≤ B.upper d
    constructor
    · calc
        B.lower d = (a + b) * B.lower d := by rw [hab, one_mul]
        _ = a * B.lower d + b * B.lower d := add_mul a b (B.lower d)
        _ ≤ a * x d + b * y d :=
          add_le_add (mul_le_mul_of_nonneg_left hxl ha) (mul_le_mul_of_nonneg_left hyl hb)
    · calc
        a * x d + b * y d ≤ a * B.upper d + b * B.upper d :=
          add_le_add (mul_le_mul_of_nonneg_left hxu ha) (mul_le_mul_of_nonneg_left hyu hb)
        _ = (a + b) * B.upper d := (add_mul a b (B.upper d)).symm
        _ = B.upper d := by rw [hab, one_mul]
  have hsub : Set.range pSorted ⊆ B.toSet := by
    rintro _ ⟨j, rfl⟩
    exact (ParamBox.mem_toSet B).mpr (hp j)
  exact (ParamBox.mem_toSet B).mp
    ((convexHull_min hsub hconv) (rrMeanBest_mem_convexHull hM hρ hreg pSorted))

/-- Sharpness of the convex-hull threshold: whenever `M ≥ 2`, `D ≥ 1`, and `1 / M < ρ`, there
exists a fitness-sorted swarm in the unit box `[0, 1]^D` whose `rrMeanBest` extrapolates strictly
outside `convexHull ℝ (Set.range pSorted)`. -/
theorem rrMeanBest_extrapolates_of_gt_inv {D M : ℕ} (hD : 1 ≤ D) (hM : 2 ≤ M) {ρ : ℝ}
    (hgt : (M : ℝ)⁻¹ < ρ) :
    ∃ pSorted : Fin M → EuclideanSpace ℝ (Fin D),
      (∀ j : Fin M, ∀ d : Fin D, pSorted j d ∈ Set.Icc (0 : ℝ) 1) ∧
      Antitone (fun j : Fin M ↦ 1 - pSorted j ⟨0, by omega⟩) ∧
      rrMeanBest ρ pSorted ∉ convexHull ℝ (Set.range pSorted) := by
  let d0 : Fin D := ⟨0, by omega⟩
  let e0 : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single d0 (1 : ℝ)
  let pSorted : Fin M → EuclideanSpace ℝ (Fin D) :=
    fun j ↦ if j.val = M - 1 then e0 else 0
  refine ⟨pSorted, ?_, ?_, ?_⟩
  · intro j d
    by_cases hj : j.val = M - 1
    · simp only [pSorted, hj, ↓reduceIte, e0]
      have he : (EuclideanSpace.single d0 (1 : ℝ)).ofLp d = if d = d0 then 1 else 0 := by simp
      change (EuclideanSpace.single d0 (1 : ℝ)).ofLp d ∈ Set.Icc (0 : ℝ) 1
      rw [he]
      split_ifs <;> norm_num
    · simp [pSorted, hj]
  · intro j₁ j₂ hle
    have hjle : j₁.val ≤ j₂.val := hle
    by_cases h1 : j₁.val = M - 1
    · have h2 : j₂.val = M - 1 := by omega
      simp [pSorted, h1, h2]
    · by_cases h2 : j₂.val = M - 1
      · simp only [pSorted, h1, h2, ↓reduceIte, e0]
        change 1 - (EuclideanSpace.single d0 (1 : ℝ)).ofLp d0 ≤ 1 - 0
        simp
      · simp [pSorted, h1, h2]
  · intro hmem
    let S : Set (EuclideanSpace ℝ (Fin D)) := {x | 0 ≤ x d0}
    have hSconv : Convex ℝ S := by
      intro x hx y hy a b ha hb _
      change 0 ≤ a * x d0 + b * y d0
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    have hSsub : Set.range pSorted ⊆ S := by
      rintro _ ⟨j, rfl⟩
      by_cases hj : j.val = M - 1
      · simp [S, pSorted, hj, e0]
      · simp [S, pSorted, hj]
    have hcoord_nonneg : 0 ≤ (rrMeanBest ρ pSorted) d0 :=
      (convexHull_min hSsub hSconv) hmem
    have hcoord_val : (rrMeanBest ρ pSorted) d0 = (M : ℝ)⁻¹ - ρ := by
      rw [rrMeanBest_eq_weighted_sum]
      have hsum :
          (∑ j : Fin M, rrWeight M ρ j • pSorted j) d0 =
            ∑ j : Fin M, rrWeight M ρ j * pSorted j d0 := by
        simp [Finset.sum_apply]
      rw [hsum]
      have hsingle :
          ∑ j : Fin M, rrWeight M ρ j * pSorted j d0 =
            rrWeight M ρ ⟨M - 1, by omega⟩ * 1 := by
        rw [Finset.sum_eq_single ⟨M - 1, by omega⟩]
        · simp [pSorted, e0]
        · intro j _ hjne
          have hjval : j.val ≠ M - 1 := fun hv ↦ hjne (Fin.ext hv)
          simp [pSorted, hjval]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rw [hsingle, mul_one, rrWeight_last hM ρ]
    linarith

/-- Regime classification at the paper's fixed correction strength `ρ = 0.015 = 3 / 200`
(`main.tex`, Section 3.3, line 163; Section 4.2, line 225):
for all swarm sizes `2 ≤ M ≤ 66` (including `M ∈ {16, 32, 48, 64}`), `rrMeanBest` stays inside
the personal-best convex hull; for `M ≥ 67` (including `M ∈ {96, 128}`), the lowest-rank weight
is strictly negative and `rrMeanBest` is extrapolative. -/
theorem paper_rr_convex_and_extrapolative_regimes :
    (∀ M : ℕ, 2 ≤ M → M ≤ 66 → (3 / 200 : ℝ) ≤ (M : ℝ)⁻¹) ∧
    (∀ M : ℕ, 67 ≤ M → (M : ℝ)⁻¹ < (3 / 200 : ℝ)) := by
  constructor
  · intro M hM2 hM66
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hMle : (M : ℝ) ≤ 66 := by exact_mod_cast hM66
    rw [le_inv_comm₀ (by norm_num) hMpos]
    linarith
  · intro M hM67
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hMge : (67 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM67
    rw [inv_lt_comm₀ hMpos (by norm_num)]
    linarith

/-! ### Directional Separation Theorem (Section 3.3, line 163) -/

/-- Directional alignment: if linear scores `j ↦ inner ℝ v (pSorted j)` are antitone in rank,
then the RR correction vector has nonnegative inner product with `v`. -/
theorem inner_rrCorrection_nonneg_of_antitone {D M : ℕ}
    (v : EuclideanSpace ℝ (Fin D)) {pSorted : Fin M → EuclideanSpace ℝ (Fin D)}
    (hanti : Antitone (fun j : Fin M ↦ inner ℝ v (pSorted j))) :
    0 ≤ inner ℝ v (rrCorrection pSorted) := by
  rw [rrCorrection_eq, inner_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [real_inner_smul_right, inner_sub_right]
  have hle : (⟨k.val, by omega⟩ : Fin M) ≤ ⟨M - 1 - k.val, by omega⟩ := by
    change k.val ≤ M - 1 - k.val
    omega
  have hdiff : 0 ≤ inner ℝ v (pSorted ⟨k.val, by omega⟩) -
      inner ℝ v (pSorted ⟨M - 1 - k.val, by omega⟩) :=
    sub_nonneg.mpr (hanti hle)
  exact mul_nonneg (by positivity) hdiff

/-- Strict directional shift (`main.tex`, Section 3.3, line 163): for `ρ > 0` and `M ≥ 2`, if
linear fitness scores `j ↦ inner ℝ v (pSorted j)` are antitone and strictly separate the best and
worst particles (`inner ℝ v (pSorted (M-1)) < inner ℝ v (pSorted 0)`), then `m_RR` strictly
improves upon `meanBest` along direction `v`. -/
theorem inner_rrMeanBest_gt_meanBest_of_strict_gap {D M : ℕ} (hM : 2 ≤ M) {ρ : ℝ} (hρ : 0 < ρ)
    (v : EuclideanSpace ℝ (Fin D)) {pSorted : Fin M → EuclideanSpace ℝ (Fin D)}
    (hanti : Antitone (fun j : Fin M ↦ inner ℝ v (pSorted j)))
    (hgap : inner ℝ v (pSorted ⟨M - 1, by omega⟩) < inner ℝ v (pSorted ⟨0, by omega⟩)) :
    inner ℝ v (meanBest pSorted) < inner ℝ v (rrMeanBest ρ pSorted) := by
  rw [rrMeanBest_eq, inner_add_right, real_inner_smul_right]
  have hcorr_pos : 0 < inner ℝ v (rrCorrection pSorted) := by
    rw [rrCorrection_eq, inner_sum]
    have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin (M / 2))),
        0 ≤ inner ℝ v ((((k.val + 1 : ℕ) : ℝ)⁻¹) •
          (pSorted ⟨k.val, by omega⟩ - pSorted ⟨M - 1 - k.val, by omega⟩)) := by
      intro k _
      rw [real_inner_smul_right, inner_sub_right]
      have hle : (⟨k.val, by omega⟩ : Fin M) ≤ ⟨M - 1 - k.val, by omega⟩ := by
        change k.val ≤ M - 1 - k.val
        omega
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (hanti hle))
    let k0 : Fin (M / 2) := ⟨0, by omega⟩
    have hk0_pos : 0 < inner ℝ v ((((k0.val + 1 : ℕ) : ℝ)⁻¹) •
        (pSorted ⟨k0.val, by omega⟩ - pSorted ⟨M - 1 - k0.val, by omega⟩)) := by
      rw [real_inner_smul_right, inner_sub_right]
      simp only [k0, Nat.zero_add, Nat.cast_one, inv_one, one_mul, Nat.sub_zero]
      linarith
    exact Finset.sum_pos' hnonneg ⟨k0, Finset.mem_univ k0, hk0_pos⟩
  nlinarith

/-! ### Sharp Harmonic Deviation Bound -/

/-- Exact real value of the `n`-th harmonic number as a finite sum over `Fin n`. -/
theorem harmonic_real_eq_sum_fin (n : ℕ) :
    ((harmonic n : ℚ) : ℝ) = ∑ k : Fin n, (((k.val + 1 : ℕ) : ℝ)⁻¹) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ih, Fin.sum_univ_castSucc]
    simp

/-- Sharp harmonic deviation bound: if the personal-best swarm has diameter at most `R`, then
`‖m_RR - meanBest‖ ≤ |ρ| * H_{⌊M/2⌋} * R`. -/
theorem norm_rrMeanBest_sub_meanBest_le {D M : ℕ} (ρ : ℝ) {R : ℝ}
    {pSorted : Fin M → EuclideanSpace ℝ (Fin D)}
    (hdiam : ∀ i j : Fin M, ‖pSorted i - pSorted j‖ ≤ R) :
    ‖rrMeanBest ρ pSorted - meanBest pSorted‖ ≤ |ρ| * ((harmonic (M / 2) : ℚ) : ℝ) * R := by
  rw [rrMeanBest_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, rrCorrection_eq,
    harmonic_real_eq_sum_fin]
  have hsum_le :
      ‖∑ k : Fin (M / 2),
          (((k.val + 1 : ℕ) : ℝ)⁻¹) •
            (pSorted ⟨k.val, by omega⟩ - pSorted ⟨M - 1 - k.val, by omega⟩)‖ ≤
        (∑ k : Fin (M / 2), (((k.val + 1 : ℕ) : ℝ)⁻¹)) * R := by
    calc
      ‖∑ k : Fin (M / 2),
          (((k.val + 1 : ℕ) : ℝ)⁻¹) •
            (pSorted ⟨k.val, by omega⟩ - pSorted ⟨M - 1 - k.val, by omega⟩)‖
          ≤ ∑ k : Fin (M / 2),
              ‖(((k.val + 1 : ℕ) : ℝ)⁻¹) •
                (pSorted ⟨k.val, by omega⟩ - pSorted ⟨M - 1 - k.val, by omega⟩)‖ :=
            norm_sum_le _ _
      _ = ∑ k : Fin (M / 2),
            (((k.val + 1 : ℕ) : ℝ)⁻¹) *
              ‖pSorted ⟨k.val, by omega⟩ - pSorted ⟨M - 1 - k.val, by omega⟩‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ ∑ k : Fin (M / 2), (((k.val + 1 : ℕ) : ℝ)⁻¹) * R := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hdiam _ _) (by positivity)
      _ = (∑ k : Fin (M / 2), (((k.val + 1 : ℕ) : ℝ)⁻¹)) * R := by
            rw [← Finset.sum_mul]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum_le (abs_nonneg ρ)

/-- Sharpness of the harmonic deviation bound: for any `D ≥ 1`, `M ≥ 2`, `ρ ≥ 0`, and `R ≥ 0`,
there exists a two-cluster swarm of diameter at most `R` attaining exact equality
`‖m_RR - meanBest‖ = ρ * H_{⌊M/2⌋} * R`. -/
theorem norm_rrMeanBest_sub_meanBest_sharp {D M : ℕ} (hD : 1 ≤ D) {ρ R : ℝ}
    (hρ : 0 ≤ ρ) (hR : 0 ≤ R) :
    ∃ pSorted : Fin M → EuclideanSpace ℝ (Fin D),
      (∀ i j : Fin M, ‖pSorted i - pSorted j‖ ≤ R) ∧
      ‖rrMeanBest ρ pSorted - meanBest pSorted‖ = ρ * ((harmonic (M / 2) : ℚ) : ℝ) * R := by
  let d0 : Fin D := ⟨0, by omega⟩
  let e0 : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single d0 (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let pSorted : Fin M → EuclideanSpace ℝ (Fin D) :=
    fun j ↦ if j.val < M / 2 then R • e0 else 0
  refine ⟨pSorted, ?_, ?_⟩
  · intro i j
    by_cases hi : i.val < M / 2 <;> by_cases hj : j.val < M / 2
    · simp [pSorted, hi, hj, hR]
    · simp [pSorted, hi, hj, norm_smul, he0, Real.norm_of_nonneg hR]
    · simp [pSorted, hi, hj, norm_smul, he0, Real.norm_of_nonneg hR]
    · simp [pSorted, hi, hj, hR]
  · rw [rrMeanBest_eq, add_sub_cancel_left, rrCorrection_eq]
    have hcorr :
        (∑ k : Fin (M / 2),
            (((k.val + 1 : ℕ) : ℝ)⁻¹) •
              (pSorted ⟨k.val, by omega⟩ - pSorted ⟨M - 1 - k.val, by omega⟩)) =
          (((harmonic (M / 2) : ℚ) : ℝ) * R) • e0 := by
      have hterm : ∀ k : Fin (M / 2),
          (((k.val + 1 : ℕ) : ℝ)⁻¹) •
            (pSorted ⟨k.val, by omega⟩ - pSorted ⟨M - 1 - k.val, by omega⟩) =
          (((k.val + 1 : ℕ) : ℝ)⁻¹ * R) • e0 := by
        intro k
        have hlt : k.val < M / 2 := k.isLt
        have hnot : ¬ (M - 1 - k.val < M / 2) := by omega
        simp [pSorted, hlt, hnot, smul_smul]
      simp_rw [hterm, ← Finset.sum_smul, ← Finset.sum_mul, ← harmonic_real_eq_sum_fin]
    rw [hcorr, smul_smul, norm_smul, he0, mul_one, ← mul_assoc]
    have hHnonneg : 0 ≤ ((harmonic (M / 2) : ℚ) : ℝ) := by
      rw [harmonic_real_eq_sum_fin]
      exact Finset.sum_nonneg fun k _ ↦ by positivity
    exact Real.norm_of_nonneg (mul_nonneg (mul_nonneg hρ hHnonneg) hR)

end Papers.arxiv_2607_10284

end
