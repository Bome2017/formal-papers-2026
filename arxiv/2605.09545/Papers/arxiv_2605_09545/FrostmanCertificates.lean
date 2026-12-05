module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "Diagnostic Certificates of Data
   Quality and Regression Identifiability for Koopman Identification", arXiv:2605.09545,
   https://arxiv.org/abs/2605.09545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Frostman-Type Non-Clustering Certificate

This module formalizes the Frostman-type non-clustering certificate $C_{\mathrm{fr}}$ from Section
4.1 of `main.tex` (`arXiv:2605.09545`): empirical $r$-ball mass
`ballMass`, scale-normalized maximum local density `frostmanDensity`, multi-scale certificate
`frostmanNonClustering`, bounds and positivity, and a concrete clustering witness.

## Main declarations

* `Papers.arxiv_2605_09545.ballMass`, `Papers.arxiv_2605_09545.ballMass_def`,
  `Papers.arxiv_2605_09545.ballMass_apply`, `Papers.arxiv_2605_09545.ballMass_nonneg`,
  `Papers.arxiv_2605_09545.ballMass_le_one`,
  `Papers.arxiv_2605_09545.inv_card_le_ballMass`, `Papers.arxiv_2605_09545.ballMass_mono`
* `Papers.arxiv_2605_09545.frostmanDensity`, `Papers.arxiv_2605_09545.frostmanDensity_def`,
  `Papers.arxiv_2605_09545.frostmanDensity_pos`,
  `Papers.arxiv_2605_09545.inv_card_div_le_frostmanDensity`,
  `Papers.arxiv_2605_09545.frostmanDensity_le_inv_add`,
  `Papers.arxiv_2605_09545.le_frostmanDensity_of_mem`
* `Papers.arxiv_2605_09545.frostmanNonClustering`,
  `Papers.arxiv_2605_09545.frostmanNonClustering_def`,
  `Papers.arxiv_2605_09545.frostmanNonClustering_pos`,
  `Papers.arxiv_2605_09545.frostmanNonClustering_le_of_mem`
* `Papers.arxiv_2605_09545.frostmanSpreadSamples`,
  `Papers.arxiv_2605_09545.frostmanClusteredSamples`,
  `Papers.arxiv_2605_09545.frostmanWitnessScales`,
  `Papers.arxiv_2605_09545.frostmanClustered_density_gt`,
  `Papers.arxiv_2605_09545.frostmanClustered_nonClustering_lt`,
  `Papers.arxiv_2605_09545.frostman_clustering_witness`

## Source correspondence

* `main.tex`, Section 4.1 ("Frostman-type non-clustering", lines 180–200): Equations (10)–(11).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09545

open Finset

section FrostmanNonClustering

/-- Empirical probability mass of the closed `r`-ball centered at sample `x i`:
`(N : ℝ)⁻¹ * ∑ j, 1{‖x j - x i‖ ≤ r}`. -/
def ballMass {N nx : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin nx)) (r : ℝ) (i : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, if ‖x j - x i‖ ≤ r then 1 else 0

/-- Definitional unfolding of `ballMass`. -/
lemma ballMass_def {N nx : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin nx)) (r : ℝ) (i : Fin N) :
    ballMass x r i = (N : ℝ)⁻¹ * ∑ j : Fin N, if ‖x j - x i‖ ≤ r then 1 else 0 := by rfl

@[simp, grind =]
lemma ballMass_apply {N nx : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin nx)) (r : ℝ) (i : Fin N) :
    ballMass x r i = (N : ℝ)⁻¹ * ∑ j : Fin N, if ‖x j - x i‖ ≤ r then 1 else 0 := by rfl

/-- Empirical ball mass is nonnegative. -/
theorem ballMass_nonneg {N nx : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin nx)) (r : ℝ) (i : Fin N) :
    0 ≤ ballMass x r i := by
  rw [ballMass_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) ?_
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

/-- Empirical ball mass never exceeds `1`. -/
theorem ballMass_le_one {N nx : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin nx)) (r : ℝ) (i : Fin N) :
    ballMass x r i ≤ 1 := by
  rw [ballMass_apply]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact i.elim0
  · have hsum : (∑ j : Fin N, if ‖x j - x i‖ ≤ r then (1 : ℝ) else 0) ≤ N := by
      calc
        ∑ j : Fin N, (if ‖x j - x i‖ ≤ r then (1 : ℝ) else 0)
            ≤ ∑ _j : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = N := by simp
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc
      (N : ℝ)⁻¹ * ∑ j : Fin N, (if ‖x j - x i‖ ≤ r then (1 : ℝ) else 0)
          ≤ (N : ℝ)⁻¹ * N := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
      _ = 1 := inv_mul_cancel₀ hNpos.ne'

/-- For `0 ≤ r`, every `r`-ball centered at `x i` contains at least `x i`, giving mass `≥ N⁻¹`. -/
theorem inv_card_le_ballMass {N nx : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin nx)) {r : ℝ}
    (hr : 0 ≤ r) (i : Fin N) : (N : ℝ)⁻¹ ≤ ballMass x r i := by
  rw [ballMass_apply]
  have h1 : (1 : ℝ) ≤ ∑ j : Fin N, if ‖x j - x i‖ ≤ r then (1 : ℝ) else 0 := by
    have hi : (if ‖x i - x i‖ ≤ r then (1 : ℝ) else 0) = 1 := by
      simp [sub_self, norm_zero, hr]
    exact hi.symm.trans_le
      (Finset.single_le_sum (f := fun j : Fin N ↦ if ‖x j - x i‖ ≤ r then (1 : ℝ) else 0)
        (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i))
  calc
    (N : ℝ)⁻¹ = (N : ℝ)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, if ‖x j - x i‖ ≤ r then (1 : ℝ) else 0 :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- Monotonicity of `ballMass` in the radius `r`. -/
theorem ballMass_mono {N nx : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin nx)) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) (i : Fin N) : ballMass x r₁ i ≤ ballMass x r₂ i := by
  rw [ballMass_apply, ballMass_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ (h₁.trans hr)).elim
  · norm_num
  · rfl

/-- Scale-normalized empirical Frostman density
`ρ(r) = max_i ballMass x r i / (r ^ s + eps)` for `0 < N`. -/
def frostmanDensity {N nx : ℕ} (hN : 0 < N) (x : Fin N → EuclideanSpace ℝ (Fin nx))
    (s eps r : ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
    (fun i ↦ ballMass x r i / (r ^ s + eps))

/-- Definitional unfolding of `frostmanDensity`. -/
lemma frostmanDensity_def {N nx : ℕ} (hN : 0 < N) (x : Fin N → EuclideanSpace ℝ (Fin nx))
    (s eps r : ℝ) :
    frostmanDensity hN x s eps r =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
        (fun i ↦ ballMass x r i / (r ^ s + eps)) := by rfl

/-- Pointwise lower bound by the density at any sample index `i : Fin N`. -/
theorem le_frostmanDensity_of_mem {N nx : ℕ} (hN : 0 < N)
    (x : Fin N → EuclideanSpace ℝ (Fin nx)) (s eps r : ℝ) (i : Fin N) :
    ballMass x r i / (r ^ s + eps) ≤ frostmanDensity hN x s eps r := by
  rw [frostmanDensity_def]
  exact Finset.le_sup' (fun j ↦ ballMass x r j / (r ^ s + eps)) (Finset.mem_univ i)

/-- Lower bound `(N : ℝ)⁻¹ / (r ^ s + eps) ≤ frostmanDensity hN x s eps r` for `0 ≤ r` and
`0 < eps`. -/
theorem inv_card_div_le_frostmanDensity {N nx : ℕ} (hN : 0 < N)
    (x : Fin N → EuclideanSpace ℝ (Fin nx)) (s : ℝ) {eps r : ℝ} (hr : 0 ≤ r) (heps : 0 < eps) :
    (N : ℝ)⁻¹ / (r ^ s + eps) ≤ frostmanDensity hN x s eps r := by
  have hden : 0 < r ^ s + eps := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hr s) heps
  calc
    (N : ℝ)⁻¹ / (r ^ s + eps)
        ≤ ballMass x r ⟨0, hN⟩ / (r ^ s + eps) :=
      div_le_div_of_nonneg_right (inv_card_le_ballMass x hr ⟨0, hN⟩) hden.le
    _ ≤ frostmanDensity hN x s eps r :=
      le_frostmanDensity_of_mem hN x s eps r ⟨0, hN⟩

/-- Positivity of `frostmanDensity` for `0 ≤ r` and `0 < eps`. -/
theorem frostmanDensity_pos {N nx : ℕ} (hN : 0 < N) (x : Fin N → EuclideanSpace ℝ (Fin nx))
    (s : ℝ) {eps r : ℝ} (hr : 0 ≤ r) (heps : 0 < eps) :
    0 < frostmanDensity hN x s eps r := by
  have hden : 0 < r ^ s + eps := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hr s) heps
  have hpos : 0 < (N : ℝ)⁻¹ / (r ^ s + eps) :=
    div_pos (inv_pos.mpr (Nat.cast_pos.mpr hN)) hden
  exact lt_of_lt_of_le hpos (inv_card_div_le_frostmanDensity hN x s hr heps)

/-- Upper bound `frostmanDensity hN x s eps r ≤ (r ^ s + eps)⁻¹` for `0 ≤ r` and `0 < eps`. -/
theorem frostmanDensity_le_inv_add {N nx : ℕ} (hN : 0 < N)
    (x : Fin N → EuclideanSpace ℝ (Fin nx)) (s : ℝ) {eps r : ℝ} (hr : 0 ≤ r) (heps : 0 < eps) :
    frostmanDensity hN x s eps r ≤ (r ^ s + eps)⁻¹ := by
  have hden : 0 < r ^ s + eps := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hr s) heps
  rw [frostmanDensity_def, Finset.sup'_le_iff]
  intro i _
  rw [← one_div]
  exact div_le_div_of_nonneg_right (ballMass_le_one x r i) hden.le

/-- Multi-scale Frostman non-clustering certificate
`C_fr = min_{r ∈ R} (rhoMax / frostmanDensity hN x s eps r)`. -/
def frostmanNonClustering {N nx : ℕ} (hN : 0 < N) (x : Fin N → EuclideanSpace ℝ (Fin nx))
    (s eps rhoMax : ℝ) (R : Finset ℝ) (hR : R.Nonempty) : ℝ :=
  R.inf' hR (fun r ↦ rhoMax / frostmanDensity hN x s eps r)

/-- Definitional unfolding of `frostmanNonClustering`. -/
lemma frostmanNonClustering_def {N nx : ℕ} (hN : 0 < N)
    (x : Fin N → EuclideanSpace ℝ (Fin nx)) (s eps rhoMax : ℝ)
    (R : Finset ℝ) (hR : R.Nonempty) :
    frostmanNonClustering hN x s eps rhoMax R hR =
      R.inf' hR (fun r ↦ rhoMax / frostmanDensity hN x s eps r) := by rfl

/-- Componentwise upper bound on `frostmanNonClustering` at any scale `r ∈ R`. -/
theorem frostmanNonClustering_le_of_mem {N nx : ℕ} (hN : 0 < N)
    (x : Fin N → EuclideanSpace ℝ (Fin nx)) (s eps rhoMax : ℝ)
    {R : Finset ℝ} (hR : R.Nonempty) {r : ℝ} (hr : r ∈ R) :
    frostmanNonClustering hN x s eps rhoMax R hR ≤
      rhoMax / frostmanDensity hN x s eps r := by
  rw [frostmanNonClustering_def]
  exact Finset.inf'_le (fun t ↦ rhoMax / frostmanDensity hN x s eps t) hr

/-- Positivity of `frostmanNonClustering` when `0 < rhoMax`, `0 < eps`, and all scales in `R` are
nonnegative. -/
theorem frostmanNonClustering_pos {N nx : ℕ} (hN : 0 < N)
    (x : Fin N → EuclideanSpace ℝ (Fin nx)) (s : ℝ) {eps rhoMax : ℝ} (hrho : 0 < rhoMax)
    {R : Finset ℝ} (hR : R.Nonempty) (hR_nonneg : ∀ r ∈ R, 0 ≤ r) (heps : 0 < eps) :
    0 < frostmanNonClustering hN x s eps rhoMax R hR := by
  rw [frostmanNonClustering_def, Finset.lt_inf'_iff]
  intro r hr
  exact div_pos hrho (frostmanDensity_pos hN x s (hR_nonneg r hr) heps)

section ClusteringWitness

/-- Well-separated two-point sample `{0, 2}` in `EuclideanSpace ℝ (Fin 1)`. -/
def frostmanSpreadSamples : Fin 2 → EuclideanSpace ℝ (Fin 1)
  | 0 => WithLp.toLp 2 ![0]
  | 1 => WithLp.toLp 2 ![2]

/-- Duplicated/clustered two-point sample `{0, 0}` in `EuclideanSpace ℝ (Fin 1)`. -/
def frostmanClusteredSamples : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ 0

/-- Two-scale diagnostic grid `{1 / 2, 1}`. -/
def frostmanWitnessScales : Finset ℝ := {1 / 2, 1}

/-- Definitional unfolding of `frostmanWitnessScales`. -/
lemma frostmanWitnessScales_def : frostmanWitnessScales = {1 / 2, 1} := by rfl

/-- Nonemptiness of `frostmanWitnessScales`. -/
lemma frostmanWitnessScales_nonempty : frostmanWitnessScales.Nonempty :=
  ⟨1, by simp [frostmanWitnessScales]⟩

private lemma norm_frostmanSpread_zero_one :
    ‖frostmanSpreadSamples 0 - frostmanSpreadSamples 1‖ = 2 := by
  rw [EuclideanSpace.norm_eq]
  simp [frostmanSpreadSamples]

private lemma norm_frostmanSpread_one_zero :
    ‖frostmanSpreadSamples 1 - frostmanSpreadSamples 0‖ = 2 := by
  rw [norm_sub_rev]
  exact norm_frostmanSpread_zero_one

private lemma ballMass_frostmanSpread {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) (i : Fin 2) :
    ballMass frostmanSpreadSamples r i = 1 / 2 := by
  rw [ballMass_apply, Fin.sum_univ_two]
  fin_cases i
  · simp [sub_self, norm_zero, hr0, norm_frostmanSpread_one_zero, hr2.not_ge]
  · simp [sub_self, norm_zero, hr0, norm_frostmanSpread_zero_one, hr2.not_ge]

private lemma ballMass_frostmanClustered {r : ℝ} (hr0 : 0 ≤ r) (i : Fin 2) :
    ballMass frostmanClusteredSamples r i = 1 := by
  rw [ballMass_apply, Fin.sum_univ_two]
  simp [frostmanClusteredSamples, sub_self, norm_zero, hr0]
  norm_num

private lemma frostmanDensity_spread_eval {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) :
    frostmanDensity (by norm_num) frostmanSpreadSamples 1 1 r = (1 / 2 : ℝ) / (r + 1) := by
  rw [frostmanDensity_def]
  have hval : ∀ i : Fin 2,
      ballMass frostmanSpreadSamples r i / (r ^ (1 : ℝ) + 1) = (1 / 2 : ℝ) / (r + 1) := by
    intro i
    rw [ballMass_frostmanSpread hr0 hr2 i, Real.rpow_one]
  simp_rw [hval, Finset.sup'_const]

private lemma frostmanDensity_clustered_eval {r : ℝ} (hr0 : 0 ≤ r) :
    frostmanDensity (by norm_num) frostmanClusteredSamples 1 1 r = (1 : ℝ) / (r + 1) := by
  rw [frostmanDensity_def]
  have hval : ∀ i : Fin 2,
      ballMass frostmanClusteredSamples r i / (r ^ (1 : ℝ) + 1) = (1 : ℝ) / (r + 1) := by
    intro i
    rw [ballMass_frostmanClustered hr0 i, Real.rpow_one]
  simp_rw [hval, Finset.sup'_const]

/-- On both scales `r ∈ {1 / 2, 1}`, duplicating the sample at `0` strictly doubles
`frostmanDensity`. -/
theorem frostmanClustered_density_gt :
    ∀ r ∈ frostmanWitnessScales,
      frostmanDensity (by norm_num) frostmanSpreadSamples 1 1 r <
        frostmanDensity (by norm_num) frostmanClusteredSamples 1 1 r := by
  intro r hr
  simp only [frostmanWitnessScales, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · rw [frostmanDensity_spread_eval (by norm_num) (by norm_num),
      frostmanDensity_clustered_eval (by norm_num)]
    norm_num
  · rw [frostmanDensity_spread_eval (by norm_num) (by norm_num),
      frostmanDensity_clustered_eval (by norm_num)]
    norm_num

/-- Duplicating the sample strictly halves `frostmanNonClustering` over `{1 / 2, 1}` (`3 / 2 < 3`).
-/
theorem frostmanClustered_nonClustering_lt :
    frostmanNonClustering (by norm_num) frostmanClusteredSamples 1 1 1 frostmanWitnessScales
        frostmanWitnessScales_nonempty <
      frostmanNonClustering (by norm_num) frostmanSpreadSamples 1 1 1 frostmanWitnessScales
        frostmanWitnessScales_nonempty := by
  have hcl :
      frostmanNonClustering (by norm_num) frostmanClusteredSamples 1 1 1 frostmanWitnessScales
        frostmanWitnessScales_nonempty = 3 / 2 := by
    refine le_antisymm ?_ ?_
    · refine (frostmanNonClustering_le_of_mem (by norm_num) frostmanClusteredSamples 1 1 1
        frostmanWitnessScales_nonempty (r := 1 / 2)
        (by simp [frostmanWitnessScales_def])).trans_eq ?_
      rw [frostmanDensity_clustered_eval (by norm_num)]
      norm_num
    · rw [frostmanNonClustering_def, Finset.le_inf'_iff]
      intro r hr
      simp only [frostmanWitnessScales_def, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;>
        rw [frostmanDensity_clustered_eval (by norm_num)] <;> norm_num
  have hsp :
      frostmanNonClustering (by norm_num) frostmanSpreadSamples 1 1 1 frostmanWitnessScales
        frostmanWitnessScales_nonempty = 3 := by
    refine le_antisymm ?_ ?_
    · refine (frostmanNonClustering_le_of_mem (by norm_num) frostmanSpreadSamples 1 1 1
        frostmanWitnessScales_nonempty (r := 1 / 2)
        (by simp [frostmanWitnessScales_def])).trans_eq ?_
      rw [frostmanDensity_spread_eval (by norm_num) (by norm_num)]
      norm_num
    · rw [frostmanNonClustering_def, Finset.le_inf'_iff]
      intro r hr
      simp only [frostmanWitnessScales_def, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;>
        rw [frostmanDensity_spread_eval (by norm_num) (by norm_num)] <;> norm_num
  rw [hcl, hsp]
  norm_num

/-- Combined clustering witness demonstrating that repeated samples strictly increase
`frostmanDensity` across `{1 / 2, 1}` and strictly decrease `frostmanNonClustering`. -/
theorem frostman_clustering_witness :
    (∀ r ∈ frostmanWitnessScales,
      frostmanDensity (by norm_num) frostmanSpreadSamples 1 1 r <
        frostmanDensity (by norm_num) frostmanClusteredSamples 1 1 r) ∧
      frostmanNonClustering (by norm_num) frostmanClusteredSamples 1 1 1 frostmanWitnessScales
          frostmanWitnessScales_nonempty <
        frostmanNonClustering (by norm_num) frostmanSpreadSamples 1 1 1 frostmanWitnessScales
          frostmanWitnessScales_nonempty :=
  ⟨frostmanClustered_density_gt, frostmanClustered_nonClustering_lt⟩

end ClusteringWitness

end FrostmanNonClustering

end Papers.arxiv_2605_09545
