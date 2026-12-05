module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Henrique M. Oliveira,
   "Temporal invariance of evolutionary entropy and comparative demographic analysis",
   arXiv:2610.15466 (v1), https://arxiv.org/abs/2610.15466. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15466.Defs

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2610_15466.ContinuousScale
import Papers.arxiv_2610_15466.TemporalAggregation

/-!
# Change of Temporal Mesh and Discrete-to-Discrete Invariance

Discrete-to-discrete coarsening, refinement, entropy decomposition, and exact mesh invariance on
uniformly nested temporal grids `h_c = m * h_f` (`0 < m`, `0 < h_f`) for `arXiv:2610.15466v1`
under standard Lean axioms.

## Main declarations

- Nested interval partition & Euclidean index equivalence: `ageClass_mul_eq_biUnion`,
  `pairwiseDisjoint_ageClass_add`, `divModEquiv`, `tsum_eq_tsum_sum_range`.
- Coarsening & splitting coefficients: `classProb_coarse_eq_sum`, `splittingCoeff_nonneg`,
  `sum_splittingCoeff_eq_one`, `splittingCoeff_le_one`, `classProb_fine_eq_mul_splittingCoeff`,
  `splittingCoeff_eq_integral_condClassDensity`.
- Refinement entropy & Shannon entropy mesh change: `refinementEntropy_nonneg`,
  `refinementEntropy_le_log`, `summable_mul_refinementEntropy`, `sum_negMulLog_classProb_fine`,
  `summable_negMulLog_fine_iff_coarse`, `entropy_mesh_refinement`,
  `classShannonEntropy_coarse_le_fine`, `classShannonEntropy_fine_le_coarse_add_log`,
  `classShannonEntropy_fine_add_log_le_coarse_add_log`.
- Within-class entropy decomposition & reconstructed cycle entropy invariance:
  `condClassDensity_coarse_eq_mul_fine`, `withinClassEntropy_coarse_eq`,
  `reconstructed_entropy_mesh_invariance`.
- Conditional mean age coarsening, generation time, evolutionary entropy & potential invariance:
  `condMeanAge_coarse_eq`, `generation_time_mesh_coarsening`, `mesh_generation_time_class_units`,
  `evolutionary_entropy_mesh_invariance`, `potential_mesh_invariance`.
- Uniform refinement & logarithmic correction: `refinementEntropy_of_uniform_splitting`,
  `classShannonEntropy_of_uniform_splitting`,
  `corrected_classShannonEntropy_invariant_of_uniform_splitting`,
  `splittingCoeff_uniformWindowDensity`.

## Source correspondence

In `temporal_invariance_theory_REV_SUBMISSION_CLEAN.tex`
(`arXiv:2610.15466v1`):
- `\label{sec:change_temporal_mesh}`,
  `\label{eq:splitting_coefficients_from_conditional_density}`:
  `ageClass_mul_eq_biUnion`, `pairwiseDisjoint_ageClass_add`, `divModEquiv`,
  `tsum_eq_tsum_sum_range`, `classProb_coarse_eq_sum`, `splittingCoeff_nonneg`,
  `sum_splittingCoeff_eq_one`, `splittingCoeff_le_one`, `classProb_fine_eq_mul_splittingCoeff`,
  `splittingCoeff_eq_integral_condClassDensity`.
- `\label{subsec:entropy_mesh_change}`, `\label{eq:entropy_refinement_bounds}`:
  `refinementEntropy_nonneg`, `refinementEntropy_le_log`, `summable_mul_refinementEntropy`,
  `sum_negMulLog_classProb_fine`, `summable_negMulLog_fine_iff_coarse`, `entropy_mesh_refinement`,
  `classShannonEntropy_coarse_le_fine`, `classShannonEntropy_fine_le_coarse_add_log`,
  `classShannonEntropy_fine_add_log_le_coarse_add_log`.
- `\label{eq:within_class_entropy_mesh_decomposition}`,
  `\label{thm:reconstructed_entropy_mesh_invariance}`:
  `condClassDensity_coarse_eq_mul_fine`, `withinClassEntropy_coarse_eq`,
  `reconstructed_entropy_mesh_invariance`.
- `\label{subsec:generation_mesh_change}`, `\label{eq:mesh_generation_time_class_units}`:
  `condMeanAge_coarse_eq`, `generation_time_mesh_coarsening`, `mesh_generation_time_class_units`.
- `\label{subsec:evolutionary_entropy_mesh_invariance}`,
  `\label{thm:evolutionary_entropy_mesh_invariance}`: `evolutionary_entropy_mesh_invariance`.
- `\label{cor:potential_mesh_invariance}`, `\label{app:potential_proofs}`:
  `potential_mesh_invariance`.
- `\label{subsec:uniform_refinement_correction}`: `refinementEntropy_of_uniform_splitting`,
  `classShannonEntropy_of_uniform_splitting`,
  `corrected_classShannonEntropy_invariant_of_uniform_splitting`,
  `splittingCoeff_uniformWindowDensity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_15466

open Filter MeasureTheory Set
open scoped Topology

/-! ### Nested interval decomposition and Euclidean index equivalence -/

private lemma ageClass_subset_Ici_zero (h : ℝ) (j : ℕ) : ageClass h j ⊆ Ici (0 : ℝ) := by
  intro a ha; rw [mem_ageClass_iff] at ha
  have hh : 0 < h := by linarith
  exact mem_Ici.mpr (by linarith [mul_nonneg (Nat.cast_nonneg j) hh.le])

/-- Every coarse age class of width `m * h_f` decomposes as the union of `m` consecutive fine age
classes of width `h_f`: `I_j^(m * h_f) = ⋃_{s < m} I_{j * m + s}^(h_f)`. -/
theorem ageClass_mul_eq_biUnion (m : ℕ) (h_f : ℝ) (j : ℕ) :
    ageClass ((m : ℝ) * h_f) j = ⋃ s ∈ Finset.range m, ageClass h_f (j * m + s) := by
  ext a; simp only [mem_ageClass_iff, mem_iUnion, Finset.mem_range]
  rcases le_or_gt h_f 0 with hle | hh
  · refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨_, _, h₁, h₂⟩ ↦ by linarith⟩
    have hstep : ((j : ℝ) + 1) * ((m : ℝ) * h_f) ≤ (j : ℝ) * ((m : ℝ) * h_f) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    linarith
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · constructor
      · rintro ⟨h₁, h₂⟩
        have ha0 : 0 ≤ a :=
          (mul_nonneg (Nat.cast_nonneg j) (mul_nonneg (Nat.cast_nonneg m) hh.le)).trans h₁
        let k := ⌊a / h_f⌋₊
        have hk_le : (k : ℝ) * h_f ≤ a :=
          (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ha0 hh.le))
        have ha_lt : a < ((k : ℝ) + 1) * h_f :=
          (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (a / h_f))
        have hjm_lt : ((j * m : ℕ) : ℝ) < (k : ℝ) + 1 :=
          lt_of_mul_lt_mul_right (by push_cast; linarith) hh.le
        have hjm_le : j * m ≤ k := Nat.le_of_lt_succ (by exact_mod_cast hjm_lt)
        have hk_lt_jm : (k : ℝ) < (((j + 1) * m : ℕ) : ℝ) :=
          lt_of_mul_lt_mul_right (by push_cast; linarith) hh.le
        have hk_lt : k < j * m + m := by
          have hk' : k < (j + 1) * m := by exact_mod_cast hk_lt_jm
          linarith [add_mul j 1 m, one_mul m]
        refine ⟨k - j * m, by omega, ?_, ?_⟩ <;> rwa [Nat.add_sub_of_le hjm_le]
      · rintro ⟨s, hs, h₁, h₂⟩
        refine ⟨?_, ?_⟩
        · calc
            (j : ℝ) * ((m : ℝ) * h_f) = ((j * m : ℕ) : ℝ) * h_f := by push_cast; ring
            _ ≤ ((j * m + s : ℕ) : ℝ) * h_f :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _) hh.le
            _ ≤ a := h₁
        · have hle_nat : j * m + s + 1 ≤ (j + 1) * m := by rw [add_mul, one_mul]; omega
          calc
            a < (((j * m + s : ℕ) : ℝ) + 1) * h_f := h₂
            _ = ((j * m + s + 1 : ℕ) : ℝ) * h_f := by push_cast; ring
            _ ≤ (((j + 1) * m : ℕ) : ℝ) * h_f :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hle_nat) hh.le
            _ = ((j : ℝ) + 1) * ((m : ℝ) * h_f) := by push_cast; ring

private lemma ageClass_fine_subset_coarse {m j s : ℕ} (h_f : ℝ) (hs : s ∈ Finset.range m) :
    ageClass h_f (j * m + s) ⊆ ageClass ((m : ℝ) * h_f) j := fun _ ha ↦ by
  rw [ageClass_mul_eq_biUnion, mem_iUnion]; exact ⟨s, mem_iUnion.mpr ⟨hs, ha⟩⟩

/-- For fixed `j` and `m`, the fine subclasses `s ↦ ageClass h_f (j * m + s)` are pairwise
disjoint across `s ∈ Finset.range m`. -/
theorem pairwiseDisjoint_ageClass_add (h_f : ℝ) (m j : ℕ) :
    (↑(Finset.range m) : Set ℕ).PairwiseDisjoint (fun s ↦ ageClass h_f (j * m + s)) :=
  fun _ _ _ _ hne ↦ pairwiseDisjoint_ageClass h_f (by omega)

/-- Euclidean division-remainder bijection `ℕ × Fin m ≃ ℕ` (`0 < m`) sending `(j, s)` to
`j * m + s.1` with inverse `k ↦ (k / m, ⟨k % m, _⟩)`. -/
def divModEquiv {m : ℕ} (hm : 0 < m) : ℕ × Fin m ≃ ℕ where
  toFun p := p.1 * m + p.2.1
  invFun k := (k / m, ⟨k % m, Nat.mod_lt k hm⟩)
  left_inv := fun ⟨j, s, hs⟩ ↦ by
    ext <;> dsimp
    · rw [mul_comm j m, Nat.mul_add_div hm, Nat.div_eq_of_lt hs, add_zero]
    · rw [mul_comm j m, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  right_inv k := by dsimp; rw [mul_comm (k / m) m]; exact Nat.div_add_mod k m

@[simp, grind =]
theorem divModEquiv_apply {m : ℕ} (hm : 0 < m) (p : ℕ × Fin m) :
    divModEquiv hm p = p.1 * m + p.2.1 := by rfl

@[simp, grind =]
theorem divModEquiv_symm_apply {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (divModEquiv hm).symm k = (k / m, ⟨k % m, Nat.mod_lt k hm⟩) := by rfl

private lemma summable_sum_range_of_summable {m : ℕ} (hm : 0 < m) {f : ℕ → ℝ} (hf : Summable f) :
    Summable (fun j ↦ ∑ s ∈ Finset.range m, f (j * m + s)) :=
  summable_sum fun _ _ ↦ hf.comp_injective fun _ _ h ↦
    Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel h)

/-- Reindexing a summable series `∑' k : ℕ, f k` into blocks of length `m > 0`:
`∑' k, f k = ∑' j, ∑ s ∈ Finset.range m, f (j * m + s)`. -/
theorem tsum_eq_tsum_sum_range {m : ℕ} (hm : 0 < m) {f : ℕ → ℝ} (hf : Summable f) :
    ∑' k : ℕ, f k = ∑' j : ℕ, ∑ s ∈ Finset.range m, f (j * m + s) := by
  have hf_prod : Summable (fun p : ℕ × Fin m ↦ f (divModEquiv hm p)) :=
    (divModEquiv hm).summable_iff.mpr hf
  rw [← (divModEquiv hm).tsum_eq f, hf_prod.tsum_prod' (fun _ ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun j ↦ ?_
  rw [tsum_fintype]; exact Fin.sum_univ_eq_sum_range (fun s ↦ f (j * m + s)) m

private lemma summable_iff_summable_sum_range_of_nonneg {m : ℕ} (hm : 0 < m) {f : ℕ → ℝ}
    (hf_nonneg : ∀ k, 0 ≤ f k) :
    Summable f ↔ Summable (fun j ↦ ∑ s ∈ Finset.range m, f (j * m + s)) := by
  rw [← (divModEquiv hm).summable_iff,
    summable_prod_of_nonneg (f := f ∘ divModEquiv hm) (fun _ ↦ hf_nonneg _)]
  refine ⟨fun ⟨_, h₂⟩ ↦ h₂.congr fun j ↦ ?_, fun h₂ ↦ ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩⟩
  · rw [tsum_fintype]; exact Fin.sum_univ_eq_sum_range (fun s ↦ f (j * m + s)) m
  · refine h₂.congr fun j ↦ ?_
    rw [tsum_fintype]; exact (Fin.sum_univ_eq_sum_range (fun s ↦ f (j * m + s)) m).symm

/-! ### Coarsening and splitting coefficients -/

/-- Coarse class probability equals the finite sum of its `m` constituent fine class
probabilities whenever `p` is integrable on the coarse class. -/
theorem classProb_coarse_eq_sum {p : ℝ → ℝ} {h_f : ℝ} {m j : ℕ}
    (hp_int : IntegrableOn p (ageClass ((m : ℝ) * h_f) j) volume) :
    classProb p ((m : ℝ) * h_f) j = ∑ s ∈ Finset.range m, classProb p h_f (j * m + s) := by
  simp only [classProb_def]
  rw [ageClass_mul_eq_biUnion m h_f j,
    integral_biUnion_finset (Finset.range m) (fun s _ ↦ measurableSet_ageClass h_f (j * m + s))
      (pairwiseDisjoint_ageClass_add h_f m j) fun s hs ↦
        hp_int.mono_set (ageClass_fine_subset_coarse h_f hs)]

/-- Splitting coefficients `α_{j,s}` are nonnegative whenever `p` is nonnegative on `[0, ∞)`. -/
theorem splittingCoeff_nonneg {p : ℝ → ℝ} (hp : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (h_f : ℝ) (m j s : ℕ) : 0 ≤ splittingCoeff p h_f m j s := by
  rw [splittingCoeff_def]
  exact div_nonneg (classProb_nonneg hp h_f (j * m + s)) (classProb_nonneg hp ((m : ℝ) * h_f) j)

/-- On every coarse class with nonzero reproductive probability, the splitting coefficients
`α_{j,0}, ..., α_{j,m - 1}` sum to `1`. -/
theorem sum_splittingCoeff_eq_one {p : ℝ → ℝ} {h_f : ℝ} {m j : ℕ}
    (hP : classProb p ((m : ℝ) * h_f) j ≠ 0) :
    ∑ s ∈ Finset.range m, splittingCoeff p h_f m j s = 1 := by
  have hp_int : IntegrableOn p (ageClass ((m : ℝ) * h_f) j) volume := by
    by_contra hnot; exact hP (by rw [classProb_def, integral_undef hnot])
  simp only [splittingCoeff_def, ← Finset.sum_div]
  rw [← classProb_coarse_eq_sum hp_int, div_self hP]

/-- Each splitting coefficient `α_{j,s}` (`s ∈ Finset.range m`) of a nonnegative density is at
most `1`. -/
theorem splittingCoeff_le_one {p : ℝ → ℝ} {h_f : ℝ} {m j s : ℕ}
    (hp : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hs : s ∈ Finset.range m) :
    splittingCoeff p h_f m j s ≤ 1 := by
  by_cases hP : classProb p ((m : ℝ) * h_f) j = 0
  · rw [splittingCoeff_def, hP, div_zero]; exact zero_le_one
  · rw [← sum_splittingCoeff_eq_one hP]
    exact Finset.single_le_sum (fun t _ ↦ splittingCoeff_nonneg hp h_f m j t) hs

/-- Exact mesh refinement of class probabilities: `P_{j * m + s}^(h_f) = P_j^(m * h_f) * α_{j,s}`
for every `s ∈ Finset.range m`, including when `P_j^(m * h_f) = 0`. -/
theorem classProb_fine_eq_mul_splittingCoeff {p : ℝ → ℝ} {h_f : ℝ} {m j s : ℕ}
    (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hp_int : IntegrableOn p (Ici 0) volume)
    (hs : s ∈ Finset.range m) :
    classProb p h_f (j * m + s) = classProb p ((m : ℝ) * h_f) j * splittingCoeff p h_f m j s := by
  by_cases hP : classProb p ((m : ℝ) * h_f) j = 0
  · have hc_int := hp_int.mono_set (ageClass_subset_Ici_zero ((m : ℝ) * h_f) j)
    have hsum : ∑ t ∈ Finset.range m, classProb p h_f (j * m + t) = 0 := by
      rw [← classProb_coarse_eq_sum hc_int, hP]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun t _ ↦ classProb_nonneg hp_nonneg h_f (j * m + t))).mp hsum s hs
    rw [hzero, hP, zero_mul]
  · rw [splittingCoeff_def, mul_div_cancel₀ _ hP]

/-- Splitting coefficients equal the integral of the coarse conditional within-class density over
each fine subclass: `α_{j,s} = ∫_{I_{j * m + s}^(h_f)} φ_j^(m * h_f)(a) da`. -/
theorem splittingCoeff_eq_integral_condClassDensity (p : ℝ → ℝ) (h_f : ℝ) (m j s : ℕ) :
    splittingCoeff p h_f m j s =
      ∫ a in ageClass h_f (j * m + s), condClassDensity p ((m : ℝ) * h_f) j a := by
  simp only [condClassDensity_apply, integral_div, ← classProb_def, splittingCoeff_def]

/-! ### Cycle entropy under a change of mesh -/

/-- Refinement entropy `E_j^(h_c, h_f)` of each coarse class is nonnegative whenever `p` is
nonnegative on `[0, ∞)`. -/
theorem refinementEntropy_nonneg {p : ℝ → ℝ} (hp : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (h_f : ℝ) (m j : ℕ) : 0 ≤ refinementEntropy p h_f m j := by
  rw [refinementEntropy_def]
  exact Finset.sum_nonneg fun s hs ↦
    Real.negMulLog_nonneg (splittingCoeff_nonneg hp h_f m j s) (splittingCoeff_le_one hp hs)

/-- Refinement entropy `E_j^(h_c, h_f)` of a coarse class subdivided into `m > 0` fine classes is
at most `log m`. -/
theorem refinementEntropy_le_log {p : ℝ → ℝ} {h_f : ℝ} {m j : ℕ}
    (hm : 0 < m) (hp : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) :
    refinementEntropy p h_f m j ≤ Real.log (m : ℝ) := by
  by_cases hP : classProb p ((m : ℝ) * h_f) j = 0
  · have hzero : refinementEntropy p h_f m j = 0 := by
      rw [refinementEntropy_def]; refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [splittingCoeff_def, hP, div_zero, Real.negMulLog_zero]
    rw [hzero]; exact Real.log_nonneg (Nat.one_le_cast.mpr hm)
  · have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hsum := sum_splittingCoeff_eq_one hP
    have hpt : ∀ s ∈ Finset.range m,
        (m : ℝ) * Real.negMulLog (splittingCoeff p h_f m j s) ≤
          1 - (m : ℝ) * splittingCoeff p h_f m j s +
            ((m : ℝ) * Real.log (m : ℝ)) * splittingCoeff p h_f m j s := by
      intro s _
      have hα := splittingCoeff_nonneg hp h_f m j s
      have hmul := Real.negMulLog_mul (m : ℝ) (splittingCoeff p h_f m j s)
      have hle := Real.negMulLog_le_one_sub_self (mul_nonneg hmR.le hα)
      have hlogm : Real.negMulLog (m : ℝ) = -(m : ℝ) * Real.log (m : ℝ) := rfl
      rw [hlogm] at hmul; linarith
    have hsum_le := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum, ← refinementEntropy_def] at hsum_le
    have hrhs : (∑ s ∈ Finset.range m,
        (1 - (m : ℝ) * splittingCoeff p h_f m j s +
          ((m : ℝ) * Real.log (m : ℝ)) * splittingCoeff p h_f m j s)) =
        (m : ℝ) * Real.log (m : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.mul_sum, hsum]; ring
    rw [hrhs] at hsum_le; exact le_of_mul_le_mul_left hsum_le hmR

/-- Probability-weighted refinement entropies `P_j^(m * h_f) * E_j^(h_c, h_f)` form a summable
series whenever `0 < m`, `0 < h_f`, and `p ≥ 0` is integrable on `[0, ∞)`. -/
theorem summable_mul_refinementEntropy {p : ℝ → ℝ} {h_f : ℝ} {m : ℕ}
    (hm : 0 < m) (hh : 0 < h_f) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume) :
    Summable (fun j ↦ classProb p ((m : ℝ) * h_f) j * refinementEntropy p h_f m j) := by
  have hc_pos : 0 < (m : ℝ) * h_f := mul_pos (Nat.cast_pos.mpr hm) hh
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (classProb_nonneg hp_nonneg _ j) (refinementEntropy_nonneg hp_nonneg _ _ _))
    (fun j ↦ mul_le_mul_of_nonneg_left (refinementEntropy_le_log hm hp_nonneg)
      (classProb_nonneg hp_nonneg _ j))
    (((hasSum_classProb hc_pos hp_int).summable).mul_right (Real.log (m : ℝ)))

/-- Per-coarse-class entropy chain rule: summing `-P_{j * m + s}^(h_f) * log P_{j * m + s}^(h_f)`
across `s ∈ Finset.range m` yields `-P_j^(m * h_f) * log P_j^(m * h_f)` plus
`P_j^(m * h_f) * E_j^(h_c, h_f)`. -/
theorem sum_negMulLog_classProb_fine {p : ℝ → ℝ} {h_f : ℝ} (m j : ℕ)
    (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hp_int : IntegrableOn p (Ici 0) volume) :
    ∑ s ∈ Finset.range m, Real.negMulLog (classProb p h_f (j * m + s)) =
      Real.negMulLog (classProb p ((m : ℝ) * h_f) j) +
        classProb p ((m : ℝ) * h_f) j * refinementEntropy p h_f m j := by
  have hcongr : ∀ s ∈ Finset.range m,
      Real.negMulLog (classProb p h_f (j * m + s)) =
        splittingCoeff p h_f m j s * Real.negMulLog (classProb p ((m : ℝ) * h_f) j) +
          classProb p ((m : ℝ) * h_f) j * Real.negMulLog (splittingCoeff p h_f m j s) := fun s hs ↦
    by rw [classProb_fine_eq_mul_splittingCoeff hp_nonneg hp_int hs, Real.negMulLog_mul]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← refinementEntropy_def]
  by_cases hP : classProb p ((m : ℝ) * h_f) j = 0
  · simp [hP]
  · rw [sum_splittingCoeff_eq_one hP, one_mul]

/-- The fine class Shannon entropy series is summable if and only if the coarse class Shannon
entropy series is summable. -/
theorem summable_negMulLog_fine_iff_coarse {p : ℝ → ℝ} {h_f : ℝ} {m : ℕ}
    (hm : 0 < m) (hh : 0 < h_f) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume) :
    Summable (fun k ↦ Real.negMulLog (classProb p h_f k)) ↔
      Summable (fun j ↦ Real.negMulLog (classProb p ((m : ℝ) * h_f) j)) := by
  have hc_pos : 0 < (m : ℝ) * h_f := mul_pos (Nat.cast_pos.mpr hm) hh
  have hle_ev : ∀ᶠ j in atTop, classProb p ((m : ℝ) * h_f) j ≤ 1 :=
    (hasSum_classProb hc_pos hp_int).summable.tendsto_atTop_zero.eventually
      (ge_mem_nhds zero_lt_one)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hle_ev
  let g : ℕ → ℝ := fun k ↦ Real.negMulLog (classProb p h_f (k + J * m))
  have hg_nonneg : ∀ k, 0 ≤ g k := by
    intro k
    have hdiv : k + J * m = (k / m + J) * m + k % m := by
      rw [add_mul, add_right_comm, mul_comm (k / m) m, Nat.div_add_mod]
    have hmod : k % m ∈ Finset.range m := Finset.mem_range.mpr (Nat.mod_lt k hm)
    have hle_c : classProb p h_f (k + J * m) ≤ classProb p ((m : ℝ) * h_f) (k / m + J) := by
      rw [hdiv, classProb_coarse_eq_sum
        (hp_int.mono_set (ageClass_subset_Ici_zero ((m : ℝ) * h_f) _))]
      exact Finset.single_le_sum (fun s _ ↦ classProb_nonneg hp_nonneg h_f _) hmod
    exact Real.negMulLog_nonneg (classProb_nonneg hp_nonneg h_f _)
      (hle_c.trans (hJ (k / m + J) (Nat.le_add_left J (k / m))))
  have h_shift_fine : Summable (fun k ↦ Real.negMulLog (classProb p h_f k)) ↔ Summable g :=
    (summable_nat_add_iff (f := fun k ↦ Real.negMulLog (classProb p h_f k)) (J * m)).symm
  have h_block : Summable g ↔ Summable (fun j ↦
      ∑ s ∈ Finset.range m, Real.negMulLog (classProb p h_f ((j + J) * m + s))) := by
    refine (summable_iff_summable_sum_range_of_nonneg hm hg_nonneg).trans
      (summable_congr fun j ↦ Finset.sum_congr rfl fun s _ ↦ ?_)
    have hidx : j * m + s + J * m = (j + J) * m + s := by ring
    dsimp only [g]; rw [hidx]
  have h_unshift : Summable (fun j ↦
      ∑ s ∈ Finset.range m, Real.negMulLog (classProb p h_f ((j + J) * m + s))) ↔
      Summable (fun j ↦ ∑ s ∈ Finset.range m, Real.negMulLog (classProb p h_f (j * m + s))) :=
    summable_nat_add_iff (f := fun j ↦
      ∑ s ∈ Finset.range m, Real.negMulLog (classProb p h_f (j * m + s))) J
  have h_sum_eq : (fun j ↦ ∑ s ∈ Finset.range m, Real.negMulLog (classProb p h_f (j * m + s))) =
      fun j ↦ Real.negMulLog (classProb p ((m : ℝ) * h_f) j) +
        classProb p ((m : ℝ) * h_f) j * refinementEntropy p h_f m j :=
    funext fun j ↦ sum_negMulLog_classProb_fine m j hp_nonneg hp_int
  have hE_sum := summable_mul_refinementEntropy hm hh hp_nonneg hp_int
  rw [h_shift_fine, h_block, h_unshift, h_sum_eq]
  exact ⟨fun h ↦ by simpa only [add_sub_cancel_right] using h.sub hE_sum, fun h ↦ h.add hE_sum⟩

/-- Entropy decomposition under mesh refinement: for `h_c = m * h_f` (`0 < m`, `0 < h_f`), the
fine class Shannon entropy equals the coarse class Shannon entropy plus the probability-weighted
sum of coarse-class refinement entropies. -/
theorem entropy_mesh_refinement {p : ℝ → ℝ} {h_f : ℝ} {m : ℕ}
    (hm : 0 < m) (hh : 0 < h_f) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hS_sum : Summable (fun j ↦ Real.negMulLog (classProb p ((m : ℝ) * h_f) j))) :
    classShannonEntropy p h_f = classShannonEntropy p ((m : ℝ) * h_f) +
      ∑' j : ℕ, classProb p ((m : ℝ) * h_f) j * refinementEntropy p h_f m j := by
  have hS_fine := (summable_negMulLog_fine_iff_coarse hm hh hp_nonneg hp_int).mpr hS_sum
  have hE_sum := summable_mul_refinementEntropy hm hh hp_nonneg hp_int
  rw [classShannonEntropy_def, discreteShannonEntropy_def, tsum_eq_tsum_sum_range hm hS_fine]
  have hcongr : (fun j ↦ ∑ s ∈ Finset.range m, Real.negMulLog (classProb p h_f (j * m + s))) =
      fun j ↦ Real.negMulLog (classProb p ((m : ℝ) * h_f) j) +
        classProb p ((m : ℝ) * h_f) j * refinementEntropy p h_f m j :=
    funext fun j ↦ sum_negMulLog_classProb_fine m j hp_nonneg hp_int
  rw [hcongr, hS_sum.tsum_add hE_sum, ← discreteShannonEntropy_def, ← classShannonEntropy_def]

/-- Refining a temporal mesh from `h_c = m * h_f` to `h_f` never decreases discrete class Shannon
entropy: `S_{m * h_f} ≤ S_{h_f}`. -/
theorem classShannonEntropy_coarse_le_fine {p : ℝ → ℝ} {h_f : ℝ} {m : ℕ}
    (hm : 0 < m) (hh : 0 < h_f) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hS_sum : Summable (fun j ↦ Real.negMulLog (classProb p ((m : ℝ) * h_f) j))) :
    classShannonEntropy p ((m : ℝ) * h_f) ≤ classShannonEntropy p h_f := by
  rw [entropy_mesh_refinement hm hh hp_nonneg hp_int hS_sum]
  exact le_add_of_nonneg_right (tsum_nonneg fun j ↦ mul_nonneg
    (classProb_nonneg hp_nonneg ((m : ℝ) * h_f) j) (refinementEntropy_nonneg hp_nonneg h_f m j))

/-- For a probability density `p` on `[0, ∞)`, refining a mesh by factor `m > 0` increases discrete
class Shannon entropy by at most `log m`: `S_{h_f} ≤ S_{m * h_f} + log m`. -/
theorem classShannonEntropy_fine_le_coarse_add_log {p : ℝ → ℝ} {h_f : ℝ} {m : ℕ}
    (hm : 0 < m) (hh : 0 < h_f) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume) (hp_one : ∫ a in Ici (0 : ℝ), p a = 1)
    (hS_sum : Summable (fun j ↦ Real.negMulLog (classProb p ((m : ℝ) * h_f) j))) :
    classShannonEntropy p h_f ≤ classShannonEntropy p ((m : ℝ) * h_f) + Real.log (m : ℝ) := by
  have hc_pos : 0 < (m : ℝ) * h_f := mul_pos (Nat.cast_pos.mpr hm) hh
  have hE_sum := summable_mul_refinementEntropy hm hh hp_nonneg hp_int
  have hP_sum := (hasSum_classProb hc_pos hp_int).summable
  rw [entropy_mesh_refinement hm hh hp_nonneg hp_int hS_sum]
  have hle := hE_sum.tsum_le_tsum
    (fun j ↦ mul_le_mul_of_nonneg_left (refinementEntropy_le_log hm hp_nonneg)
      (classProb_nonneg hp_nonneg _ j))
    (hP_sum.mul_right (Real.log (m : ℝ)))
  rw [tsum_mul_right, tsum_classProb_eq_integral hc_pos hp_int, hp_one, one_mul] at hle
  linarith

/-- Under `m`-fold mesh refinement of a probability density on `[0, ∞)`, the logarithmically
corrected discrete entropy `S_h + log h` is non-increasing toward finer meshes:
`S_{h_f} + log h_f ≤ S_{m * h_f} + log (m * h_f)`. -/
theorem classShannonEntropy_fine_add_log_le_coarse_add_log {p : ℝ → ℝ} {h_f : ℝ} {m : ℕ}
    (hm : 0 < m) (hh : 0 < h_f) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume) (hp_one : ∫ a in Ici (0 : ℝ), p a = 1)
    (hS_sum : Summable (fun j ↦ Real.negMulLog (classProb p ((m : ℝ) * h_f) j))) :
    classShannonEntropy p h_f + Real.log h_f ≤
      classShannonEntropy p ((m : ℝ) * h_f) + Real.log ((m : ℝ) * h_f) := by
  have hle := classShannonEntropy_fine_le_coarse_add_log hm hh hp_nonneg hp_int hp_one hS_sum
  rw [Real.log_mul (Nat.cast_ne_zero.mpr hm.ne') hh.ne']; linarith

/-! ### Within-class entropy mesh decomposition and invariance of reconstructed cycle entropy -/

/-- On any fine subclass with nonzero reproductive probability, the coarse conditional density
factors as `φ_j^(m * h_f)(a) = α_{j,s} * φ_{j * m + s}^(h_f)(a)`. -/
theorem condClassDensity_coarse_eq_mul_fine {p : ℝ → ℝ} {h_f : ℝ} {m j s : ℕ}
    (hPf : classProb p h_f (j * m + s) ≠ 0) (a : ℝ) :
    condClassDensity p ((m : ℝ) * h_f) j a =
      splittingCoeff p h_f m j s * condClassDensity p h_f (j * m + s) a := by
  simp only [condClassDensity_apply, splittingCoeff_def]
  rw [div_mul_div_comm, mul_comm (classProb p h_f (j * m + s)) (p a),
    mul_div_mul_right (p a) _ hPf]

private lemma classProb_mul_withinClassEntropy_coarse_eq {τ : ℝ} {p : ℝ → ℝ} (h_f : ℝ)
    (m j : ℕ) (hτ : 0 < τ) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hplog_int : IntegrableOn (fun a ↦ p a * Real.log (τ * p a)) (Ici 0) volume) :
    classProb p ((m : ℝ) * h_f) j * withinClassEntropy τ p ((m : ℝ) * h_f) j =
      classProb p ((m : ℝ) * h_f) j * refinementEntropy p h_f m j +
        ∑ s ∈ Finset.range m,
          classProb p h_f (j * m + s) * withinClassEntropy τ p h_f (j * m + s) := by
  have hc_sub := ageClass_subset_Ici_zero ((m : ℝ) * h_f) j
  have h_coarse := neg_setIntegral_mul_log_eq hτ (fun a ha ↦ hp_nonneg a (hc_sub ha))
    (hp_int.mono_set hc_sub) (hplog_int.mono_set hc_sub)
  have h_union : (-∫ a in ageClass ((m : ℝ) * h_f) j, p a * Real.log (τ * p a)) =
      ∑ s ∈ Finset.range m, (-∫ a in ageClass h_f (j * m + s), p a * Real.log (τ * p a)) := by
    rw [ageClass_mul_eq_biUnion m h_f j,
      integral_biUnion_finset (Finset.range m) (fun s _ ↦ measurableSet_ageClass h_f _)
        (pairwiseDisjoint_ageClass_add h_f m j) (fun s hs ↦
          (hplog_int.mono_set hc_sub).mono_set (ageClass_fine_subset_coarse h_f hs)),
      Finset.sum_neg_distrib]
  have h_fine : ∀ s ∈ Finset.range m,
      (-∫ a in ageClass h_f (j * m + s), p a * Real.log (τ * p a)) =
        Real.negMulLog (classProb p h_f (j * m + s)) +
          classProb p h_f (j * m + s) * withinClassEntropy τ p h_f (j * m + s) := fun s _ ↦ by
    have hf_sub := ageClass_subset_Ici_zero h_f (j * m + s)
    exact neg_setIntegral_mul_log_eq hτ (fun a ha ↦ hp_nonneg a (hf_sub ha))
      (hp_int.mono_set hf_sub) (hplog_int.mono_set hf_sub)
  rw [h_union, Finset.sum_congr rfl h_fine, Finset.sum_add_distrib,
    sum_negMulLog_classProb_fine m j hp_nonneg hp_int] at h_coarse
  linarith

/-- Within-class cycle entropy on a coarse class with positive probability decomposes into the
coarse-class refinement entropy plus the `α_{j,s}`-weighted mean of fine within-class entropies. -/
theorem withinClassEntropy_coarse_eq {τ : ℝ} {p : ℝ → ℝ} {h_f : ℝ} {m j : ℕ}
    (hτ : 0 < τ) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hplog_int : IntegrableOn (fun a ↦ p a * Real.log (τ * p a)) (Ici 0) volume)
    (hPc : 0 < classProb p ((m : ℝ) * h_f) j) :
    withinClassEntropy τ p ((m : ℝ) * h_f) j = refinementEntropy p h_f m j +
      ∑ s ∈ Finset.range m,
        splittingCoeff p h_f m j s * withinClassEntropy τ p h_f (j * m + s) := by
  have hmul := classProb_mul_withinClassEntropy_coarse_eq h_f m j hτ hp_nonneg hp_int hplog_int
  have hrhs : (∑ s ∈ Finset.range m,
      classProb p h_f (j * m + s) * withinClassEntropy τ p h_f (j * m + s)) =
      classProb p ((m : ℝ) * h_f) j * ∑ s ∈ Finset.range m,
        splittingCoeff p h_f m j s * withinClassEntropy τ p h_f (j * m + s) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [classProb_fine_eq_mul_splittingCoeff hp_nonneg hp_int hs, mul_assoc]
  rw [hrhs, ← mul_add] at hmul; exact mul_left_cancel₀ hPc.ne' hmul

/-- Mesh invariance of reconstructed cycle entropy: on any two nested temporal meshes
`h_c = m * h_f` (`0 < m`, `0 < h_f`), both reconstructed cycle entropies coincide and equal the
continuous cycle entropy `cycleEntropy τ p`. -/
theorem reconstructed_entropy_mesh_invariance {τ : ℝ} {p : ℝ → ℝ} {h_f : ℝ} {m : ℕ}
    (hm : 0 < m) (hh : 0 < h_f) (hτ : 0 < τ) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hplog_int : IntegrableOn (fun a ↦ p a * Real.log (τ * p a)) (Ici 0) volume)
    (hS_fine : Summable (fun k ↦ Real.negMulLog (classProb p h_f k))) :
    reconstructedCycleEntropy τ p ((m : ℝ) * h_f) = reconstructedCycleEntropy τ p h_f ∧
      reconstructedCycleEntropy τ p h_f = cycleEntropy τ p := by
  have hS_coarse := (summable_negMulLog_fine_iff_coarse hm hh hp_nonneg hp_int).mp hS_fine
  have hC_fine := summable_classProb_mul_withinClassEntropy hh hτ hp_nonneg hp_int hplog_int hS_fine
  have hE_sum := summable_mul_refinementEntropy hm hh hp_nonneg hp_int
  have hC_block := summable_sum_range_of_summable hm hC_fine
  have h_within_tsum : (∑' j : ℕ,
      classProb p ((m : ℝ) * h_f) j * withinClassEntropy τ p ((m : ℝ) * h_f) j) =
      (∑' j : ℕ, classProb p ((m : ℝ) * h_f) j * refinementEntropy p h_f m j) +
        ∑' k : ℕ, classProb p h_f k * withinClassEntropy τ p h_f k := by
    have hcongr : (fun j ↦
        classProb p ((m : ℝ) * h_f) j * withinClassEntropy τ p ((m : ℝ) * h_f) j) =
        fun j ↦ classProb p ((m : ℝ) * h_f) j * refinementEntropy p h_f m j +
          ∑ s ∈ Finset.range m,
            classProb p h_f (j * m + s) * withinClassEntropy τ p h_f (j * m + s) :=
      funext fun j ↦
        classProb_mul_withinClassEntropy_coarse_eq h_f m j hτ hp_nonneg hp_int hplog_int
    rw [hcongr, hE_sum.tsum_add hC_block, ← tsum_eq_tsum_sum_range hm hC_fine]
  refine ⟨?_, reconstructedCycleEntropy_eq hh hτ hp_nonneg hp_int hplog_int hS_fine⟩
  rw [reconstructedCycleEntropy_def, reconstructedCycleEntropy_def, h_within_tsum,
    entropy_mesh_refinement hm hh hp_nonneg hp_int hS_coarse]; ring

/-! ### Generation time, evolutionary entropy, and reproductive potential under mesh change -/

private lemma classProb_mul_condMeanAge_coarse_eq {p : ℝ → ℝ} (h_f : ℝ) (m j : ℕ)
    (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    classProb p ((m : ℝ) * h_f) j * condMeanAge p ((m : ℝ) * h_f) j =
      ∑ s ∈ Finset.range m, classProb p h_f (j * m + s) * condMeanAge p h_f (j * m + s) := by
  have hc_sub := ageClass_subset_Ici_zero ((m : ℝ) * h_f) j
  rw [classProb_mul_condMeanAge_eq (fun a ha ↦ hp_nonneg a (hc_sub ha)) (hp_int.mono_set hc_sub),
    ageClass_mul_eq_biUnion m h_f j,
    integral_biUnion_finset (Finset.range m) (fun s _ ↦ measurableSet_ageClass h_f _)
      (pairwiseDisjoint_ageClass_add h_f m j) fun s hs ↦
        (hap_int.mono_set hc_sub).mono_set (ageClass_fine_subset_coarse h_f hs)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hf_sub := ageClass_subset_Ici_zero h_f (j * m + s)
  exact (classProb_mul_condMeanAge_eq (fun a ha ↦ hp_nonneg a (hf_sub ha))
    (hp_int.mono_set hf_sub)).symm

/-- On every coarse class with positive reproductive probability, the coarse conditional mean age
is the `α_{j,s}`-weighted convex combination of fine conditional mean ages. -/
theorem condMeanAge_coarse_eq {p : ℝ → ℝ} {h_f : ℝ} {m j : ℕ}
    (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume)
    (hPc : 0 < classProb p ((m : ℝ) * h_f) j) :
    condMeanAge p ((m : ℝ) * h_f) j =
      ∑ s ∈ Finset.range m, splittingCoeff p h_f m j s * condMeanAge p h_f (j * m + s) := by
  have hmul := classProb_mul_condMeanAge_coarse_eq h_f m j hp_nonneg hp_int hap_int
  have hrhs : (∑ s ∈ Finset.range m,
      classProb p h_f (j * m + s) * condMeanAge p h_f (j * m + s)) =
      classProb p ((m : ℝ) * h_f) j *
        ∑ s ∈ Finset.range m, splittingCoeff p h_f m j s * condMeanAge p h_f (j * m + s) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [classProb_fine_eq_mul_splittingCoeff hp_nonneg hp_int hs, mul_assoc]
  rw [hrhs] at hmul; exact mul_left_cancel₀ hPc.ne' hmul

/-- Generation time is preserved under exact coarsening: `T_{m * h_f} = T_{h_f} = T`. -/
theorem generation_time_mesh_coarsening {p : ℝ → ℝ} {h_f : ℝ} {m : ℕ}
    (hm : 0 < m) (hh : 0 < h_f) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    reconstructedGenerationTime p ((m : ℝ) * h_f) = reconstructedGenerationTime p h_f ∧
      reconstructedGenerationTime p h_f = generationTime p := by
  have hT_fine := summable_classProb_mul_condMeanAge hh hp_nonneg hp_int hap_int
  refine ⟨?_, reconstructedGenerationTime_eq hh hp_nonneg hp_int hap_int⟩
  rw [reconstructedGenerationTime_def, reconstructedGenerationTime_def,
    tsum_eq_tsum_sum_range hm hT_fine]
  exact tsum_congr fun j ↦ classProb_mul_condMeanAge_coarse_eq h_f m j hp_nonneg hp_int hap_int

/-- Measured in class units on nested meshes `h_c = m * h_f` (`0 < m`, `0 < h_f`), both products
`h_c * T_{h_c}^class` and `h_f * T_{h_f}^class` equal physical generation time `T`. -/
theorem mesh_generation_time_class_units {p : ℝ → ℝ} {h_f : ℝ} {m : ℕ}
    (nRep_c nRep_f : ℕ → ℝ) (hm : 0 < m) (hh : 0 < h_f)
    (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    ((m : ℝ) * h_f) * classUnitGenerationTime p ((m : ℝ) * h_f) nRep_c =
        h_f * classUnitGenerationTime p h_f nRep_f ∧
      h_f * classUnitGenerationTime p h_f nRep_f = generationTime p := by
  have hc_pos : 0 < (m : ℝ) * h_f := mul_pos (Nat.cast_pos.mpr hm) hh
  have hc_eq := mul_classUnitGenerationTime_eq nRep_c hc_pos hp_nonneg hp_int hap_int
  have hf_eq := mul_classUnitGenerationTime_eq nRep_f hh hp_nonneg hp_int hap_int
  exact ⟨hc_eq.trans hf_eq.symm, hf_eq⟩

/-- Mesh invariance of evolutionary entropy: on nested temporal meshes `h_c = m * h_f` (`0 < m`,
`0 < h_f`) retaining within-class entropies and displacements, both reconstructed evolutionary
entropies per unit time coincide and equal `evolutionaryEntropy τ p`. -/
theorem evolutionary_entropy_mesh_invariance {τ : ℝ} {p : ℝ → ℝ} {h_f : ℝ} {m : ℕ}
    (nRep_c nRep_f : ℕ → ℝ) (hm : 0 < m) (hh : 0 < h_f) (hτ : 0 < τ)
    (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume)
    (hplog_int : IntegrableOn (fun a ↦ p a * Real.log (τ * p a)) (Ici 0) volume)
    (hS_fine : Summable (fun k ↦ Real.negMulLog (classProb p h_f k))) :
    reconstructedEvolutionaryEntropy τ p ((m : ℝ) * h_f) nRep_c =
        reconstructedEvolutionaryEntropy τ p h_f nRep_f ∧
      reconstructedEvolutionaryEntropy τ p h_f nRep_f = evolutionaryEntropy τ p := by
  obtain ⟨hS_cf, hS_f⟩ :=
    reconstructed_entropy_mesh_invariance hm hh hτ hp_nonneg hp_int hplog_int hS_fine
  obtain ⟨hT_cf, hT_f⟩ :=
    mesh_generation_time_class_units nRep_c nRep_f hm hh hp_nonneg hp_int hap_int
  have hf_eq : reconstructedEvolutionaryEntropy τ p h_f nRep_f = evolutionaryEntropy τ p := by
    rw [reconstructedEvolutionaryEntropy_def, div_mul_div_comm, one_mul, hS_f, hT_f,
      evolutionaryEntropy_def]
  have hc_eq :
      reconstructedEvolutionaryEntropy τ p ((m : ℝ) * h_f) nRep_c = evolutionaryEntropy τ p := by
    rw [reconstructedEvolutionaryEntropy_def, div_mul_div_comm, one_mul, hS_cf, hS_f, hT_cf,
      hT_f, evolutionaryEntropy_def]
  exact ⟨hc_eq.trans hf_eq.symm, hf_eq⟩

/-- Mesh invariance of reproductive potential: when nested temporal meshes `h_c = m * h_f`
(`0 < m`, `0 < h_f`) describe the same schedule `V` with Euler–Lotka rate `r` and retain
within-class entropies and displacements, both reconstructed potentials equal the continuous
reproductive potential `reproductivePotential τ V (reproductiveDensity V r)`. -/
theorem potential_mesh_invariance {τ r : ℝ} {V : ℝ → ℝ} {h_f : ℝ} {m : ℕ}
    (nRep_c nRep_f : ℕ → ℝ) (hm : 0 < m) (hh : 0 < h_f) (hτ : 0 < τ)
    (hV_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ V a) (hr : IsEulerLotkaRate V r)
    (hT : 0 < generationTime (reproductiveDensity V r))
    (hplog_int : IntegrableOn
      (fun a ↦ reproductiveDensity V r a * Real.log (τ * reproductiveDensity V r a))
      (Ici 0) volume)
    (hS_fine : Summable (fun k ↦ Real.negMulLog (classProb (reproductiveDensity V r) h_f k))) :
    reconstructedPotential τ r (reproductiveDensity V r) ((m : ℝ) * h_f) nRep_c =
        reconstructedPotential τ r (reproductiveDensity V r) h_f nRep_f ∧
      reconstructedPotential τ r (reproductiveDensity V r) h_f nRep_f =
        reproductivePotential τ V (reproductiveDensity V r) := by
  have hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ reproductiveDensity V r a := fun a ha ↦ by
    rw [reproductiveDensity_apply]; exact mul_nonneg (Real.exp_nonneg _) (hV_nonneg a ha)
  have hp_int : IntegrableOn (reproductiveDensity V r) (Ici 0) volume := by
    simpa only [reproductiveDensity_def] using (isEulerLotkaRate_iff.mp hr).1
  obtain ⟨hH_cf, hH_f⟩ := evolutionary_entropy_mesh_invariance nRep_c nRep_f hm hh hτ
    hp_nonneg hp_int (integrableOn_mul_of_generationTime_pos hT) hplog_int hS_fine
  have hpot_sub : ∀ (h : ℝ) (nRep : ℕ → ℝ),
      reconstructedPotential τ r (reproductiveDensity V r) h nRep =
        r - reconstructedEvolutionaryEntropy τ (reproductiveDensity V r) h nRep := fun h nRep ↦ by
    rw [reconstructedPotential_def, reconstructedEvolutionaryEntropy_def, div_mul_div_comm, one_mul]
  have hΦ_eq := reproductivePotential_eq_sub hτ hV_nonneg hT hplog_int
  exact ⟨by rw [hpot_sub, hpot_sub, hH_cf], by rw [hpot_sub, hH_f, hΦ_eq]⟩

/-! ### Uniform refinement and the logarithmic correction -/

/-- Under uniform `m`-fold splitting `α_{j,s} = 1 / m` (`0 < m`) across `s ∈ Finset.range m`, the
refinement entropy of coarse class `j` equals `log m`. -/
theorem refinementEntropy_of_uniform_splitting {p : ℝ → ℝ} {h_f : ℝ} {m j : ℕ} (hm : 0 < m)
    (hunif : ∀ s ∈ Finset.range m, splittingCoeff p h_f m j s = 1 / (m : ℝ)) :
    refinementEntropy p h_f m j = Real.log (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hval : Real.negMulLog (1 / (m : ℝ)) = (1 / (m : ℝ)) * Real.log (m : ℝ) := by
    simp [Real.negMulLog]
  rw [refinementEntropy_def, Finset.sum_congr rfl fun s hs ↦ by rw [hunif s hs],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, hval, ← mul_assoc,
    mul_one_div_cancel hm0, one_mul]

/-- When every coarse class with positive probability splits uniformly (`α_{j,s} = 1 / m`),
refining a probability density on `[0, ∞)` by factor `m > 0` increases discrete class Shannon
entropy by `log m`: `S_{h_f} = S_{m * h_f} + log m`. -/
theorem classShannonEntropy_of_uniform_splitting {p : ℝ → ℝ} {h_f : ℝ} {m : ℕ}
    (hm : 0 < m) (hh : 0 < h_f) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume) (hp_one : ∫ a in Ici (0 : ℝ), p a = 1)
    (hS_sum : Summable (fun j ↦ Real.negMulLog (classProb p ((m : ℝ) * h_f) j)))
    (hunif : ∀ j, 0 < classProb p ((m : ℝ) * h_f) j →
      ∀ s ∈ Finset.range m, splittingCoeff p h_f m j s = 1 / (m : ℝ)) :
    classShannonEntropy p h_f = classShannonEntropy p ((m : ℝ) * h_f) + Real.log (m : ℝ) := by
  have hc_pos : 0 < (m : ℝ) * h_f := mul_pos (Nat.cast_pos.mpr hm) hh
  rw [entropy_mesh_refinement hm hh hp_nonneg hp_int hS_sum]
  have hterm : ∀ j : ℕ, classProb p ((m : ℝ) * h_f) j * refinementEntropy p h_f m j =
      classProb p ((m : ℝ) * h_f) j * Real.log (m : ℝ) := fun j ↦ by
    by_cases hP : classProb p ((m : ℝ) * h_f) j = 0
    · rw [hP, zero_mul, zero_mul]
    · exact congrArg (classProb p ((m : ℝ) * h_f) j * ·) (refinementEntropy_of_uniform_splitting hm
        (hunif j (lt_of_le_of_ne (classProb_nonneg hp_nonneg _ j) (Ne.symm hP))))
  rw [tsum_congr hterm, tsum_mul_right, tsum_classProb_eq_integral hc_pos hp_int, hp_one, one_mul]

/-- Under uniform `m`-fold splitting of every positive-probability coarse class, the
logarithmically corrected entropy `S_h + log h` is mesh invariant:
`S_{h_f} + log h_f = S_{m * h_f} + log (m * h_f)`. -/
theorem corrected_classShannonEntropy_invariant_of_uniform_splitting {p : ℝ → ℝ} {h_f : ℝ} {m : ℕ}
    (hm : 0 < m) (hh : 0 < h_f) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume) (hp_one : ∫ a in Ici (0 : ℝ), p a = 1)
    (hS_sum : Summable (fun j ↦ Real.negMulLog (classProb p ((m : ℝ) * h_f) j)))
    (hunif : ∀ j, 0 < classProb p ((m : ℝ) * h_f) j →
      ∀ s ∈ Finset.range m, splittingCoeff p h_f m j s = 1 / (m : ℝ)) :
    classShannonEntropy p h_f + Real.log h_f =
      classShannonEntropy p ((m : ℝ) * h_f) + Real.log ((m : ℝ) * h_f) := by
  rw [classShannonEntropy_of_uniform_splitting hm hh hp_nonneg hp_int hp_one hS_sum hunif,
    Real.log_mul (Nat.cast_ne_zero.mpr hm.ne') hh.ne']
  ring

/-- Non-vacuity witness for uniform mesh refinement: `uniformWindowDensity 0 ((m : ℝ) * h_f)` has
coarse probability `1` on `j = 0`, `0` on `j ≥ 1`, and uniform splitting `1 / m` on `j = 0`. -/
theorem splittingCoeff_uniformWindowDensity {h_f : ℝ} {m : ℕ} (hm : 0 < m) (hh : 0 < h_f) :
    classProb (uniformWindowDensity 0 ((m : ℝ) * h_f)) ((m : ℝ) * h_f) 0 = 1 ∧
      (∀ j, 0 < classProb (uniformWindowDensity 0 ((m : ℝ) * h_f)) ((m : ℝ) * h_f) j →
        ∀ s ∈ Finset.range m,
          splittingCoeff (uniformWindowDensity 0 ((m : ℝ) * h_f)) h_f m j s = 1 / (m : ℝ)) := by
  set h_c := (m : ℝ) * h_f
  have hc_pos : 0 < h_c := mul_pos (Nat.cast_pos.mpr hm) hh
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hP0 : classProb (uniformWindowDensity 0 h_c) h_c 0 = 1 := by
    rw [classProb_def]
    have hcongr : ∀ a ∈ ageClass h_c 0, uniformWindowDensity 0 h_c a = 1 / h_c := fun a ha ↦ by
      rw [mem_ageClass_iff] at ha; push_cast at ha
      have hmem : a ∈ Icc (0 : ℝ) (0 + h_c) := ⟨by linarith, by linarith⟩
      simp only [uniformWindowDensity_apply, hmem, ↓reduceIte]
    rw [setIntegral_congr_fun (measurableSet_ageClass h_c 0) hcongr, setIntegral_const,
      volume_ageClass hc_pos.le 0, smul_eq_mul, mul_one_div_cancel hc_pos.ne']
  refine ⟨hP0, fun j hj_pos s hs ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hPs : classProb (uniformWindowDensity 0 h_c) h_f s = 1 / (m : ℝ) := by
      rw [classProb_def]
      have hs_lt : (s : ℝ) + 1 ≤ (m : ℝ) :=
        by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hs)
      have hcongr : ∀ a ∈ ageClass h_f s, uniformWindowDensity 0 h_c a = 1 / h_c := fun a ha ↦ by
        rw [mem_ageClass_iff] at ha
        have hle1 : 0 ≤ (s : ℝ) * h_f := mul_nonneg (Nat.cast_nonneg s) hh.le
        have hle2 : ((s : ℝ) + 1) * h_f ≤ h_c := mul_le_mul_of_nonneg_right hs_lt hh.le
        have hmem : a ∈ Icc (0 : ℝ) (0 + h_c) := ⟨by linarith, by linarith⟩
        simp only [uniformWindowDensity_apply, hmem, ↓reduceIte]
      rw [setIntegral_congr_fun (measurableSet_ageClass h_f s) hcongr, setIntegral_const,
        volume_ageClass hh.le s, smul_eq_mul]
      dsimp only [h_c]; field_simp [hh.ne', hm0]
    rw [splittingCoeff_def, zero_mul, zero_add, hPs, hP0, div_one]
  · exfalso
    have hj_ge : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
    have h_ioo : ∫ a in Ioo ((j : ℝ) * h_c) (((j : ℝ) + 1) * h_c),
        uniformWindowDensity 0 h_c a = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦ ?_
      have hnot : a ∉ Icc (0 : ℝ) (0 + h_c) := fun ⟨_, _⟩ ↦ by nlinarith [ha.1]
      simp only [uniformWindowDensity_apply, hnot, ↓reduceIte]
    have hPj : classProb (uniformWindowDensity 0 h_c) h_c j = 0 := by
      rw [classProb_def, ageClass_def, setIntegral_congr_set Ioo_ae_eq_Ico.symm, h_ioo]
    linarith

end Papers.arxiv_2610_15466
