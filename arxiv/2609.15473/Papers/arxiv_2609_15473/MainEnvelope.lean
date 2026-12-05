module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, S. Sadigova, "The lower
   envelope of ultraspherical polynomials", arXiv:2609.15473, https://arxiv.org/abs/2609.15473.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_15473/README.md.
-/

public import Papers.arxiv_2609_15473.AuxiliaryPlateau
public import Papers.arxiv_2609_15473.InitialCellsAndMoments
public import Papers.arxiv_2609_15473.SpectralAngleBound

/-!
# Pointwise Lower Envelope of Ultraspherical Polynomials and Minimising Degrees

Completes the main lower envelope theorem and minimiser characterization (Sections 1, 4, 5,
and 6) of K. Castillo and S. Sadigova, *"The lower envelope of ultraspherical polynomials"*
(`arXiv:2609.15473`), proved under standard Lean axioms:

* Higher-interval envelope comparison `main_envelope_ge_three` and strict form
  `main_envelope_ge_three_strict` for `3 ≤ k`, combining the spectral angle bound with the
  auxiliary plateau estimates and positive connection formula.
* Full pointwise lower envelope `main_envelope_le`, `main_envelope`, and `main_envelope_eq_sInf`
  for all `1 ≤ k` and `0 ≤ α`, together with the endpoint tie identities `U_pred_eq_at_xi`,
  `U_eq_succ_at_xi`, and `main_envelope_endpoints`.
* Least-minimiser monotonicity `least_minimiser_antitone`, uniqueness
  `existsUnique_least_minimiser`, and neighbouring Jacobi sign conditions `minimiser_Q_signs`.
* Complete classification of minimising degrees for positive parameters `0 < α`:
  `positive_minimisers_strict_interior`, `positive_minimisers_breakpoint`,
  `positive_minimisers_iff`, `positive_minimisers_antitone`, and `positive_minimisers`.

## Main declarations

* `Papers.arxiv_2609_15473.main_envelope_ge_three`,
  `Papers.arxiv_2609_15473.main_envelope_ge_three_strict`: lower envelope on `[xi α (k - 1),
  xi α k]` for `3 ≤ k`.
* `Papers.arxiv_2609_15473.main_envelope_le`, `Papers.arxiv_2609_15473.main_envelope`,
  `Papers.arxiv_2609_15473.main_envelope_eq_sInf`: full lower envelope for all `1 ≤ k`.
* `Papers.arxiv_2609_15473.U_pred_eq_at_xi`, `Papers.arxiv_2609_15473.U_eq_succ_at_xi`,
  `Papers.arxiv_2609_15473.main_envelope_endpoints`: endpoint ties and boundary evaluations.
* `Papers.arxiv_2609_15473.least_minimiser_antitone`,
  `Papers.arxiv_2609_15473.existsUnique_least_minimiser`,
  `Papers.arxiv_2609_15473.minimiser_Q_signs`: least-minimiser descent and sign conditions.
* `Papers.arxiv_2609_15473.positive_minimisers_strict_interior`,
  `Papers.arxiv_2609_15473.positive_minimisers_breakpoint`,
  `Papers.arxiv_2609_15473.positive_minimisers_iff`,
  `Papers.arxiv_2609_15473.positive_minimisers_antitone`,
  `Papers.arxiv_2609_15473.positive_minimisers`: uniqueness and descent for `0 < α`.

## Source correspondence

* `OliveiraQuestion2.tex`:
  - Section 4: `main_envelope_ge_three`,
    `main_envelope_ge_three_strict`.
  - Sections 1 & 5: `main_envelope_le`,
    `main_envelope`, `main_envelope_eq_sInf`, `U_pred_eq_at_xi`, `U_eq_succ_at_xi`,
    `main_envelope_endpoints`.
  - Section 6: `least_minimiser_antitone`,
    `existsUnique_least_minimiser`, `minimiser_Q_signs`, `positive_minimisers_strict_interior`,
    `positive_minimisers_breakpoint`, `positive_minimisers_iff`,
    `positive_minimisers_antitone`, `positive_minimisers`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_15473

section HigherIntervals

private lemma angle_bounds_of_ge_three {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 3 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (xi α (k - 1)) (xi α k)) :
    Real.cos (Real.arccos x) = x ∧
      0 < Real.arccos x ∧
      Real.arccos x ≤ min (Real.pi / 2) (4 * Real.pi * (α + 1 / 2) / (k : ℝ)) ∧
      Real.arccos x ≤ min (Real.pi / 2) (4 * Real.pi * (α + 1 / 2) / ((k : ℝ) + 1)) := by
  have hxi_eq : xi α (k - 1) = Polynomial.jacobiLargestZero (α + 1) α (k - 1) := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, k - 1 = m + 1 := ⟨k - 2, by omega⟩
    rw [hm, xi_succ]
  obtain ⟨hpos_zero, _⟩ := largest_zero_pos hα hk
  rw [← hxi_eq] at hpos_zero
  have hx_pos : 0 < x := lt_of_lt_of_le hpos_zero hx.1
  have hx_lt_one : x < 1 := lt_of_le_of_lt hx.2 (xi_lt_one hα k)
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos (by linarith) hx_lt_one.le
  have hθ0 : 0 < Real.arccos x := Real.arccos_pos.mpr hx_lt_one
  have harccos_le : Real.arccos x ≤ Real.arccos (xi α (k - 1)) := Real.arccos_le_arccos hx.1
  have hmem := largest_zero_angle_mem_Ioo hα hk
  have hle := largest_zero_angle_le hα hk
  rw [← hxi_eq] at hmem hle
  have hpi : Real.arccos x ≤ Real.pi / 2 := harccos_le.trans hmem.2.le
  have hdiv_k1 : Real.arccos x ≤ 4 * Real.pi * (α + 1 / 2) / ((k : ℝ) + 1) :=
    harccos_le.trans hle
  have hdiv_mono :
      4 * Real.pi * (α + 1 / 2) / ((k : ℝ) + 1) ≤ 4 * Real.pi * (α + 1 / 2) / (k : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  exact ⟨hcos, hθ0, le_min hpi (hdiv_k1.trans hdiv_mono), le_min hpi hdiv_k1⟩

/-- Pointwise lower envelope on `[xi α (k - 1), xi α k]` for `3 ≤ k` and `0 ≤ α`. -/
theorem main_envelope_ge_three {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 3 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (xi α (k - 1)) (xi α k)) (n : ℕ) :
    U α k x ≤ U α n x := by
  rcases le_or_gt n k with hnk | hkn
  · exact U_antitone_on_cell hα (by omega : 1 ≤ k) hx
      (Set.mem_Iic.mpr hnk) (Set.mem_Iic.mpr le_rfl) hnk
  · obtain ⟨hcos, hθ0, hθk, hθk1⟩ := angle_bounds_of_ge_three hα hk hx
    have hlam : (1 : ℝ) / 2 ≤ α + 1 / 2 := by linarith
    have hW1 : auxW (k : ℝ) (α + 1 / 2) ((n : ℤ) - (k : ℤ)) x ≤ 1 := by
      rw [← hcos]
      exact auxiliary_upper_bound hlam (by positivity) hθ0.le hθk (by omega)
    have hW2 : auxW ((k : ℝ) + 1) (α + 1 / 2) ((n : ℤ) - (k : ℤ) - 1) x ≤ 1 := by
      rw [← hcos]
      exact auxiliary_upper_bound hlam (by positivity) hθ0.le hθk1 (by omega)
    exact U_ge_of_auxW_le_one hα (by omega : 1 ≤ k) hkn.le hx hW1 hW2

/-- Strict pointwise lower envelope on `[xi α (k - 1), xi α k]` for `3 ≤ k` and `0 < α`
away from the self-index `k` and endpoint ties `(k - 1, xi α (k - 1))` and `(k + 1, xi α k)`. -/
theorem main_envelope_ge_three_strict {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 3 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (xi α (k - 1)) (xi α k)) {n : ℕ} (hne_self : n ≠ k)
    (hne_pred : ¬ (n = k - 1 ∧ x = xi α (k - 1)))
    (hne_succ : ¬ (n = k + 1 ∧ x = xi α k)) :
    U α k x < U α n x := by
  rcases lt_trichotomy n k with hnk | rfl | hkn
  · rcases eq_or_lt_of_le hx.1 with hxeq | hxgt
    · have hn_le : n ≤ k - 2 := by
        by_contra hlt
        exact hne_pred ⟨by omega, hxeq.symm⟩
      have hk1 : 1 ≤ k - 1 := by omega
      have hlt_xi : xi α (k - 1 - 1) < xi α (k - 1) :=
        strictMono_xi hα.le (by omega : k - 1 - 1 < k - 1)
      have hx' : x ∈ Set.Icc (xi α (k - 1 - 1)) (xi α (k - 1)) := by
        rw [← hxeq]
        exact ⟨hlt_xi.le, le_rfl⟩
      have hgt' : xi α (k - 1 - 1) < x := by
        rw [← hxeq]
        exact hlt_xi
      have hstrict := U_strictAnti_on_cell hα.le hk1 hx' hgt'
        (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr le_rfl) (by omega : n < k - 1)
      have hle := U_antitone_on_cell hα.le (by omega : 1 ≤ k) hx
        (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr le_rfl) (by omega : k - 1 ≤ k)
      exact lt_of_le_of_lt hle hstrict
    · exact U_strictAnti_on_cell hα.le (by omega : 1 ≤ k) hx hxgt
        (Set.mem_Iic.mpr hnk.le) (Set.mem_Iic.mpr le_rfl) hnk
  · exact absurd rfl hne_self
  · rcases eq_or_lt_of_le (by omega : k + 1 ≤ n) with rfl | hkn2
    · have hxlt : x < xi α k := by
        by_contra hge
        exact hne_succ ⟨rfl, le_antisymm hx.2 (le_of_not_gt hge)⟩
      exact U_lt_succ_on_cell hα.le (by omega : 1 ≤ k) hx hxlt
    · obtain ⟨hcos, hθ0, hθk, hθk1⟩ := angle_bounds_of_ge_three hα.le hk hx
      have hlam : (1 : ℝ) / 2 < α + 1 / 2 := by linarith
      have hW1 : auxW (k : ℝ) (α + 1 / 2) ((n : ℤ) - (k : ℤ)) x < 1 := by
        rw [← hcos]
        exact auxiliary_strict_upper_bound hlam (by positivity) hθ0 hθk (by omega)
      have hW2 : auxW ((k : ℝ) + 1) (α + 1 / 2) ((n : ℤ) - (k : ℤ) - 1) x < 1 := by
        rw [← hcos]
        exact auxiliary_strict_upper_bound hlam (by positivity) hθ0 hθk1 (by omega)
      exact U_lt_of_auxW_lt_one hα.le (by omega : 1 ≤ k) hkn2 hx hW1 hW2

end HigherIntervals

section FullLowerEnvelope

/-- Pointwise lower envelope inequality: for `0 ≤ α`, `1 ≤ k`, and
`x ∈ [xi α (k - 1), xi α k]`, `U α k x ≤ U α n x` for every `n : ℕ`. -/
theorem main_envelope_le {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (xi α (k - 1)) (xi α k)) (n : ℕ) :
    U α k x ≤ U α n x := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [Nat.sub_self, xi_zero] at hx
    rw [U_one hα]
    rcases lt_or_ge n 7 with hn7 | hn7
    · exact first_cell hα (by omega) hx.1 hx.2
    · exact large_initial_degrees_first hα hn7 hx.1 hx.2
  · rcases eq_or_lt_of_le (by omega : 2 ≤ k) with rfl | hk3
    · rw [show 2 - 1 = 1 by rfl] at hx
      rcases lt_or_ge n 7 with hn7 | hn7
      · exact second_cell hα (by omega) hx.1 hx.2
      · exact large_initial_degrees_second hα hn7 hx.1 hx.2
    · exact main_envelope_ge_three hα hk3 hx n

/-- Pointwise lower envelope characterization: for `0 ≤ α`, `1 ≤ k`, and
`x ∈ [xi α (k - 1), xi α k]`, `U α k x` is the least element of `{U α n x | n : ℕ}`. -/
theorem main_envelope {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (xi α (k - 1)) (xi α k)) :
    IsLeast (Set.range (fun n : ℕ ↦ U α n x)) (U α k x) :=
  ⟨⟨k, rfl⟩, by rintro y ⟨n, rfl⟩; exact main_envelope_le hα hk hx n⟩

/-- Infimum form of the pointwise lower envelope: for `0 ≤ α`, `1 ≤ k`, and
`x ∈ [xi α (k - 1), xi α k]`, `U α k x = sInf (Set.range (fun n : ℕ ↦ U α n x))`. -/
theorem main_envelope_eq_sInf {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (xi α (k - 1)) (xi α k)) :
    U α k x = sInf (Set.range (fun n : ℕ ↦ U α n x)) :=
  (main_envelope hα hk hx).csInf_eq.symm

/-- Right-endpoint tie at `xi α k` for `1 ≤ k` and `0 ≤ α`:
`U α k (xi α k) = U α (k + 1) (xi α k)`. -/
theorem U_eq_succ_at_xi {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 1 ≤ k) :
    U α k (xi α k) = U α (k + 1) (xi α k) := by
  have hdiff := contiguous_difference hα k (xi α k)
  rw [eval_Q_xi hα hk, mul_zero] at hdiff
  have hsub : U α k (xi α k) - U α (k + 1) (xi α k) = 0 :=
    (mul_eq_zero.mp hdiff.symm).resolve_left (by linarith)
  linarith

/-- Left-endpoint tie at `xi α (k - 1)` for `2 ≤ k` and `0 ≤ α`:
`U α (k - 1) (xi α (k - 1)) = U α k (xi α (k - 1))`. -/
theorem U_pred_eq_at_xi {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 2 ≤ k) :
    U α (k - 1) (xi α (k - 1)) = U α k (xi α (k - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact U_eq_succ_at_xi hα (by omega : 1 ≤ m)

/-- Summary of breakpoint ties and interval-endpoint evaluations for `0 ≤ α`. -/
theorem main_envelope_endpoints {α : ℝ} (hα : 0 ≤ α) :
    (∀ {k : ℕ}, 2 ≤ k → U α (k - 1) (xi α (k - 1)) = U α k (xi α (k - 1))) ∧
    (∀ {k : ℕ}, 1 ≤ k → U α k (xi α k) = U α (k + 1) (xi α k)) ∧
    (∀ n : ℕ, U α n (-1) = (-1 : ℝ) ^ n) ∧
    (∀ n : ℕ, U α n 1 = 1) :=
  ⟨fun hk ↦ U_pred_eq_at_xi hα hk, fun hk ↦ U_eq_succ_at_xi hα hk,
    U_eval_neg_one hα, U_eval_one hα⟩

end FullLowerEnvelope

section MinimisingIndices

private lemma main_envelope_strict_of_pos {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx_gt : -1 < x) (hx : x ∈ Set.Icc (xi α (k - 1)) (xi α k)) {n : ℕ} (hne_self : n ≠ k)
    (hne_pred : ¬ (n = k - 1 ∧ x = xi α (k - 1)))
    (hne_succ : ¬ (n = k + 1 ∧ x = xi α k)) :
    U α k x < U α n x := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [Nat.sub_self] at hx hne_pred
    rw [U_one hα.le]
    rcases lt_or_ge n 7 with hn7 | hn7
    · exact first_cell_strict_of_pos hα (by omega) hne_self hx_gt hx.2 hne_succ
    · exact large_initial_degrees_first_strict hα.le hn7 hx_gt hx.2
  · rcases eq_or_lt_of_le (by omega : 2 ≤ k) with rfl | hk3
    · rw [show 2 - 1 = 1 by rfl] at hx hne_pred
      rw [show 2 + 1 = 3 by rfl] at hne_succ
      rcases lt_or_ge n 7 with hn7 | hn7
      · exact second_cell_strict_of_pos hα (by omega) hne_self hx.1 hx.2 hne_pred hne_succ
      · exact large_initial_degrees_second_strict hα.le hn7 hx.1 hx.2
    · exact main_envelope_ge_three_strict hα hk3 hx hne_self hne_pred hne_succ

/-- Monotonicity up to the least minimising degree: for `0 ≤ α` and `x ∈ (-1, 1)`, if `k` is
the least index attaining `min_{n : ℕ} U α n x`, then `n ↦ U α n x` is non-increasing on
`{0, ..., k}`. -/
theorem least_minimiser_antitone {α x : ℝ} (hα : 0 ≤ α) (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    {k : ℕ} (hk : IsLeast {n : ℕ | ∀ m : ℕ, U α n x ≤ U α m x} k) :
    AntitoneOn (fun n : ℕ ↦ U α n x) (Set.Iic k) := by
  obtain ⟨j, hj1, hjx⟩ := exists_cell_of_mem_Ico hα ⟨hx.1.le, hx.2⟩
  have hkj : k ≤ j := hk.2 (main_envelope_le hα hj1 hjx)
  exact (U_antitone_on_cell hα hj1 hjx).mono (Set.Iic_subset_Iic.mpr hkj)

/-- Existence and uniqueness of the least minimising degree for `0 ≤ α` and `x ∈ (-1, 1)`. -/
theorem existsUnique_least_minimiser {α x : ℝ} (hα : 0 ≤ α) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃! k : ℕ, IsLeast {n : ℕ | ∀ m : ℕ, U α n x ≤ U α m x} k := by
  classical
  obtain ⟨j, hj1, hjx⟩ := exists_cell_of_mem_Ico hα ⟨hx.1.le, hx.2⟩
  have hex : ∃ n : ℕ, ∀ m : ℕ, U α n x ≤ U α m x := ⟨j, main_envelope_le hα hj1 hjx⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun m hm ↦ Nat.find_min' hex hm⟩, ?_⟩
  rintro k ⟨hk1, hk2⟩
  exact le_antisymm (hk2 (Nat.find_spec hex)) (Nat.find_min' hex hk1)

/-- Sign condition on neighbouring Jacobi polynomials at any minimising degree `1 ≤ k` for
`0 ≤ α` and `x ∈ (-1, 1)`: `0 ≤ Q α (k - 1) x` and `Q α k x ≤ 0`. -/
theorem minimiser_Q_signs {α x : ℝ} (hα : 0 ≤ α) (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : ∀ n : ℕ, U α k x ≤ U α n x) :
    0 ≤ Q α (k - 1) x ∧ Q α k x ≤ 0 := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hα1 : 0 < α + 1 := by linarith
  refine ⟨?_, ?_⟩
  · have hdiff := contiguous_difference hα (k - 1) x
    rw [show k - 1 + 1 = k by omega] at hdiff
    have hcoef : 0 < ((k - 1 : ℕ) + α + 1) * (1 - x) :=
      mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) (k - 1)]) h1x
    have hrhs : 0 ≤ (α + 1) * (U α (k - 1) x - U α k x) :=
      mul_nonneg hα1.le (sub_nonneg.mpr (hk (k - 1)))
    rw [← hdiff] at hrhs
    exact nonneg_of_mul_nonneg_right hrhs hcoef
  · have hdiff := contiguous_difference hα k x
    have hcoef : 0 < (k + α + 1) * (1 - x) :=
      mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) h1x
    have hrhs : (α + 1) * (U α k x - U α (k + 1) x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα1.le (sub_nonpos.mpr (hk (k + 1)))
    rw [← hdiff] at hrhs
    exact nonpos_of_mul_nonpos_right hrhs hcoef

/-- Unique minimiser in the open cell `(xi α (k - 1), xi α k)` for `0 < α` and `1 ≤ k`. -/
theorem positive_minimisers_strict_interior {α x : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k)
    (hx : x ∈ Set.Ioo (xi α (k - 1)) (xi α k)) (n : ℕ) :
    (∀ m : ℕ, U α n x ≤ U α m x) ↔ n = k := by
  have hxc : x ∈ Set.Icc (xi α (k - 1)) (xi α k) := ⟨hx.1.le, hx.2.le⟩
  refine ⟨fun hn_min ↦ ?_, fun hnk ↦ hnk ▸ main_envelope_le hα.le hk hxc⟩
  by_contra hne_self
  have hx_gt : -1 < x := lt_of_le_of_lt (neg_one_le_xi hα.le (k - 1)) hx.1
  have hstrict := main_envelope_strict_of_pos hα hk hx_gt hxc hne_self
    (fun h ↦ hx.1.ne' h.2) (fun h ↦ hx.2.ne h.2)
  linarith [hn_min k]

/-- Exact two-degree tie at the breakpoint `xi α k` for `0 < α` and `1 ≤ k`:
`U α n (xi α k)` attains the global minimum if and only if `n = k ∨ n = k + 1`. -/
theorem positive_minimisers_breakpoint {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (∀ m : ℕ, U α n (xi α k) ≤ U α m (xi α k)) ↔ n = k ∨ n = k + 1 := by
  have hlt_xi : xi α (k - 1) < xi α k := strictMono_xi hα.le (by omega : k - 1 < k)
  have hxc : xi α k ∈ Set.Icc (xi α (k - 1)) (xi α k) := ⟨hlt_xi.le, le_rfl⟩
  refine ⟨fun hn_min ↦ ?_, fun hmem ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have hx_gt : -1 < xi α k := (xi_mem_Ioo_of_pos hα.le hk).1
    have hstrict := main_envelope_strict_of_pos hα hk hx_gt hxc hnot.1
      (fun h ↦ hlt_xi.ne' h.2) (fun h ↦ hnot.2 h.1)
    linarith [hn_min k]
  · rcases hmem with rfl | rfl
    · exact main_envelope_le hα.le hk hxc
    · rw [← U_eq_succ_at_xi hα.le hk]
      exact main_envelope_le hα.le hk hxc

/-- Necessary and sufficient interval characterization of minimising degrees `1 ≤ k` for
`0 < α` and `x ∈ (-1, 1)`. -/
theorem positive_minimisers_iff {α x : ℝ} (hα : 0 < α) (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    (∀ n : ℕ, U α k x ≤ U α n x) ↔ x ∈ Set.Icc (xi α (k - 1)) (xi α k) := by
  refine ⟨fun hk_min ↦ ?_, fun hxc ↦ main_envelope_le hα.le hk hxc⟩
  obtain ⟨j, hj1, hjx⟩ := exists_cell_of_mem_Ico hα.le ⟨hx.1.le, hx.2⟩
  rcases eq_or_lt_of_le hjx.2 with hxj | hxj
  · have hmem : k = j ∨ k = j + 1 :=
      (positive_minimisers_breakpoint hα hj1 k).mp (by simpa [hxj] using hk_min)
    rcases hmem with rfl | rfl
    · exact hjx
    · rw [hxj, Nat.add_sub_cancel]
      exact ⟨le_rfl, (strictMono_xi hα.le (Nat.lt_succ_self j)).le⟩
  · rcases eq_or_lt_of_le hjx.1 with hxj1 | hxj1
    · have hj2 : 2 ≤ j := by
        by_contra hj_lt
        have hj_eq1 : j = 1 := by omega
        rw [hj_eq1, Nat.sub_self, xi_zero] at hxj1
        linarith [hx.1]
      have hmem : k = j - 1 ∨ k = j := by
        have hbp := (positive_minimisers_breakpoint hα (by omega : 1 ≤ j - 1) k).mp
          (by simpa [← hxj1] using hk_min)
        rwa [show j - 1 + 1 = j by omega] at hbp
      rcases hmem with rfl | rfl
      · rw [← hxj1]
        exact ⟨(strictMono_xi hα.le (by omega : j - 1 - 1 < j - 1)).le, le_rfl⟩
      · exact hjx
    · have hkj : k = j := (positive_minimisers_strict_interior hα hj1 ⟨hxj1, hxj⟩ k).mp hk_min
      rwa [hkj]

/-- Monotonicity up to any minimising degree for `0 < α` and `x ∈ (-1, 1)`. -/
theorem positive_minimisers_antitone {α x : ℝ} (hα : 0 < α) (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    {k : ℕ} (hk : ∀ n : ℕ, U α k x ≤ U α n x) :
    AntitoneOn (fun n : ℕ ↦ U α n x) (Set.Iic k) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk1
  · intro i hi j hj hij
    change i ≤ 0 at hi
    change j ≤ 0 at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    rw [hi0, hj0]
  · exact U_antitone_on_cell hα.le hk1 ((positive_minimisers_iff hα hx hk1).mp hk)

/-- Complete characterization of minimising degrees and initial descent for `0 < α` and
`x ∈ (-1, 1)`. -/
theorem positive_minimisers {α x : ℝ} (hα : 0 < α) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (∀ {k : ℕ}, 1 ≤ k →
      ((∀ n : ℕ, U α k x ≤ U α n x) ↔ x ∈ Set.Icc (xi α (k - 1)) (xi α k))) ∧
    (∀ {k : ℕ}, 1 ≤ k → x ∈ Set.Ioo (xi α (k - 1)) (xi α k) →
      ∀ n : ℕ, (∀ m : ℕ, U α n x ≤ U α m x) ↔ n = k) ∧
    (∀ {k : ℕ}, 1 ≤ k → x = xi α k →
      ∀ n : ℕ, (∀ m : ℕ, U α n x ≤ U α m x) ↔ n = k ∨ n = k + 1) ∧
    (∀ {k : ℕ}, (∀ n : ℕ, U α k x ≤ U α n x) →
      AntitoneOn (fun n : ℕ ↦ U α n x) (Set.Iic k)) :=
  ⟨fun hk ↦ positive_minimisers_iff hα hx hk,
    fun hk hxk n ↦ positive_minimisers_strict_interior hα hk hxk n,
    fun hk hxk n ↦ by subst hxk; exact positive_minimisers_breakpoint hα hk n,
    fun hk ↦ positive_minimisers_antitone hα hx hk⟩

end MinimisingIndices

section BenchmarkVerification

/-- Concrete non-vacuity sanity check verifying the lower envelope infimum, unique interior
minimiser, and two-degree breakpoint tie at `α = 1`. -/
theorem benchmark_main_envelope :
    U 1 1 (-1 / 2) = sInf (Set.range (fun n : ℕ ↦ U 1 n (-1 / 2))) ∧
      (∀ n : ℕ, (∀ m : ℕ, U 1 n (-1 / 2) ≤ U 1 m (-1 / 2)) ↔ n = 1) ∧
      (∀ n : ℕ, (∀ m : ℕ, U 1 n (xi 1 3) ≤ U 1 m (xi 1 3)) ↔ n = 3 ∨ n = 4) := by
  have hα : (0 : ℝ) < 1 := zero_lt_one
  have hx_ioo : (-1 / 2 : ℝ) ∈ Set.Ioo (xi 1 (1 - 1)) (xi 1 1) := by
    rw [Nat.sub_self, xi_zero, xi_one hα.le]
    norm_num
  have hx_icc : (-1 / 2 : ℝ) ∈ Set.Icc (xi 1 (1 - 1)) (xi 1 1) :=
    ⟨hx_ioo.1.le, hx_ioo.2.le⟩
  have hpos := positive_minimisers hα (by norm_num : (-1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)
  have hpos3 := positive_minimisers hα (xi_mem_Ioo_of_pos hα.le (by omega : 1 ≤ 3))
  exact ⟨main_envelope_eq_sInf hα.le le_rfl hx_icc, hpos.2.1 le_rfl hx_ioo,
    hpos3.2.2.1 (by omega : 1 ≤ 3) rfl⟩

end BenchmarkVerification

end Papers.arxiv_2609_15473
