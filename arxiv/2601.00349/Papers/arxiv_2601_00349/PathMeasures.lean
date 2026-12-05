module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James Tian, "Random Frame Decompositions from Weighted Residual Flows", arXiv:2601.00349
(2026-01-01), https://arxiv.org/abs/2601.00349. Original paper copyright (c) 2026 James Tian,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2601_00349.EnergyTree

import PaperLib.Analysis.InnerProductSpace.DouglasFactorization

/-!
# Energy-Biased WR Path Measures, Splitting, and Binary Complementarity

This module constructs the energy-biased weighted residual (WR) path measure `ν_x` on infinite
word space `ℕ → Fin m`, characterizes dead nodes via common kernels, establishes evolving range
inclusion via Douglas factorization, and develops the splitting and binary residual path measure
`μ_x` with conjugate transition identities:

1. **Energy coefficients and transition probabilities**:
   `Papers.arxiv_2601_00349.wrEnergyCoeff`, `Papers.arxiv_2601_00349.wrEnergyTotal`,
   `Papers.arxiv_2601_00349.IsEnergyAlive`, and `Papers.arxiv_2601_00349.wrEnergyProb` normalize
   dissipated energies `re ⟪x, D_{wj} x⟫` at alive nodes and fall back to a reference probability
   vector `q` at dead nodes.
2. **Energy-biased WR path measure**: `Papers.arxiv_2601_00349.wrEnergyMeasure` constructs `ν_x`
   via `ProbabilityTheory.treePathMeasure`, establishes its cylinder mass formula, Borel/product
   uniqueness, and finite-horizon dead-node event decomposition
   (`Papers.arxiv_2601_00349.thm_c_4_wr_path_measure`).
3. **Dead-node characterization**:
   `Papers.arxiv_2601_00349.wrEnergyTotal_eq_zero_iff_forall_proj_posSqrt_eq_zero` and
   `Papers.arxiv_2601_00349.wrEnergyTotal_eq_zero_iff_mem_iInf_ker` show that a node `w` is
   `x`-dead if and only if `R_w^{1/2} x` lies in `⋂ j, ker (P j)`.
4. **Splitting and binary complementarity**:
   `Papers.arxiv_2601_00349.wrResidual_posSqrt_range_le` proves
   `ran (R_w^{1/2}) ≤ ran (R₀^{1/2})` via Douglas's range-inclusion theorem,
   `Papers.arxiv_2601_00349.IsSplittingOnSupport` propagates `∑ j, P j = 1` to all evolving
   supports and implies `HasLeakage R₀ P 1`, and in the binary case `m = 2` the conjugate residual
   path measure `Papers.arxiv_2601_00349.wrResidualMeasure` satisfies
   `μ_x([w]) = re ⟪x, R_w x⟫ / re ⟪x, R₀ x⟫` and `p_x(0 | w) = μ_x([w1]) / μ_x([w])`, illustrated
   on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2601_00349.wrEnergyCoeff`, `Papers.arxiv_2601_00349.wrEnergyCoeff_def`,
  `Papers.arxiv_2601_00349.wrEnergyCoeff_eq_norm_sq`,
  `Papers.arxiv_2601_00349.wrEnergyCoeff_nonneg`,
  `Papers.arxiv_2601_00349.wrEnergyTotal`, `Papers.arxiv_2601_00349.wrEnergyTotal_def`,
  `Papers.arxiv_2601_00349.wrEnergyTotal_eq_sum_norm_sq`,
  `Papers.arxiv_2601_00349.wrEnergyTotal_nonneg`,
  `Papers.arxiv_2601_00349.IsEnergyAlive`, `Papers.arxiv_2601_00349.isEnergyAlive_def`,
  `Papers.arxiv_2601_00349.isEnergyAlive_iff`,
  `Papers.arxiv_2601_00349.wrEnergyTotal_eq_zero_iff_not_isEnergyAlive`.
* `Papers.arxiv_2601_00349.wrEnergyProb`, `Papers.arxiv_2601_00349.wrEnergyProb_def`,
  `Papers.arxiv_2601_00349.wrEnergyProb_nonneg`,
  `Papers.arxiv_2601_00349.sum_wrEnergyProb_eq_one`,
  `Papers.arxiv_2601_00349.wrEnergyProb_of_alive`,
  `Papers.arxiv_2601_00349.wrEnergyProb_of_dead`,
  `Papers.arxiv_2601_00349.wrEnergyProb_of_wrEnergyTotal_eq_zero`.
* `Papers.arxiv_2601_00349.wrEnergyMeasure`, `Papers.arxiv_2601_00349.wrEnergyMeasure_def`,
  `Papers.arxiv_2601_00349.instIsProbabilityMeasure_wrEnergyMeasure`,
  `Papers.arxiv_2601_00349.wrEnergyMeasure_wordCylinder`,
  `Papers.arxiv_2601_00349.wrEnergyMeasure_real_wordCylinder`,
  `Papers.arxiv_2601_00349.eq_wrEnergyMeasure_of_forall_wordCylinder`,
  `Papers.arxiv_2601_00349.eq_wrEnergyMeasure_of_borel_forall_wordCylinder`,
  `Papers.arxiv_2601_00349.wrEnergyMeasure_deadEvent_eq_sum`,
  `Papers.arxiv_2601_00349.wrEnergyMeasure_real_deadEvent_eq_sum`,
  `Papers.arxiv_2601_00349.thm_c_4_wr_path_measure`.
* `Papers.arxiv_2601_00349.wrEnergyTotal_eq_zero_iff_forall_proj_posSqrt_eq_zero`,
  `Papers.arxiv_2601_00349.wrEnergyTotal_eq_zero_iff_mem_iInf_ker`.
* `Papers.arxiv_2601_00349.wrResidual_posSqrt_range_le`,
  `Papers.arxiv_2601_00349.IsSplittingOnSupport`,
  `Papers.arxiv_2601_00349.isSplittingOnSupport_def`,
  `Papers.arxiv_2601_00349.isSplittingOnSupport_iff`,
  `Papers.arxiv_2601_00349.IsSplittingOnSupport.sum_proj_apply_eq_self_of_mem_residualSupport`,
  `Papers.arxiv_2601_00349.IsSplittingOnSupport.wrResidual_eq_sum_wrDissipated`,
  `Papers.arxiv_2601_00349.IsSplittingOnSupport.re_inner_wrResidual_eq_wrEnergyTotal`,
  `Papers.arxiv_2601_00349.IsSplittingOnSupport.isEnergyAlive_iff_pos_re_inner`,
  `Papers.arxiv_2601_00349.IsSplittingOnSupport.wrEnergyProb_eq_div_re_inner`,
  `Papers.arxiv_2601_00349.IsSplittingOnSupport.hasLeakage_one`.
* `Papers.arxiv_2601_00349.IsSplittingOnSupport.wrResidual_append_zero_eq_wrDissipated_one`,
  `Papers.arxiv_2601_00349.IsSplittingOnSupport.wrResidual_append_one_eq_wrDissipated_zero`,
  `Papers.arxiv_2601_00349.IsSplittingOnSupport.re_inner_wrResidual_binary_add`,
  `Papers.arxiv_2601_00349.wrResidualProb`, `Papers.arxiv_2601_00349.wrResidualProb_def`,
  `Papers.arxiv_2601_00349.wrResidualProb_nonneg`,
  `Papers.arxiv_2601_00349.sum_wrResidualProb_eq_one`,
  `Papers.arxiv_2601_00349.wrResidualMeasure`,
  `Papers.arxiv_2601_00349.wrResidualMeasure_def`,
  `Papers.arxiv_2601_00349.instIsProbabilityMeasure_wrResidualMeasure`,
  `Papers.arxiv_2601_00349.wordWeight_wrResidualProb`,
  `Papers.arxiv_2601_00349.wrResidualMeasure_wordCylinder`,
  `Papers.arxiv_2601_00349.wrResidualMeasure_real_wordCylinder`,
  `Papers.arxiv_2601_00349.wrEnergyProb_zero_eq_wrResidualMeasure_div`,
  `Papers.arxiv_2601_00349.wrEnergyProb_one_eq_wrResidualMeasure_div`,
  `Papers.arxiv_2601_00349.exists_wrPathMeasures_witness`.

## Source correspondence

Corresponds to `wr-frame.tex` (`arXiv:2601.00349`), Section 3:
* Lines 434--476: `wrEnergyCoeff`, `wrEnergyTotal`, `IsEnergyAlive`, `wrEnergyProb`, and their
  nonnegativity and normalization properties.
*  (lines 484--516): `wrEnergyMeasure`,
  `instIsProbabilityMeasure_wrEnergyMeasure`, `wrEnergyMeasure_wordCylinder`,
  `wrEnergyMeasure_real_wordCylinder`, `eq_wrEnergyMeasure_of_forall_wordCylinder`,
  `eq_wrEnergyMeasure_of_borel_forall_wordCylinder`, `wrEnergyMeasure_deadEvent_eq_sum`,
  `wrEnergyMeasure_real_deadEvent_eq_sum`, `thm_c_4_wr_path_measure`.
* Lines 527--550 (dead-node kernel remark):
  `wrEnergyTotal_eq_zero_iff_forall_proj_posSqrt_eq_zero`,
  `wrEnergyTotal_eq_zero_iff_mem_iInf_ker`.
*  (`\eqref{eq:c-1}`, `\eqref{eq:c-3}`, lines 553--631):
  `wrResidual_posSqrt_range_le`, `IsSplittingOnSupport`,
  `IsSplittingOnSupport.sum_proj_apply_eq_self_of_mem_residualSupport`,
  `IsSplittingOnSupport.wrResidual_eq_sum_wrDissipated`,
  `IsSplittingOnSupport.re_inner_wrResidual_eq_wrEnergyTotal`,
  `IsSplittingOnSupport.wrEnergyProb_eq_div_re_inner`,
  `IsSplittingOnSupport.hasLeakage_one`,
  `IsSplittingOnSupport.wrResidual_append_zero_eq_wrDissipated_one`,
  `IsSplittingOnSupport.wrResidual_append_one_eq_wrDissipated_zero`,
  `IsSplittingOnSupport.re_inner_wrResidual_binary_add`, `wrResidualProb`, `wrResidualMeasure`,
  `wrResidualMeasure_wordCylinder`, `wrResidualMeasure_real_wordCylinder`,
  `wrEnergyProb_zero_eq_wrResidualMeasure_div`, `wrEnergyProb_one_eq_wrResidualMeasure_div`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_00349

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace InnerProduct

section Helpers

private lemma re_inner_right_nonneg_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {A : E →L[ℂ] E} (hA : 0 ≤ A) (x : E) :
    0 ≤ RCLike.re ⟪x, A x⟫_ℂ :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).re_inner_nonneg_right x

private lemma re_inner_right_le_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {A B : E →L[ℂ] E} (h : A ≤ B) (x : E) :
    RCLike.re ⟪x, A x⟫_ℂ ≤ RCLike.re ⟪x, B x⟫_ℂ := by
  have hpos := re_inner_right_nonneg_of_nonneg (sub_nonneg.mpr h) x
  simp only [sub_apply, inner_sub_right, map_sub, sub_nonneg] at hpos
  exact hpos

private lemma subst_measure_apply {α : Type*} {m₁ m₂ : MeasurableSpace α} (hm : m₁ = m₂)
    (μ : @MeasureTheory.Measure α m₁) (s : Set α) : (hm ▸ μ) s = μ s := by
  subst hm
  rfl

end Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. Energy Coefficients and Transition Probabilities -/

section EnergyCoefficients

variable {m : ℕ}

/-- The `x`-energy coefficient `a_{wj} := re ⟪x, D_{wj} x⟫` dissipated through channel `j` at
node `w`. -/
noncomputable def wrEnergyCoeff (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (w : List (Fin m)) (j : Fin m) : ℝ :=
  RCLike.re ⟪x, wrDissipated R₀ P w j x⟫_ℂ

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrEnergyCoeff`. -/
theorem wrEnergyCoeff_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (w : List (Fin m)) (j : Fin m) :
    wrEnergyCoeff R₀ P x w j = RCLike.re ⟪x, wrDissipated R₀ P w j x⟫_ℂ := rfl

/-- When `P j` is a star projection, `wrEnergyCoeff R₀ P x w j = ‖P j (R_w^{1/2} x)‖²`. -/
theorem wrEnergyCoeff_eq_norm_sq {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {j : Fin m} (hPj : IsStarProjection (P j)) (x : H) (w : List (Fin m)) :
    wrEnergyCoeff R₀ P x w j = ‖P j ((wrResidual R₀ P w).posSqrt x)‖ ^ 2 :=
  re_inner_wrDissipated_eq_norm_sq hPj x

/-- Every energy coefficient `wrEnergyCoeff R₀ P x w j` is nonnegative when `P j` is a star
projection. -/
theorem wrEnergyCoeff_nonneg {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (x : H)
    {j : Fin m} (hPj : IsStarProjection (P j)) (w : List (Fin m)) :
    0 ≤ wrEnergyCoeff R₀ P x w j := by
  rw [wrEnergyCoeff_eq_norm_sq hPj]
  exact sq_nonneg _

/-- The total `x`-energy `∑ j, a_{wj}` dissipated across all channels at node `w`. -/
noncomputable def wrEnergyTotal (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (w : List (Fin m)) : ℝ :=
  ∑ j, wrEnergyCoeff R₀ P x w j

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrEnergyTotal`. -/
theorem wrEnergyTotal_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (w : List (Fin m)) :
    wrEnergyTotal R₀ P x w = ∑ j, wrEnergyCoeff R₀ P x w j := rfl

/-- When every `P j` is a star projection, `wrEnergyTotal R₀ P x w` equals
`∑ j, ‖P j (R_w^{1/2} x)‖²`. -/
theorem wrEnergyTotal_eq_sum_norm_sq {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hP : ∀ j, IsStarProjection (P j)) (x : H) (w : List (Fin m)) :
    wrEnergyTotal R₀ P x w = ∑ j, ‖P j ((wrResidual R₀ P w).posSqrt x)‖ ^ 2 := by
  rw [wrEnergyTotal_def]
  exact Finset.sum_congr rfl fun j _ ↦ wrEnergyCoeff_eq_norm_sq (hP j) x w

/-- Nonnegativity of `wrEnergyTotal R₀ P x w` when each `P j` is a star projection. -/
theorem wrEnergyTotal_nonneg {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hP : ∀ j, IsStarProjection (P j)) (x : H) (w : List (Fin m)) :
    0 ≤ wrEnergyTotal R₀ P x w := by
  rw [wrEnergyTotal_def]
  exact Finset.sum_nonneg fun j _ ↦ wrEnergyCoeff_nonneg x (hP j) w

/-- Predicate stating that node `w` is `x`-alive, meaning `0 < wrEnergyTotal R₀ P x w`. -/
def IsEnergyAlive (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (w : List (Fin m)) : Prop :=
  0 < wrEnergyTotal R₀ P x w

/-- Definitional unfolding of `Papers.arxiv_2601_00349.IsEnergyAlive`. -/
theorem isEnergyAlive_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (w : List (Fin m)) :
    IsEnergyAlive R₀ P x w = (0 < wrEnergyTotal R₀ P x w) := rfl

/-- Characterization of `Papers.arxiv_2601_00349.IsEnergyAlive`. -/
@[simp, grind =]
theorem isEnergyAlive_iff (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (w : List (Fin m)) :
    IsEnergyAlive R₀ P x w ↔ 0 < wrEnergyTotal R₀ P x w := Iff.rfl

/-- Under star projections, node `w` is `x`-dead (`¬ IsEnergyAlive`) if and only if
`wrEnergyTotal R₀ P x w = 0`. -/
theorem wrEnergyTotal_eq_zero_iff_not_isEnergyAlive {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hP : ∀ j, IsStarProjection (P j)) (x : H) (w : List (Fin m)) :
    wrEnergyTotal R₀ P x w = 0 ↔ ¬ IsEnergyAlive R₀ P x w := by
  rw [isEnergyAlive_iff]
  constructor
  · intro h0 hlt
    linarith
  · intro hnot
    exact le_antisymm (not_lt.mp hnot) (wrEnergyTotal_nonneg hP x w)

/-- Energy-biased transition probability `p_x(j | w)` at node `w`: normalized dissipated energy
`a_{wj} / ∑ k, a_{wk}` at `x`-alive nodes, and reference probability `q j` at `x`-dead nodes. -/
noncomputable def wrEnergyProb (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (q : Fin m → ℝ) (w : List (Fin m)) (j : Fin m) : ℝ :=
  if 0 < wrEnergyTotal R₀ P x w then wrEnergyCoeff R₀ P x w j / wrEnergyTotal R₀ P x w else q j

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrEnergyProb`. -/
theorem wrEnergyProb_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (q : Fin m → ℝ) (w : List (Fin m)) (j : Fin m) :
    wrEnergyProb R₀ P x q w j =
      if 0 < wrEnergyTotal R₀ P x w then
        wrEnergyCoeff R₀ P x w j / wrEnergyTotal R₀ P x w
      else q j := rfl

/-- Nonnegativity of `wrEnergyProb` when each `P j` is a star projection and `q` is nonnegative. -/
theorem wrEnergyProb_nonneg {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} {x : H}
    {q : Fin m → ℝ} (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (w : List (Fin m)) (j : Fin m) :
    0 ≤ wrEnergyProb R₀ P x q w j := by
  rw [wrEnergyProb_def]
  split_ifs with h
  · exact div_nonneg (wrEnergyCoeff_nonneg x (hP j) w) h.le
  · exact hq_nonneg j

/-- Normalization `∑ j, wrEnergyProb R₀ P x q w j = 1` whenever `∑ j, q j = 1`. -/
theorem sum_wrEnergyProb_eq_one {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} {x : H}
    {q : Fin m → ℝ} (hq_sum : ∑ j, q j = 1) (w : List (Fin m)) :
    ∑ j, wrEnergyProb R₀ P x q w j = 1 := by
  simp only [wrEnergyProb_def]
  split_ifs with h
  · rw [← Finset.sum_div, ← wrEnergyTotal_def, div_self h.ne']
  · exact hq_sum

/-- Formula for `wrEnergyProb` at an `x`-alive node `w`. -/
theorem wrEnergyProb_of_alive {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} {x : H}
    {q : Fin m → ℝ} {w : List (Fin m)} (hw : IsEnergyAlive R₀ P x w) (j : Fin m) :
    wrEnergyProb R₀ P x q w j = wrEnergyCoeff R₀ P x w j / wrEnergyTotal R₀ P x w := by
  rw [wrEnergyProb_def]
  split_ifs with h
  · rfl
  · exact absurd ((isEnergyAlive_iff R₀ P x w).mp hw) h

/-- Formula for `wrEnergyProb` at an `x`-dead node `w` (`¬ IsEnergyAlive`). -/
theorem wrEnergyProb_of_dead {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} {x : H}
    {q : Fin m → ℝ} {w : List (Fin m)} (hw : ¬ IsEnergyAlive R₀ P x w) (j : Fin m) :
    wrEnergyProb R₀ P x q w j = q j := by
  rw [wrEnergyProb_def]
  split_ifs with h
  · exact absurd ((isEnergyAlive_iff R₀ P x w).mpr h) hw
  · rfl

/-- Formula for `wrEnergyProb` when `wrEnergyTotal R₀ P x w = 0`. -/
theorem wrEnergyProb_of_wrEnergyTotal_eq_zero {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {x : H} {q : Fin m → ℝ} {w : List (Fin m)} (hw : wrEnergyTotal R₀ P x w = 0) (j : Fin m) :
    wrEnergyProb R₀ P x q w j = q j := by
  rw [wrEnergyProb_def, hw]
  split_ifs with h
  · exact absurd h (lt_irrefl 0)
  · rfl

end EnergyCoefficients

/-! ### 2. Energy-Biased WR Path Measure -/

section EnergyMeasure

/-- Canonical `Fintype` instance on fixed-length words satisfying a predicate `Q`. -/
noncomputable scoped instance instFintypeWordOfLengthAnd {α : Type*} [Fintype α] (n : ℕ)
    (Q : List α → Prop) : Fintype {w : List α // w.length = n ∧ Q w} := by
  classical
  exact Fintype.ofEquiv {w : {w : List α // w.length = n} // Q w.1}
    { toFun := fun w ↦ ⟨w.1.1, w.1.2, w.2⟩
      invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, w.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

variable {m : ℕ}

/-- The energy-biased WR path measure `ν_x` on `ℕ → Fin m` induced by the transition probabilities
`wrEnergyProb R₀ P x q`. -/
noncomputable def wrEnergyMeasure (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) : MeasureTheory.Measure (ℕ → Fin m) :=
  ProbabilityTheory.treePathMeasure (wrEnergyProb R₀ P x q)
    (wrEnergyProb_nonneg hP hq_nonneg) (sum_wrEnergyProb_eq_one hq_sum)

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrEnergyMeasure`. -/
theorem wrEnergyMeasure_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) :
    wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum =
      ProbabilityTheory.treePathMeasure (wrEnergyProb R₀ P x q)
        (wrEnergyProb_nonneg hP hq_nonneg) (sum_wrEnergyProb_eq_one hq_sum) := rfl

/-- `wrEnergyMeasure` is a probability measure on `ℕ → Fin m`. -/
instance instIsProbabilityMeasure_wrEnergyMeasure (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (x : H) (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) :
    MeasureTheory.IsProbabilityMeasure (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) := by
  rw [wrEnergyMeasure_def]
  infer_instance

/-- Cylinder measure formula for `wrEnergyMeasure` in `ENNReal`. -/
theorem wrEnergyMeasure_wordCylinder (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) (w : List (Fin m)) :
    wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum (ProbabilityTheory.wordCylinder w) =
      ENNReal.ofReal (ProbabilityTheory.wordWeight (wrEnergyProb R₀ P x q) w) := by
  rw [wrEnergyMeasure_def, ProbabilityTheory.treePathMeasure_wordCylinder]

/-- Real-valued cylinder measure formula for `wrEnergyMeasure`. -/
theorem wrEnergyMeasure_real_wordCylinder (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) (w : List (Fin m)) :
    (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum).real (ProbabilityTheory.wordCylinder w) =
      ProbabilityTheory.wordWeight (wrEnergyProb R₀ P x q) w := by
  rw [wrEnergyMeasure_def, ProbabilityTheory.treePathMeasure_real_wordCylinder]

/-- Uniqueness of `wrEnergyMeasure` among product-measurable (equivalently Borel) measures on
`ℕ → Fin m` assigning the prescribed cylinder weights. -/
theorem eq_wrEnergyMeasure_of_forall_wordCylinder {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {x : H} {q : Fin m → ℝ} (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) {μ : MeasureTheory.Measure (ℕ → Fin m)}
    (hμ : ∀ w : List (Fin m),
      μ (ProbabilityTheory.wordCylinder w) =
        ENNReal.ofReal (ProbabilityTheory.wordWeight (wrEnergyProb R₀ P x q) w)) :
    μ = wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum := by
  rw [wrEnergyMeasure_def]
  exact ProbabilityTheory.eq_treePathMeasure_of_forall_wordCylinder
    (wrEnergyProb_nonneg hP hq_nonneg) (sum_wrEnergyProb_eq_one hq_sum) hμ

/-- Uniqueness of `wrEnergyMeasure` with respect to the explicit Borel σ-algebra `borel (ℕ → Fin m)`
via `borel_eq_pi_of_finite_discrete`. -/
theorem eq_wrEnergyMeasure_of_borel_forall_wordCylinder {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} {x : H} {q : Fin m → ℝ}
    (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1)
    (μ : @MeasureTheory.Measure (ℕ → Fin m) (borel (ℕ → Fin m)))
    (hμ : ∀ w : List (Fin m),
      μ (ProbabilityTheory.wordCylinder w) =
        ENNReal.ofReal (ProbabilityTheory.wordWeight (wrEnergyProb R₀ P x q) w)) :
    ∀ s : Set (ℕ → Fin m), μ s = wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum s := by
  have hm : borel (ℕ → Fin m) = MeasurableSpace.pi :=
    ProbabilityTheory.borel_eq_pi_of_finite_discrete (Fin m)
  have heq : (hm ▸ μ) = wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum :=
    eq_wrEnergyMeasure_of_forall_wordCylinder hP hq_nonneg hq_sum fun w ↦ by
      rw [subst_measure_apply, hμ w]
  intro s
  rw [← subst_measure_apply hm μ s, heq]

private lemma deadEvent_eq_iUnion_wordCylinder (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (x : H) (n : ℕ) :
    {ω : ℕ → Fin m | wrEnergyTotal R₀ P x (ProbabilityTheory.prefixList n ω) = 0} =
      ⋃ w : {w : List (Fin m) // w.length = n ∧ wrEnergyTotal R₀ P x w = 0},
        ProbabilityTheory.wordCylinder w.1 := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ProbabilityTheory.mem_wordCylinder_iff]
  constructor
  · intro hω
    refine ⟨⟨ProbabilityTheory.prefixList n ω,
      ProbabilityTheory.length_prefixList n ω, hω⟩, ?_⟩
    dsimp only
    rw [ProbabilityTheory.length_prefixList]
  · rintro ⟨w, hω⟩
    rw [w.2.1] at hω
    rw [hω]
    exact w.2.2

/-- Probability at horizon `n` that the prefix `ω|_n` is an `x`-dead node equals the finite sum
of cylinder probabilities over all `x`-dead words of length `n`. -/
theorem wrEnergyMeasure_deadEvent_eq_sum (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (x : H) (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) (n : ℕ) :
    wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum
        {ω | wrEnergyTotal R₀ P x (ProbabilityTheory.prefixList n ω) = 0} =
      ∑ w : {w : List (Fin m) // w.length = n ∧ wrEnergyTotal R₀ P x w = 0},
        wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum (ProbabilityTheory.wordCylinder w.1) := by
  rw [deadEvent_eq_iUnion_wordCylinder, MeasureTheory.measure_iUnion, tsum_fintype]
  · intro w₁ w₂ hne
    exact ProbabilityTheory.disjoint_wordCylinder_of_length_eq (w₁.2.1.trans w₂.2.1.symm)
      fun h ↦ hne (Subtype.ext h)
  · intro w
    exact ProbabilityTheory.measurableSet_wordCylinder w.1

/-- Real-valued probability at horizon `n` that `ω|_n` is an `x`-dead node equals the finite sum
of real-valued cylinder probabilities over all `x`-dead words of length `n`. -/
theorem wrEnergyMeasure_real_deadEvent_eq_sum (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (x : H) (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) (n : ℕ) :
    (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum).real
        {ω | wrEnergyTotal R₀ P x (ProbabilityTheory.prefixList n ω) = 0} =
      ∑ w : {w : List (Fin m) // w.length = n ∧ wrEnergyTotal R₀ P x w = 0},
        (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum).real
          (ProbabilityTheory.wordCylinder w.1) := by
  simp only [MeasureTheory.Measure.real]
  rw [wrEnergyMeasure_deadEvent_eq_sum, ENNReal.toReal_sum]
  intro w _
  exact MeasureTheory.measure_ne_top _ _

/-- Existence, Borel uniqueness, and horizon-`n` dead-node decomposition for the energy-biased WR
path measure `ν_x` on `ℕ → Fin m`. -/
theorem thm_c_4_wr_path_measure (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) :
    (∃ (μ : @MeasureTheory.Measure (ℕ → Fin m) (borel (ℕ → Fin m))),
      @MeasureTheory.IsProbabilityMeasure (ℕ → Fin m) (borel (ℕ → Fin m)) μ ∧
      ∀ w : List (Fin m),
        μ (ProbabilityTheory.wordCylinder w) =
          ENNReal.ofReal (ProbabilityTheory.wordWeight (wrEnergyProb R₀ P x q) w)) ∧
    (∀ (μ' : @MeasureTheory.Measure (ℕ → Fin m) (borel (ℕ → Fin m))),
      (∀ w : List (Fin m),
        μ' (ProbabilityTheory.wordCylinder w) =
          ENNReal.ofReal (ProbabilityTheory.wordWeight (wrEnergyProb R₀ P x q) w)) →
      ∀ s : Set (ℕ → Fin m), μ' s = wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum s) ∧
    (∀ n : ℕ,
      wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum
          {ω | wrEnergyTotal R₀ P x (ProbabilityTheory.prefixList n ω) = 0} =
        ∑ w : {w : List (Fin m) // w.length = n ∧ wrEnergyTotal R₀ P x w = 0},
          wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum (ProbabilityTheory.wordCylinder w.1)) := by
  have hm : MeasurableSpace.pi = borel (ℕ → Fin m) :=
    (ProbabilityTheory.borel_eq_pi_of_finite_discrete (Fin m)).symm
  refine ⟨⟨hm ▸ wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum,
    ⟨by rw [subst_measure_apply hm, MeasureTheory.measure_univ]⟩,
    fun w ↦ by rw [subst_measure_apply hm, wrEnergyMeasure_wordCylinder]⟩,
    eq_wrEnergyMeasure_of_borel_forall_wordCylinder hP hq_nonneg hq_sum,
    wrEnergyMeasure_deadEvent_eq_sum R₀ P x q hP hq_nonneg hq_sum⟩

end EnergyMeasure

/-! ### 3. Dead-Node Kernel Characterization -/

section DeadNodeCharacterization

variable {m : ℕ}

/-- Under star projections, node `w` is `x`-dead (`wrEnergyTotal R₀ P x w = 0`) if and only if
every projection `P j` annihilates `(wrResidual R₀ P w).posSqrt x`. -/
theorem wrEnergyTotal_eq_zero_iff_forall_proj_posSqrt_eq_zero {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hP : ∀ j, IsStarProjection (P j)) (x : H) (w : List (Fin m)) :
    wrEnergyTotal R₀ P x w = 0 ↔ ∀ j, P j ((wrResidual R₀ P w).posSqrt x) = 0 := by
  rw [wrEnergyTotal_eq_sum_norm_sq hP,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, norm_eq_zero]

/-- Under star projections, node `w` is `x`-dead if and only if `(wrResidual R₀ P w).posSqrt x`
belongs to the common kernel `⨅ j, LinearMap.ker (P j : H →ₗ[ℂ] H)`. -/
theorem wrEnergyTotal_eq_zero_iff_mem_iInf_ker {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hP : ∀ j, IsStarProjection (P j)) (x : H) (w : List (Fin m)) :
    wrEnergyTotal R₀ P x w = 0 ↔
      (wrResidual R₀ P w).posSqrt x ∈ ⨅ j, LinearMap.ker (P j : H →ₗ[ℂ] H) := by
  rw [wrEnergyTotal_eq_zero_iff_forall_proj_posSqrt_eq_zero hP, Submodule.mem_iInf]
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

end DeadNodeCharacterization

/-! ### 4. Splitting on the Evolving Support and Binary Complementarity -/

section Splitting

variable {m : ℕ}

/-- Evolving square-root range inclusion via Douglas factorization: when `0 ≤ R₀` and every `P j`
is a star projection, `ran (R_w^{1/2}) ≤ ran (R₀^{1/2})` for every word `w`. -/
theorem wrResidual_posSqrt_range_le {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (w : List (Fin m)) :
    (wrResidual R₀ P w).posSqrt.range ≤ R₀.posSqrt.range := by
  have hRw : 0 ≤ wrResidual R₀ P w := wrResidual_nonneg hR₀ hP w
  have hcomp_w : (wrResidual R₀ P w).posSqrt ∘L (wrResidual R₀ P w).posSqrt.adjoint =
      wrResidual R₀ P w := by
    rw [ContinuousLinearMap.adjoint_posSqrt, ContinuousLinearMap.posSqrt_comp_posSqrt hRw]
  have hcomp_0 : R₀.posSqrt ∘L R₀.posSqrt.adjoint = R₀ := by
    rw [ContinuousLinearMap.adjoint_posSqrt, ContinuousLinearMap.posSqrt_comp_posSqrt hR₀]
  refine ((ContinuousLinearMap.douglas_range_tfae
    (wrResidual R₀ P w).posSqrt R₀.posSqrt).out 4 1).mp ?_
  refine ⟨1, zero_le_one, ?_⟩
  rw [hcomp_w, hcomp_0, one_pow, RCLike.ofReal_one, one_smul]
  exact wrResidual_le_init hR₀ hP w

/-- Splitting condition on the initial support: `∑ j, P j v = v` for every
`v ∈ wrInitialSupport R₀`. -/
def IsSplittingOnSupport (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) : Prop :=
  ∀ v ∈ wrInitialSupport R₀, ∑ j, P j v = v

/-- Definitional unfolding of `Papers.arxiv_2601_00349.IsSplittingOnSupport`. -/
theorem isSplittingOnSupport_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) :
    IsSplittingOnSupport R₀ P = (∀ v ∈ wrInitialSupport R₀, ∑ j, P j v = v) := rfl

/-- Characterization of `Papers.arxiv_2601_00349.IsSplittingOnSupport`. -/
@[simp, grind =]
theorem isSplittingOnSupport_iff (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) :
    IsSplittingOnSupport R₀ P ↔ ∀ v ∈ wrInitialSupport R₀, ∑ j, P j v = v := Iff.rfl

/-- Under `IsSplittingOnSupport`, `∑ j, P j v = v` holds on every evolving support
`\overline{\mathrm{ran}}(R_w^{1/2})`. -/
theorem IsSplittingOnSupport.sum_proj_apply_eq_self_of_mem_residualSupport {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hsplit : IsSplittingOnSupport R₀ P) (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (w : List (Fin m)) {v : H}
    (hv : v ∈ (wrResidual R₀ P w).posSqrt.range.topologicalClosure) :
    ∑ j, P j v = v := by
  have hsub : (wrResidual R₀ P w).posSqrt.range.topologicalClosure ≤ wrInitialSupport R₀ := by
    rw [wrInitialSupport_def]
    exact Submodule.topologicalClosure_mono (wrResidual_posSqrt_range_le hR₀ hP w)
  exact (isSplittingOnSupport_iff R₀ P).mp hsplit v (hsub hv)

/-- Under `IsSplittingOnSupport`, each residual operator splits as the sum of its edge
dissipations: `R_w = ∑ j, D_{wj}`. -/
theorem IsSplittingOnSupport.wrResidual_eq_sum_wrDissipated {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hsplit : IsSplittingOnSupport R₀ P) (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (w : List (Fin m)) :
    wrResidual R₀ P w = ∑ j, wrDissipated R₀ P w j := by
  have hRw : 0 ≤ wrResidual R₀ P w := wrResidual_nonneg hR₀ hP w
  ext x
  rw [sum_apply]
  have hmem : (wrResidual R₀ P w).posSqrt x ∈
      (wrResidual R₀ P w).posSqrt.range.topologicalClosure :=
    Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  have hsum : ∑ j, P j ((wrResidual R₀ P w).posSqrt x) = (wrResidual R₀ P w).posSqrt x :=
    hsplit.sum_proj_apply_eq_self_of_mem_residualSupport hR₀ hP w hmem
  calc wrResidual R₀ P w x
      = (wrResidual R₀ P w).posSqrt ((wrResidual R₀ P w).posSqrt x) :=
        (ContinuousLinearMap.posSqrt_posSqrt_apply hRw x).symm
    _ = (wrResidual R₀ P w).posSqrt (∑ j, P j ((wrResidual R₀ P w).posSqrt x)) := by rw [hsum]
    _ = ∑ j, (wrResidual R₀ P w).posSqrt (P j ((wrResidual R₀ P w).posSqrt x)) := map_sum _ _ _
    _ = ∑ j, wrDissipated R₀ P w j x := by
      simp only [wrDissipated_def, ContinuousLinearMap.comp_apply]

/-- Under `IsSplittingOnSupport`, the residual quadratic form equals the total dissipated energy:
`re ⟪x, R_w x⟫ = wrEnergyTotal R₀ P x w`. -/
theorem IsSplittingOnSupport.re_inner_wrResidual_eq_wrEnergyTotal {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hsplit : IsSplittingOnSupport R₀ P) (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (w : List (Fin m)) (x : H) :
    RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ = wrEnergyTotal R₀ P x w := by
  conv_lhs => rw [hsplit.wrResidual_eq_sum_wrDissipated hR₀ hP w]
  rw [sum_apply, inner_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (wrEnergyCoeff_def R₀ P x w j).symm

/-- Under `IsSplittingOnSupport`, node `w` is `x`-alive if and only if `0 < re ⟪x, R_w x⟫`. -/
theorem IsSplittingOnSupport.isEnergyAlive_iff_pos_re_inner {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hsplit : IsSplittingOnSupport R₀ P) (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (x : H) (w : List (Fin m)) :
    IsEnergyAlive R₀ P x w ↔ 0 < RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ := by
  rw [isEnergyAlive_iff, hsplit.re_inner_wrResidual_eq_wrEnergyTotal hR₀ hP w x]

/-- Under `IsSplittingOnSupport`, at any `x`-alive node `w` the energy-biased transition
probability equals `wrEnergyCoeff R₀ P x w j / re ⟪x, R_w x⟫`. -/
theorem IsSplittingOnSupport.wrEnergyProb_eq_div_re_inner {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hsplit : IsSplittingOnSupport R₀ P) (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) {x : H} {q : Fin m → ℝ} {w : List (Fin m)}
    (halive : IsEnergyAlive R₀ P x w) (j : Fin m) :
    wrEnergyProb R₀ P x q w j =
      wrEnergyCoeff R₀ P x w j / RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ := by
  rw [wrEnergyProb_of_alive halive, hsplit.re_inner_wrResidual_eq_wrEnergyTotal hR₀ hP w x]

/-- Splitting on the initial support implies the uniform leakage condition with margin `α = 1`. -/
theorem IsSplittingOnSupport.hasLeakage_one {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hsplit : IsSplittingOnSupport R₀ P) : HasLeakage R₀ P 1 := by
  rw [hasLeakage_iff]
  refine ⟨one_pos, fun v hv ↦ ?_⟩
  have hv_sum : ∑ j, P j v = v := (isSplittingOnSupport_iff R₀ P).mp hsplit v hv
  refine le_of_eq ?_
  calc 1 * ‖v‖ ^ 2
      = RCLike.re ⟪v, v⟫_ℂ := by rw [one_mul, norm_sq_eq_re_inner (𝕜 := ℂ)]
    _ = RCLike.re ⟪v, ∑ j, P j v⟫_ℂ := by rw [hv_sum]
    _ = ∑ j, RCLike.re ⟪v, P j v⟫_ℂ := by rw [inner_sum, map_sum]

end Splitting

section BinaryComplementarity

/-- Binary cross-identity `R_{w0} = D_{w1}` under splitting on the initial support. -/
theorem IsSplittingOnSupport.wrResidual_append_zero_eq_wrDissipated_one {R₀ : H →L[ℂ] H}
    {P : Fin 2 → (H →L[ℂ] H)} (hsplit : IsSplittingOnSupport R₀ P) (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (w : List (Fin 2)) :
    wrResidual R₀ P (w ++ [0]) = wrDissipated R₀ P w 1 := by
  have hsum := hsplit.wrResidual_eq_sum_wrDissipated hR₀ hP w
  rw [Fin.sum_univ_two] at hsum
  have hsub := wrResidual_sub_append_singleton hR₀ hP w 0
  calc wrResidual R₀ P (w ++ [0])
      = wrResidual R₀ P w - (wrResidual R₀ P w - wrResidual R₀ P (w ++ [0])) := by abel
    _ = (wrDissipated R₀ P w 0 + wrDissipated R₀ P w 1) - wrDissipated R₀ P w 0 := by
        rw [hsub, hsum]
    _ = wrDissipated R₀ P w 1 := by abel

/-- Binary cross-identity `R_{w1} = D_{w0}` under splitting on the initial support. -/
theorem IsSplittingOnSupport.wrResidual_append_one_eq_wrDissipated_zero {R₀ : H →L[ℂ] H}
    {P : Fin 2 → (H →L[ℂ] H)} (hsplit : IsSplittingOnSupport R₀ P) (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (w : List (Fin 2)) :
    wrResidual R₀ P (w ++ [1]) = wrDissipated R₀ P w 0 := by
  have hsum := hsplit.wrResidual_eq_sum_wrDissipated hR₀ hP w
  rw [Fin.sum_univ_two] at hsum
  have hsub := wrResidual_sub_append_singleton hR₀ hP w 1
  calc wrResidual R₀ P (w ++ [1])
      = wrResidual R₀ P w - (wrResidual R₀ P w - wrResidual R₀ P (w ++ [1])) := by abel
    _ = (wrDissipated R₀ P w 0 + wrDissipated R₀ P w 1) - wrDissipated R₀ P w 1 := by
        rw [hsub, hsum]
    _ = wrDissipated R₀ P w 0 := by abel

/-- Binary additivity of residual energies:
`re ⟪x, R_w x⟫ = re ⟪x, R_{w0} x⟫ + re ⟪x, R_{w1} x⟫`. -/
theorem IsSplittingOnSupport.re_inner_wrResidual_binary_add {R₀ : H →L[ℂ] H}
    {P : Fin 2 → (H →L[ℂ] H)} (hsplit : IsSplittingOnSupport R₀ P) (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (w : List (Fin 2)) (x : H) :
    RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ =
      RCLike.re ⟪x, wrResidual R₀ P (w ++ [0]) x⟫_ℂ +
        RCLike.re ⟪x, wrResidual R₀ P (w ++ [1]) x⟫_ℂ := by
  rw [hsplit.re_inner_wrResidual_eq_wrEnergyTotal hR₀ hP w x, wrEnergyTotal_def, Fin.sum_univ_two,
    wrEnergyCoeff_def, wrEnergyCoeff_def,
    ← hsplit.wrResidual_append_one_eq_wrDissipated_zero hR₀ hP w,
    ← hsplit.wrResidual_append_zero_eq_wrDissipated_one hR₀ hP w, add_comm]

/-- Binary residual transition probabilities `re ⟪x, R_{wj} x⟫ / re ⟪x, R_w x⟫` when
`0 < re ⟪x, R_w x⟫`, falling back to `q j` when the residual energy vanishes. -/
noncomputable def wrResidualProb (R₀ : H →L[ℂ] H) (P : Fin 2 → (H →L[ℂ] H)) (x : H)
    (q : Fin 2 → ℝ) (w : List (Fin 2)) (j : Fin 2) : ℝ :=
  if 0 < RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ then
    RCLike.re ⟪x, wrResidual R₀ P (w ++ [j]) x⟫_ℂ / RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ
  else q j

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrResidualProb`. -/
theorem wrResidualProb_def (R₀ : H →L[ℂ] H) (P : Fin 2 → (H →L[ℂ] H)) (x : H)
    (q : Fin 2 → ℝ) (w : List (Fin 2)) (j : Fin 2) :
    wrResidualProb R₀ P x q w j =
      if 0 < RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ then
        RCLike.re ⟪x, wrResidual R₀ P (w ++ [j]) x⟫_ℂ / RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ
      else q j := rfl

/-- Nonnegativity of `wrResidualProb` when `0 ≤ R₀`, each `P j` is a star projection, and `q` is
nonnegative. -/
theorem wrResidualProb_nonneg {R₀ : H →L[ℂ] H} {P : Fin 2 → (H →L[ℂ] H)} {x : H}
    {q : Fin 2 → ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hq_nonneg : ∀ j, 0 ≤ q j) (w : List (Fin 2)) (j : Fin 2) :
    0 ≤ wrResidualProb R₀ P x q w j := by
  rw [wrResidualProb_def]
  split_ifs with h
  · exact div_nonneg (re_inner_right_nonneg_of_nonneg (wrResidual_nonneg hR₀ hP (w ++ [j])) x) h.le
  · exact hq_nonneg j

/-- Normalization `∑ j, wrResidualProb R₀ P x q w j = 1` in the binary splitting setting. -/
theorem sum_wrResidualProb_eq_one {R₀ : H →L[ℂ] H} {P : Fin 2 → (H →L[ℂ] H)} {x : H}
    {q : Fin 2 → ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hsplit : IsSplittingOnSupport R₀ P) (hq_sum : ∑ j, q j = 1) (w : List (Fin 2)) :
    ∑ j, wrResidualProb R₀ P x q w j = 1 := by
  simp only [wrResidualProb_def]
  split_ifs with h
  · rw [Fin.sum_univ_two, ← add_div, ← hsplit.re_inner_wrResidual_binary_add hR₀ hP w x,
      div_self h.ne']
  · exact hq_sum

/-- The binary **residual path measure** `μ_x` on `ℕ → Fin 2` constructed from `wrResidualProb`. -/
noncomputable def wrResidualMeasure (R₀ : H →L[ℂ] H) (P : Fin 2 → (H →L[ℂ] H)) (x : H)
    (q : Fin 2 → ℝ) (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hsplit : IsSplittingOnSupport R₀ P) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    MeasureTheory.Measure (ℕ → Fin 2) :=
  ProbabilityTheory.treePathMeasure (wrResidualProb R₀ P x q)
    (wrResidualProb_nonneg hR₀ hP hq_nonneg)
    (sum_wrResidualProb_eq_one hR₀ hP hsplit hq_sum)

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrResidualMeasure`. -/
theorem wrResidualMeasure_def (R₀ : H →L[ℂ] H) (P : Fin 2 → (H →L[ℂ] H)) (x : H)
    (q : Fin 2 → ℝ) (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hsplit : IsSplittingOnSupport R₀ P) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    wrResidualMeasure R₀ P x q hR₀ hP hsplit hq_nonneg hq_sum =
      ProbabilityTheory.treePathMeasure (wrResidualProb R₀ P x q)
        (wrResidualProb_nonneg hR₀ hP hq_nonneg)
        (sum_wrResidualProb_eq_one hR₀ hP hsplit hq_sum) := rfl

/-- `wrResidualMeasure` is a probability measure on `ℕ → Fin 2`. -/
instance instIsProbabilityMeasure_wrResidualMeasure (R₀ : H →L[ℂ] H) (P : Fin 2 → (H →L[ℂ] H))
    (x : H) (q : Fin 2 → ℝ) (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hsplit : IsSplittingOnSupport R₀ P) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    MeasureTheory.IsProbabilityMeasure
      (wrResidualMeasure R₀ P x q hR₀ hP hsplit hq_nonneg hq_sum) := by
  rw [wrResidualMeasure_def]
  infer_instance

/-- Telescoping closed form for `wordWeight (wrResidualProb R₀ P x q) w` when `0 < re ⟪x, R₀ x⟫`. -/
theorem wordWeight_wrResidualProb {R₀ : H →L[ℂ] H} {P : Fin 2 → (H →L[ℂ] H)} {x : H}
    {q : Fin 2 → ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hx : 0 < RCLike.re ⟪x, R₀ x⟫_ℂ) (w : List (Fin 2)) :
    ProbabilityTheory.wordWeight (wrResidualProb R₀ P x q) w =
      RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ / RCLike.re ⟪x, R₀ x⟫_ℂ := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [ProbabilityTheory.wordWeight_nil, wrResidual_nil, div_self hx.ne']
  | append_singleton w j ih =>
    rw [ProbabilityTheory.wordWeight_append_singleton, ih, wrResidualProb_def]
    split_ifs with h
    · field_simp [hx.ne', h.ne']
    · have hw0 : RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ = 0 :=
        le_antisymm (not_lt.mp h) (re_inner_right_nonneg_of_nonneg (wrResidual_nonneg hR₀ hP w) x)
      have hwj_le : RCLike.re ⟪x, wrResidual R₀ P (w ++ [j]) x⟫_ℂ ≤
          RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ :=
        re_inner_right_le_of_le (wrResidual_append_singleton_le hR₀ hP w j) x
      have hwj0 : RCLike.re ⟪x, wrResidual R₀ P (w ++ [j]) x⟫_ℂ = 0 :=
        le_antisymm (hwj_le.trans hw0.le)
          (re_inner_right_nonneg_of_nonneg (wrResidual_nonneg hR₀ hP (w ++ [j])) x)
      rw [hw0, hwj0, zero_div, zero_mul]

/-- Closed-form cylinder probability `μ_x([w]) = ENNReal.ofReal (re ⟪x, R_w x⟫ / re ⟪x, R₀ x⟫)`
for the binary residual path measure when `0 < re ⟪x, R₀ x⟫`. -/
theorem wrResidualMeasure_wordCylinder {R₀ : H →L[ℂ] H} {P : Fin 2 → (H →L[ℂ] H)} {x : H}
    {q : Fin 2 → ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hsplit : IsSplittingOnSupport R₀ P) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1)
    (hx : 0 < RCLike.re ⟪x, R₀ x⟫_ℂ) (w : List (Fin 2)) :
    wrResidualMeasure R₀ P x q hR₀ hP hsplit hq_nonneg hq_sum (ProbabilityTheory.wordCylinder w) =
      ENNReal.ofReal (RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ / RCLike.re ⟪x, R₀ x⟫_ℂ) := by
  rw [wrResidualMeasure_def, ProbabilityTheory.treePathMeasure_wordCylinder,
    wordWeight_wrResidualProb hR₀ hP hx w]

/-- Real-valued closed-form cylinder probability `μ_x.real ([w]) = re ⟪x, R_w x⟫ / re ⟪x, R₀ x⟫`
when `0 < re ⟪x, R₀ x⟫`. -/
theorem wrResidualMeasure_real_wordCylinder {R₀ : H →L[ℂ] H} {P : Fin 2 → (H →L[ℂ] H)} {x : H}
    {q : Fin 2 → ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hsplit : IsSplittingOnSupport R₀ P) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1)
    (hx : 0 < RCLike.re ⟪x, R₀ x⟫_ℂ) (w : List (Fin 2)) :
    (wrResidualMeasure R₀ P x q hR₀ hP hsplit hq_nonneg hq_sum).real
        (ProbabilityTheory.wordCylinder w) =
      RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ / RCLike.re ⟪x, R₀ x⟫_ℂ := by
  rw [wrResidualMeasure_def, ProbabilityTheory.treePathMeasure_real_wordCylinder,
    wordWeight_wrResidualProb hR₀ hP hx w]

/-- Conjugacy identity `p_x(0 | w) = μ_x.real ([w1]) / μ_x.real ([w])` when `0 < re ⟪x, R_w x⟫`. -/
theorem wrEnergyProb_zero_eq_wrResidualMeasure_div {R₀ : H →L[ℂ] H} {P : Fin 2 → (H →L[ℂ] H)}
    {x : H} {q : Fin 2 → ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hsplit : IsSplittingOnSupport R₀ P) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1)
    {w : List (Fin 2)} (hw : 0 < RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ) :
    wrEnergyProb R₀ P x q w 0 =
      (wrResidualMeasure R₀ P x q hR₀ hP hsplit hq_nonneg hq_sum).real
          (ProbabilityTheory.wordCylinder (w ++ [1])) /
        (wrResidualMeasure R₀ P x q hR₀ hP hsplit hq_nonneg hq_sum).real
          (ProbabilityTheory.wordCylinder w) := by
  have hx : 0 < RCLike.re ⟪x, R₀ x⟫_ℂ :=
    hw.trans_le (re_inner_right_le_of_le (wrResidual_le_init hR₀ hP w) x)
  have halive : IsEnergyAlive R₀ P x w :=
    (hsplit.isEnergyAlive_iff_pos_re_inner hR₀ hP x w).mpr hw
  rw [hsplit.wrEnergyProb_eq_div_re_inner hR₀ hP halive 0, wrEnergyCoeff_def,
    ← hsplit.wrResidual_append_one_eq_wrDissipated_zero hR₀ hP w,
    wrResidualMeasure_real_wordCylinder hR₀ hP hsplit hq_nonneg hq_sum hx (w ++ [1]),
    wrResidualMeasure_real_wordCylinder hR₀ hP hsplit hq_nonneg hq_sum hx w]
  field_simp [hx.ne', hw.ne']

/-- Conjugacy identity `p_x(1 | w) = μ_x.real ([w0]) / μ_x.real ([w])` when `0 < re ⟪x, R_w x⟫`. -/
theorem wrEnergyProb_one_eq_wrResidualMeasure_div {R₀ : H →L[ℂ] H} {P : Fin 2 → (H →L[ℂ] H)}
    {x : H} {q : Fin 2 → ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hsplit : IsSplittingOnSupport R₀ P) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1)
    {w : List (Fin 2)} (hw : 0 < RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ) :
    wrEnergyProb R₀ P x q w 1 =
      (wrResidualMeasure R₀ P x q hR₀ hP hsplit hq_nonneg hq_sum).real
          (ProbabilityTheory.wordCylinder (w ++ [0])) /
        (wrResidualMeasure R₀ P x q hR₀ hP hsplit hq_nonneg hq_sum).real
          (ProbabilityTheory.wordCylinder w) := by
  have hx : 0 < RCLike.re ⟪x, R₀ x⟫_ℂ :=
    hw.trans_le (re_inner_right_le_of_le (wrResidual_le_init hR₀ hP w) x)
  have halive : IsEnergyAlive R₀ P x w :=
    (hsplit.isEnergyAlive_iff_pos_re_inner hR₀ hP x w).mpr hw
  rw [hsplit.wrEnergyProb_eq_div_re_inner hR₀ hP halive 1, wrEnergyCoeff_def,
    ← hsplit.wrResidual_append_zero_eq_wrDissipated_one hR₀ hP w,
    wrResidualMeasure_real_wordCylinder hR₀ hP hsplit hq_nonneg hq_sum hx (w ++ [0]),
    wrResidualMeasure_real_wordCylinder hR₀ hP hsplit hq_nonneg hq_sum hx w]
  field_simp [hx.ne', hw.ne']

end BinaryComplementarity

/-! ### 5. Non-Vacuity Witness on `EuclideanSpace ℂ (Fin 2)` -/

section Witness

private lemma exists_witness_coord_projs :
    ∃ (P : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (x : EuclideanSpace ℂ (Fin 2)),
      (∀ j, IsStarProjection (P j)) ∧ P 0 ≠ 0 ∧ P 1 ≠ 0 ∧ P 0 + P 1 = 1 ∧
      IsSplittingOnSupport 1 P ∧ ‖P 0 x‖ ^ 2 = 1 ∧ ‖P 1 x‖ ^ 2 = 4 ∧
      P 0 (P 1 x) = 0 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {e₀}
  let P : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    Fin.cons U.starProjection (Fin.cons Uᗮ.starProjection finZeroElim)
  let x : EuclideanSpace ℂ (Fin 2) := e₀ + (2 : ℂ) • e₁
  have hP : ∀ j, IsStarProjection (P j) := fun j ↦ by
    fin_cases j <;> simp [P]
  have he₀_mem : e₀ ∈ U := Submodule.subset_span (Set.mem_singleton e₀)
  have he₁_mem : e₁ ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hP0_e₀ : P 0 e₀ = e₀ := U.starProjection_eq_self_iff.mpr he₀_mem
  have hP1_e₁ : P 1 e₁ = e₁ := Uᗮ.starProjection_eq_self_iff.mpr he₁_mem
  have hP0_e₁ : P 0 e₁ = 0 := U.starProjection_apply_eq_zero_iff.mpr he₁_mem
  have hP1_e₀ : P 1 e₀ = 0 :=
    Uᗮ.starProjection_apply_eq_zero_iff.mpr (U.le_orthogonal_orthogonal he₀_mem)
  have hP0_ne : P 0 ≠ 0 := fun h ↦ by
    have hn : ‖e₀‖ = 1 := by simp [e₀]
    have h0 := congr($h e₀)
    rw [hP0_e₀, zero_apply] at h0
    simp [h0] at hn
  have hP1_ne : P 1 ≠ 0 := fun h ↦ by
    have hn : ‖e₁‖ = 1 := by simp [e₁]
    have h1 := congr($h e₁)
    rw [hP1_e₁, zero_apply] at h1
    simp [h1] at hn
  have hsum_proj : P 0 + P 1 = 1 := by
    ext v
    simp [P]
  have hsplit : IsSplittingOnSupport 1 P := by
    rw [isSplittingOnSupport_iff]
    intro v _
    rw [Fin.sum_univ_two, ← add_apply, hsum_proj, one_apply_eq_self]
  have hP0_x : P 0 x = e₀ := by simp [x, map_add, map_smul, hP0_e₀, hP0_e₁]
  have hP1_x : P 1 x = (2 : ℂ) • e₁ := by simp [x, map_add, map_smul, hP1_e₀, hP1_e₁]
  have hnorm_P0x : ‖P 0 x‖ ^ 2 = 1 := by simp [hP0_x, e₀]
  have hnorm_P1x : ‖P 1 x‖ ^ 2 = 4 := by
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
    rw [hP1_x, norm_smul, he₁_norm, mul_one]
    norm_num
  have hP0P1x : P 0 (P 1 x) = 0 := by
    rw [hP1_x, map_smul, hP0_e₁, smul_zero]
  exact ⟨P, x, hP, hP0_ne, hP1_ne, hsum_proj, hsplit, hnorm_P0x, hnorm_P1x, hP0P1x⟩

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: complementary coordinate star projections
`P 0, P 1` satisfy `IsSplittingOnSupport 1 P`, and for `x = e₀ + 2 e₁` and fair fallback `q`, the
dissipation measure `wrEnergyMeasure` and conjugate residual measure `wrResidualMeasure` are
distinct probability measures with explicit nontrivial cylinder weights. -/
theorem exists_wrPathMeasures_witness :
    ∃ (P : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (x : EuclideanSpace ℂ (Fin 2)) (q : Fin 2 → ℝ)
      (hR₀ : 0 ≤ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (hP : ∀ j, IsStarProjection (P j))
      (hsplit : IsSplittingOnSupport 1 P)
      (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1),
      P 0 ≠ 0 ∧ P 1 ≠ 0 ∧
      (wrEnergyMeasure 1 P x q hP hq_nonneg hq_sum).real
          (ProbabilityTheory.wordCylinder [(0 : Fin 2)]) = 1 / 5 ∧
      (wrEnergyMeasure 1 P x q hP hq_nonneg hq_sum).real
          (ProbabilityTheory.wordCylinder [(1 : Fin 2)]) = 4 / 5 ∧
      (wrEnergyMeasure 1 P x q hP hq_nonneg hq_sum).real
          (ProbabilityTheory.wordCylinder [(0 : Fin 2), 1]) = 1 / 5 ∧
      (wrEnergyMeasure 1 P x q hP hq_nonneg hq_sum).real
          (ProbabilityTheory.wordCylinder [(0 : Fin 2), 1, 0]) = 1 / 10 ∧
      (wrResidualMeasure 1 P x q hR₀ hP hsplit hq_nonneg hq_sum).real
          (ProbabilityTheory.wordCylinder [(0 : Fin 2)]) = 4 / 5 ∧
      (wrResidualMeasure 1 P x q hR₀ hP hsplit hq_nonneg hq_sum).real
          (ProbabilityTheory.wordCylinder [(1 : Fin 2)]) = 1 / 5 ∧
      (wrResidualMeasure 1 P x q hR₀ hP hsplit hq_nonneg hq_sum).real
          (ProbabilityTheory.wordCylinder [(0 : Fin 2), 0]) = 4 / 5 ∧
      (wrResidualMeasure 1 P x q hR₀ hP hsplit hq_nonneg hq_sum).real
          (ProbabilityTheory.wordCylinder [(0 : Fin 2), 1]) = 0 ∧
      wrEnergyMeasure 1 P x q hP hq_nonneg hq_sum ≠
        wrResidualMeasure 1 P x q hR₀ hP hsplit hq_nonneg hq_sum := by
  obtain ⟨P, x, hP, hP0_ne, hP1_ne, hsum_proj, hsplit, hnorm_P0x, hnorm_P1x, hP0P1x⟩ :=
    exists_witness_coord_projs
  let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hR₀ : 0 ≤ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have hq_nonneg : ∀ j, 0 ≤ q j := fun _ ↦ by norm_num [q]
  have hq_sum : ∑ j : Fin 2, q j = 1 := by norm_num [q, Fin.sum_univ_two]
  have ha0 : wrEnergyCoeff 1 P x [] 0 = 1 := by
    rw [wrEnergyCoeff_eq_norm_sq (hP 0), wrResidual_nil, ContinuousLinearMap.posSqrt_one,
      one_apply_eq_self, hnorm_P0x]
  have ha1 : wrEnergyCoeff 1 P x [] 1 = 4 := by
    rw [wrEnergyCoeff_eq_norm_sq (hP 1), wrResidual_nil, ContinuousLinearMap.posSqrt_one,
      one_apply_eq_self, hnorm_P1x]
  have htot_nil : wrEnergyTotal 1 P x [] = 5 := by
    rw [wrEnergyTotal_def, Fin.sum_univ_two, ha0, ha1]
    norm_num
  have h1sub0 : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - P 0 = P 1 :=
    sub_eq_of_eq_add (by rw [← hsum_proj, add_comm])
  have hres0 : wrResidual 1 P [0] = P 1 := by
    change wrResidual 1 P ([] ++ [0]) = P 1
    rw [wrResidual_append_singleton, wrResidual_nil, wrStep_def, ContinuousLinearMap.posSqrt_one]
    change 1 * (1 - P 0) * 1 = P 1
    rw [one_mul, mul_one, h1sub0]
  have hres00 : wrResidual 1 P [0, 0] = P 1 := by
    change wrResidual 1 P ([0] ++ [0]) = P 1
    rw [wrResidual_append_singleton, hres0, wrStep_def,
      ContinuousLinearMap.posSqrt_of_isStarProjection (hP 1)]
    change P 1 * (1 - P 0) * P 1 = P 1
    rw [h1sub0, (hP 1).isIdempotentElem.eq, (hP 1).isIdempotentElem.eq]
  have hres01 : wrResidual 1 P [0, 1] = 0 := by
    change wrResidual 1 P ([0] ++ [1]) = 0
    rw [wrResidual_append_singleton, hres0, wrStep_def,
      ContinuousLinearMap.posSqrt_of_isStarProjection (hP 1)]
    change P 1 * (1 - P 1) * P 1 = 0
    rw [(hP 1).mul_one_sub_self, zero_mul]
  have hinner_x : RCLike.re ⟪x, (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) x⟫_ℂ = 5 := by
    have h := hsplit.re_inner_wrResidual_eq_wrEnergyTotal hR₀ hP [] x
    rw [wrResidual_nil, htot_nil] at h
    exact h
  have hx_pos : 0 < RCLike.re ⟪x, (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) x⟫_ℂ := by
    rw [hinner_x]
    norm_num
  have hinner_0 : RCLike.re ⟪x, wrResidual 1 P [0] x⟫_ℂ = 4 := by
    have h : wrResidual 1 P [0] = wrDissipated 1 P [] 1 :=
      hsplit.wrResidual_append_zero_eq_wrDissipated_one hR₀ hP []
    rw [h, ← wrEnergyCoeff_def, ha1]
  have hinner_1 : RCLike.re ⟪x, wrResidual 1 P [1] x⟫_ℂ = 1 := by
    have h : wrResidual 1 P [1] = wrDissipated 1 P [] 0 :=
      hsplit.wrResidual_append_one_eq_wrDissipated_zero hR₀ hP []
    rw [h, ← wrEnergyCoeff_def, ha0]
  have hinner_00 : RCLike.re ⟪x, wrResidual 1 P [0, 0] x⟫_ℂ = 4 := by
    rw [hres00, ← hres0, hinner_0]
  have hinner_01 : RCLike.re ⟪x, wrResidual 1 P [0, 1] x⟫_ℂ = 0 := by
    rw [hres01, zero_apply, inner_zero_right, map_zero]
  have hprob_nil_0 : wrEnergyProb 1 P x q [] 0 = 1 / 5 := by
    simp [wrEnergyProb_def, htot_nil, ha0]
  have hprob_nil_1 : wrEnergyProb 1 P x q [] 1 = 4 / 5 := by
    simp [wrEnergyProb_def, htot_nil, ha1]
  have hprob_0_1 : wrEnergyProb 1 P x q [0] 1 = 1 := by
    have ha00 : wrEnergyCoeff 1 P x [0] 0 = 0 := by
      rw [wrEnergyCoeff_eq_norm_sq (hP 0), hres0,
        ContinuousLinearMap.posSqrt_of_isStarProjection (hP 1), hP0P1x, norm_zero,
        zero_pow two_ne_zero]
    have ha01 : wrEnergyCoeff 1 P x [0] 1 = 4 := by
      rw [wrEnergyCoeff_eq_norm_sq (hP 1), hres0,
        ContinuousLinearMap.posSqrt_of_isStarProjection (hP 1)]
      change ‖(P 1 * P 1) x‖ ^ 2 = 4
      rw [(hP 1).isIdempotentElem.eq, hnorm_P1x]
    have htot0 : wrEnergyTotal 1 P x [0] = 4 := by
      rw [wrEnergyTotal_def, Fin.sum_univ_two, ha00, ha01, zero_add]
    simp [wrEnergyProb_def, htot0, ha01]
  have hprob_01_0 : wrEnergyProb 1 P x q [0, 1] 0 = 1 / 2 := by
    have htot01 : wrEnergyTotal 1 P x [0, 1] = 0 := by
      rw [wrEnergyTotal_eq_sum_norm_sq hP, hres01, ContinuousLinearMap.posSqrt_zero, zero_apply]
      simp
    rw [wrEnergyProb_of_wrEnergyTotal_eq_zero htot01 0]
  have hnu0 : (wrEnergyMeasure 1 P x q hP hq_nonneg hq_sum).real
      (ProbabilityTheory.wordCylinder [(0 : Fin 2)]) = 1 / 5 := by
    rw [wrEnergyMeasure_real_wordCylinder, ProbabilityTheory.wordWeight_singleton, hprob_nil_0]
  have hnu1 : (wrEnergyMeasure 1 P x q hP hq_nonneg hq_sum).real
      (ProbabilityTheory.wordCylinder [(1 : Fin 2)]) = 4 / 5 := by
    rw [wrEnergyMeasure_real_wordCylinder, ProbabilityTheory.wordWeight_singleton, hprob_nil_1]
  have hnu01 : (wrEnergyMeasure 1 P x q hP hq_nonneg hq_sum).real
      (ProbabilityTheory.wordCylinder [(0 : Fin 2), 1]) = 1 / 5 := by
    rw [wrEnergyMeasure_real_wordCylinder,
      show ([(0 : Fin 2), 1] : List (Fin 2)) = [0] ++ [1] from rfl,
      ProbabilityTheory.wordWeight_append_singleton, ProbabilityTheory.wordWeight_singleton,
      hprob_nil_0, hprob_0_1, mul_one]
  have hnu010 : (wrEnergyMeasure 1 P x q hP hq_nonneg hq_sum).real
      (ProbabilityTheory.wordCylinder [(0 : Fin 2), 1, 0]) = 1 / 10 := by
    rw [wrEnergyMeasure_real_wordCylinder,
      show ([(0 : Fin 2), 1, 0] : List (Fin 2)) = [0, 1] ++ [0] from rfl,
      ProbabilityTheory.wordWeight_append_singleton, hprob_01_0,
      show ([(0 : Fin 2), 1] : List (Fin 2)) = [0] ++ [1] from rfl,
      ProbabilityTheory.wordWeight_append_singleton, ProbabilityTheory.wordWeight_singleton,
      hprob_nil_0, hprob_0_1]
    norm_num
  have hmu0 : (wrResidualMeasure 1 P x q hR₀ hP hsplit hq_nonneg hq_sum).real
      (ProbabilityTheory.wordCylinder [(0 : Fin 2)]) = 4 / 5 := by
    rw [wrResidualMeasure_real_wordCylinder _ _ _ _ _ hx_pos, hinner_0, hinner_x]
  have hmu1 : (wrResidualMeasure 1 P x q hR₀ hP hsplit hq_nonneg hq_sum).real
      (ProbabilityTheory.wordCylinder [(1 : Fin 2)]) = 1 / 5 := by
    rw [wrResidualMeasure_real_wordCylinder _ _ _ _ _ hx_pos, hinner_1, hinner_x]
  have hmu00 : (wrResidualMeasure 1 P x q hR₀ hP hsplit hq_nonneg hq_sum).real
      (ProbabilityTheory.wordCylinder [(0 : Fin 2), 0]) = 4 / 5 := by
    rw [wrResidualMeasure_real_wordCylinder _ _ _ _ _ hx_pos, hinner_00, hinner_x]
  have hmu01 : (wrResidualMeasure 1 P x q hR₀ hP hsplit hq_nonneg hq_sum).real
      (ProbabilityTheory.wordCylinder [(0 : Fin 2), 1]) = 0 := by
    rw [wrResidualMeasure_real_wordCylinder _ _ _ _ _ hx_pos, hinner_01, hinner_x, zero_div]
  have hne_meas : wrEnergyMeasure 1 P x q hP hq_nonneg hq_sum ≠
      wrResidualMeasure 1 P x q hR₀ hP hsplit hq_nonneg hq_sum := by
    intro heq
    have h0 := congrArg (fun ν : MeasureTheory.Measure (ℕ → Fin 2) ↦
      ν.real (ProbabilityTheory.wordCylinder [(0 : Fin 2)])) heq
    rw [hnu0, hmu0] at h0
    norm_num at h0
  exact ⟨P, x, q, hR₀, hP, hsplit, hq_nonneg, hq_sum, hP0_ne, hP1_ne,
    hnu0, hnu1, hnu01, hnu010, hmu0, hmu1, hmu00, hmu01, hne_meas⟩

end Witness

end Papers.arxiv_2601_00349
