module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James Tian, "Random Frame Decompositions from Weighted Residual Flows", arXiv:2601.00349
(2026-01-01), https://arxiv.org/abs/2601.00349. Original paper copyright (c) 2026 James Tian,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2601_00349.PathMeasures

/-!
# Random Branches, Energy Supermartingale, and Energy Balance

This module formalizes Section 4 of James Tian, *Random Frame Decompositions
from Weighted Residual Flows* (`arXiv:2601.00349`):

1. **Measurability of boundary operators**:
   `Papers.arxiv_2601_00349.stronglyMeasurable_inner_wrBranchResidual`,
   `Papers.arxiv_2601_00349.stronglyMeasurable_re_inner_wrBranchResidual`,
   `Papers.arxiv_2601_00349.stronglyMeasurable_inner_wrLimit`,
   `Papers.arxiv_2601_00349.stronglyMeasurable_re_inner_wrLimit`,
   `Papers.arxiv_2601_00349.measurable_re_inner_wrLimit`, and
   `Papers.arxiv_2601_00349.prop_d_1_measurability`
   show that `ω ↦ ⟪x, R_{ω|_n} y⟫` is `ℱ_n`-measurable, its strong operator limit
   `ω ↦ ⟪x, R_∞(ω) y⟫` is `ℱ_∞`-measurable and product/Borel-measurable, and
   `ω ↦ re ⟪x, R_∞(ω) x⟫` is nonnegative and `ν_x`-measurable.
2. **Energy supermartingale and boundary limit**: `Papers.arxiv_2601_00349.wrEnergyProcess`
   defines `M_n(ω) := re ⟪x, R_{ω|_n} x⟫` (`\eqref{eq:d-1}`), proves boundedness
   `0 ≤ M_n(ω) ≤ re ⟪x, R₀ x⟫`, pathwise antitone convergence to `re ⟪x, R_∞(ω) x⟫`, the
   conditional expectation inequality `Papers.arxiv_2601_00349.condExp_wrEnergyProcess_succ_le`,
   the `Papers.arxiv_2601_00349.supermartingale_wrEnergyProcess`, almost-sure and `L¹(ν_x)`
   convergence `Papers.arxiv_2601_00349.tendsto_wrEnergyProcess_ae_and_L1`, and the bundled
   Theorem `Papers.arxiv_2601_00349.thm_d_2_energy_supermartingale`.
3. **Expected energy balance, extinction equivalence, and tail identities**:
   `Papers.arxiv_2601_00349.wrExtinctionEvent` defines `E_ext(x) := {ω | re ⟪x, R_∞(ω) x⟫ = 0}`,
   `Papers.arxiv_2601_00349.prop_d_4_energy_balance` establishes integrability, summability, and
   `re ⟪x, R₀ x⟫ = E[re ⟪x, R_∞ x⟫] + ∑' k, E[A_{k+1}]`,
   `Papers.arxiv_2601_00349.cor_d_4_extinction_tfae` proves the three-way equivalence between
   `ν_x(E_ext(x)) = 1`, `E[re ⟪x, R_∞ x⟫] = 0`, and `∑' k, E[A_{k+1}] = re ⟪x, R₀ x⟫`, and
   `Papers.arxiv_2601_00349.cor_d_4_tail_identity`,
   `Papers.arxiv_2601_00349.integral_wrLimit_eq_sInf`, and
   `Papers.arxiv_2601_00349.tendsto_integral_wrEnergyProcess` establish the depth-`n` tail
   identity and infimum/limit representation.
4. **Non-vacuity witness**: `Papers.arxiv_2601_00349.exists_wrEnergyBalance_witness` instantiates
   the energy balance on `EuclideanSpace ℂ (Fin 2)` with `R₀ = 1`, `re ⟪x, R₀ x⟫ = 5`,
   `E[M_∞] = 0`, and `∑' k, E[A_{k+1}] = 5`.

## Main declarations

* `Papers.arxiv_2601_00349.stronglyMeasurable_inner_wrBranchResidual`,
  `Papers.arxiv_2601_00349.stronglyMeasurable_re_inner_wrBranchResidual`,
  `Papers.arxiv_2601_00349.stronglyMeasurable_inner_wrLimit`,
  `Papers.arxiv_2601_00349.stronglyMeasurable_re_inner_wrLimit`,
  `Papers.arxiv_2601_00349.measurable_re_inner_wrLimit`,
  `Papers.arxiv_2601_00349.measurable_borel_re_inner_wrLimit`,
  `Papers.arxiv_2601_00349.prop_d_1_measurability`.
* `Papers.arxiv_2601_00349.wrEnergyProcess`, `Papers.arxiv_2601_00349.wrEnergyProcess_def`,
  `Papers.arxiv_2601_00349.wrEnergyProcess_zero`,
  `Papers.arxiv_2601_00349.wrEnergyProcess_nonneg`,
  `Papers.arxiv_2601_00349.wrEnergyProcess_antitone`,
  `Papers.arxiv_2601_00349.wrEnergyProcess_le_init`,
  `Papers.arxiv_2601_00349.tendsto_wrEnergyProcess`,
  `Papers.arxiv_2601_00349.stronglyMeasurable_wrEnergyProcess`,
  `Papers.arxiv_2601_00349.integrable_wrEnergyProcess`,
  `Papers.arxiv_2601_00349.integrable_re_inner_wrLimit`,
  `Papers.arxiv_2601_00349.condExp_wrEnergyProcess_succ_ae_eq`,
  `Papers.arxiv_2601_00349.condExp_wrEnergyProcess_succ_le`,
  `Papers.arxiv_2601_00349.supermartingale_wrEnergyProcess`,
  `Papers.arxiv_2601_00349.tendsto_wrEnergyProcess_ae_and_L1`,
  `Papers.arxiv_2601_00349.thm_d_2_energy_supermartingale`.
* `Papers.arxiv_2601_00349.wrExtinctionEvent`, `Papers.arxiv_2601_00349.wrExtinctionEvent_def`,
  `Papers.arxiv_2601_00349.mem_wrExtinctionEvent_iff`,
  `Papers.arxiv_2601_00349.measurableSet_wrExtinctionEvent`,
  `Papers.arxiv_2601_00349.stronglyMeasurable_wrScalarDiss`,
  `Papers.arxiv_2601_00349.integrable_wrScalarDiss`,
  `Papers.arxiv_2601_00349.prop_d_4_energy_balance`,
  `Papers.arxiv_2601_00349.wrEnergyMeasure_real_wrExtinctionEvent_eq_one_iff`,
  `Papers.arxiv_2601_00349.cor_d_4_extinction_tfae`,
  `Papers.arxiv_2601_00349.cor_d_4_tail_identity`,
  `Papers.arxiv_2601_00349.antitone_integral_wrEnergyProcess`,
  `Papers.arxiv_2601_00349.integral_wrLimit_eq_sInf`,
  `Papers.arxiv_2601_00349.tendsto_integral_wrEnergyProcess`.
* `Papers.arxiv_2601_00349.exists_wrEnergyBalance_witness`.

## Source correspondence

Corresponds to `wr-frame.tex` (`arXiv:2601.00349`), Section 4
(, lines 634--874):
* : `stronglyMeasurable_inner_wrBranchResidual`,
  `stronglyMeasurable_re_inner_wrBranchResidual`, `stronglyMeasurable_inner_wrLimit`,
  `stronglyMeasurable_re_inner_wrLimit`, `measurable_re_inner_wrLimit`,
  `measurable_borel_re_inner_wrLimit`, `prop_d_1_measurability`.
* `\eqref{eq:d-1}` and : `wrEnergyProcess`, `wrEnergyProcess_def`,
  `wrEnergyProcess_zero`, `wrEnergyProcess_nonneg`, `wrEnergyProcess_antitone`,
  `wrEnergyProcess_le_init`, `tendsto_wrEnergyProcess`, `stronglyMeasurable_wrEnergyProcess`,
  `integrable_wrEnergyProcess`, `condExp_wrEnergyProcess_succ_ae_eq`,
  `condExp_wrEnergyProcess_succ_le`, `supermartingale_wrEnergyProcess`,
  `tendsto_wrEnergyProcess_ae_and_L1`, `thm_d_2_energy_supermartingale`.
*  and `Corollary` (lines 783--873): `wrExtinctionEvent`,
  `wrExtinctionEvent_def`, `mem_wrExtinctionEvent_iff`, `measurableSet_wrExtinctionEvent`,
  `stronglyMeasurable_wrScalarDiss`, `integrable_wrScalarDiss`, `integrable_re_inner_wrLimit`,
  `prop_d_4_energy_balance`, `wrEnergyMeasure_real_wrExtinctionEvent_eq_one_iff`,
  `cor_d_4_extinction_tfae`, `cor_d_4_tail_identity`, `antitone_integral_wrEnergyProcess`,
  `integral_wrLimit_eq_sInf`, `tendsto_integral_wrEnergyProcess`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_00349

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal InnerProductSpace InnerProduct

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

private lemma nonempty_fin_of_sum_eq_one {m : ℕ} {q : Fin m → ℝ} (hq_sum : ∑ j, q j = 1) :
    Nonempty (Fin m) := by
  by_contra hE
  rw [not_nonempty_iff] at hE
  simp at hq_sum

end Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. Measurability and Random Boundary Operators -/

section BoundaryMeasurability

variable {m : ℕ}

/-- For every `x y : H` and depth `n`, the matrix element `ω ↦ ⟪x, wrBranchResidual R₀ P ω n y⟫_ℂ`
is strongly measurable with respect to the `n`-th prefix σ-algebra. -/
theorem stronglyMeasurable_inner_wrBranchResidual (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (x y : H) (n : ℕ) :
    StronglyMeasurable[ProbabilityTheory.prefixFiltration (Fin m) n]
      (fun ω ↦ ⟪x, wrBranchResidual R₀ P ω n y⟫_ℂ) := by
  have hcomp :
      (fun ω : ℕ → Fin m ↦ ⟪x, wrBranchResidual R₀ P ω n y⟫_ℂ) =
        fun ω ↦ (fun w ↦ ⟪x, wrResidual R₀ P w y⟫_ℂ) (ProbabilityTheory.prefixList n ω) := by
    ext ω
    rw [wrBranchResidual_def]
  rw [hcomp]
  exact ProbabilityTheory.stronglyMeasurable_comp_prefixList n
    (fun w ↦ ⟪x, wrResidual R₀ P w y⟫_ℂ)

/-- For every `x y : H` and depth `n`, the real part `ω ↦ re ⟪x, wrBranchResidual R₀ P ω n y⟫_ℂ`
is strongly measurable with respect to the `n`-th prefix σ-algebra. -/
theorem stronglyMeasurable_re_inner_wrBranchResidual (R₀ : H →L[ℂ] H)
    (P : Fin m → (H →L[ℂ] H)) (x y : H) (n : ℕ) :
    StronglyMeasurable[ProbabilityTheory.prefixFiltration (Fin m) n]
      (fun ω ↦ RCLike.re ⟪x, wrBranchResidual R₀ P ω n y⟫_ℂ) :=
  (RCLike.reCLM (K := ℂ)).continuous.comp_stronglyMeasurable
    (stronglyMeasurable_inner_wrBranchResidual R₀ P x y n)

/-- For every `x y : H`, the boundary matrix element `ω ↦ ⟪x, wrLimit R₀ P ω y⟫_ℂ` is strongly
measurable with respect to `⨆ n, prefixFiltration (Fin m) n`. -/
theorem stronglyMeasurable_inner_wrLimit {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (x y : H) :
    StronglyMeasurable[⨆ n, ProbabilityTheory.prefixFiltration (Fin m) n]
      (fun ω ↦ ⟪x, wrLimit R₀ P ω y⟫_ℂ) := by
  exact stronglyMeasurable_of_tendsto (atTop : Filter ℕ)
    (fun n ↦ (stronglyMeasurable_inner_wrBranchResidual R₀ P x y n).mono
      (le_iSup (ProbabilityTheory.prefixFiltration (Fin m)) n))
    (tendsto_pi_nhds.mpr fun ω ↦
      (tendsto_const_nhds (x := x)).inner (tendsto_wrBranchResidual_sot hR₀ hP ω y))

/-- For every `x y : H`, `ω ↦ re ⟪x, wrLimit R₀ P ω y⟫_ℂ` is strongly measurable with respect to
`⨆ n, prefixFiltration (Fin m) n`. -/
theorem stronglyMeasurable_re_inner_wrLimit {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (x y : H) :
    StronglyMeasurable[⨆ n, ProbabilityTheory.prefixFiltration (Fin m) n]
      (fun ω ↦ RCLike.re ⟪x, wrLimit R₀ P ω y⟫_ℂ) :=
  (RCLike.reCLM (K := ℂ)).continuous.comp_stronglyMeasurable
    (stronglyMeasurable_inner_wrLimit hR₀ hP x y)

/-- For every `x y : H`, `ω ↦ re ⟪x, wrLimit R₀ P ω y⟫_ℂ` is measurable with respect to the
product σ-algebra `MeasurableSpace.pi` on `ℕ → Fin m`. -/
theorem measurable_re_inner_wrLimit {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (x y : H) :
    Measurable (fun ω : ℕ → Fin m ↦ RCLike.re ⟪x, wrLimit R₀ P ω y⟫_ℂ) :=
  (stronglyMeasurable_re_inner_wrLimit hR₀ hP x y).measurable.mono
    (le_of_eq (ProbabilityTheory.iSup_prefixFiltration_eq_pi (Fin m))) le_rfl

/-- For every `x y : H`, `ω ↦ re ⟪x, wrLimit R₀ P ω y⟫_ℂ` is measurable with respect to the Borel
σ-algebra `borel (ℕ → Fin m)`. -/
theorem measurable_borel_re_inner_wrLimit {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (x y : H) :
    @Measurable (ℕ → Fin m) ℝ (borel (ℕ → Fin m)) inferInstance
      (fun ω ↦ RCLike.re ⟪x, wrLimit R₀ P ω y⟫_ℂ) := by
  have hm : borel (ℕ → Fin m) = MeasurableSpace.pi :=
    ProbabilityTheory.borel_eq_pi_of_finite_discrete (Fin m)
  exact (measurable_re_inner_wrLimit hR₀ hP x y).mono (le_of_eq hm.symm) le_rfl

/-- **Measurability of WR boundary operators**: finite-horizon matrix elements `⟪u, R_{ω|_n} v⟫`
are `ℱ_n`-measurable, boundary matrix elements `⟪u, R_∞(ω) v⟫` are `ℱ_∞`-measurable and
product/Borel measurable, and `ω ↦ re ⟪x, R_∞(ω) x⟫` is nonnegative and `ν_x`-measurable. -/
theorem prop_d_1_measurability {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    (∀ (u v : H) (n : ℕ),
        StronglyMeasurable[ProbabilityTheory.prefixFiltration (Fin m) n]
          (fun ω ↦ ⟪u, wrBranchResidual R₀ P ω n v⟫_ℂ) ∧
        StronglyMeasurable[ProbabilityTheory.prefixFiltration (Fin m) n]
          (fun ω ↦ RCLike.re ⟪u, wrBranchResidual R₀ P ω n v⟫_ℂ)) ∧
      (∀ u v : H,
        StronglyMeasurable[⨆ n, ProbabilityTheory.prefixFiltration (Fin m) n]
          (fun ω ↦ ⟪u, wrLimit R₀ P ω v⟫_ℂ) ∧
        StronglyMeasurable[⨆ n, ProbabilityTheory.prefixFiltration (Fin m) n]
          (fun ω ↦ RCLike.re ⟪u, wrLimit R₀ P ω v⟫_ℂ) ∧
        Measurable (fun ω : ℕ → Fin m ↦ RCLike.re ⟪u, wrLimit R₀ P ω v⟫_ℂ) ∧
        @Measurable (ℕ → Fin m) ℝ (borel (ℕ → Fin m)) inferInstance
          (fun ω ↦ RCLike.re ⟪u, wrLimit R₀ P ω v⟫_ℂ)) ∧
      (∀ ω : ℕ → Fin m, 0 ≤ RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ) ∧
      Measurable (fun ω : ℕ → Fin m ↦ RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ) ∧
      AEMeasurable (fun ω : ℕ → Fin m ↦ RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ)
        (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) ∧
      AEStronglyMeasurable (fun ω : ℕ → Fin m ↦ RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ)
        (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) := by
  have hm : Measurable (fun ω : ℕ → Fin m ↦ RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ) :=
    measurable_re_inner_wrLimit hR₀ hP x x
  exact ⟨fun u v n ↦ ⟨stronglyMeasurable_inner_wrBranchResidual R₀ P u v n,
      stronglyMeasurable_re_inner_wrBranchResidual R₀ P u v n⟩,
    fun u v ↦ ⟨stronglyMeasurable_inner_wrLimit hR₀ hP u v,
      stronglyMeasurable_re_inner_wrLimit hR₀ hP u v,
      measurable_re_inner_wrLimit hR₀ hP u v,
      measurable_borel_re_inner_wrLimit hR₀ hP u v⟩,
    fun ω ↦ re_inner_right_nonneg_of_nonneg (wrLimit_nonneg hR₀ hP ω) x,
    hm, hm.aemeasurable, hm.aestronglyMeasurable⟩

end BoundaryMeasurability

/-! ### 2. Energy Supermartingale and Boundary Limit -/

section EnergySupermartingale

variable {m : ℕ}

/-- The residual energy process `M_n(ω) := re ⟪x, R_{ω|_n} x⟫` along infinite branches
`ω : ℕ → Fin m`. -/
noncomputable def wrEnergyProcess (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (n : ℕ) (ω : ℕ → Fin m) : ℝ :=
  RCLike.re ⟪x, wrBranchResidual R₀ P ω n x⟫_ℂ

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrEnergyProcess`. -/
theorem wrEnergyProcess_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (n : ℕ) (ω : ℕ → Fin m) :
    wrEnergyProcess R₀ P x n ω = RCLike.re ⟪x, wrBranchResidual R₀ P ω n x⟫_ℂ := rfl

/-- At time `0`, `wrEnergyProcess R₀ P x 0 ω` equals `RCLike.re ⟪x, R₀ x⟫_ℂ`. -/
@[simp, grind =]
theorem wrEnergyProcess_zero (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (ω : ℕ → Fin m) :
    wrEnergyProcess R₀ P x 0 ω = RCLike.re ⟪x, R₀ x⟫_ℂ := by
  rw [wrEnergyProcess_def, wrBranchResidual_zero]

/-- Every value `wrEnergyProcess R₀ P x n ω` is nonnegative when `0 ≤ R₀` and each `P j` is a
star projection. -/
theorem wrEnergyProcess_nonneg {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (x : H) (n : ℕ) (ω : ℕ → Fin m) :
    0 ≤ wrEnergyProcess R₀ P x n ω :=
  re_inner_right_nonneg_of_nonneg (wrBranchResidual_nonneg hR₀ hP ω n) x

/-- Along every branch `ω`, `n ↦ wrEnergyProcess R₀ P x n ω` is antitone. -/
theorem wrEnergyProcess_antitone {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (x : H) (ω : ℕ → Fin m) :
    Antitone (fun n ↦ wrEnergyProcess R₀ P x n ω) :=
  antitone_re_inner_wrBranchResidual hR₀ hP ω x

/-- Every value `wrEnergyProcess R₀ P x n ω` is bounded above by `RCLike.re ⟪x, R₀ x⟫_ℂ`. -/
theorem wrEnergyProcess_le_init {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (x : H) (n : ℕ) (ω : ℕ → Fin m) :
    wrEnergyProcess R₀ P x n ω ≤ RCLike.re ⟪x, R₀ x⟫_ℂ := by
  simpa using wrEnergyProcess_antitone hR₀ hP x ω (Nat.zero_le n)

/-- Pointwise convergence of `n ↦ wrEnergyProcess R₀ P x n ω` to `re ⟪x, wrLimit R₀ P ω x⟫_ℂ`. -/
theorem tendsto_wrEnergyProcess {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (x : H) (ω : ℕ → Fin m) :
    Tendsto (fun n ↦ wrEnergyProcess R₀ P x n ω) atTop
      (𝓝 (RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ)) :=
  tendsto_re_inner_wrBranchResidual hR₀ hP ω x

/-- `wrEnergyProcess R₀ P x n` is strongly measurable with respect to
`prefixFiltration (Fin m) n`. -/
theorem stronglyMeasurable_wrEnergyProcess (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (x : H) (n : ℕ) :
    StronglyMeasurable[ProbabilityTheory.prefixFiltration (Fin m) n] (wrEnergyProcess R₀ P x n) :=
  stronglyMeasurable_re_inner_wrBranchResidual R₀ P x x n

private lemma wrEnergyProcess_eq_comp_prefixList (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (x : H) (n : ℕ) :
    wrEnergyProcess R₀ P x n =
      fun ω ↦ RCLike.re ⟪x, wrResidual R₀ P (ProbabilityTheory.prefixList n ω) x⟫_ℂ := by
  ext ω
  rw [wrEnergyProcess_def, wrBranchResidual_def]

private lemma integrable_comp_prefixList_wr (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) (n : ℕ) (g : List (Fin m) → ℝ) :
    Integrable (fun ω ↦ g (ProbabilityTheory.prefixList n ω))
      (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) := by
  have hm_ne : Nonempty (Fin m) := nonempty_fin_of_sum_eq_one hq_sum
  have hsm : StronglyMeasurable (fun ω : ℕ → Fin m ↦ g (ProbabilityTheory.prefixList n ω)) :=
    (ProbabilityTheory.stronglyMeasurable_comp_prefixList n g).mono
      ((ProbabilityTheory.prefixFiltration (Fin m)).le n)
  let M : ℝ := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr
      ⟨⟨ProbabilityTheory.prefixList n (fun _ ↦ Classical.arbitrary (Fin m)),
        ProbabilityTheory.length_prefixList n _⟩⟩)
    (fun w : {w : List (Fin m) // w.length = n} ↦ ‖g w.1‖)
  exact Integrable.of_bound hsm.aestronglyMeasurable M (Eventually.of_forall fun ω ↦
    Finset.le_sup' (fun w : {w : List (Fin m) // w.length = n} ↦ ‖g w.1‖)
      (Finset.mem_univ
        ⟨ProbabilityTheory.prefixList n ω, ProbabilityTheory.length_prefixList n ω⟩))

/-- `wrEnergyProcess R₀ P x n` is integrable under the energy-biased WR path measure `ν_x`. -/
theorem integrable_wrEnergyProcess (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) (n : ℕ) :
    Integrable (wrEnergyProcess R₀ P x n) (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) := by
  rw [wrEnergyProcess_eq_comp_prefixList]
  exact integrable_comp_prefixList_wr R₀ P x q hP hq_nonneg hq_sum n
    (fun w ↦ RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ)

/-- The boundary energy `ω ↦ re ⟪x, wrLimit R₀ P ω x⟫_ℂ` is integrable under `ν_x`. -/
theorem integrable_re_inner_wrLimit {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    Integrable (fun ω ↦ RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ)
      (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) := by
  have hsm : StronglyMeasurable (fun ω ↦ RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ) :=
    (stronglyMeasurable_re_inner_wrLimit hR₀ hP x x).mono
      (iSup_le (ProbabilityTheory.prefixFiltration (Fin m)).le)
  refine Integrable.of_bound hsm.aestronglyMeasurable (RCLike.re ⟪x, R₀ x⟫_ℂ)
    (Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ :=
    re_inner_right_nonneg_of_nonneg (wrLimit_nonneg hR₀ hP ω) x
  have hle : RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ ≤ RCLike.re ⟪x, R₀ x⟫_ℂ :=
    re_inner_right_le_of_le (wrLimit_le_init hR₀ hP ω) x
  rw [Real.norm_of_nonneg hnn]
  exact hle

/-- Explicit one-step conditional expectation formula for `wrEnergyProcess R₀ P x (n + 1)` given
`prefixFiltration (Fin m) n` under `ν_x`. -/
theorem condExp_wrEnergyProcess_succ_ae_eq (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (x : H) (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) (n : ℕ) :
    (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum)[wrEnergyProcess R₀ P x (n + 1) |
        ProbabilityTheory.prefixFiltration (Fin m) n]
      =ᵐ[wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum]
        fun ω ↦ ∑ j : Fin m,
          wrEnergyProb R₀ P x q (ProbabilityTheory.prefixList n ω) j *
            RCLike.re ⟪x, wrResidual R₀ P (ProbabilityTheory.prefixList n ω ++ [j]) x⟫_ℂ := by
  have hcond := ProbabilityTheory.condExp_comp_prefixList_succ (wrEnergyProb R₀ P x q)
    (wrEnergyProb_nonneg hP hq_nonneg) (sum_wrEnergyProb_eq_one hq_sum) n
    (fun w ↦ RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ)
  have hcongr :
      (fun ω ↦ RCLike.re ⟪x, wrResidual R₀ P (ProbabilityTheory.prefixList (n + 1) ω) x⟫_ℂ) =
        wrEnergyProcess R₀ P x (n + 1) := (wrEnergyProcess_eq_comp_prefixList R₀ P x (n + 1)).symm
  rw [wrEnergyMeasure_def]
  change (ProbabilityTheory.treePathMeasure (wrEnergyProb R₀ P x q)
      (wrEnergyProb_nonneg hP hq_nonneg) (sum_wrEnergyProb_eq_one hq_sum))[
      fun ω ↦ RCLike.re ⟪x, wrResidual R₀ P (ProbabilityTheory.prefixList (n + 1) ω) x⟫_ℂ |
      ProbabilityTheory.prefixFiltration (Fin m) n]
    =ᵐ[_] _ at hcond
  rwa [hcongr] at hcond

/-- One-step supermartingale inequality `ν_x[M_{n+1} | ℱ_n] ≤ M_n` almost surely. -/
theorem condExp_wrEnergyProcess_succ_le {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) (n : ℕ) :
    (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum)[wrEnergyProcess R₀ P x (n + 1) |
        ProbabilityTheory.prefixFiltration (Fin m) n]
      ≤ᵐ[wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum]
        wrEnergyProcess R₀ P x n := by
  filter_upwards [condExp_wrEnergyProcess_succ_ae_eq R₀ P x q hP hq_nonneg hq_sum n] with ω hω
  rw [hω, wrEnergyProcess_def, wrBranchResidual_def]
  set w := ProbabilityTheory.prefixList n ω
  calc ∑ j : Fin m, wrEnergyProb R₀ P x q w j * RCLike.re ⟪x, wrResidual R₀ P (w ++ [j]) x⟫_ℂ
      ≤ ∑ j : Fin m, wrEnergyProb R₀ P x q w j * RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
          (wrEnergyProb_nonneg hP hq_nonneg w j)
        exact re_inner_right_le_of_le (wrResidual_append_singleton_le hR₀ hP w j) x
    _ = (∑ j : Fin m, wrEnergyProb R₀ P x q w j) * RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ :=
        (Finset.sum_mul _ _ _).symm
    _ = RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ := by
        rw [sum_wrEnergyProb_eq_one hq_sum w, one_mul]

/-- The residual energy process `wrEnergyProcess R₀ P x` is a supermartingale with respect to
`(ν_x, prefixFiltration (Fin m))`. -/
theorem supermartingale_wrEnergyProcess {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    Supermartingale (wrEnergyProcess R₀ P x) (ProbabilityTheory.prefixFiltration (Fin m))
      (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) :=
  supermartingale_nat (fun n ↦ stronglyMeasurable_wrEnergyProcess R₀ P x n)
    (fun n ↦ integrable_wrEnergyProcess R₀ P x q hP hq_nonneg hq_sum n)
    (fun n ↦ condExp_wrEnergyProcess_succ_le hR₀ hP x q hq_nonneg hq_sum n)

private lemma uniformIntegrable_neg_wrEnergyProcess {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (x : H)
    (q : Fin m → ℝ) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    UniformIntegrable (-(wrEnergyProcess R₀ P x)) 1
      (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) := by
  let μ := wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum
  refine uniformIntegrable_of (p := 1) le_rfl ENNReal.one_ne_top (fun n ↦ ?_) fun ε hε ↦ ?_
  · exact ((stronglyMeasurable_wrEnergyProcess R₀ P x n).neg.mono
      ((ProbabilityTheory.prefixFiltration (Fin m)).le n)).aestronglyMeasurable
  · let C : ℝ≥0 := (RCLike.re ⟪x, R₀ x⟫_ℂ).toNNReal + 1
    refine ⟨C, fun n ↦ ?_⟩
    have hempty : {ω : ℕ → Fin m | C ≤ ‖(-wrEnergyProcess R₀ P x) n ω‖₊} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        Pi.neg_apply, nnNorm_neg]
      have hnn := wrEnergyProcess_nonneg hR₀ hP x n ω
      have hle := wrEnergyProcess_le_init hR₀ hP x n ω
      rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_of_nonneg hnn]
      have hx_nn : 0 ≤ RCLike.re ⟪x, R₀ x⟫_ℂ := re_inner_right_nonneg_of_nonneg hR₀ x
      have hC_val : (C : ℝ) = RCLike.re ⟪x, R₀ x⟫_ℂ + 1 := by
        change ((Real.toNNReal (RCLike.re ⟪x, R₀ x⟫_ℂ) + 1 : ℝ≥0) : ℝ) = _
        rw [NNReal.coe_add, Real.coe_toNNReal _ hx_nn, NNReal.coe_one]
      linarith
    rw [hempty, Set.indicator_empty]
    change eLpNorm (0 : (ℕ → Fin m) → ℝ) 1 μ ≤ ε
    rw [eLpNorm_zero]
    exact zero_le

/-- **Almost-sure and `L¹(ν_x)` convergence** of the energy supermartingale `M_n` to
`ω ↦ re ⟪x, wrLimit R₀ P ω x⟫_ℂ` (both in `eLpNorm ... 1` and Bochner `L¹` norm integral). -/
theorem tendsto_wrEnergyProcess_ae_and_L1 {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    (∀ᵐ ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum),
        Tendsto (fun n ↦ wrEnergyProcess R₀ P x n ω) atTop
          (𝓝 (RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ))) ∧
      Tendsto (fun n ↦ eLpNorm
          (fun ω ↦ wrEnergyProcess R₀ P x n ω - RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ) 1
          (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦
          ∫ ω, ‖wrEnergyProcess R₀ P x n ω - RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ‖
            ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum))
        atTop (𝓝 0) := by
  let μ := wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum
  let ℱ := ProbabilityTheory.prefixFiltration (Fin m)
  have hsub : Submartingale (-wrEnergyProcess R₀ P x) ℱ μ :=
    (supermartingale_wrEnergyProcess hR₀ hP x q hq_nonneg hq_sum).neg
  have hunif : UniformIntegrable (-wrEnergyProcess R₀ P x) 1 μ :=
    uniformIntegrable_neg_wrEnergyProcess hR₀ hP x q hq_nonneg hq_sum
  have hlim_conv := hsub.tendsto_eLpNorm_one_limitProcess hunif
  have hlim_eq : ℱ.limitProcess (-wrEnergyProcess R₀ P x) μ =ᵐ[μ]
      fun ω ↦ -RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ :=
    ℱ.limitProcess_ae_eq
      (stronglyMeasurable_re_inner_wrLimit hR₀ hP x x).neg
      (Eventually.of_forall fun ω ↦ (tendsto_wrEnergyProcess hR₀ hP x ω).neg)
  have hL1 : Tendsto (fun n ↦ eLpNorm
      (fun ω ↦ wrEnergyProcess R₀ P x n ω - RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ) 1 μ)
      atTop (𝓝 0) := by
    refine hlim_conv.congr fun n ↦ ?_
    rw [← eLpNorm_neg]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hlim_eq] with ω hω
    simp only [Pi.neg_apply, Pi.sub_apply, hω]
    ring
  have hint_lim : Integrable (fun ω ↦ RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ) μ :=
    integrable_re_inner_wrLimit hR₀ hP x q hq_nonneg hq_sum
  have hnorm_tend : Tendsto (fun n ↦
      ∫ ω, ‖wrEnergyProcess R₀ P x n ω - RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ‖ ∂μ)
      atTop (𝓝 0) := by
    have htoReal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1
    simp only [ENNReal.toReal_zero, Function.comp_def] at htoReal
    refine htoReal.congr fun n ↦ ?_
    have hdiff_int :
        Integrable (wrEnergyProcess R₀ P x n - fun ω ↦ RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ) μ :=
      (integrable_wrEnergyProcess R₀ P x q hP hq_nonneg hq_sum n).sub hint_lim
    change (eLpNorm (wrEnergyProcess R₀ P x n -
        fun ω ↦ RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ) 1 μ).toReal =
      ∫ ω, ‖(wrEnergyProcess R₀ P x n - fun ω ↦ RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ) ω‖ ∂μ
    rw [eLpNorm_one_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable]
  exact ⟨Eventually.of_forall (tendsto_wrEnergyProcess hR₀ hP x), hL1, hnorm_tend⟩

/-- **Energy supermartingale theorem**: `M_n(ω) := re ⟪x, R_{ω|_n} x⟫` is a bounded nonnegative
`(ν_x, ℱ_n)`-supermartingale (`0 ≤ M_n ≤ re ⟪x, R₀ x⟫`) converging `ν_x`-almost surely and in
`L¹(ν_x)` to an integrable limit `M_∞` matching `re ⟪x, R_∞(ω) x⟫` almost everywhere. -/
theorem thm_d_2_energy_supermartingale {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    Supermartingale (wrEnergyProcess R₀ P x) (ProbabilityTheory.prefixFiltration (Fin m))
        (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) ∧
      (∀ n : ℕ,
        StronglyMeasurable[ProbabilityTheory.prefixFiltration (Fin m) n]
          (wrEnergyProcess R₀ P x n) ∧
        ∀ ω, 0 ≤ wrEnergyProcess R₀ P x n ω ∧
          wrEnergyProcess R₀ P x n ω ≤ RCLike.re ⟪x, R₀ x⟫_ℂ) ∧
      (∀ n : ℕ,
        (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum)[wrEnergyProcess R₀ P x (n + 1) |
            ProbabilityTheory.prefixFiltration (Fin m) n]
          ≤ᵐ[wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum]
            wrEnergyProcess R₀ P x n) ∧
      (∃ M_inf : (ℕ → Fin m) → ℝ,
        Integrable M_inf (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) ∧
        (∀ᵐ ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum),
          Tendsto (fun n ↦ wrEnergyProcess R₀ P x n ω) atTop (𝓝 (M_inf ω))) ∧
        Tendsto (fun n ↦
            eLpNorm (fun ω ↦ wrEnergyProcess R₀ P x n ω - M_inf ω) 1
              (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum))
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦
            ∫ ω, ‖wrEnergyProcess R₀ P x n ω - M_inf ω‖
              ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum))
          atTop (𝓝 0) ∧
        (∀ᵐ ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum),
          M_inf ω = RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ)) := by
  have hconv := tendsto_wrEnergyProcess_ae_and_L1 hR₀ hP x q hq_nonneg hq_sum
  refine ⟨supermartingale_wrEnergyProcess hR₀ hP x q hq_nonneg hq_sum,
    fun n ↦ ⟨stronglyMeasurable_wrEnergyProcess R₀ P x n,
      fun ω ↦ ⟨wrEnergyProcess_nonneg hR₀ hP x n ω, wrEnergyProcess_le_init hR₀ hP x n ω⟩⟩,
    fun n ↦ condExp_wrEnergyProcess_succ_le hR₀ hP x q hq_nonneg hq_sum n,
    fun ω ↦ RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ,
    integrable_re_inner_wrLimit hR₀ hP x q hq_nonneg hq_sum,
    hconv.1, hconv.2.1, hconv.2.2, Eventually.of_forall fun _ ↦ rfl⟩

end EnergySupermartingale

/-! ### 3. Expected Energy Balance, Extinction Equivalence, and Tail Identities -/

section EnergyBalance

variable {m : ℕ}

/-- The `x`-energy extinction event `E_ext(x) := {ω | re ⟪x, R_∞(ω) x⟫ = 0}`. -/
def wrExtinctionEvent (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H) :
    Set (ℕ → Fin m) :=
  {ω | RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ = 0}

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrExtinctionEvent`. -/
theorem wrExtinctionEvent_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H) :
    wrExtinctionEvent R₀ P x = {ω | RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ = 0} := rfl

/-- Membership characterization for `Papers.arxiv_2601_00349.wrExtinctionEvent`. -/
@[simp, grind =]
theorem mem_wrExtinctionEvent_iff (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (ω : ℕ → Fin m) :
    ω ∈ wrExtinctionEvent R₀ P x ↔ RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ = 0 := Iff.rfl

/-- `wrExtinctionEvent R₀ P x` is measurable in `MeasurableSpace.pi` when `0 ≤ R₀` and each
`P j` is a star projection. -/
theorem measurableSet_wrExtinctionEvent {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (x : H) :
    MeasurableSet (wrExtinctionEvent R₀ P x) :=
  (measurable_re_inner_wrLimit hR₀ hP x x) (measurableSet_singleton 0)

/-- Each step-`k` scalar dissipation `ω ↦ wrScalarDiss R₀ P x ω k` is strongly measurable with
respect to `prefixFiltration (Fin m) k`. -/
theorem stronglyMeasurable_wrScalarDiss (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (k : ℕ) :
    StronglyMeasurable[ProbabilityTheory.prefixFiltration (Fin m) k]
      (fun ω ↦ wrScalarDiss R₀ P x ω k) := by
  cases k with
  | zero =>
    have h0 : (fun ω : ℕ → Fin m ↦ wrScalarDiss R₀ P x ω 0) = fun _ ↦ 0 := by
      ext ω
      exact wrScalarDiss_zero R₀ P x ω
    rw [h0]
    exact stronglyMeasurable_const
  | succ k =>
    have hcomp :
        (fun ω : ℕ → Fin m ↦ wrScalarDiss R₀ P x ω (k + 1)) =
          fun ω ↦ (fun w ↦ RCLike.re ⟪x, wrWordDissipated R₀ P w x⟫_ℂ)
            (ProbabilityTheory.prefixList (k + 1) ω) := by
      ext ω
      rw [wrScalarDiss_def, wrBranchDissipated_succ_eq_wrWordDissipated]
    rw [hcomp]
    exact ProbabilityTheory.stronglyMeasurable_comp_prefixList (k + 1)
      (fun w ↦ RCLike.re ⟪x, wrWordDissipated R₀ P w x⟫_ℂ)

/-- Each step-`k` scalar dissipation `ω ↦ wrScalarDiss R₀ P x ω k` is integrable under `ν_x`. -/
theorem integrable_wrScalarDiss (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) (k : ℕ) :
    Integrable (fun ω ↦ wrScalarDiss R₀ P x ω k)
      (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) := by
  cases k with
  | zero =>
    have h0 : (fun ω : ℕ → Fin m ↦ wrScalarDiss R₀ P x ω 0) = fun _ ↦ 0 := by
      ext ω
      exact wrScalarDiss_zero R₀ P x ω
    rw [h0]
    exact integrable_zero _ _ _
  | succ k =>
    have hcomp :
        (fun ω : ℕ → Fin m ↦ wrScalarDiss R₀ P x ω (k + 1)) =
          fun ω ↦ (fun w ↦ RCLike.re ⟪x, wrWordDissipated R₀ P w x⟫_ℂ)
            (ProbabilityTheory.prefixList (k + 1) ω) := by
      ext ω
      rw [wrScalarDiss_def, wrBranchDissipated_succ_eq_wrWordDissipated]
    rw [hcomp]
    exact integrable_comp_prefixList_wr R₀ P x q hP hq_nonneg hq_sum (k + 1)
      (fun w ↦ RCLike.re ⟪x, wrWordDissipated R₀ P w x⟫_ℂ)

/-- Expectation convergence `E[M_n] → E[re ⟪x, wrLimit R₀ P · x⟫]` under `ν_x`. -/
theorem tendsto_integral_wrEnergyProcess {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, wrEnergyProcess R₀ P x n ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum))
      atTop
      (𝓝 (∫ ω, RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ
        ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum))) := by
  let μ := wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum
  have hint_lim : Integrable (fun ω ↦ RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ) μ :=
    integrable_re_inner_wrLimit hR₀ hP x q hq_nonneg hq_sum
  have hnorm_tend := (tendsto_wrEnergyProcess_ae_and_L1 hR₀ hP x q hq_nonneg hq_sum).2.2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_tend
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [← integral_sub (integrable_wrEnergyProcess R₀ P x q hP hq_nonneg hq_sum n) hint_lim]
  exact norm_integral_le_integral_norm _

/-- The expected residual energies `n ↦ E[M_n]` form an antitone sequence in `ℕ`. -/
theorem antitone_integral_wrEnergyProcess {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    Antitone (fun n : ℕ ↦
      ∫ ω, wrEnergyProcess R₀ P x n ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum)) := by
  intro a b hab
  exact integral_mono (integrable_wrEnergyProcess R₀ P x q hP hq_nonneg hq_sum b)
    (integrable_wrEnergyProcess R₀ P x q hP hq_nonneg hq_sum a)
    fun ω ↦ wrEnergyProcess_antitone hR₀ hP x ω hab

/-- Infimum representation `E[re ⟪x, R_∞ x⟫] = sInf (Set.range fun n ↦ E[M_n])`. -/
theorem integral_wrLimit_eq_sInf {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    ∫ ω, RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) =
      sInf (Set.range fun n : ℕ ↦
        ∫ ω, wrEnergyProcess R₀ P x n ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum)) := by
  let μ := wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum
  let f : ℕ → ℝ := fun n ↦ ∫ ω, wrEnergyProcess R₀ P x n ω ∂μ
  have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  have hbdd : BddBelow (Set.range f) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact integral_nonneg (wrEnergyProcess_nonneg hR₀ hP x n)⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne ?_
    rintro _ ⟨n, rfl⟩
    exact integral_mono (integrable_re_inner_wrLimit hR₀ hP x q hq_nonneg hq_sum)
      (integrable_wrEnergyProcess R₀ P x q hP hq_nonneg hq_sum n)
      fun ω ↦ re_inner_right_le_of_le (wrLimit_le_wrBranchResidual hR₀ hP ω n) x
  · exact ge_of_tendsto (tendsto_integral_wrEnergyProcess hR₀ hP x q hq_nonneg hq_sum)
      (Eventually.of_forall fun n ↦ csInf_le hbdd ⟨n, rfl⟩)

private lemma sum_wrScalarDiss_shift_range {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (x : H) (ω : ℕ → Fin m) (n N : ℕ) :
    ∑ k ∈ Finset.range N, wrScalarDiss R₀ P x ω (n + 1 + k) =
      wrEnergyProcess R₀ P x n ω - wrEnergyProcess R₀ P x (n + N) ω := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep : wrEnergyProcess R₀ P x (n + N) ω - wrEnergyProcess R₀ P x (n + N + 1) ω =
        wrScalarDiss R₀ P x ω (n + 1 + N) := by
      have hsub := wrBranchResidual_sub_succ hR₀ hP ω (n + N)
      have hre := congrArg (fun T : H →L[ℂ] H ↦ RCLike.re ⟪x, T x⟫_ℂ) hsub
      simp only [sub_apply, inner_sub_right, map_sub] at hre
      rw [← wrEnergyProcess_def, ← wrEnergyProcess_def, ← wrScalarDiss_def] at hre
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hre
    rw [Finset.sum_range_succ, ih, ← hstep, ← Nat.add_assoc]
    abel

private lemma hasSum_integral_wrScalarDiss_shift {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) (n : ℕ) :
    HasSum (fun k : ℕ ↦
        ∫ ω, wrScalarDiss R₀ P x ω (n + 1 + k)
          ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum))
      ((∫ ω, wrEnergyProcess R₀ P x n ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum)) -
        ∫ ω, RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ
          ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum)) := by
  let μ := wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦
    integral_nonneg fun ω ↦ wrScalarDiss_nonneg hP x ω (n + 1 + k)) _).2 ?_
  have hcongr :
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ∫ ω, wrScalarDiss R₀ P x ω (n + 1 + k) ∂μ) =
        fun N : ℕ ↦
          (∫ ω, wrEnergyProcess R₀ P x n ω ∂μ) - ∫ ω, wrEnergyProcess R₀ P x (n + N) ω ∂μ := by
    ext N
    rw [← integral_finsetSum _ fun k _ ↦
        integrable_wrScalarDiss R₀ P x q hP hq_nonneg hq_sum (n + 1 + k)]
    have hpt : (fun ω ↦ ∑ k ∈ Finset.range N, wrScalarDiss R₀ P x ω (n + 1 + k)) =
        fun ω ↦ wrEnergyProcess R₀ P x n ω - wrEnergyProcess R₀ P x (n + N) ω := by
      ext ω
      exact sum_wrScalarDiss_shift_range hR₀ hP x ω n N
    rw [hpt, integral_sub (integrable_wrEnergyProcess R₀ P x q hP hq_nonneg hq_sum n)
      (integrable_wrEnergyProcess R₀ P x q hP hq_nonneg hq_sum (n + N))]
  rw [hcongr]
  have hshift :
      Tendsto (fun N : ℕ ↦ ∫ ω, wrEnergyProcess R₀ P x (n + N) ω ∂μ) atTop
        (𝓝 (∫ ω, RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ ∂μ)) := by
    have hbase := (tendsto_integral_wrEnergyProcess hR₀ hP x q hq_nonneg hq_sum).comp
      (tendsto_add_atTop_nat n)
    simpa only [Function.comp_def, Nat.add_comm] using hbase
  exact tendsto_const_nhds.sub hshift

/-- **Energy balance for random WR branches**: for `k ≥ 1`, each `A_k(ω) = re ⟪x, D_k(ω) x⟫` is
nonnegative and `ν_x`-integrable, the series `∑ k, E[A_{k+1}]` is summable with sum
`re ⟪x, R₀ x⟫ - E[re ⟪x, R_∞ x⟫]`, and `re ⟪x, R₀ x⟫ = E[re ⟪x, R_∞ x⟫] + ∑' k, E[A_{k+1}]`. -/
theorem prop_d_4_energy_balance {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    (∀ k : ℕ, 1 ≤ k → (∀ ω, 0 ≤ wrScalarDiss R₀ P x ω k) ∧
        Integrable (fun ω ↦ wrScalarDiss R₀ P x ω k)
          (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum)) ∧
      Summable (fun k : ℕ ↦
        ∫ ω, wrScalarDiss R₀ P x ω (k + 1) ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum)) ∧
      HasSum (fun k : ℕ ↦
          ∫ ω, wrScalarDiss R₀ P x ω (k + 1) ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum))
        (RCLike.re ⟪x, R₀ x⟫_ℂ -
          ∫ ω, RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ
            ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum)) ∧
      RCLike.re ⟪x, R₀ x⟫_ℂ =
        (∫ ω, RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ
            ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum)) +
          ∑' k : ℕ, ∫ ω, wrScalarDiss R₀ P x ω (k + 1)
            ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) := by
  let μ := wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum
  have hhas0 := hasSum_integral_wrScalarDiss_shift hR₀ hP x q hq_nonneg hq_sum 0
  have hint0 : ∫ ω, wrEnergyProcess R₀ P x 0 ω ∂μ = RCLike.re ⟪x, R₀ x⟫_ℂ := by
    simp [wrEnergyProcess_zero, integral_const, probReal_univ]
  have hhas : HasSum (fun k : ℕ ↦ ∫ ω, wrScalarDiss R₀ P x ω (k + 1) ∂μ)
      (RCLike.re ⟪x, R₀ x⟫_ℂ - ∫ ω, RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ ∂μ) := by
    have hcongr : (fun k : ℕ ↦ ∫ ω, wrScalarDiss R₀ P x ω (0 + 1 + k) ∂μ) =
        fun k : ℕ ↦ ∫ ω, wrScalarDiss R₀ P x ω (k + 1) ∂μ := by
      ext k
      rw [Nat.zero_add, Nat.add_comm]
    rwa [hcongr, hint0] at hhas0
  refine ⟨fun k _ ↦ ⟨fun ω ↦ wrScalarDiss_nonneg hP x ω k,
      integrable_wrScalarDiss R₀ P x q hP hq_nonneg hq_sum k⟩,
    hhas.summable, hhas, ?_⟩
  linarith [hhas.tsum_eq]

/-- Real-valued measure equivalence `(ν_x).real (E_ext(x)) = 1 ↔ ν_x (E_ext(x)) = 1`. -/
theorem wrEnergyMeasure_real_wrExtinctionEvent_eq_one_iff (R₀ : H →L[ℂ] H)
    (P : Fin m → (H →L[ℂ] H)) (x : H) (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j))
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum).real (wrExtinctionEvent R₀ P x) = 1 ↔
      wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum (wrExtinctionEvent R₀ P x) = 1 :=
  ENNReal.toReal_eq_one_iff _

/-- **Extinction characterization**: under `ν_x`, full-measure energy extinction
`ν_x(E_ext(x)) = 1`, zero expected boundary energy `E[re ⟪x, R_∞ x⟫] = 0`, and full expected
dissipation `∑' k, E[A_{k+1}] = re ⟪x, R₀ x⟫` are equivalent. -/
theorem cor_d_4_extinction_tfae {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    List.TFAE [
      wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum (wrExtinctionEvent R₀ P x) = 1,
      ∫ ω, RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ
        ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) = 0,
      ∑' k : ℕ, ∫ ω, wrScalarDiss R₀ P x ω (k + 1)
        ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) = RCLike.re ⟪x, R₀ x⟫_ℂ] := by
  let μ := wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum
  have hint_lim : Integrable (fun ω ↦ RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ) μ :=
    integrable_re_inner_wrLimit hR₀ hP x q hq_nonneg hq_sum
  have hbal := (prop_d_4_energy_balance hR₀ hP x q hq_nonneg hq_sum).2.2.2
  tfae_have 1 ↔ 2 := by
    have hnn : ∀ ω, 0 ≤ RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ :=
      fun ω ↦ re_inner_right_nonneg_of_nonneg (wrLimit_nonneg hR₀ hP ω) x
    rw [integral_eq_zero_iff_of_nonneg hnn hint_lim]
    change μ (wrExtinctionEvent R₀ P x) = 1 ↔ ∀ᵐ ω ∂μ, RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ = 0
    rw [← prob_compl_eq_zero_iff (measurableSet_wrExtinctionEvent hR₀ hP x), ae_iff]
    rfl
  tfae_have 2 ↔ 3 := by
    constructor <;> intro h <;> linarith
  tfae_finish

/-- **Depth-`n` tail energy identity**: for every `n : ℕ`,
`E[M_n] = E[re ⟪x, R_∞ x⟫] + ∑' k, E[A_{n + 1 + k}]`. -/
theorem cor_d_4_tail_identity {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) (n : ℕ) :
    ∫ ω, wrEnergyProcess R₀ P x n ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) =
      (∫ ω, RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ
          ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum)) +
        ∑' k : ℕ, ∫ ω, wrScalarDiss R₀ P x ω (n + 1 + k)
          ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) := by
  have hhas := hasSum_integral_wrScalarDiss_shift hR₀ hP x q hq_nonneg hq_sum n
  linarith [hhas.tsum_eq]

end EnergyBalance

/-! ### 4. Non-Vacuity Witness on `EuclideanSpace ℂ (Fin 2)` -/

section Witness

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: with `R₀ = 1`, complementary coordinate star
projections `P 0, P 1`, and `x = e₀ + 2 e₁`, we have `0 < re ⟪x, R₀ x⟫ = 5`, full-measure
energy extinction `ν_x(E_ext(x)) = 1`, `E[M_∞] = 0`, and `∑' k, E[A_{k+1}] = 5`. -/
theorem exists_wrEnergyBalance_witness :
    ∃ (R₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (P : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (x : EuclideanSpace ℂ (Fin 2)) (q : Fin 2 → ℝ)
      (hP : ∀ j, IsStarProjection (P j))
      (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1),
      0 ≤ R₀ ∧ P 0 ≠ 0 ∧ P 1 ≠ 0 ∧ P 0 + P 1 = 1 ∧
      RCLike.re ⟪x, R₀ x⟫_ℂ = 5 ∧ 0 < RCLike.re ⟪x, R₀ x⟫_ℂ ∧
      wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum (wrExtinctionEvent R₀ P x) = 1 ∧
      ∫ ω, RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ
        ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) = 0 ∧
      ∑' k : ℕ, ∫ ω, wrScalarDiss R₀ P x ω (k + 1)
        ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) = 5 := by
  let R₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {e₀}
  let P : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    Fin.cons U.starProjection (Fin.cons Uᗮ.starProjection finZeroElim)
  let x : EuclideanSpace ℂ (Fin 2) := e₀ + (2 : ℂ) • e₁
  let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hR₀ : 0 ≤ R₀ :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have hP : ∀ j, IsStarProjection (P j) := fun j ↦ by fin_cases j <;> simp [P]
  have hq_nonneg : ∀ j, 0 ≤ q j := fun _ ↦ by norm_num [q]
  have hq_sum : ∑ j : Fin 2, q j = 1 := by norm_num [q, Fin.sum_univ_two]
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
    have h0 := congr($h e₀); rw [hP0_e₀, zero_apply] at h0; simp [h0] at hn
  have hP1_ne : P 1 ≠ 0 := fun h ↦ by
    have hn : ‖e₁‖ = 1 := by simp [e₁]
    have h1 := congr($h e₁); rw [hP1_e₁, zero_apply] at h1; simp [h1] at hn
  have hsum_proj : P 0 + P 1 = 1 := by ext v; simp [P]
  have hP0_x : P 0 x = e₀ := by simp [x, map_add, map_smul, hP0_e₀, hP0_e₁]
  have hP1_x : P 1 x = (2 : ℂ) • e₁ := by simp [x, map_add, map_smul, hP1_e₀, hP1_e₁]
  have hnorm_P0x : ‖P 0 x‖ ^ 2 = 1 := by simp [hP0_x, e₀]
  have hnorm_P1x : ‖P 1 x‖ ^ 2 = 4 := by
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
    rw [hP1_x, norm_smul, he₁_norm, mul_one]; norm_num
  have hinit : RCLike.re ⟪x, R₀ x⟫_ℂ = 5 := by
    have hsplit_x : x = P 0 x + P 1 x := by rw [← add_apply, hsum_proj, one_apply_eq_self]
    have hre : RCLike.re ⟪x, R₀ x⟫_ℂ = RCLike.re ⟪x, P 0 x⟫_ℂ + RCLike.re ⟪x, P 1 x⟫_ℂ := by
      calc RCLike.re ⟪x, R₀ x⟫_ℂ
          = RCLike.re ⟪x, x⟫_ℂ := rfl
        _ = RCLike.re ⟪x, P 0 x + P 1 x⟫_ℂ := by rw [← hsplit_x]
        _ = RCLike.re ⟪x, P 0 x⟫_ℂ + RCLike.re ⟪x, P 1 x⟫_ℂ := by rw [inner_add_right, map_add]
    have hre_proj (j : Fin 2) : RCLike.re ⟪x, P j x⟫_ℂ = ‖P j x‖ ^ 2 := by
      have hsq : P j ∘L P j = P j := (hP j).isIdempotentElem.eq
      have hadj : (P j)† = P j := (hP j).isSelfAdjoint.adjoint_eq
      calc RCLike.re ⟪x, P j x⟫_ℂ
          = RCLike.re ⟪x, P j (P j x)⟫_ℂ := by rw [← ContinuousLinearMap.comp_apply, hsq]
        _ = RCLike.re ⟪((P j)†) x, P j x⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_left]
        _ = RCLike.re ⟪P j x, P j x⟫_ℂ := by rw [hadj]
        _ = ‖P j x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (P j x)).symm
    have h0 : RCLike.re ⟪x, P 0 x⟫_ℂ = 1 := (hre_proj 0).trans hnorm_P0x
    have h1 : RCLike.re ⟪x, P 1 x⟫_ℂ = 4 := (hre_proj 1).trans hnorm_P1x
    rw [hre, h0, h1]
    norm_num
  have hinit_pos : 0 < RCLike.re ⟪x, R₀ x⟫_ℂ := by rw [hinit]; norm_num
  have h1sub0 : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - P 0 = P 1 :=
    sub_eq_of_eq_add (by rw [← hsum_proj, add_comm])
  have h1sub1 : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - P 1 = P 0 :=
    sub_eq_of_eq_add hsum_proj.symm
  have hres0 : wrResidual R₀ P [0] = P 1 := by
    change wrResidual 1 P ([] ++ [0]) = P 1
    rw [wrResidual_append_singleton, wrResidual_nil, wrStep_def, ContinuousLinearMap.posSqrt_one]
    change 1 * (1 - P 0) * 1 = P 1
    rw [one_mul, mul_one, h1sub0]
  have hres1 : wrResidual R₀ P [1] = P 0 := by
    change wrResidual 1 P ([] ++ [1]) = P 0
    rw [wrResidual_append_singleton, wrResidual_nil, wrStep_def, ContinuousLinearMap.posSqrt_one]
    change 1 * (1 - P 1) * 1 = P 0
    rw [one_mul, mul_one, h1sub1]
  have hres01 : wrResidual R₀ P [0, 1] = 0 := by
    change wrResidual R₀ P ([0] ++ [1]) = 0
    rw [wrResidual_append_singleton, hres0, wrStep_def,
      ContinuousLinearMap.posSqrt_of_isStarProjection (hP 1)]
    change P 1 * (1 - P 1) * P 1 = 0
    rw [(hP 1).mul_one_sub_self, zero_mul]
  have hres10 : wrResidual R₀ P [1, 0] = 0 := by
    change wrResidual R₀ P ([1] ++ [0]) = 0
    rw [wrResidual_append_singleton, hres1, wrStep_def,
      ContinuousLinearMap.posSqrt_of_isStarProjection (hP 0)]
    change P 0 * (1 - P 0) * P 0 = 0
    rw [(hP 0).mul_one_sub_self, zero_mul]
  have ha0 : wrEnergyCoeff R₀ P x [] 0 = 1 := by
    rw [wrEnergyCoeff_eq_norm_sq (hP 0), wrResidual_nil, ContinuousLinearMap.posSqrt_one,
      one_apply_eq_self, hnorm_P0x]
  have ha1 : wrEnergyCoeff R₀ P x [] 1 = 4 := by
    rw [wrEnergyCoeff_eq_norm_sq (hP 1), wrResidual_nil, ContinuousLinearMap.posSqrt_one,
      one_apply_eq_self, hnorm_P1x]
  have htot_nil : wrEnergyTotal R₀ P x [] = 5 := by
    rw [wrEnergyTotal_def, Fin.sum_univ_two, ha0, ha1]; norm_num
  have hprob_nil0 : wrEnergyProb R₀ P x q [] 0 = 1 / 5 := by simp [wrEnergyProb_def, htot_nil, ha0]
  have hprob_nil1 : wrEnergyProb R₀ P x q [] 1 = 4 / 5 := by simp [wrEnergyProb_def, htot_nil, ha1]
  have hP0P1x : P 0 (P 1 x) = 0 := by rw [hP1_x, map_smul, hP0_e₁, smul_zero]
  have hP1P0x : P 1 (P 0 x) = 0 := by rw [hP0_x, hP1_e₀]
  have hprob_0_1 : wrEnergyProb R₀ P x q [0] 1 = 1 := by
    have ha00 : wrEnergyCoeff R₀ P x [0] 0 = 0 := by
      rw [wrEnergyCoeff_eq_norm_sq (hP 0), hres0,
        ContinuousLinearMap.posSqrt_of_isStarProjection (hP 1), hP0P1x, norm_zero,
        zero_pow two_ne_zero]
    have ha01 : wrEnergyCoeff R₀ P x [0] 1 = 4 := by
      rw [wrEnergyCoeff_eq_norm_sq (hP 1), hres0,
        ContinuousLinearMap.posSqrt_of_isStarProjection (hP 1)]
      change ‖(P 1 * P 1) x‖ ^ 2 = 4
      rw [(hP 1).isIdempotentElem.eq, hnorm_P1x]
    have htot0 : wrEnergyTotal R₀ P x [0] = 4 := by
      rw [wrEnergyTotal_def, Fin.sum_univ_two, ha00, ha01, zero_add]
    simp [wrEnergyProb_def, htot0, ha01]
  have hprob_1_0 : wrEnergyProb R₀ P x q [1] 0 = 1 := by
    have ha10 : wrEnergyCoeff R₀ P x [1] 0 = 1 := by
      rw [wrEnergyCoeff_eq_norm_sq (hP 0), hres1,
        ContinuousLinearMap.posSqrt_of_isStarProjection (hP 0)]
      change ‖(P 0 * P 0) x‖ ^ 2 = 1
      rw [(hP 0).isIdempotentElem.eq, hnorm_P0x]
    have ha11 : wrEnergyCoeff R₀ P x [1] 1 = 0 := by
      rw [wrEnergyCoeff_eq_norm_sq (hP 1), hres1,
        ContinuousLinearMap.posSqrt_of_isStarProjection (hP 0), hP1P0x, norm_zero,
        zero_pow two_ne_zero]
    have htot1 : wrEnergyTotal R₀ P x [1] = 1 := by
      rw [wrEnergyTotal_def, Fin.sum_univ_two, ha10, ha11, add_zero]
    simp [wrEnergyProb_def, htot1, ha10]
  let μ := wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum
  let S : Set (ℕ → Fin 2) :=
    ProbabilityTheory.wordCylinder [(0 : Fin 2), 1] ∪
      ProbabilityTheory.wordCylinder [(1 : Fin 2), 0]
  have hμ01 : μ (ProbabilityTheory.wordCylinder [(0 : Fin 2), 1]) = ENNReal.ofReal (1 / 5) := by
    rw [wrEnergyMeasure_wordCylinder, show ([(0 : Fin 2), 1] : List (Fin 2)) = [0] ++ [1] from rfl,
      ProbabilityTheory.wordWeight_append_singleton, ProbabilityTheory.wordWeight_singleton,
      hprob_nil0, hprob_0_1, mul_one]
  have hμ10 : μ (ProbabilityTheory.wordCylinder [(1 : Fin 2), 0]) = ENNReal.ofReal (4 / 5) := by
    rw [wrEnergyMeasure_wordCylinder, show ([(1 : Fin 2), 0] : List (Fin 2)) = [1] ++ [0] from rfl,
      ProbabilityTheory.wordWeight_append_singleton, ProbabilityTheory.wordWeight_singleton,
      hprob_nil1, hprob_1_0, mul_one]
  have hμS : μ S = 1 := by
    have hdisj : Disjoint (ProbabilityTheory.wordCylinder [(0 : Fin 2), 1])
        (ProbabilityTheory.wordCylinder [(1 : Fin 2), 0]) :=
      ProbabilityTheory.disjoint_wordCylinder_of_length_eq rfl (by decide)
    rw [measure_union hdisj (ProbabilityTheory.measurableSet_wordCylinder _), hμ01, hμ10,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have haeS : ∀ᵐ ω ∂μ, ω ∈ S := by
    have hS_meas : MeasurableSet S :=
      (ProbabilityTheory.measurableSet_wordCylinder _).union
        (ProbabilityTheory.measurableSet_wordCylinder _)
    rw [← prob_compl_eq_zero_iff hS_meas] at hμS
    rwa [ae_iff]
  have hae_M2 : ∀ᵐ ω ∂μ, wrEnergyProcess R₀ P x 2 ω = 0 := by
    filter_upwards [haeS] with ω hω
    rcases hω with h01 | h10
    · have hlen01 : ([(0 : Fin 2), 1] : List (Fin 2)).length = 2 := rfl
      rw [ProbabilityTheory.mem_wordCylinder_iff, hlen01] at h01
      rw [wrEnergyProcess_def, wrBranchResidual_def, h01, hres01, zero_apply, inner_zero_right,
        map_zero]
    · have hlen10 : ([(1 : Fin 2), 0] : List (Fin 2)).length = 2 := rfl
      rw [ProbabilityTheory.mem_wordCylinder_iff, hlen10] at h10
      rw [wrEnergyProcess_def, wrBranchResidual_def, h10, hres10, zero_apply, inner_zero_right,
        map_zero]
  have hint_M2 : ∫ ω, wrEnergyProcess R₀ P x 2 ω ∂μ = 0 := integral_eq_zero_of_ae hae_M2
  have hint_lim : ∫ ω, RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ ∂μ = 0 := by
    have hnn : 0 ≤ ∫ ω, RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ ∂μ :=
      integral_nonneg fun ω ↦ re_inner_right_nonneg_of_nonneg (wrLimit_nonneg hR₀ hP ω) x
    have hle : ∫ ω, RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ ∂μ ≤
        ∫ ω, wrEnergyProcess R₀ P x 2 ω ∂μ :=
      integral_mono (integrable_re_inner_wrLimit hR₀ hP x q hq_nonneg hq_sum)
        (integrable_wrEnergyProcess R₀ P x q hP hq_nonneg hq_sum 2)
        fun ω ↦ re_inner_right_le_of_le (wrLimit_le_wrBranchResidual hR₀ hP ω 2) x
    linarith
  have htfae := cor_d_4_extinction_tfae hR₀ hP x q hq_nonneg hq_sum
  have hext : μ (wrExtinctionEvent R₀ P x) = 1 := (htfae.out 2 1).mp hint_lim
  have hsum_diss : ∑' k : ℕ, ∫ ω, wrScalarDiss R₀ P x ω (k + 1) ∂μ = 5 := by
    rw [← hinit]; exact (htfae.out 2 3).mp hint_lim
  exact ⟨R₀, P, x, q, hP, hq_nonneg, hq_sum, hR₀, hP0_ne, hP1_ne, hsum_proj,
    hinit, hinit_pos, hext, hint_lim, hsum_diss⟩

end Witness

end Papers.arxiv_2601_00349
