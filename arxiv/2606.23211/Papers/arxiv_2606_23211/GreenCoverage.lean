module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angela Monti, Fasma Diele, Carmela Marangi,
   "Turing-region preservation in matrix-oriented splitting methods for reaction-diffusion
   systems", arXiv:2606.23211, https://arxiv.org/abs/2606.23211. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_23211.ContinuousTuring
public import Papers.arxiv_2606_23211.EXModalBenchmarks
public import Papers.arxiv_2606_23211.EXModalDiagnostics
public import Papers.arxiv_2606_23211.IEAlgebraicDiagnostics
public import Papers.arxiv_2606_23211.IMEXPreservation
public import Papers.arxiv_2606_23211.JuryAsymptotics
public import Papers.arxiv_2606_23211.JuryCriteria
public import Papers.arxiv_2606_23211.SplittingSchemes
public import Papers.arxiv_2606_23211.TensorDiscretization
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real

import Papers.arxiv_2606_23211.BenchmarkThresholds
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.NhdsWithin

/-!
# Green-Coverage Sensitivity and Comparative Diffusion-Treatment Synthesis

Two-dimensional Lebesgue measure formulation of the green-coverage indicator `G^{\mathcal S}(h_t)`
(`\eqref{eq:green_coverage_section74}`), Borel measurability of the continuous and fully discrete
Gierer–Meinhardt parameter-plane Turing regions, small-`h_t` convergence `G^{\mathcal S}(h_t) → 1`
for both `IE-S` and `EX-S`, exact `0`/`1` coverage theorems over the Example 2 neighbourhood box,
and the comparative synthesis across diffusion treatments (`arXiv:2606.23211`, Sections
`\ref{subsec:green_coverage_section7}`–`\ref{sec:conclusions}`).

## Main declarations

* `greenCoverage`, `greenCoverage_def`, `greenCoverage_mem_Icc`, `greenCoverage_eq_integral`.
* `measurableSet_gmContTuringRegion`, `measurableSet_gmIEAlgTuringRegion`,
  `measurableSet_gmEXModalTuringRegion`.
* `greenCoverage_imex_eq_one_of_uniform_hom`, `greenCoverage_ie_tendsto_one`,
  `greenCoverage_ex_tendsto_one`, `greenCoverage_ex_tendsto_one_of_forall`.
* `exampleTwoBox`, `exampleTwoBox_volume_real`, `exampleTwoBox_subset_gmContTuringRegion`,
  `exampleTwoBox_ie_greenCoverage`, `exampleTwoBox_ex_greenCoverage`,
  `exampleTwoBox_ex_greenCoverage_unitTen`.
* `comparative_summary_reaction_dichotomy`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2606.23211`):
  `\label{subsec:green_coverage_section7}` (`\eqref{eq:green_coverage_section74}`), and
  `\label{sec:conclusions}`.

## Formalization Notes

None for the green-coverage definitions and comparative synthesis (see
`README.md#formalization-notes` for the homogeneous-mode `EV` threshold table entry).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_23211

open Filter MeasureTheory
open scoped Topology

/-! ### 1. Green-Coverage Indicator (`\eqref{eq:green_coverage_section74}`) -/

/-- Green-coverage indicator `G^{\mathcal S}(h_t) = |(Ω ∩ C) ∩ D| / |Ω ∩ C|` measuring the fraction
of the sampled continuous Turing region `Ω ∩ C` recovered by the discrete Turing region `D`. -/
def greenCoverage (Ω C D : Set (ℝ × ℝ)) : ℝ :=
  MeasureTheory.volume.real ((Ω ∩ C) ∩ D) / MeasureTheory.volume.real (Ω ∩ C)

/-- Definitional unfolding of `greenCoverage`. -/
theorem greenCoverage_def (Ω C D : Set (ℝ × ℝ)) :
    greenCoverage Ω C D =
      MeasureTheory.volume.real ((Ω ∩ C) ∩ D) / MeasureTheory.volume.real (Ω ∩ C) := rfl

/-- Simplification `greenCoverage Ω C D = |C ∩ D| / |C|` when `C ⊆ Ω`. -/
theorem greenCoverage_eq_of_subset {Ω C D : Set (ℝ × ℝ)} (hC : C ⊆ Ω) :
    greenCoverage Ω C D = MeasureTheory.volume.real (C ∩ D) / MeasureTheory.volume.real C := by
  rw [greenCoverage_def, Set.inter_eq_right.mpr hC]

/-- Nonnegativity of `greenCoverage`. -/
theorem greenCoverage_nonneg (Ω C D : Set (ℝ × ℝ)) : 0 ≤ greenCoverage Ω C D :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- Upper bound `greenCoverage Ω C D ≤ 1` whenever `Ω ∩ C` has finite Lebesgue measure. -/
theorem greenCoverage_le_one {Ω C : Set (ℝ × ℝ)} (hfin : MeasureTheory.volume (Ω ∩ C) ≠ ⊤)
    (D : Set (ℝ × ℝ)) : greenCoverage Ω C D ≤ 1 := by
  rw [greenCoverage_def]
  exact div_le_one_of_le₀ (measureReal_mono Set.inter_subset_left hfin) measureReal_nonneg

/-- Unit-interval membership `greenCoverage Ω C D ∈ [0, 1]` when `Ω ∩ C` has finite measure. -/
theorem greenCoverage_mem_Icc {Ω C : Set (ℝ × ℝ)} (hfin : MeasureTheory.volume (Ω ∩ C) ≠ ⊤)
    (D : Set (ℝ × ℝ)) : greenCoverage Ω C D ∈ Set.Icc 0 1 :=
  ⟨greenCoverage_nonneg Ω C D, greenCoverage_le_one hfin D⟩

/-- Monotonicity of `greenCoverage` with respect to set inclusion of discrete Turing regions. -/
theorem greenCoverage_mono {Ω C D₁ D₂ : Set (ℝ × ℝ)} (hsub : D₁ ⊆ D₂)
    (hfin : MeasureTheory.volume (Ω ∩ C) ≠ ⊤) :
    greenCoverage Ω C D₁ ≤ greenCoverage Ω C D₂ := by
  rw [greenCoverage_def, greenCoverage_def]
  have hfin2 : MeasureTheory.volume ((Ω ∩ C) ∩ D₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
  exact div_le_div_of_nonneg_right
    (measureReal_mono (Set.inter_subset_inter_right _ hsub) hfin2) measureReal_nonneg

/-- Exact `greenCoverage = 1` when `0 < |Ω ∩ C|` and `Ω ∩ C ⊆ D`. -/
theorem greenCoverage_eq_one_of_subset {Ω C D : Set (ℝ × ℝ)}
    (hpos : 0 < MeasureTheory.volume.real (Ω ∩ C)) (hsub : Ω ∩ C ⊆ D) :
    greenCoverage Ω C D = 1 := by
  rw [greenCoverage_def, Set.inter_eq_left.mpr hsub, div_self hpos.ne']

/-- Exact `greenCoverage = 0` when `Ω ∩ C` and `D` are disjoint. -/
theorem greenCoverage_eq_zero_of_disjoint {Ω C D : Set (ℝ × ℝ)} (hdisj : Disjoint (Ω ∩ C) D) :
    greenCoverage Ω C D = 0 := by
  rw [greenCoverage_def, hdisj.inter_eq, measureReal_empty, zero_div]

/-- Lebesgue integral representation of `greenCoverage` on `volume.restrict (Ω ∩ C)`. -/
theorem greenCoverage_eq_integral (Ω C : Set (ℝ × ℝ)) {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) :
    greenCoverage Ω C D =
      (∫ ab, D.indicator (1 : ℝ × ℝ → ℝ) ab ∂MeasureTheory.volume.restrict (Ω ∩ C)) /
        MeasureTheory.volume.real (Ω ∩ C) := by
  rw [greenCoverage_def, integral_indicator_one hD, measureReal_restrict_apply hD,
    Set.inter_comm D (Ω ∩ C)]

/-! ### 2. Borel Measurability of Parameter-Plane Regions -/

private lemma measurable_gmJacobian_zero_zero (Dᵤ Dᵥ γ c : ℝ) :
    Measurable fun ab : ℝ × ℝ ↦ gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 0 := by
  have heq : (fun ab : ℝ × ℝ ↦ gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 0) =
      fun ab : ℝ × ℝ ↦ γ * c * (ab.2 - ab.1) / (ab.1 + ab.2) := by
    ext ab; rw [gmReactionJacobian_zero_zero, gmModel_def]
  rw [heq]
  exact ((measurable_snd.sub measurable_fst).const_mul (γ * c)).div
    (measurable_fst.add measurable_snd)

private lemma measurable_gmJacobian_zero_one (Dᵤ Dᵥ γ c : ℝ) :
    Measurable fun ab : ℝ × ℝ ↦ gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 1 := by
  have heq : (fun ab : ℝ × ℝ ↦ gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 1) =
      fun ab : ℝ × ℝ ↦ -γ * c ^ 2 * ab.2 ^ 2 / (ab.1 + ab.2) ^ 2 := by
    ext ab; rw [gmReactionJacobian_zero_one, gmModel_def]
  rw [heq]
  exact ((measurable_snd.pow_const 2).const_mul (-γ * c ^ 2)).div
    ((measurable_fst.add measurable_snd).pow_const 2)

private lemma measurable_gmJacobian_one_zero (Dᵤ Dᵥ γ c : ℝ) :
    Measurable fun ab : ℝ × ℝ ↦ gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 0 := by
  have heq : (fun ab : ℝ × ℝ ↦ gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 0) =
      fun ab : ℝ × ℝ ↦ 2 * γ * (ab.1 + ab.2) / c := by
    ext ab; rw [gmReactionJacobian_one_zero, gmModel_def]
  rw [heq]
  exact ((measurable_fst.add measurable_snd).const_mul (2 * γ)).div measurable_const

private lemma measurable_gmJacobian_one_one (Dᵤ Dᵥ γ c : ℝ) :
    Measurable fun ab : ℝ × ℝ ↦ gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 1 := by
  have heq : (fun ab : ℝ × ℝ ↦ gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 1) =
      fun ab : ℝ × ℝ ↦ -γ * ab.2 := by
    ext ab; rw [gmReactionJacobian_one_one, gmModel_def]
  rw [heq]
  exact measurable_snd.const_mul (-γ)

private lemma measurableSet_gmIsKineticStable (Dᵤ Dᵥ γ c : ℝ) :
    MeasurableSet {ab : ℝ × ℝ |
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      IsKineticStable (J 0 0) (J 0 1) (J 1 0) (J 1 1)} := by
  have h00 := measurable_gmJacobian_zero_zero Dᵤ Dᵥ γ c
  have h01 := measurable_gmJacobian_zero_one Dᵤ Dᵥ γ c
  have h10 := measurable_gmJacobian_one_zero Dᵤ Dᵥ γ c
  have h11 := measurable_gmJacobian_one_one Dᵤ Dᵥ γ c
  have hset : {ab : ℝ × ℝ |
        let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
        IsKineticStable (J 0 0) (J 0 1) (J 1 0) (J 1 1)} =
      {ab : ℝ × ℝ |
        gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 0 +
          gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 1 < 0} ∩
      {ab : ℝ × ℝ |
        (0 : ℝ) < gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 0 *
          gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 1 -
          gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 1 *
          gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 0} := by
    ext ab; rfl
  rw [hset]
  exact (measurableSet_lt (h00.add h11) measurable_const).inter
    (measurableSet_lt measurable_const ((h00.mul h11).sub (h01.mul h10)))

private lemma measurable_gmReactionJacobian_entry (s : ReactionScheme) (h_t Dᵤ Dᵥ γ c : ℝ)
    (i j : Fin 2) :
    Measurable fun ab : ℝ × ℝ ↦
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1) i j := by
  have h00 := measurable_gmJacobian_zero_zero Dᵤ Dᵥ γ c
  have h01 := measurable_gmJacobian_zero_one Dᵤ Dᵥ γ c
  have h10 := measurable_gmJacobian_one_zero Dᵤ Dᵥ γ c
  have h11 := measurable_gmJacobian_one_one Dᵤ Dᵥ γ c
  have h_ee : ∀ a b : Fin 2, Measurable fun ab : ℝ × ℝ ↦
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      reactionJacobian .ee h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1) a b := by
    intro a b; fin_cases a <;> fin_cases b
    · exact measurable_const.add (h00.const_mul _)
    · exact h01.const_mul _
    · exact h10.const_mul _
    · exact measurable_const.add (h11.const_mul _)
  have h_ase : ∀ a b : Fin 2, Measurable fun ab : ℝ × ℝ ↦
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      reactionJacobian .ase h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1) a b := by
    intro a b; fin_cases a <;> fin_cases b
    · exact (measurable_const.add (h00.const_mul _)).add
        (((h01.const_mul (h_t ^ 2)).mul h10).div (measurable_const.sub (h11.const_mul _)))
    · exact (h01.const_mul _).div (measurable_const.sub (h11.const_mul _))
    · exact (h10.const_mul _).div (measurable_const.sub (h11.const_mul _))
    · exact measurable_const.div (measurable_const.sub (h11.const_mul _))
  have h_se : ∀ a b : Fin 2, Measurable fun ab : ℝ × ℝ ↦
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      reactionJacobian .se h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1) a b := by
    intro a b; fin_cases a <;> fin_cases b
    · exact measurable_const.div (measurable_const.sub (h00.const_mul _))
    · exact (h01.const_mul _).div (measurable_const.sub (h00.const_mul _))
    · exact (h10.const_mul _).div (measurable_const.sub (h00.const_mul _))
    · exact (measurable_const.add (h11.const_mul _)).add
        (((h10.const_mul (h_t ^ 2)).mul h01).div (measurable_const.sub (h00.const_mul _)))
  have h_evse : ∀ a b : Fin 2, Measurable fun ab : ℝ × ℝ ↦
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      reactionJacobian .evse h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1) a b := by
    intro a b; fin_cases a <;> fin_cases b
    · exact measurable_const.add (h00.const_mul _)
    · exact h01.const_mul _
    · exact (h10.const_mul _).mul (measurable_const.add (h00.const_mul _))
    · exact (measurable_const.add (h11.const_mul _)).add ((h10.const_mul (h_t ^ 2)).mul h01)
  have h_evase : ∀ a b : Fin 2, Measurable fun ab : ℝ × ℝ ↦
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      reactionJacobian .evase h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1) a b := by
    intro a b; fin_cases a <;> fin_cases b
    · exact (measurable_const.add (h00.const_mul _)).add ((h01.const_mul (h_t ^ 2)).mul h10)
    · exact (h01.const_mul _).mul (measurable_const.add (h11.const_mul _))
    · exact h10.const_mul _
    · exact measurable_const.add (h11.const_mul _)
  cases s with
  | ee => exact h_ee i j
  | se => exact h_se i j
  | pe => simpa only [reactionJacobian_pe_eq] using h_se i j
  | ase => exact h_ase i j
  | ape => simpa only [reactionJacobian_ape_eq] using h_ase i j
  | evse => exact h_evse i j
  | evpe => simpa only [reactionJacobian_evpe_eq] using h_evse i j
  | evase => exact h_evase i j
  | evape => simpa only [reactionJacobian_evape_eq] using h_evase i j

private lemma measurableSet_gmHomStable (s : ReactionScheme) (h_t Dᵤ Dᵥ γ c : ℝ) :
    MeasurableSet {ab : ℝ × ℝ |
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      IsStableOnMode (reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1))} := by
  have ha00 := measurable_gmReactionJacobian_entry s h_t Dᵤ Dᵥ γ c 0 0
  have ha01 := measurable_gmReactionJacobian_entry s h_t Dᵤ Dᵥ γ c 0 1
  have ha10 := measurable_gmReactionJacobian_entry s h_t Dᵤ Dᵥ γ c 1 0
  have ha11 := measurable_gmReactionJacobian_entry s h_t Dᵤ Dᵥ γ c 1 1
  have htr : Measurable fun ab : ℝ × ℝ ↦
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      (reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1)).trace := by
    have heq : (fun ab : ℝ × ℝ ↦
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          (reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1)).trace) =
        fun ab : ℝ × ℝ ↦
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1) 0 0 +
            reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1) 1 1 := by
      ext ab; rw [Matrix.trace_fin_two]
    rw [heq]
    exact ha00.add ha11
  have hdet : Measurable fun ab : ℝ × ℝ ↦
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      (reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1)).det := by
    have heq : (fun ab : ℝ × ℝ ↦
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          (reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1)).det) =
        fun ab : ℝ × ℝ ↦
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1) 0 0 *
              reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1) 1 1 -
            reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1) 0 1 *
              reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1) 1 0 := by
      ext ab; rw [Matrix.det_fin_two]
    rw [heq]
    exact (ha00.mul ha11).sub (ha01.mul ha10)
  have hset : {ab : ℝ × ℝ |
        let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
        IsStableOnMode (reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1))} =
      {ab : ℝ × ℝ |
        let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
        let A := reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1)
        (0 : ℝ) < 1 - A.trace + A.det} ∩
      {ab : ℝ × ℝ |
        let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
        let A := reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1)
        (0 : ℝ) < 1 + A.trace + A.det} ∩
      {ab : ℝ × ℝ |
        let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
        let A := reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1)
        (0 : ℝ) < 1 - A.det} := by
    ext ab
    rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      Set.mem_ofPred_eq, Set.mem_ofPred_eq, isStableOnMode_iff_jury, juryOne_def, juryTwo_def,
      juryThree_def]
    dsimp only
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  rw [hset]
  exact ((measurableSet_lt measurable_const ((measurable_const.sub htr).add hdet)).inter
    (measurableSet_lt measurable_const ((measurable_const.add htr).add hdet))).inter
    (measurableSet_lt measurable_const (measurable_const.sub hdet))

/-- Borel measurability of the continuous Gierer–Meinhardt Turing region `gmContTuringRegion`. -/
theorem measurableSet_gmContTuringRegion (Dᵤ Dᵥ γ c : ℝ) :
    MeasurableSet (gmContTuringRegion Dᵤ Dᵥ γ c) := by
  have h00 := measurable_gmJacobian_zero_zero Dᵤ Dᵥ γ c
  have h01 := measurable_gmJacobian_zero_one Dᵤ Dᵥ γ c
  have h10 := measurable_gmJacobian_one_zero Dᵤ Dᵥ γ c
  have h11 := measurable_gmJacobian_one_one Dᵤ Dᵥ γ c
  have hrat : ∀ ab : ℝ × ℝ,
      (∃ μ > 0, let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
        turingPoly Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) μ < 0) ↔
      ∃ q : {q : ℚ // 0 < q}, let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
        turingPoly Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) (q.1 : ℝ) < 0 := by
    intro ab
    constructor
    · rintro ⟨μ, hμ, hneg⟩
      set J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      have hcont : Continuous (fun r : ℝ ↦ turingPoly Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) r) := by
        simp only [turingPoly_def]; fun_prop
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
        (-turingPoly Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) μ) (by linarith)
      have hlt : max 0 (μ - δ) < μ := max_lt hμ (by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hqpos : 0 < q := by
        exact_mod_cast lt_of_le_of_lt (le_max_left 0 (μ - δ)) hq1
      have hdist : dist (q : ℝ) μ < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        linarith [le_max_right 0 (μ - δ)]
      have hlt' : turingPoly Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) (q : ℝ) < 0 := by
        have hbd := hδ hdist
        rw [Real.dist_eq] at hbd
        linarith [(abs_lt.mp hbd).2]
      exact ⟨⟨q, hqpos⟩, hlt'⟩
    · rintro ⟨⟨q, hq⟩, hlt⟩
      exact ⟨(q : ℝ), by exact_mod_cast hq, hlt⟩
  have hset : gmContTuringRegion Dᵤ Dᵥ γ c =
      {ab : ℝ × ℝ |
        let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
        IsKineticStable (J 0 0) (J 0 1) (J 1 0) (J 1 1)} ∩
      ⋃ q : {q : ℚ // 0 < q}, {ab : ℝ × ℝ |
        let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
        turingPoly Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) (q.1 : ℝ) < 0} := by
    ext ab
    rw [mem_gmContTuringRegion_iff, hasContinuousTuring_iff, Set.mem_inter_iff,
      Set.mem_iUnion, Set.mem_ofPred_eq]
    exact and_congr_right fun _ ↦ hrat ab
  rw [hset]
  refine (measurableSet_gmIsKineticStable Dᵤ Dᵥ γ c).inter (MeasurableSet.iUnion fun q ↦ ?_)
  have hpoly : Measurable fun ab : ℝ × ℝ ↦
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      turingPoly Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) (q.1 : ℝ) := by
    have heq : (fun ab : ℝ × ℝ ↦
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          turingPoly Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) (q.1 : ℝ)) =
        fun ab : ℝ × ℝ ↦
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          Dᵤ * Dᵥ * (q.1 : ℝ) ^ 2 - (Dᵤ * J 1 1 + Dᵥ * J 0 0) * (q.1 : ℝ) +
            (J 0 0 * J 1 1 - J 0 1 * J 1 0) := by
      ext ab; simp [turingPoly_def]
    rw [heq]
    exact (measurable_const.sub (((h11.const_mul Dᵤ).add (h00.const_mul Dᵥ)).mul_const _)).add
      ((h00.mul h11).sub (h01.mul h10))
  exact measurableSet_lt hpoly measurable_const

private lemma measurableSet_gmNeZero_se (s : ReactionScheme) (h_t Dᵤ Dᵥ γ c : ℝ) :
    MeasurableSet {ab : ℝ × ℝ |
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      s.reactionClass = .se → 1 - h_t * J 0 0 ≠ 0} := by
  by_cases hc : s.reactionClass = .se
  · have h00 := measurable_gmJacobian_zero_zero Dᵤ Dᵥ γ c
    have hf : Measurable fun ab : ℝ × ℝ ↦
        1 - h_t * gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 0 :=
      measurable_const.sub (h00.const_mul h_t)
    have hset : {ab : ℝ × ℝ |
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          s.reactionClass = .se → 1 - h_t * J 0 0 ≠ 0} =
        {ab : ℝ × ℝ | 1 - h_t * gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 0 < 0} ∪
        {ab : ℝ × ℝ | 0 < 1 - h_t * gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 0} := by
      ext ab
      simp only [Set.mem_ofPred_eq, Set.mem_union, hc, true_implies, ne_iff_lt_or_gt]
    rw [hset]
    exact (measurableSet_lt hf measurable_const).union (measurableSet_lt measurable_const hf)
  · have hset : {ab : ℝ × ℝ |
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          s.reactionClass = .se → 1 - h_t * J 0 0 ≠ 0} = Set.univ := by
      ext ab
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun h ↦ absurd h hc
    rw [hset]
    exact MeasurableSet.univ

private lemma measurableSet_gmNeZero_ase (s : ReactionScheme) (h_t Dᵤ Dᵥ γ c : ℝ) :
    MeasurableSet {ab : ℝ × ℝ |
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      s.reactionClass = .ase → 1 - h_t * J 1 1 ≠ 0} := by
  by_cases hc : s.reactionClass = .ase
  · have h11 := measurable_gmJacobian_one_one Dᵤ Dᵥ γ c
    have hf : Measurable fun ab : ℝ × ℝ ↦
        1 - h_t * gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 1 :=
      measurable_const.sub (h11.const_mul h_t)
    have hset : {ab : ℝ × ℝ |
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          s.reactionClass = .ase → 1 - h_t * J 1 1 ≠ 0} =
        {ab : ℝ × ℝ | 1 - h_t * gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 1 < 0} ∪
        {ab : ℝ × ℝ | 0 < 1 - h_t * gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 1} := by
      ext ab
      simp only [Set.mem_ofPred_eq, Set.mem_union, hc, true_implies, ne_iff_lt_or_gt]
    rw [hset]
    exact (measurableSet_lt hf measurable_const).union (measurableSet_lt measurable_const hf)
  · have hset : {ab : ℝ × ℝ |
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          s.reactionClass = .ase → 1 - h_t * J 1 1 ≠ 0} = Set.univ := by
      ext ab
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun h ↦ absurd h hc
    rw [hset]
    exact MeasurableSet.univ

/-- Borel measurability of the parameter-only `IE-S` region `gmIEAlgTuringRegion`. -/
theorem measurableSet_gmIEAlgTuringRegion (s : ReactionScheme) (Dᵤ Dᵥ γ c h_t : ℝ) :
    MeasurableSet (gmIEAlgTuringRegion s Dᵤ Dᵥ γ c h_t) := by
  have ha00 := measurable_gmReactionJacobian_entry s h_t Dᵤ Dᵥ γ c 0 0
  have ha01 := measurable_gmReactionJacobian_entry s h_t Dᵤ Dᵥ γ c 0 1
  have ha10 := measurable_gmReactionJacobian_entry s h_t Dᵤ Dᵥ γ c 1 0
  have ha11 := measurable_gmReactionJacobian_entry s h_t Dᵤ Dᵥ γ c 1 1
  have hB : ∀ σ : ℝ, Measurable fun ab : ℝ × ℝ ↦
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      iePolyB s σ h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) := by
    intro σ
    have heq : (fun ab : ℝ × ℝ ↦
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          iePolyB s σ h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1)) =
        fun ab : ℝ × ℝ ↦
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          let A := reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1)
          h_t * Dᵥ * (1 + σ * A 0 0) + h_t * Dᵤ * (1 + σ * A 1 1) := by
      ext ab; rw [iePolyB_def]
    rw [heq]
    exact ((measurable_const.add (ha00.const_mul σ)).const_mul (h_t * Dᵥ)).add
      ((measurable_const.add (ha11.const_mul σ)).const_mul (h_t * Dᵤ))
  have hΔ : ∀ σ : ℝ, Measurable fun ab : ℝ × ℝ ↦
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      iePolyDelta s σ h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) := by
    intro σ
    have heq : (fun ab : ℝ × ℝ ↦
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          iePolyDelta s σ h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1)) =
        fun ab : ℝ × ℝ ↦
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          let A := reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1)
          (iePolyB s σ h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1)) ^ 2 -
            4 * (h_t ^ 2 * Dᵤ * Dᵥ) * ((1 + σ * A 0 0) * (1 + σ * A 1 1) - A 0 1 * A 1 0) := by
      ext ab; rw [iePolyDelta_def, iePolyA_def, iePolyC_def]
    rw [heq]
    exact ((hB σ).pow_const 2).sub
      ((((measurable_const.add (ha00.const_mul σ)).mul
        (measurable_const.add (ha11.const_mul σ))).sub (ha01.mul ha10)).const_mul _)
  have hset : gmIEAlgTuringRegion s Dᵤ Dᵥ γ c h_t =
      ({ab : ℝ × ℝ | 0 < h_t} ∩
        ({ab : ℝ × ℝ |
            let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
            IsKineticStable (J 0 0) (J 0 1) (J 1 0) (J 1 1)} ∩
          ({ab : ℝ × ℝ |
              let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
              s.reactionClass = .se → 1 - h_t * J 0 0 ≠ 0} ∩
            ({ab : ℝ × ℝ |
                let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
                s.reactionClass = .ase → 1 - h_t * J 1 1 ≠ 0} ∩
              {ab : ℝ × ℝ |
                let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
                IsStableOnMode (reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1))})))) ∩
      (({ab : ℝ × ℝ |
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          iePolyB s (-1) h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) < 0} ∩
        {ab : ℝ × ℝ |
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          0 < iePolyDelta s (-1) h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1)}) ∪
       ({ab : ℝ × ℝ |
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          iePolyB s 1 h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) < 0} ∩
        {ab : ℝ × ℝ |
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          0 < iePolyDelta s 1 h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1)})) := by
    ext ab
    simp only [mem_gmIEAlgTuringRegion_iff, ieAlgCriterion_iff, Set.mem_inter_iff,
      Set.mem_union, Set.mem_ofPred_eq]
  rw [hset]
  exact ((MeasurableSet.const (0 < h_t)).inter
      ((measurableSet_gmIsKineticStable Dᵤ Dᵥ γ c).inter
        ((measurableSet_gmNeZero_se s h_t Dᵤ Dᵥ γ c).inter
          ((measurableSet_gmNeZero_ase s h_t Dᵤ Dᵥ γ c).inter
            (measurableSet_gmHomStable s h_t Dᵤ Dᵥ γ c))))).inter
    (((measurableSet_lt (hB (-1)) measurable_const).inter
      (measurableSet_lt measurable_const (hΔ (-1)))).union
      ((measurableSet_lt (hB 1) measurable_const).inter
        (measurableSet_lt measurable_const (hΔ 1))))

/-- Borel measurability of the fixed-mesh `EX-S` region `gmEXModalTuringRegion`. -/
theorem measurableSet_gmEXModalTuringRegion (Nx Ny M : ℕ) (hₓ hᵧ : ℝ) (s : ReactionScheme)
    (Dᵤ Dᵥ γ c h_t : ℝ) :
    MeasurableSet (gmEXModalTuringRegion Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t) := by
  have ha00 := measurable_gmReactionJacobian_entry s h_t Dᵤ Dᵥ γ c 0 0
  have ha01 := measurable_gmReactionJacobian_entry s h_t Dᵤ Dᵥ γ c 0 1
  have ha10 := measurable_gmReactionJacobian_entry s h_t Dᵤ Dᵥ γ c 1 0
  have ha11 := measurable_gmReactionJacobian_entry s h_t Dᵤ Dᵥ γ c 1 1
  have hJ1 : ∀ μ : ℝ, Measurable fun ab : ℝ × ℝ ↦
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      juryOne (modalAmpMatrix .ex s h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) μ) := by
    intro μ
    have heq : (fun ab : ℝ × ℝ ↦
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          juryOne (modalAmpMatrix .ex s h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) μ)) =
        fun ab : ℝ × ℝ ↦
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          let A := reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1)
          1 + (-1) * A 0 0 * Real.exp (-h_t * Dᵤ * μ) +
            (-1) * A 1 1 * Real.exp (-h_t * Dᵥ * μ) +
            (A 0 0 * A 1 1 - A 0 1 * A 1 0) * Real.exp (-h_t * (Dᵤ + Dᵥ) * μ) := by
      ext ab
      rw [← juryCompact_eq_juryOne_of_neg_one,
        prop_negative_jury_some_mu_EX_exp s (Or.inl rfl), Matrix.det_fin_two]
    rw [heq]
    exact ((measurable_const.add ((ha00.const_mul (-1)).mul_const _)).add
      ((ha11.const_mul (-1)).mul_const _)).add
      (((ha00.mul ha11).sub (ha01.mul ha10)).mul_const _)
  have hJ2 : ∀ μ : ℝ, Measurable fun ab : ℝ × ℝ ↦
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      juryTwo (modalAmpMatrix .ex s h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) μ) := by
    intro μ
    have heq : (fun ab : ℝ × ℝ ↦
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          juryTwo (modalAmpMatrix .ex s h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) μ)) =
        fun ab : ℝ × ℝ ↦
          let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
          let A := reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1)
          1 + 1 * A 0 0 * Real.exp (-h_t * Dᵤ * μ) +
            1 * A 1 1 * Real.exp (-h_t * Dᵥ * μ) +
            (A 0 0 * A 1 1 - A 0 1 * A 1 0) * Real.exp (-h_t * (Dᵤ + Dᵥ) * μ) := by
      ext ab
      rw [← juryCompact_eq_juryTwo_of_pos_one,
        prop_negative_jury_some_mu_EX_exp s (Or.inr rfl), Matrix.det_fin_two]
    rw [heq]
    exact ((measurable_const.add ((ha00.const_mul 1).mul_const _)).add
      ((ha11.const_mul 1).mul_const _)).add
      (((ha00.mul ha11).sub (ha01.mul ha10)).mul_const _)
  have hset : gmEXModalTuringRegion Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t =
      ({ab : ℝ × ℝ | 0 < h_t} ∩
        ({ab : ℝ × ℝ |
            let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
            IsKineticStable (J 0 0) (J 0 1) (J 1 0) (J 1 1)} ∩
          ({ab : ℝ × ℝ |
              let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
              s.reactionClass = .se → 1 - h_t * J 0 0 ≠ 0} ∩
            ({ab : ℝ × ℝ |
                let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
                s.reactionClass = .ase → 1 - h_t * J 1 1 ≠ 0} ∩
              {ab : ℝ × ℝ |
                let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
                IsStableOnMode (reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1))})))) ∩
      ⋃ μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ,
        ({ab : ℝ × ℝ |
            let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
            juryOne (modalAmpMatrix .ex s h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) μ) < 0} ∪
         {ab : ℝ × ℝ |
            let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
            juryTwo (modalAmpMatrix .ex s h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) μ) < 0}) := by
    ext ab
    simp only [mem_gmEXModalTuringRegion_iff, exModalCriterion_def, Set.mem_inter_iff,
      Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, exists_prop]
  rw [hset]
  refine ((MeasurableSet.const (0 < h_t)).inter
      ((measurableSet_gmIsKineticStable Dᵤ Dᵥ γ c).inter
        ((measurableSet_gmNeZero_se s h_t Dᵤ Dᵥ γ c).inter
          ((measurableSet_gmNeZero_ase s h_t Dᵤ Dᵥ γ c).inter
            (measurableSet_gmHomStable s h_t Dᵤ Dᵥ γ c))))).inter
    (Finset.measurableSet_biUnion _ fun μ _ ↦ ?_)
  exact (measurableSet_lt (hJ1 μ) measurable_const).union
    (measurableSet_lt (hJ2 μ) measurable_const)

/-! ### 3. IMEX Exact Coverage and Small-`h_t` Convergence (`G^{\mathcal S}(h_t) → 1`) -/

/-- Exact `greenCoverage = 1` for `IE-EE` (IMEX) whenever `h_t` lies uniformly below the EE
homogeneous stability threshold across `Ω ∩ gmContTuringRegion Dᵤ Dᵥ γ c`. -/
theorem greenCoverage_imex_eq_one_of_uniform_hom {Dᵤ Dᵥ γ c h_t : ℝ}
    (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ) (hh : 0 < h_t) {Ω : Set (ℝ × ℝ)}
    (hpos : 0 < MeasureTheory.volume.real (Ω ∩ gmContTuringRegion Dᵤ Dᵥ γ c))
    (hhom : ∀ ab ∈ Ω ∩ gmContTuringRegion Dᵤ Dᵥ γ c,
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      h_t < homThresholdEE (J 0 0 + J 1 1) (J 0 0 * J 1 1 - J 0 1 * J 1 0)) :
    greenCoverage Ω (gmContTuringRegion Dᵤ Dᵥ γ c) (gmIEAlgTuringRegion .ee Dᵤ Dᵥ γ c h_t) =
      1 := by
  refine greenCoverage_eq_one_of_subset hpos fun ab hab ↦ ?_
  have hcont : ab ∈ gmContTuringRegion Dᵤ Dᵥ γ c := hab.2
  rw [mem_gmContTuringRegion_iff] at hcont
  obtain ⟨hkin, μ, hμ, hpoly⟩ := hcont
  set J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
  have hm : 2 * Real.sqrt (Dᵤ * Dᵥ * (J 0 0 * J 1 1 - J 0 1 * J 1 0)) <
      Dᵤ * J 1 1 + Dᵥ * J 0 0 :=
    ((hasContinuousTuring_iff_algebraic hDu hDv).mp ⟨hkin, μ, hμ, hpoly⟩ |> fun h ↦ by
      have hprod : 0 ≤ Dᵤ * Dᵥ * (J 0 0 * J 1 1 - J 0 1 * J 1 0) :=
        mul_nonneg (mul_nonneg hDu.le hDv.le) hkin.2.le
      have hsq : (2 * Real.sqrt (Dᵤ * Dᵥ * (J 0 0 * J 1 1 - J 0 1 * J 1 0))) ^ 2 <
          (Dᵤ * J 1 1 + Dᵥ * J 0 0) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hprod]
        nlinarith [h.2.2]
      exact (sq_lt_sq₀ (by positivity) h.2.1.le).mp hsq)
  have hpres := (thm_imex_sufficient_turing_regime (Set.Ioi 0) (fun _ h ↦ h.le) hDu hDv hkin hm hh
    (hhom ab hab)).1
  rw [isTuringPreservingOn_iff, modalAmpMatrix_zero_eq_reactionJacobian] at hpres
  have hunst := ((hpres.2 μ hμ hpoly.ne).2).mpr hpoly
  rw [mem_gmIEAlgTuringRegion_iff,
    ieAlgCriterion_iff_hasDiscreteTuringInstability .ee hh hDu hDv hkin (by simp) (by simp),
    hasDiscreteTuringInstability_iff, modalAmpMatrix_zero_eq_reactionJacobian]
  exact ⟨hpres.1, μ, hμ, hunst⟩

/-- Small-`h_t` recovery `G^{IE-S}(h_t) → 1` as `h_t → 0+` for every `IE-S` splitting scheme
whenever `Ω ∩ gmContTuringRegion` has strictly positive finite Lebesgue measure. -/
theorem greenCoverage_ie_tendsto_one (s : ReactionScheme) {Dᵤ Dᵥ γ c : ℝ}
    (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ) {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (hpos : 0 < MeasureTheory.volume.real (Ω ∩ gmContTuringRegion Dᵤ Dᵥ γ c)) :
    Filter.Tendsto (fun h_t ↦ greenCoverage Ω (gmContTuringRegion Dᵤ Dᵥ γ c)
      (gmIEAlgTuringRegion s Dᵤ Dᵥ γ c h_t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  set C := gmContTuringRegion Dᵤ Dᵥ γ c
  set μ : MeasureTheory.Measure (ℝ × ℝ) := MeasureTheory.volume.restrict (Ω ∩ C)
  have hC_meas : MeasurableSet C := measurableSet_gmContTuringRegion Dᵤ Dᵥ γ c
  have hOC_meas : MeasurableSet (Ω ∩ C) := hΩ.inter hC_meas
  have hfin : MeasureTheory.volume (Ω ∩ C) ≠ ⊤ := by
    intro htop
    simp [MeasureTheory.measureReal_def, htop] at hpos
  have : MeasureTheory.IsFiniteMeasure μ := MeasureTheory.isFiniteMeasure_restrict.mpr hfin
  have h_meas : ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ),
      MeasureTheory.AEStronglyMeasurable
        ((gmIEAlgTuringRegion s Dᵤ Dᵥ γ c h_t).indicator (1 : ℝ × ℝ → ℝ)) μ :=
    Eventually.of_forall fun h_t ↦
      continuous_const.aestronglyMeasurable.indicator
        (measurableSet_gmIEAlgTuringRegion s Dᵤ Dᵥ γ c h_t)
  have h_bound : ∃ K : ℝ, ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ ab ∂μ, ‖(gmIEAlgTuringRegion s Dᵤ Dᵥ γ c h_t).indicator (1 : ℝ × ℝ → ℝ) ab‖ ≤ K :=
    ⟨1, Eventually.of_forall fun h_t ↦ Eventually.of_forall fun ab ↦ by
      by_cases hab : ab ∈ gmIEAlgTuringRegion s Dᵤ Dᵥ γ c h_t <;> simp [hab]⟩
  have h_lim : ∀ᵐ ab ∂μ, Filter.Tendsto (fun h_t ↦
      (gmIEAlgTuringRegion s Dᵤ Dᵥ γ c h_t).indicator (1 : ℝ × ℝ → ℝ) ab)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem hOC_meas] with ab hab
    have hcrit := ieAlgCriterion_eventually_of_hasContinuousTuring s hDu hDv hab.2
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hcrit] with h_t hh
    simp [mem_gmIEAlgTuringRegion_iff.mpr hh]
  have ht_int : Filter.Tendsto (fun h_t ↦
      ∫ ab, (gmIEAlgTuringRegion s Dᵤ Dᵥ γ c h_t).indicator (1 : ℝ × ℝ → ℝ) ab ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : ℝ × ℝ, (1 : ℝ) ∂μ)) :=
    MeasureTheory.tendsto_integral_filter_of_norm_le_const h_meas h_bound h_lim
  have hint_const : ∫ _ : ℝ × ℝ, (1 : ℝ) ∂μ = MeasureTheory.volume.real (Ω ∩ C) := by
    rw [MeasureTheory.integral_const, MeasureTheory.measureReal_restrict_apply_univ, smul_eq_mul,
      mul_one]
  rw [hint_const] at ht_int
  have ht_cov : Filter.Tendsto (fun h_t ↦
      (∫ ab, (gmIEAlgTuringRegion s Dᵤ Dᵥ γ c h_t).indicator (1 : ℝ × ℝ → ℝ) ab ∂μ) /
        MeasureTheory.volume.real (Ω ∩ C))
      (𝓝[>] (0 : ℝ)) (𝓝 (MeasureTheory.volume.real (Ω ∩ C) /
        MeasureTheory.volume.real (Ω ∩ C))) :=
    ht_int.div_const _
  rw [div_self hpos.ne'] at ht_cov
  refine ht_cov.congr fun h_t ↦ ?_
  exact (greenCoverage_eq_integral Ω C (measurableSet_gmIEAlgTuringRegion s Dᵤ Dᵥ γ c h_t)).symm

/-- Small-`h_t` recovery `G_{h,M}^{EX-S}(h_t) → 1` as `h_t → 0+` for every `EX-S` splitting
scheme on any mesh `(Nx, Ny, M, hₓ, hᵧ)` resolving a.e. parameter point in `Ω ∩ C` with a
retained continuous Turing mode `μ ∈ \Lambda_h^M`. -/
theorem greenCoverage_ex_tendsto_one (Nx Ny M : ℕ) (hₓ hᵧ : ℝ) (s : ReactionScheme)
    {Dᵤ Dᵥ γ c : ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (hpos : 0 < MeasureTheory.volume.real (Ω ∩ gmContTuringRegion Dᵤ Dᵥ γ c))
    (hmode : ∀ᵐ ab ∂MeasureTheory.volume.restrict (Ω ∩ gmContTuringRegion Dᵤ Dᵥ γ c),
      ∃ μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ,
        let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
        turingPoly Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) μ < 0) :
    Filter.Tendsto (fun h_t ↦ greenCoverage Ω (gmContTuringRegion Dᵤ Dᵥ γ c)
      (gmEXModalTuringRegion Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  set C := gmContTuringRegion Dᵤ Dᵥ γ c
  set μ : MeasureTheory.Measure (ℝ × ℝ) := MeasureTheory.volume.restrict (Ω ∩ C)
  have hC_meas : MeasurableSet C := measurableSet_gmContTuringRegion Dᵤ Dᵥ γ c
  have hOC_meas : MeasurableSet (Ω ∩ C) := hΩ.inter hC_meas
  have hfin : MeasureTheory.volume (Ω ∩ C) ≠ ⊤ := by
    intro htop
    simp [MeasureTheory.measureReal_def, htop] at hpos
  have : MeasureTheory.IsFiniteMeasure μ := MeasureTheory.isFiniteMeasure_restrict.mpr hfin
  have h_meas : ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ),
      MeasureTheory.AEStronglyMeasurable
        ((gmEXModalTuringRegion Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t).indicator (1 : ℝ × ℝ → ℝ)) μ :=
    Eventually.of_forall fun h_t ↦
      continuous_const.aestronglyMeasurable.indicator
        (measurableSet_gmEXModalTuringRegion Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t)
  have h_bound : ∃ K : ℝ, ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ ab ∂μ,
        ‖(gmEXModalTuringRegion Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t).indicator (1 : ℝ × ℝ → ℝ) ab‖ ≤
          K :=
    ⟨1, Eventually.of_forall fun h_t ↦ Eventually.of_forall fun ab ↦ by
      by_cases hab : ab ∈ gmEXModalTuringRegion Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t <;> simp [hab]⟩
  have h_lim : ∀ᵐ ab ∂μ, Filter.Tendsto (fun h_t ↦
      (gmEXModalTuringRegion Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t).indicator (1 : ℝ × ℝ → ℝ) ab)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem hOC_meas, hmode] with ab hab hμ
    have hcrit := exModalCriterion_eventually_of_mode_turing Nx Ny M hₓ hᵧ s hab.2.1 hμ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hcrit] with h_t hh
    simp [mem_gmEXModalTuringRegion_iff.mpr hh]
  have ht_int : Filter.Tendsto (fun h_t ↦
      ∫ ab, (gmEXModalTuringRegion Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t).indicator (1 : ℝ × ℝ → ℝ) ab ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : ℝ × ℝ, (1 : ℝ) ∂μ)) :=
    MeasureTheory.tendsto_integral_filter_of_norm_le_const h_meas h_bound h_lim
  have hint_const : ∫ _ : ℝ × ℝ, (1 : ℝ) ∂μ = MeasureTheory.volume.real (Ω ∩ C) := by
    rw [MeasureTheory.integral_const, MeasureTheory.measureReal_restrict_apply_univ, smul_eq_mul,
      mul_one]
  rw [hint_const] at ht_int
  have ht_cov : Filter.Tendsto (fun h_t ↦
      (∫ ab, (gmEXModalTuringRegion Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t).indicator
          (1 : ℝ × ℝ → ℝ) ab ∂μ) /
        MeasureTheory.volume.real (Ω ∩ C))
      (𝓝[>] (0 : ℝ)) (𝓝 (MeasureTheory.volume.real (Ω ∩ C) /
        MeasureTheory.volume.real (Ω ∩ C))) :=
    ht_int.div_const _
  rw [div_self hpos.ne'] at ht_cov
  refine ht_cov.congr fun h_t ↦ ?_
  exact (greenCoverage_eq_integral Ω C
    (measurableSet_gmEXModalTuringRegion Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t)).symm

/-- Pointwise-assumption variant of `greenCoverage_ex_tendsto_one`. -/
theorem greenCoverage_ex_tendsto_one_of_forall (Nx Ny M : ℕ) (hₓ hᵧ : ℝ) (s : ReactionScheme)
    {Dᵤ Dᵥ γ c : ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (hpos : 0 < MeasureTheory.volume.real (Ω ∩ gmContTuringRegion Dᵤ Dᵥ γ c))
    (hmode : ∀ ab ∈ Ω ∩ gmContTuringRegion Dᵤ Dᵥ γ c,
      ∃ μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ,
        let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
        turingPoly Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) μ < 0) :
    Filter.Tendsto (fun h_t ↦ greenCoverage Ω (gmContTuringRegion Dᵤ Dᵥ γ c)
      (gmEXModalTuringRegion Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  refine greenCoverage_ex_tendsto_one Nx Ny M hₓ hᵧ s hΩ hpos ?_
  have hOC_meas : MeasurableSet (Ω ∩ gmContTuringRegion Dᵤ Dᵥ γ c) :=
    hΩ.inter (measurableSet_gmContTuringRegion Dᵤ Dᵥ γ c)
  filter_upwards [MeasureTheory.ae_restrict_mem hOC_meas] with ab hab
  exact hmode ab hab

/-! ### 4. Example 2 Neighbourhood Box Green-Coverage Theorems -/

/-- Open Example 2 neighbourhood parameter box `(0.69, 0.70) × (1.99, 2.01)` around
`(a₂, b₂) = (0.6933, 2)`. -/
def exampleTwoBox : Set (ℝ × ℝ) :=
  Set.Ioo (69 / 100 : ℝ) (70 / 100) ×ˢ Set.Ioo (199 / 100 : ℝ) (201 / 100)

/-- Definitional unfolding of `exampleTwoBox`. -/
theorem exampleTwoBox_def :
    exampleTwoBox = Set.Ioo (69 / 100 : ℝ) (70 / 100) ×ˢ Set.Ioo (199 / 100 : ℝ) (201 / 100) :=
  rfl

/-- Borel measurability of `exampleTwoBox`. -/
theorem measurableSet_exampleTwoBox : MeasurableSet exampleTwoBox :=
  measurableSet_Ioo.prod measurableSet_Ioo

/-- Exact two-dimensional Lebesgue measure `1 / 5000` of `exampleTwoBox`. -/
theorem exampleTwoBox_volume_real : MeasureTheory.volume.real exampleTwoBox = 1 / 5000 := by
  rw [exampleTwoBox_def, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.measureReal_prod_prod,
    Real.volume_real_Ioo_of_le (by norm_num), Real.volume_real_Ioo_of_le (by norm_num)]
  norm_num

/-- Finiteness of the Lebesgue measure of `exampleTwoBox`. -/
theorem exampleTwoBox_volume_ne_top : MeasureTheory.volume exampleTwoBox ≠ ⊤ := by
  intro htop
  have hpos : (0 : ℝ) < MeasureTheory.volume.real exampleTwoBox := by
    rw [exampleTwoBox_volume_real]; norm_num
  simp [MeasureTheory.measureReal_def, htop] at hpos

/-- Inclusion of `exampleTwoBox` inside `gmContTuringRegion 1 160 5 1`. -/
theorem exampleTwoBox_subset_gmContTuringRegion :
    exampleTwoBox ⊆ gmContTuringRegion 1 160 5 1 := by
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  exact gmBox_subset_contTuringRegion (Set.Ioo_subset_Icc_self ha) (Set.Ioo_subset_Icc_self hb)

/-- Exact `0`/`1` `IE-S` green-coverage values over `exampleTwoBox` at `h_t = 1/20`:
`G^{IE-S}(1/20) = 1` for `EE`, `SE/PE`, and `EVSE/EVPE`, whereas `G^{IE-S}(1/20) = 0` for the
adjoint-symplectic and adjoint-Poisson schemes `ASE/APE` and `EVASE/EVAPE`. -/
theorem exampleTwoBox_ie_greenCoverage :
    (∀ s : ReactionScheme, s = .ee ∨ s = .se ∨ s = .pe ∨ s = .evse ∨ s = .evpe →
      greenCoverage exampleTwoBox (gmContTuringRegion 1 160 5 1)
        (gmIEAlgTuringRegion s 1 160 5 1 (1 / 20)) = 1) ∧
    (∀ s : ReactionScheme, s = .ase ∨ s = .ape ∨ s = .evase ∨ s = .evape →
      greenCoverage exampleTwoBox (gmContTuringRegion 1 160 5 1)
        (gmIEAlgTuringRegion s 1 160 5 1 (1 / 20)) = 0) := by
  have hinter : exampleTwoBox ∩ gmContTuringRegion 1 160 5 1 = exampleTwoBox :=
    Set.inter_eq_left.mpr exampleTwoBox_subset_gmContTuringRegion
  have hpos : 0 < MeasureTheory.volume.real (exampleTwoBox ∩ gmContTuringRegion 1 160 5 1) := by
    rw [hinter, exampleTwoBox_volume_real]; norm_num
  constructor
  · intro s hs
    refine greenCoverage_eq_one_of_subset hpos ?_
    rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, _⟩
    exact (exampleTwoBox_ie_uniform_classification (Set.Ioo_subset_Icc_self ha)
      (Set.Ioo_subset_Icc_self hb)).1 s hs
  · intro s hs
    refine greenCoverage_eq_zero_of_disjoint ?_
    rw [hinter, Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact (exampleTwoBox_ie_uniform_classification (Set.Ioo_subset_Icc_self ha)
      (Set.Ioo_subset_Icc_self hb)).2 s hs

/-- Exact `0`/`1` `EX-S` green-coverage values over `exampleTwoBox` at `h_t = 1/20`: for any mesh
retaining a mode `μ ∈ [0.35, 0.45]`, `G_{h,M}^{EX-S}(1/20) = 1` for `EE`, `SE/PE`, and
`EVSE/EVPE`, whereas on every mesh `G_{h,M}^{EX-S}(1/20) = 0` for `ASE/APE` and `EVASE/EVAPE`. -/
theorem exampleTwoBox_ex_greenCoverage :
    (∀ s : ReactionScheme, s = .ee ∨ s = .se ∨ s = .pe ∨ s = .evse ∨ s = .evpe →
      ∀ (Nx Ny M : ℕ) (hₓ hᵧ μ : ℝ),
        μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ →
        μ ∈ Set.Icc (35 / 100 : ℝ) (45 / 100) →
        greenCoverage exampleTwoBox (gmContTuringRegion 1 160 5 1)
          (gmEXModalTuringRegion Nx Ny M hₓ hᵧ s 1 160 5 1 (1 / 20)) = 1) ∧
    (∀ s : ReactionScheme, s = .ase ∨ s = .ape ∨ s = .evase ∨ s = .evape →
      ∀ (Nx Ny M : ℕ) (hₓ hᵧ : ℝ),
        greenCoverage exampleTwoBox (gmContTuringRegion 1 160 5 1)
          (gmEXModalTuringRegion Nx Ny M hₓ hᵧ s 1 160 5 1 (1 / 20)) = 0) := by
  have hinter : exampleTwoBox ∩ gmContTuringRegion 1 160 5 1 = exampleTwoBox :=
    Set.inter_eq_left.mpr exampleTwoBox_subset_gmContTuringRegion
  have hpos : 0 < MeasureTheory.volume.real (exampleTwoBox ∩ gmContTuringRegion 1 160 5 1) := by
    rw [hinter, exampleTwoBox_volume_real]; norm_num
  constructor
  · intro s hs Nx Ny M hₓ hᵧ μ hmem hμ
    refine greenCoverage_eq_one_of_subset hpos ?_
    rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, _⟩
    exact (exampleTwoBox_ex_uniform_classification (Set.Ioo_subset_Icc_self ha)
      (Set.Ioo_subset_Icc_self hb)).1 s hs Nx Ny M hₓ hᵧ μ hmem hμ
  · intro s hs Nx Ny M hₓ hᵧ
    refine greenCoverage_eq_zero_of_disjoint ?_
    rw [hinter, Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact (exampleTwoBox_ex_uniform_classification (Set.Ioo_subset_Icc_self ha)
      (Set.Ioo_subset_Icc_self hb)).2 s hs Nx Ny M hₓ hᵧ

/-- Concrete `[0, 10]^2` (`h = 0.1`, `M = 500`, `99 ≤ N ≤ 100`) `EX-S` green-coverage theorem over
`exampleTwoBox` at `h_t = 1/20`. -/
theorem exampleTwoBox_ex_greenCoverage_unitTen {N : ℕ} (hNlo : 99 ≤ N) (hNhi : N ≤ 100) :
    (∀ s : ReactionScheme, s = .ee ∨ s = .se ∨ s = .pe ∨ s = .evse ∨ s = .evpe →
      greenCoverage exampleTwoBox (gmContTuringRegion 1 160 5 1)
        (gmEXModalTuringRegion N N 500 (1 / 10) (1 / 10) s 1 160 5 1 (1 / 20)) = 1) ∧
    (∀ s : ReactionScheme, s = .ase ∨ s = .ape ∨ s = .evase ∨ s = .evape →
      greenCoverage exampleTwoBox (gmContTuringRegion 1 160 5 1)
        (gmEXModalTuringRegion N N 500 (1 / 10) (1 / 10) s 1 160 5 1 (1 / 20)) = 0) := by
  have hmem := ecdfNeumannModeEig_sq_zero_mem_retained (N := N) (M := 500) (h := 1 / 10)
    (k := ⟨2, by omega⟩) (by norm_num) (by simp) (by norm_num)
  have hbd := squareMode_two_zero_bounds hNlo hNhi
  exact ⟨fun s hs ↦ exampleTwoBox_ex_greenCoverage.1 s hs N N 500 (1 / 10) (1 / 10) _ hmem hbd,
    fun s hs ↦ exampleTwoBox_ex_greenCoverage.2 s hs N N 500 (1 / 10) (1 / 10)⟩

/-! ### 5. Comparative Synthesis Across Diffusion Treatments (Sections 7.5 and 8) -/

/-- Synthesis of Section `\ref{subsec:comparative_summary}` and Section `\ref{sec:conclusions}`:
1. For both `IE` and `EX` diffusion treatments, `J₁(G^{D-S}(μ)) = h_t^2 h(μ) + O(h_t^3)` as
   `h_t → 0`, with exact sign agreement `sign(J₁(G^{IMEX}(μ))) = sign(h(μ))`.
2. In Example 1 (`h_t = 0.67`) and Example 2 (`h_t = 0.05`, `[0, 10]^2` mesh), `IE-S` and `EX-S`
   share the exact reaction-family classification and green-coverage dichotomy (`SE/PE` balanced,
   `EE` `J₂`-spurious in Example 1 / `G = 1` in Example 2, `ASE/APE` and `EVASE/EVAPE`
   homogeneously inadmissible in Example 1 / suppressing `G = 0` in Example 2).
3. Neither `IE-S` nor `EX-S` guarantees `h_t`-independent Turing-region preservation (`h_t = 0.67`
   lies below `homThresholdEE` yet fails `imexDomThreshold` and destabilizes both `IE-EE` and
   `EX-EE`). -/
theorem comparative_summary_reaction_dichotomy {N : ℕ} (hNlo : 99 ≤ N) (hNhi : N ≤ 100) :
    (∀ (d : DiffusionScheme) (s : ReactionScheme) (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ),
      (fun h_t ↦ juryOne (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) -
        h_t ^ 2 * turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) =O[𝓝 (0 : ℝ)] (· ^ 3)) ∧
    (∀ {h_t Dᵤ Dᵥ : ℝ}, 0 < h_t → 0 ≤ Dᵤ → 0 ≤ Dᵥ → ∀ (fᵤ fᵥ gᵤ gᵥ : ℝ) {μ : ℝ}, 0 ≤ μ →
      (juryOne (modalAmpMatrix .ie .ee h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) < 0 ↔
        turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0)) ∧
    (gmIERegionColour .ee exampleOneGM.Du exampleOneGM.Dv exampleOneGM.gamma exampleOneGM.c
        (67 / 100) (exampleOneGM.a, exampleOneGM.b) = .orange ∧
      gmEXRegionColour N N 500 (1 / 10) (1 / 10) .ee exampleOneGM.Du exampleOneGM.Dv
        exampleOneGM.gamma exampleOneGM.c (67 / 100) (exampleOneGM.a, exampleOneGM.b) =
        .orange ∧
      gmIERegionColour .se exampleOneGM.Du exampleOneGM.Dv exampleOneGM.gamma exampleOneGM.c
        (67 / 100) (exampleOneGM.a, exampleOneGM.b) = .grey ∧
      gmEXRegionColour N N 500 (1 / 10) (1 / 10) .se exampleOneGM.Du exampleOneGM.Dv
        exampleOneGM.gamma exampleOneGM.c (67 / 100) (exampleOneGM.a, exampleOneGM.b) = .grey) ∧
    (∀ s : ReactionScheme, s = .ee ∨ s = .se ∨ s = .pe ∨ s = .evse ∨ s = .evpe →
      gmIERegionColour s exampleTwoGM.Du exampleTwoGM.Dv exampleTwoGM.gamma exampleTwoGM.c
        (1 / 20) (exampleTwoGM.a, exampleTwoGM.b) = .green ∧
      gmEXRegionColour N N 500 (1 / 10) (1 / 10) s exampleTwoGM.Du exampleTwoGM.Dv
        exampleTwoGM.gamma exampleTwoGM.c (1 / 20) (exampleTwoGM.a, exampleTwoGM.b) = .green ∧
      greenCoverage exampleTwoBox (gmContTuringRegion 1 160 5 1)
        (gmIEAlgTuringRegion s 1 160 5 1 (1 / 20)) = 1 ∧
      greenCoverage exampleTwoBox (gmContTuringRegion 1 160 5 1)
        (gmEXModalTuringRegion N N 500 (1 / 10) (1 / 10) s 1 160 5 1 (1 / 20)) = 1) ∧
    (∀ s : ReactionScheme, s = .ase ∨ s = .ape ∨ s = .evase ∨ s = .evape →
      gmIERegionColour s exampleTwoGM.Du exampleTwoGM.Dv exampleTwoGM.gamma exampleTwoGM.c
        (1 / 20) (exampleTwoGM.a, exampleTwoGM.b) = .blue ∧
      gmEXRegionColour N N 500 (1 / 10) (1 / 10) s exampleTwoGM.Du exampleTwoGM.Dv
        exampleTwoGM.gamma exampleTwoGM.c (1 / 20) (exampleTwoGM.a, exampleTwoGM.b) = .blue ∧
      greenCoverage exampleTwoBox (gmContTuringRegion 1 160 5 1)
        (gmIEAlgTuringRegion s 1 160 5 1 (1 / 20)) = 0 ∧
      greenCoverage exampleTwoBox (gmContTuringRegion 1 160 5 1)
        (gmEXModalTuringRegion N N 500 (1 / 10) (1 / 10) s 1 160 5 1 (1 / 20)) = 0) ∧
    (imexDomThreshold exampleOneGM.Du exampleOneGM.Dv
        (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 1 1) < 67 / 100 ∧
      (67 / 100 : ℝ) < homThresholdEE
        ((gmReactionJacobian exampleOneGM 0 0) + (gmReactionJacobian exampleOneGM 1 1))
        ((gmReactionJacobian exampleOneGM 0 0) * (gmReactionJacobian exampleOneGM 1 1) -
          (gmReactionJacobian exampleOneGM 0 1) * (gmReactionJacobian exampleOneGM 1 0))) := by
  have hex1 := exampleOne_ex_diagnostics_unitTen hNlo hNhi
  have hex2 := exampleTwo_ex_diagnostics_unitTen hNlo hNhi
  have hcov_ie := exampleTwoBox_ie_greenCoverage
  have hcov_ex := exampleTwoBox_ex_greenCoverage_unitTen hNlo hNhi
  have hdom := exampleOne_imex_dominance_fail_witness
  have hbox_ie := exampleTwoBox_ie_uniform_classification (a := exampleTwoGM.a)
    (b := exampleTwoGM.b) (by simp; norm_num) (by simp; norm_num)
  have hkin2 := exampleTwo_continuous_turing_unstable_witness.1
  have hcont2 := exampleTwo_continuous_turing_unstable_witness.2.2.1
  have hstab2 := tab_hom_thresholds_exampleTwo.2.2.2.2
  have hsf2 : 1 - (1 / 20 : ℝ) * gmReactionJacobian exampleTwoGM 0 0 ≠ 0 := by
    rw [exampleTwoGM_jacobian_entries.1]; norm_num
  have hsg2 : 1 - (1 / 20 : ℝ) * gmReactionJacobian exampleTwoGM 1 1 ≠ 0 := by
    rw [exampleTwoGM_jacobian_entries.2.2.2]; norm_num
  have hmod2 : gmModel exampleTwoGM.Du exampleTwoGM.Dv exampleTwoGM.gamma exampleTwoGM.c
      (exampleTwoGM.a, exampleTwoGM.b) = exampleTwoGM := rfl
  refine ⟨fun d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ ↦ juryOne_continuous_interpretation d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ,
    fun {h_t Dᵤ Dᵥ} hh hDu hDv fᵤ fᵥ gᵤ gᵥ {μ} hμ ↦
      (prop_EE_J1_structure hh hDu hDv fᵤ fᵥ gᵤ gᵥ hμ).2.1,
    ⟨tab_IE_algebraic_example1.1.2.2.2.2.2.2, hex1.2.1,
      tab_IE_algebraic_example1.2.1.2.2.2.2.2.2.2.1, hex1.2.2.2.2.1⟩,
    fun s hs ↦ ?_, fun s hs ↦ ?_, ⟨hdom.2.1, hdom.2.2.1⟩⟩
  · have h_ie_green : gmIERegionColour s exampleTwoGM.Du exampleTwoGM.Dv exampleTwoGM.gamma
        exampleTwoGM.c (1 / 20) (exampleTwoGM.a, exampleTwoGM.b) = .green := by
      rw [gmIERegionColour_def, classifyRegionColour_eq_green_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [hmod2]; exact ⟨by norm_num, hkin2, fun _ ↦ hsf2, fun _ ↦ hsg2, hstab2 s⟩
      · rw [mem_gmContTuringRegion_iff, hmod2]; exact hcont2
      · rw [exampleTwoGM_Du, exampleTwoGM_Dv, exampleTwoGM_gamma, exampleTwoGM_c]
        exact hbox_ie.1 s hs
    exact ⟨h_ie_green, (hex2.1 s hs).2, hcov_ie.1 s hs, hcov_ex.1 s hs⟩
  · have h_ie_blue : gmIERegionColour s exampleTwoGM.Du exampleTwoGM.Dv exampleTwoGM.gamma
        exampleTwoGM.c (1 / 20) (exampleTwoGM.a, exampleTwoGM.b) = .blue := by
      rw [gmIERegionColour_def, classifyRegionColour_eq_blue_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [hmod2]; exact ⟨by norm_num, hkin2, fun _ ↦ hsf2, fun _ ↦ hsg2, hstab2 s⟩
      · rw [mem_gmContTuringRegion_iff, hmod2]; exact hcont2
      · rw [exampleTwoGM_Du, exampleTwoGM_Dv, exampleTwoGM_gamma, exampleTwoGM_c]
        exact hbox_ie.2 s hs
    exact ⟨h_ie_blue, (hex2.2 s hs).2.2, hcov_ie.2 s hs, hcov_ex.2 s hs⟩

end Papers.arxiv_2606_23211
