module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olaf Frommann, "Rule-Induced Behavior of
   Fuzzy Scalar Objective Functions for Reliable Multi-Criteria Decision Making",
   arXiv:2607.20731, https://arxiv.org/abs/2607.20731v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20731.DominatedStudy

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytical and Parabolic C4 Mechanisms in the Dominated-Reference Study

This module formalizes under standard Lean axioms the sampled grids, empirical aggregation, and
analytical plus concrete parabolic rule-induced mechanisms for the two-dimensional
dominated-reference study of Olaf Frommann, *Rule-Induced Behavior of Fuzzy Scalar Objective
Functions for Reliable Multi-Criteria Decision Making*, `arXiv:2607.20731`:

1. **Sampled candidate grid and reference parameters**: `dominatedCandidateGrid` (`1001 × 201`),
   `dominatedRefParams` (`99` points), cardinality/interiority/grid-separation properties, and
   `empiricalDominatedMetrics`.
2. **Mechanism 1 (`RSP` — reference-stagnation plateau)**:
   `singleConsequent_tieFraction_and_unique_refDesign`,
   `classifyDominatedBehavior_singleConsequent_eq_rsp`, `parabolicRulesSingleTolerable`, and
   unconditional `RSP` corollaries on `convexFront` and `concaveFront`.
3. **Mechanism 2 (`RL` — reference lock)**: `parabolicRulesF4`, strict reference-neighborhood
   desirability (`parabolicRulesF4_desirable_iff`), exact minimum at `refDesign lam` with tie
   fraction `≤ 1 / 10` (`parabolicRulesF4_pointwise_rl`), aggregated `.rl` classification, and
   unconditional `RL` corollaries on `convexFront` and `concaveFront`.
4. **Mechanism 3 (`PRI` — Pareto reference improvement)**: `parabolicRulesF6`, strict-dominance
   cone characterization (`parabolicRulesF6_strict_dominance_and_pareto_descent`), Pareto-slice
   optimality (`parabolicRulesF6_pointwise_pri`), aggregated `.pri` classification, and
   unconditional `PRI` corollaries on `convexFront` and `concaveFront`.

## Main declarations

- `Papers.arxiv_2607_20731.dominatedCandidateGrid`,
  `Papers.arxiv_2607_20731.dominatedRefParams`,
  `Papers.arxiv_2607_20731.empiricalDominatedMetrics`.
- `Papers.arxiv_2607_20731.singleConsequent_tieFraction_and_unique_refDesign`,
  `Papers.arxiv_2607_20731.classifyDominatedBehavior_singleConsequent_eq_rsp`,
  `Papers.arxiv_2607_20731.parabolicRulesSingleTolerable`,
  `Papers.arxiv_2607_20731.parabolicSingleTolerable_convexFront_rsp`,
  `Papers.arxiv_2607_20731.parabolicSingleTolerable_concaveFront_rsp`.
- `Papers.arxiv_2607_20731.parabolicRulesF4`,
  `Papers.arxiv_2607_20731.parabolicRulesF4_pointwise_rl`,
  `Papers.arxiv_2607_20731.classifyDominatedBehavior_parabolicF4_eq_rl`,
  `Papers.arxiv_2607_20731.parabolicRulesF4_convexFront_rl`,
  `Papers.arxiv_2607_20731.parabolicRulesF4_concaveFront_rl`.
- `Papers.arxiv_2607_20731.parabolicRulesF6`,
  `Papers.arxiv_2607_20731.parabolicRulesF6_pointwise_pri`,
  `Papers.arxiv_2607_20731.classifyDominatedBehavior_parabolicF6_eq_pri`,
  `Papers.arxiv_2607_20731.parabolicRulesF6_convexFront_pri`,
  `Papers.arxiv_2607_20731.parabolicRulesF6_concaveFront_pri`.

## Source correspondence

Anchored to `manuscript.tex`:
- `\label{sec:2d_study}` (lines 538–599) and `\label{sec:metrics}` (lines 615–628):
  `dominatedCandidateGrid`, `dominatedRefParams`.
- `\label{sec:dominated_reference_metrics}` (lines 1034–1059): `empiricalDominatedMetrics`.
- `\label{sec:dominated_reference_results}` (lines 1268–1410):
  `RSP` (`parabolicRulesSingleTolerable`), `RL` (`parabolicRulesF4`), and `PRI`
  (`parabolicRulesF6`) mechanism theorems and front instantiations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20731

/-! ### 3. Analytical and concrete parabolic C4 dominated-reference mechanisms -/

/-- Sampled two-dimensional `1001 × 201` tensor-product candidate grid on `[0, 1] × [0, 1]`. -/
noncomputable def dominatedCandidateGrid : Finset (ℝ × ℝ) :=
  ((Finset.range 1001).image fun i : ℕ ↦ (i : ℝ) / 1000) ×ˢ
    ((Finset.range 201).image fun j : ℕ ↦ (j : ℝ) / 200)
/-- Definitional equality for `dominatedCandidateGrid`. -/
lemma dominatedCandidateGrid_def :
    dominatedCandidateGrid =
      ((Finset.range 1001).image fun i : ℕ ↦ (i : ℝ) / 1000) ×ˢ
        ((Finset.range 201).image fun j : ℕ ↦ (j : ℝ) / 200) := rfl
attribute [irreducible] dominatedCandidateGrid

/-- Sampled 99-point reference parameter set `{0.01, 0.02, ..., 0.99}`. -/
noncomputable def dominatedRefParams : Finset ℝ :=
  (Finset.Icc (1 : ℕ) 99).image fun k : ℕ ↦ (k : ℝ) / 100
/-- Definitional equality for `dominatedRefParams`. -/
lemma dominatedRefParams_def :
    dominatedRefParams = (Finset.Icc (1 : ℕ) 99).image fun k : ℕ ↦ (k : ℝ) / 100 := rfl
attribute [irreducible] dominatedRefParams

private lemma inj_div_pos {d : ℝ} (hd : d ≠ 0) : Function.Injective (fun n : ℕ ↦ (n : ℝ) / d) :=
  fun _ _ h ↦ Nat.cast_injective ((div_left_inj₀ hd).mp h)

/-- Membership characterization for `dominatedCandidateGrid`. -/
lemma mem_dominatedCandidateGrid_iff {z : ℝ × ℝ} :
    z ∈ dominatedCandidateGrid ↔
      (∃ i : ℕ, i < 1001 ∧ (i : ℝ) / 1000 = z.1) ∧
        ∃ j : ℕ, j < 201 ∧ (j : ℝ) / 200 = z.2 := by
  rw [dominatedCandidateGrid_def, Finset.mem_product, Finset.mem_image, Finset.mem_image]
  simp only [Finset.mem_range]

/-- Membership characterization for `dominatedRefParams`. -/
lemma mem_dominatedRefParams_iff {lam : ℝ} :
    lam ∈ dominatedRefParams ↔ ∃ k : ℕ, (1 ≤ k ∧ k ≤ 99) ∧ (k : ℝ) / 100 = lam := by
  rw [dominatedRefParams_def, Finset.mem_image]; simp only [Finset.mem_Icc]

/-- `dominatedCandidateGrid` contains `1001 × 201 = 201201` candidate points. -/
theorem card_dominatedCandidateGrid : dominatedCandidateGrid.card = 201201 := by
  rw [dominatedCandidateGrid_def, Finset.card_product,
    Finset.card_image_of_injective _ (inj_div_pos (by norm_num)),
    Finset.card_image_of_injective _ (inj_div_pos (by norm_num)),
    Finset.card_range, Finset.card_range]
/-- `dominatedCandidateGrid` is nonempty. -/
theorem dominatedCandidateGrid_nonempty : dominatedCandidateGrid.Nonempty :=
  Finset.card_pos.mp (by rw [card_dominatedCandidateGrid]; decide)

/-- Every point of `dominatedCandidateGrid` belongs to `designSpace = [0, 1] × [0, 1]`. -/
theorem dominatedCandidateGrid_subset_designSpace {z : ℝ × ℝ}
    (hz : z ∈ dominatedCandidateGrid) : z ∈ designSpace := by
  rcases mem_dominatedCandidateGrid_iff.mp hz with ⟨⟨i, hi, hzi⟩, ⟨j, hj, hzj⟩⟩
  have hi1 : (i : ℝ) ≤ 1000 := by exact_mod_cast Nat.le_of_lt_succ hi
  have hj1 : (j : ℝ) ≤ 200 := by exact_mod_cast Nat.le_of_lt_succ hj
  rw [mem_designSpace_iff, ← hzi, ← hzj]
  exact ⟨⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩⟩

/-- `dominatedRefParams` contains `99` reference parameter values. -/
theorem card_dominatedRefParams : dominatedRefParams.card = 99 := by
  rw [dominatedRefParams_def, Finset.card_image_of_injective _ (inj_div_pos (by norm_num)),
    Nat.card_Icc]
/-- `dominatedRefParams` is nonempty. -/
theorem dominatedRefParams_nonempty : dominatedRefParams.Nonempty :=
  Finset.card_pos.mp (by rw [card_dominatedRefParams]; decide)

/-- Every `lam ∈ dominatedRefParams` lies strictly in `(0, 1)`. -/
theorem dominatedRefParams_subset_Ioo {lam : ℝ} (hlam : lam ∈ dominatedRefParams) :
    lam ∈ Set.Ioo 0 1 := by
  rcases mem_dominatedRefParams_iff.mp hlam with ⟨k, hk, rfl⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
  have hk99 : (k : ℝ) ≤ 99 := by exact_mod_cast hk.2
  exact ⟨by linarith, by linarith⟩

/-- Every `lam ∈ dominatedRefParams` belongs to `[0, 1]`. -/
theorem dominatedRefParams_subset_Icc {lam : ℝ} (hlam : lam ∈ dominatedRefParams) :
    lam ∈ Set.Icc 0 1 :=
  let h := dominatedRefParams_subset_Ioo hlam; ⟨h.1.le, h.2.le⟩

/-- For every `lam ∈ dominatedRefParams`, `refDesign lam` lies on `dominatedCandidateGrid`. -/
theorem refDesign_mem_dominatedCandidateGrid {lam : ℝ} (hlam : lam ∈ dominatedRefParams) :
    refDesign lam ∈ dominatedCandidateGrid := by
  rcases mem_dominatedRefParams_iff.mp hlam with ⟨k, hk, rfl⟩
  rw [mem_dominatedCandidateGrid_iff, refDesign_fst, refDesign_snd]
  refine ⟨⟨10 * k, by omega, ?_⟩, ⟨100, by decide, by norm_num⟩⟩; push_cast; ring

/-- For every `lam ∈ dominatedRefParams`, `(lam, 0)` lies on `dominatedCandidateGrid`. -/
theorem paretoSlice_mem_dominatedCandidateGrid {lam : ℝ} (hlam : lam ∈ dominatedRefParams) :
    (lam, (0 : ℝ)) ∈ dominatedCandidateGrid := by
  rcases mem_dominatedRefParams_iff.mp hlam with ⟨k, hk, rfl⟩
  rw [mem_dominatedCandidateGrid_iff]
  refine ⟨⟨10 * k, by omega, ?_⟩, ⟨0, by decide, by norm_num⟩⟩; push_cast; ring

/-- Projecting any `z ∈ dominatedCandidateGrid` onto `(z.1, 0)` stays in `dominatedCandidateGrid`.
-/
theorem fst_zero_mem_dominatedCandidateGrid {z : ℝ × ℝ} (hz : z ∈ dominatedCandidateGrid) :
    (z.1, (0 : ℝ)) ∈ dominatedCandidateGrid := by
  rcases mem_dominatedCandidateGrid_iff.mp hz with ⟨h1, _⟩
  exact mem_dominatedCandidateGrid_iff.mpr ⟨h1, ⟨0, by decide, by norm_num⟩⟩

/-- Exact `1 / 2000` grid-denominator separation: for any `z ∈ dominatedCandidateGrid` and
`lam ∈ dominatedRefParams`, strict inequality `z.1 < embeddedCriteria g (refDesign lam) 0` forces
`z.1 ≤ embeddedCriteria g (refDesign lam) 0 - 1 / 2000` (independent of `g`). -/
theorem fst_le_ref_sub_inv_two_thousand (g : ℝ → ℝ) {z : ℝ × ℝ}
    (hz : z ∈ dominatedCandidateGrid) {lam : ℝ} (hlam : lam ∈ dominatedRefParams)
    (hlt : z.1 < embeddedCriteria g (refDesign lam) 0) :
    z.1 ≤ embeddedCriteria g (refDesign lam) 0 - 1 / 2000 := by
  rcases mem_dominatedCandidateGrid_iff.mp hz with ⟨⟨i, _, hzi⟩, _⟩
  rcases mem_dominatedRefParams_iff.mp hlam with ⟨k, _, rfl⟩
  rw [embeddedCriteria_zero_coord, refDesign_fst, refDesign_snd, eta_eq, ← hzi] at hlt ⊢
  have hmul : ((2 * i : ℕ) : ℝ) < ((15 * k + 500 : ℕ) : ℝ) := by push_cast; linarith
  have hreal : ((2 * i + 1 : ℕ) : ℝ) ≤ ((15 * k + 500 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hmul))
  push_cast at hreal; linarith

private lemma meanOver_lt_of_forall_lt {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {f : α → ℝ} {b : ℝ} (hb : ∀ x ∈ S, f x < b) : meanOver S f < b := by
  rw [meanOver_def, div_lt_iff₀ (Nat.cast_pos.mpr hS.card_pos)]
  calc ∑ x ∈ S, f x < ∑ _ ∈ S, b := Finset.sum_lt_sum_of_nonempty hS hb
    _ = b * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Empirical `DominatedMetrics` aggregated over a finite reference-parameter set `Λ` from
selected designs `zOpt` and tie fractions `tau`. -/
noncomputable def empiricalDominatedMetrics (g : ℝ → ℝ) (Λ : Finset ℝ)
    (zOpt : ℝ → ℝ × ℝ) (tau : ℝ → ℝ) : DominatedMetrics :=
  { meanTie := meanOver Λ tau
    paretoRate := meanOver Λ (fun lam ↦ paretoIndicator paretoTol (zOpt lam))
    stagnationRate :=
      meanOver Λ (fun lam ↦ stagnationIndicator stagnationTol (zOpt lam) (refDesign lam))
    dominanceRate :=
      meanOver Λ (fun lam ↦
        dominanceIndicator domTol (embeddedCriteria g (zOpt lam))
          (embeddedCriteria g (refDesign lam)))
    endpointRate := meanOver Λ (fun lam ↦ domEndpointIndicator (zOpt lam))
    meanViolation :=
      meanOver Λ (fun lam ↦
        refViolation (embeddedCriteria g (zOpt lam)) (embeddedCriteria g (refDesign lam)))
    meanImprovement :=
      meanOver Λ (fun lam ↦
        refImprovement (embeddedCriteria g (zOpt lam)) (embeddedCriteria g (refDesign lam))) }

/-- Definitional unfolding of `empiricalDominatedMetrics`. -/
lemma empiricalDominatedMetrics_def (g : ℝ → ℝ) (Λ : Finset ℝ)
    (zOpt : ℝ → ℝ × ℝ) (tau : ℝ → ℝ) :
    empiricalDominatedMetrics g Λ zOpt tau =
      { meanTie := meanOver Λ tau
        paretoRate := meanOver Λ (fun lam ↦ paretoIndicator paretoTol (zOpt lam))
        stagnationRate :=
          meanOver Λ (fun lam ↦ stagnationIndicator stagnationTol (zOpt lam) (refDesign lam))
        dominanceRate :=
          meanOver Λ (fun lam ↦
            dominanceIndicator domTol (embeddedCriteria g (zOpt lam))
              (embeddedCriteria g (refDesign lam)))
        endpointRate := meanOver Λ (fun lam ↦ domEndpointIndicator (zOpt lam))
        meanViolation :=
          meanOver Λ (fun lam ↦
            refViolation (embeddedCriteria g (zOpt lam)) (embeddedCriteria g (refDesign lam)))
        meanImprovement :=
          meanOver Λ (fun lam ↦
            refImprovement (embeddedCriteria g (zOpt lam))
              (embeddedCriteria g (refDesign lam))) } := rfl

/-- `meanTie` projection of `empiricalDominatedMetrics`. -/
@[simp] lemma empiricalDominatedMetrics_meanTie (g : ℝ → ℝ) (Λ : Finset ℝ)
    (zOpt : ℝ → ℝ × ℝ) (tau : ℝ → ℝ) :
    (empiricalDominatedMetrics g Λ zOpt tau).meanTie = meanOver Λ tau := rfl
/-- `paretoRate` projection of `empiricalDominatedMetrics`. -/
@[simp] lemma empiricalDominatedMetrics_paretoRate (g : ℝ → ℝ) (Λ : Finset ℝ)
    (zOpt : ℝ → ℝ × ℝ) (tau : ℝ → ℝ) :
    (empiricalDominatedMetrics g Λ zOpt tau).paretoRate =
      meanOver Λ (fun lam ↦ paretoIndicator paretoTol (zOpt lam)) := rfl
/-- `stagnationRate` projection of `empiricalDominatedMetrics`. -/
@[simp] lemma empiricalDominatedMetrics_stagnationRate (g : ℝ → ℝ) (Λ : Finset ℝ)
    (zOpt : ℝ → ℝ × ℝ) (tau : ℝ → ℝ) :
    (empiricalDominatedMetrics g Λ zOpt tau).stagnationRate =
      meanOver Λ (fun lam ↦ stagnationIndicator stagnationTol (zOpt lam) (refDesign lam)) := rfl
/-- `dominanceRate` projection of `empiricalDominatedMetrics`. -/
@[simp] lemma empiricalDominatedMetrics_dominanceRate (g : ℝ → ℝ) (Λ : Finset ℝ)
    (zOpt : ℝ → ℝ × ℝ) (tau : ℝ → ℝ) :
    (empiricalDominatedMetrics g Λ zOpt tau).dominanceRate =
      meanOver Λ (fun lam ↦
        dominanceIndicator domTol (embeddedCriteria g (zOpt lam))
          (embeddedCriteria g (refDesign lam))) := rfl
/-- `meanViolation` projection of `empiricalDominatedMetrics`. -/
@[simp] lemma empiricalDominatedMetrics_meanViolation (g : ℝ → ℝ) (Λ : Finset ℝ)
    (zOpt : ℝ → ℝ × ℝ) (tau : ℝ → ℝ) :
    (empiricalDominatedMetrics g Λ zOpt tau).meanViolation =
      meanOver Λ (fun lam ↦
        refViolation (embeddedCriteria g (zOpt lam)) (embeddedCriteria g (refDesign lam))) := rfl
/-- `meanImprovement` projection of `empiricalDominatedMetrics`. -/
@[simp] lemma empiricalDominatedMetrics_meanImprovement (g : ℝ → ℝ) (Λ : Finset ℝ)
    (zOpt : ℝ → ℝ × ℝ) (tau : ℝ → ℝ) :
    (empiricalDominatedMetrics g Λ zOpt tau).meanImprovement =
      meanOver Λ (fun lam ↦
        refImprovement (embeddedCriteria g (zOpt lam)) (embeddedCriteria g (refDesign lam))) := rfl

/-- On any nonempty finite reference set `Λ`, `empiricalDominatedMetrics` satisfies
`paretoRate + stagnationRate ≤ 1`. -/
theorem empiricalDominatedMetrics_rate_sum_le_one (g : ℝ → ℝ) {Λ : Finset ℝ} (hΛ : Λ.Nonempty)
    (zOpt : ℝ → ℝ × ℝ) (tau : ℝ → ℝ) :
    (empiricalDominatedMetrics g Λ zOpt tau).paretoRate +
      (empiricalDominatedMetrics g Λ zOpt tau).stagnationRate ≤ 1 :=
  paretoRate_add_stagnationRate_le_one hΛ zOpt refDesign fun _ _ ↦ by
    rw [paretoTol_def, stagnationTol_def, refDesign_snd]; norm_num

/-- Reference-based parabolic criterion membership evaluation for `OutputClass` relative to
`cStar`. -/
noncomputable def parabolicRefMemberships (cStar c : Fin 2 → ℝ) (i : Fin 2) : OutputClass → ℝ
  | .desirable => parabolicRefDesirable (cStar i) (c i)
  | .tolerable => parabolicRefTolerable (cStar i) (c i)
  | .undesirable => parabolicRefUndesirable (cStar i) (c i)

/-! #### Mechanism 1 (`RSP`): Single-consequent reference-stagnation plateaus -/

/-- **Mechanism 1 (Pointwise `RSP`)**: for any strictly decreasing front `g` on `[0, 1]` with
`g 0 = 1` and any explicit-rules-only single-consequent rule base (`∀ r ∈ rules, r.consequent = k`)
that is valid at `refDesign lam` (`lam ∈ dominatedRefParams`), `tieFraction = 1` and
`IsTieBrokenOptimum` on `dominatedCandidateGrid` uniquely selects `refDesign lam` for every
`0 ≤ ε_f`. -/
theorem singleConsequent_tieFraction_and_unique_refDesign {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Icc 0 1)) (h0 : g 0 = 1) {lam : ℝ}
    (hlam : lam ∈ dominatedRefParams) {k : OutputClass} {rules : List (FuzzyRule 2)}
    (hcons : ∀ r ∈ rules, r.consequent = k) (m : (Fin 2 → ℝ) → Fin 2 → OutputClass → ℝ)
    (href_pos : 0 < totalStrength (accumulatedStrength configC4.useImplicit m rules
      (embeddedCriteria g (refDesign lam)))) {ε_f : ℝ} (hε : 0 ≤ ε_f) :
    let R : ℝ × ℝ → OutputClass → ℝ :=
      fun z ↦ accumulatedStrength configC4.useImplicit m rules (embeddedCriteria g z)
    ∃ hval : (validCandidates dominatedCandidateGrid R).Nonempty,
      tieFraction dominatedCandidateGrid R hval ε_f = 1 ∧
        IsTieBrokenOptimum dominatedCandidateGrid R hval ε_f (embeddedCriteria g)
          (embeddedCriteria g (refDesign lam)) (refDesign lam) ∧
        ∀ zOpt, IsTieBrokenOptimum dominatedCandidateGrid R hval ε_f (embeddedCriteria g)
          (embeddedCriteria g (refDesign lam)) zOpt → zOpt = refDesign lam := by
  dsimp only
  set R : ℝ × ℝ → OutputClass → ℝ :=
    fun z ↦ accumulatedStrength configC4.useImplicit m rules (embeddedCriteria g z)
  have hzRef_val : refDesign lam ∈ validCandidates dominatedCandidateGrid R :=
    mem_validCandidates_iff.mpr ⟨refDesign_mem_dominatedCandidateGrid hlam, href_pos⟩
  have hval : (validCandidates dominatedCandidateGrid R).Nonempty := ⟨refDesign lam, hzRef_val⟩
  have hsingle : ∀ z ∈ validCandidates dominatedCandidateGrid R, IsSingleConsequentActive k (R z) :=
    fun z hz ↦ by
      have hpos : 0 < totalStrength (accumulatedStrength false m rules (embeddedCriteria g z)) := by
        simpa only [R, configC4_useImplicit] using (mem_validCandidates_iff.mp hz).2
      simpa only [R, configC4_useImplicit] using
        isSingleConsequentActive_accumulatedStrength_false hcons hpos
  have hzRef_tied : refDesign lam ∈ tiedMinimizers dominatedCandidateGrid R hval ε_f := by
    rw [tiedMinimizers_eq_validCandidates_of_singleConsequent hval hsingle hε]; exact hzRef_val
  have hOpt_ref : IsTieBrokenOptimum dominatedCandidateGrid R hval ε_f (embeddedCriteria g)
      (embeddedCriteria g (refDesign lam)) (refDesign lam) :=
    ⟨hzRef_tied, fun z _ ↦ by rw [refDistSq_eq_zero_iff.mpr rfl]; exact refDistSq_nonneg _ _ z⟩
  have hinj : Set.InjOn (embeddedCriteria g) ↑(validCandidates dominatedCandidateGrid R) :=
    (injOn_embeddedCriteria hanti h0).mono fun z hz ↦
      dominatedCandidateGrid_subset_designSpace (validCandidates_subset _ _ hz)
  exact ⟨hval, tieFraction_eq_one_of_singleConsequent hval hsingle hε, hOpt_ref,
    fun zOpt hOpt ↦ hOpt.eq_of_injOn hzRef_tied rfl hinj⟩

/-- **Mechanism 1 (Aggregated `RSP`)**: whenever every `lam ∈ dominatedRefParams` selects
`zOpt lam = refDesign lam` with `tau lam = 1`, `empiricalDominatedMetrics` has `dominanceRate = 0`,
`meanViolation = 0`, `meanImprovement = 0`, `paretoRate = 0`, `stagnationRate = 1`, `meanTie = 1`,
and classifies as `.rsp`. -/
theorem classifyDominatedBehavior_singleConsequent_eq_rsp (g : ℝ → ℝ)
    {zOpt : ℝ → ℝ × ℝ} {tau : ℝ → ℝ}
    (hzOpt : ∀ lam ∈ dominatedRefParams, zOpt lam = refDesign lam)
    (htau : ∀ lam ∈ dominatedRefParams, tau lam = 1) :
    let M := empiricalDominatedMetrics g dominatedRefParams zOpt tau
    M.dominanceRate = 0 ∧ M.meanViolation = 0 ∧ M.meanImprovement = 0 ∧
      M.paretoRate = 0 ∧ M.stagnationRate = 1 ∧ M.meanTie = 1 ∧
      classifyDominatedBehavior M = .rsp := by
  dsimp only; have hne := dominatedRefParams_nonempty
  have hdom : (empiricalDominatedMetrics g dominatedRefParams zOpt tau).dominanceRate = 0 := by
    rw [empiricalDominatedMetrics_dominanceRate, meanOver_def, Finset.sum_eq_zero fun lam hlam ↦ by
      rw [hzOpt lam hlam]; exact dominanceIndicator_eq_zero
        (DominatesWithTol.irrefl domTol_nonneg _), zero_div]
  have hviol : (empiricalDominatedMetrics g dominatedRefParams zOpt tau).meanViolation = 0 := by
    rw [empiricalDominatedMetrics_meanViolation, meanOver_def, Finset.sum_eq_zero fun lam hlam ↦ by
      rw [hzOpt lam hlam, refViolation_self], zero_div]
  have himp : (empiricalDominatedMetrics g dominatedRefParams zOpt tau).meanImprovement = 0 := by
    rw [empiricalDominatedMetrics_meanImprovement, meanOver_def,
      Finset.sum_eq_zero fun lam hlam ↦ by rw [hzOpt lam hlam, refImprovement_self], zero_div]
  have hpar : (empiricalDominatedMetrics g dominatedRefParams zOpt tau).paretoRate = 0 := by
    rw [empiricalDominatedMetrics_paretoRate, meanOver_def, Finset.sum_eq_zero fun lam hlam ↦ by
      rw [hzOpt lam hlam]; refine paretoIndicator_eq_zero ?_
      rw [isParetoRecovered_iff, refDesign_snd, paretoTol_def]; norm_num, zero_div]
  have hstag : (empiricalDominatedMetrics g dominatedRefParams zOpt tau).stagnationRate = 1 := by
    have h1 : ∀ lam ∈ dominatedRefParams,
        stagnationIndicator stagnationTol (zOpt lam) (refDesign lam) = 1 := fun lam hlam ↦ by
      rw [hzOpt lam hlam]
      exact stagnationIndicator_eq_one (isRefStagnant_self stagnationTol_pos.le _)
    rw [empiricalDominatedMetrics_stagnationRate, meanOver_def, Finset.sum_congr rfl h1,
      ← meanOver_def, meanOver_const hne]
  have htie : (empiricalDominatedMetrics g dominatedRefParams zOpt tau).meanTie = 1 := by
    rw [empiricalDominatedMetrics_meanTie, meanOver_def, Finset.sum_congr rfl htau, ← meanOver_def,
      meanOver_const hne]
  refine ⟨hdom, hviol, himp, hpar, hstag, htie, ?_⟩
  rw [classifyDominatedBehavior_eq_rsp_iff, isNearReference_iff, hasNoImprovement_iff,
    isHighTie_iff, hstag, himp, htie, tieHigh_def]; norm_num

/-- Concrete parabolic single-consequent rule base mapping the simultaneous tolerable reference
neighborhood to `.tolerable`. -/
noncomputable def parabolicRulesSingleTolerable (cStar : Fin 2 → ℝ) : List (FuzzyRule 2) :=
  [{ consequent := .tolerable
     activation := fun c ↦
       parabolicRefTolerable (cStar 0) (c 0) * parabolicRefTolerable (cStar 1) (c 1) }]
/-- Definitional unfolding of `parabolicRulesSingleTolerable`. -/
lemma parabolicRulesSingleTolerable_def (cStar : Fin 2 → ℝ) :
    parabolicRulesSingleTolerable cStar =
      [{ consequent := .tolerable
         activation := fun c ↦
           parabolicRefTolerable (cStar 0) (c 0) *
             parabolicRefTolerable (cStar 1) (c 1) }] := rfl

private lemma totalStrength_parabolicRulesSingleTolerable (cStar c : Fin 2 → ℝ) :
    totalStrength (accumulatedStrength configC4.useImplicit (parabolicRefMemberships cStar)
      (parabolicRulesSingleTolerable cStar) c) =
      parabolicRefTolerable (cStar 0) (c 0) * parabolicRefTolerable (cStar 1) (c 1) := by
  change totalStrength (explicitStrength (parabolicRulesSingleTolerable cStar) c) = _
  rw [totalStrength_explicitStrength, parabolicRulesSingleTolerable_def, List.map_singleton,
    List.sum_singleton]

/-- Uniform lower bound `9 / 16 ≤ parabolicRefTolerable * parabolicRefTolerable` on `[0, 1]²`. -/
theorem nine_sixteenths_le_parabolicRefTolerable_mul {cStar c : Fin 2 → ℝ}
    (hcStar : ∀ i, cStar i ∈ Set.Icc 0 1) (hc : ∀ i, c i ∈ Set.Icc 0 1) :
    9 / 16 ≤ parabolicRefTolerable (cStar 0) (c 0) * parabolicRefTolerable (cStar 1) (c 1) := by
  have h0 := (parabolicRefTolerable_mem_Icc_three_fourths (hcStar 0) (hc 0)).1
  have h1 := (parabolicRefTolerable_mem_Icc_three_fourths (hcStar 1) (hc 1)).1
  nlinarith

/-- On any front `g` mapping `[0, 1]` into `[0, 1]` and `lam ∈ dominatedRefParams`,
`parabolicRulesSingleTolerable` achieves `validityFraction = 1` on `dominatedCandidateGrid`. -/
theorem validityFraction_parabolicRulesSingleTolerable_eq_one {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc 0 1, g t ∈ Set.Icc 0 1) {lam : ℝ} (hlam : lam ∈ dominatedRefParams) :
    let cStar := embeddedCriteria g (refDesign lam)
    validityFraction dominatedCandidateGrid
      (fun z ↦ accumulatedStrength configC4.useImplicit (parabolicRefMemberships cStar)
        (parabolicRulesSingleTolerable cStar) (embeddedCriteria g z)) = 1 := by
  dsimp only; set cStar := embeddedCriteria g (refDesign lam)
  set R : ℝ × ℝ → OutputClass → ℝ := fun z ↦
    accumulatedStrength configC4.useImplicit (parabolicRefMemberships cStar)
      (parabolicRulesSingleTolerable cStar) (embeddedCriteria g z)
  have hcStar := embeddedCriteria_mem_Icc hg
    (refDesign_mem_designSpace (dominatedRefParams_subset_Icc hlam))
  have hvalid_eq : validCandidates dominatedCandidateGrid R = dominatedCandidateGrid := by
    ext z; rw [mem_validCandidates_iff, and_iff_left_iff_imp]; intro hz
    have h916 := nine_sixteenths_le_parabolicRefTolerable_mul hcStar
      (embeddedCriteria_mem_Icc hg (dominatedCandidateGrid_subset_designSpace hz))
    change 0 < totalStrength (accumulatedStrength configC4.useImplicit
      (parabolicRefMemberships cStar) (parabolicRulesSingleTolerable cStar) (embeddedCriteria g z))
    rw [totalStrength_parabolicRulesSingleTolerable]; linarith
  rw [validityFraction_def, hvalid_eq,
    div_self (Nat.cast_ne_zero.mpr dominatedCandidateGrid_nonempty.card_pos.ne')]

/-- Unconditional `RSP` corollary on `convexFront` for `parabolicRulesSingleTolerable`. -/
theorem parabolicSingleTolerable_convexFront_rsp {lam : ℝ} (hlam : lam ∈ dominatedRefParams)
    {ε_f : ℝ} (hε : 0 ≤ ε_f) :
    let cStar := embeddedCriteria convexFront (refDesign lam)
    let R : ℝ × ℝ → OutputClass → ℝ := fun z ↦
      accumulatedStrength configC4.useImplicit (parabolicRefMemberships cStar)
        (parabolicRulesSingleTolerable cStar) (embeddedCriteria convexFront z)
    ∃ hval : (validCandidates dominatedCandidateGrid R).Nonempty,
      validityFraction dominatedCandidateGrid R = 1 ∧
      tieFraction dominatedCandidateGrid R hval ε_f = 1 ∧
      ∀ zOpt, IsTieBrokenOptimum dominatedCandidateGrid R hval ε_f
        (embeddedCriteria convexFront) cStar zOpt → zOpt = refDesign lam := by
  dsimp only; set cStar := embeddedCriteria convexFront (refDesign lam)
  have hcStar := embeddedCriteria_convexFront_mem_Icc
    (refDesign_mem_designSpace (dominatedRefParams_subset_Icc hlam))
  have href_pos : 0 < totalStrength (accumulatedStrength configC4.useImplicit
      (parabolicRefMemberships cStar) (parabolicRulesSingleTolerable cStar) cStar) := by
    rw [totalStrength_parabolicRulesSingleTolerable]
    linarith [nine_sixteenths_le_parabolicRefTolerable_mul hcStar hcStar]
  have hcons : ∀ r ∈ parabolicRulesSingleTolerable cStar, r.consequent = .tolerable := by
    rw [parabolicRulesSingleTolerable_def]; rintro r hr; rcases List.mem_singleton.mp hr with rfl
    rfl
  obtain ⟨hval, htie, _, huniq⟩ := singleConsequent_tieFraction_and_unique_refDesign
    strictAntiOn_convexFront convexFront_zero hlam hcons (parabolicRefMemberships cStar) href_pos hε
  exact ⟨hval,
    validityFraction_parabolicRulesSingleTolerable_eq_one (fun _ ht ↦ convexFront_mem_Icc ht) hlam,
    htie, huniq⟩

/-- Unconditional `RSP` corollary on `concaveFront` for `parabolicRulesSingleTolerable`. -/
theorem parabolicSingleTolerable_concaveFront_rsp {lam : ℝ} (hlam : lam ∈ dominatedRefParams)
    {ε_f : ℝ} (hε : 0 ≤ ε_f) :
    let cStar := embeddedCriteria concaveFront (refDesign lam)
    let R : ℝ × ℝ → OutputClass → ℝ := fun z ↦
      accumulatedStrength configC4.useImplicit (parabolicRefMemberships cStar)
        (parabolicRulesSingleTolerable cStar) (embeddedCriteria concaveFront z)
    ∃ hval : (validCandidates dominatedCandidateGrid R).Nonempty,
      validityFraction dominatedCandidateGrid R = 1 ∧
      tieFraction dominatedCandidateGrid R hval ε_f = 1 ∧
      ∀ zOpt, IsTieBrokenOptimum dominatedCandidateGrid R hval ε_f
        (embeddedCriteria concaveFront) cStar zOpt → zOpt = refDesign lam := by
  dsimp only; set cStar := embeddedCriteria concaveFront (refDesign lam)
  have hcStar := embeddedCriteria_concaveFront_mem_Icc
    (refDesign_mem_designSpace (dominatedRefParams_subset_Icc hlam))
  have href_pos : 0 < totalStrength (accumulatedStrength configC4.useImplicit
      (parabolicRefMemberships cStar) (parabolicRulesSingleTolerable cStar) cStar) := by
    rw [totalStrength_parabolicRulesSingleTolerable]
    linarith [nine_sixteenths_le_parabolicRefTolerable_mul hcStar hcStar]
  have hcons : ∀ r ∈ parabolicRulesSingleTolerable cStar, r.consequent = .tolerable := by
    rw [parabolicRulesSingleTolerable_def]; rintro r hr; rcases List.mem_singleton.mp hr with rfl
    rfl
  obtain ⟨hval, htie, _, huniq⟩ := singleConsequent_tieFraction_and_unique_refDesign
    strictAntiOn_concaveFront concaveFront_zero hlam hcons
    (parabolicRefMemberships cStar) href_pos hε
  exact ⟨hval,
    validityFraction_parabolicRulesSingleTolerable_eq_one (fun _ ht ↦ concaveFront_mem_Icc ht) hlam,
    htie, huniq⟩

/-! #### Mechanism 2 (`RL`): Reference-attracting rule base `parabolicRulesF4` -/

/-- Concrete parabolic reference-attracting rule base `F4` (explicit rules only):
the simultaneous tolerable rule maps to `.desirable`, while each single-criterion undesirable rule
maps to `.undesirable`. -/
noncomputable def parabolicRulesF4 (cStar : Fin 2 → ℝ) : List (FuzzyRule 2) :=
  [{ consequent := .desirable
     activation := fun c ↦
       parabolicRefTolerable (cStar 0) (c 0) * parabolicRefTolerable (cStar 1) (c 1) },
   { consequent := .undesirable, activation := fun c ↦ parabolicRefUndesirable (cStar 0) (c 0) },
   { consequent := .undesirable, activation := fun c ↦ parabolicRefUndesirable (cStar 1) (c 1) }]
/-- Definitional unfolding of `parabolicRulesF4`. -/
lemma parabolicRulesF4_def (cStar : Fin 2 → ℝ) :
    parabolicRulesF4 cStar =
      [{ consequent := .desirable
         activation := fun c ↦
           parabolicRefTolerable (cStar 0) (c 0) * parabolicRefTolerable (cStar 1) (c 1) },
       { consequent := .undesirable,
         activation := fun c ↦ parabolicRefUndesirable (cStar 0) (c 0) },
       { consequent := .undesirable,
         activation := fun c ↦ parabolicRefUndesirable (cStar 1) (c 1) }] := rfl

private lemma strength_parabolicRulesF4 (cStar c : Fin 2 → ℝ) :
    let R := accumulatedStrength configC4.useImplicit (parabolicRefMemberships cStar)
      (parabolicRulesF4 cStar) c
    R .desirable = parabolicRefTolerable (cStar 0) (c 0) * parabolicRefTolerable (cStar 1) (c 1) ∧
    R .tolerable = 0 ∧
    R .undesirable =
      parabolicRefUndesirable (cStar 0) (c 0) + parabolicRefUndesirable (cStar 1) (c 1) := by
  change explicitStrength (parabolicRulesF4 cStar) c .desirable = _ ∧
    explicitStrength (parabolicRulesF4 cStar) c .tolerable = 0 ∧
    explicitStrength (parabolicRulesF4 cStar) c .undesirable = _
  rw [parabolicRulesF4_def]
  simp only [explicitStrength_cons, explicitStrength_nil, reduceCtorEq, ↓reduceIte]
  exact ⟨by ring, by ring, by ring⟩

private lemma parabolicRefUndesirable_eq_zero_iff {ref x : ℝ} (href1 : ref < 1) :
    parabolicRefUndesirable ref x = 0 ↔ x ≤ ref := by
  rw [parabolicRefUndesirable_def]; split_ifs with hlt
  · refine ⟨fun h ↦ ?_, fun hle ↦ absurd hlt (not_lt_of_ge hle)⟩
    have hpos : 0 < 1 - ref := by linarith
    linarith [(div_eq_zero_iff.mp (sq_eq_zero_iff.mp h)).resolve_right hpos.ne']
  · exact ⟨fun _ ↦ not_lt.mp hlt, fun _ ↦ rfl⟩

/-- Dominance-cone sublevel characterization for `parabolicRulesF4`: across all `c ∈ [0, 1]²`,
`totalStrength > 0` and `fuzzyObjective = 0` iff `∀ i, c i ≤ cStar i`. -/
theorem fuzzyObjective_parabolicRulesF4_eq_zero_iff {cStar c : Fin 2 → ℝ}
    (hcStar : ∀ i, cStar i ∈ Set.Icc 0 1) (hcStar_lt : ∀ i, cStar i < 1)
    (hc : ∀ i, c i ∈ Set.Icc 0 1) :
    let R := accumulatedStrength configC4.useImplicit (parabolicRefMemberships cStar)
      (parabolicRulesF4 cStar) c
    0 < totalStrength R ∧ (fuzzyObjective R = 0 ↔ ∀ i, c i ≤ cStar i) := by
  intro R; obtain ⟨hRd, hRt, hRu⟩ := strength_parabolicRulesF4 cStar c
  have h916 := nine_sixteenths_le_parabolicRefTolerable_mul hcStar hc
  have hu0_nn := parabolicRefUndesirable_nonneg (cStar 0) (c 0)
  have hu1_nn := parabolicRefUndesirable_nonneg (cStar 1) (c 1)
  have hR_nn : ∀ k, 0 ≤ R k := fun k ↦ by cases k <;> linarith [hRd, hRt, hRu]
  have htot : 0 < totalStrength R := by rw [totalStrength_def]; linarith [hRd, hRt, hRu]
  refine ⟨htot, ?_⟩
  rw [fuzzyObjective_eq_zero_iff hR_nn htot, show R .tolerable = 0 from hRt,
    show R .undesirable = _ from hRu, and_iff_right rfl, Fin.forall_fin_two,
    ← parabolicRefUndesirable_eq_zero_iff (hcStar_lt 0),
    ← parabolicRefUndesirable_eq_zero_iff (hcStar_lt 1)]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ by linarith⟩

private noncomputable def lowerHalfCandidateGrid : Finset (ℝ × ℝ) :=
  ((Finset.range 1001).image fun i : ℕ ↦ (i : ℝ) / 1000) ×ˢ
    ((Finset.range 100).image fun j : ℕ ↦ (j : ℝ) / 200)
private lemma lowerHalfCandidateGrid_def :
    lowerHalfCandidateGrid =
      ((Finset.range 1001).image fun i : ℕ ↦ (i : ℝ) / 1000) ×ˢ
        ((Finset.range 100).image fun j : ℕ ↦ (j : ℝ) / 200) := rfl
attribute [irreducible] lowerHalfCandidateGrid

private lemma card_lowerHalfCandidateGrid : lowerHalfCandidateGrid.card = 100100 := by
  rw [lowerHalfCandidateGrid_def, Finset.card_product,
    Finset.card_image_of_injective _ (inj_div_pos (by norm_num)),
    Finset.card_image_of_injective _ (inj_div_pos (by norm_num)),
    Finset.card_range, Finset.card_range]

private lemma mem_lowerHalfCandidateGrid_of_lt {z : ℝ × ℝ} {i j : ℕ}
    (hi : i < 1001) (hzi : (i : ℝ) / 1000 = z.1) (hj : j < 100) (hzj : (j : ℝ) / 200 = z.2) :
    z ∈ lowerHalfCandidateGrid := by
  rw [lowerHalfCandidateGrid_def, Finset.mem_product, Finset.mem_image, Finset.mem_image]
  exact ⟨⟨i, Finset.mem_range.mpr hi, hzi⟩, ⟨j, Finset.mem_range.mpr hj, hzj⟩⟩

private noncomputable def paretoSliceCandidateGrid : Finset (ℝ × ℝ) :=
  ((Finset.range 1001).image fun i : ℕ ↦ (i : ℝ) / 1000) ×ˢ ({(0 : ℝ)} : Finset ℝ)
private lemma paretoSliceCandidateGrid_def :
    paretoSliceCandidateGrid =
      ((Finset.range 1001).image fun i : ℕ ↦ (i : ℝ) / 1000) ×ˢ ({(0 : ℝ)} : Finset ℝ) := rfl
attribute [irreducible] paretoSliceCandidateGrid

private lemma card_paretoSliceCandidateGrid : paretoSliceCandidateGrid.card = 1001 := by
  rw [paretoSliceCandidateGrid_def, Finset.card_product,
    Finset.card_image_of_injective _ (inj_div_pos (by norm_num)),
    Finset.card_range, Finset.card_singleton, mul_one]

private lemma mem_paretoSliceCandidateGrid_of_snd_zero {z : ℝ × ℝ} {i : ℕ}
    (hi : i < 1001) (hzi : (i : ℝ) / 1000 = z.1) (hz2 : z.2 = 0) :
    z ∈ paretoSliceCandidateGrid := by
  rw [paretoSliceCandidateGrid_def, Finset.mem_product, Finset.mem_image, Finset.mem_singleton]
  exact ⟨⟨i, Finset.mem_range.mpr hi, hzi⟩, hz2⟩

/-- **Mechanism 2 (Pointwise `RL` for `parabolicRulesF4`)**: for any strictly decreasing front `g`
mapping `[0, 1]` into `[0, 1]` with `g 0 = 1` and any `lam ∈ dominatedRefParams`,
`parabolicRulesF4` has `validityFraction = 1`, achieves `minFuzzyObjective = 0` at `refDesign lam`,
uniquely selects `refDesign lam` via tie-breaking for every `0 ≤ ε_f`, and satisfies
`tieFraction < tieHigh` at exact minimization (`ε_f = 0`). -/
theorem parabolicRulesF4_pointwise_rl {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc 0 1, g t ∈ Set.Icc 0 1) (hanti : StrictAntiOn g (Set.Icc 0 1))
    (h0 : g 0 = 1) {lam : ℝ} (hlam : lam ∈ dominatedRefParams) :
    let cStar := embeddedCriteria g (refDesign lam)
    let R : ℝ × ℝ → OutputClass → ℝ := fun z ↦
      accumulatedStrength configC4.useImplicit (parabolicRefMemberships cStar)
        (parabolicRulesF4 cStar) (embeddedCriteria g z)
    ∃ hval : (validCandidates dominatedCandidateGrid R).Nonempty,
      validityFraction dominatedCandidateGrid R = 1 ∧
      minFuzzyObjective dominatedCandidateGrid R hval = 0 ∧
      tieFraction dominatedCandidateGrid R hval 0 < tieHigh ∧
      (∀ {ε_f : ℝ}, 0 ≤ ε_f →
        IsTieBrokenOptimum dominatedCandidateGrid R hval ε_f (embeddedCriteria g) cStar
          (refDesign lam) ∧
        ∀ zOpt, IsTieBrokenOptimum dominatedCandidateGrid R hval ε_f (embeddedCriteria g)
          cStar zOpt → zOpt = refDesign lam) := by
  intro cStar R
  have hlam_ioo := dominatedRefParams_subset_Ioo hlam
  have hlam_icc := dominatedRefParams_subset_Icc hlam
  have hcStar : ∀ i, cStar i ∈ Set.Icc 0 1 :=
    embeddedCriteria_mem_Icc hg (refDesign_mem_designSpace hlam_icc)
  have hglam_lt : g lam < 1 := h0 ▸ hanti (Set.left_mem_Icc.mpr zero_le_one) hlam_icc hlam_ioo.1
  have hcStar0 : cStar 0 = lam + 1 / 4 * (1 - lam) := by
    change embeddedCriteria g (refDesign lam) 0 = _
    rw [embeddedCriteria_zero_coord, refDesign_fst, refDesign_snd, eta_eq]; ring
  have hcStar1 : cStar 1 = g lam + 1 / 4 * (1 - g lam) := by
    change embeddedCriteria g (refDesign lam) 1 = _
    rw [embeddedCriteria_one_coord, refDesign_fst, refDesign_snd, eta_eq]; ring
  have hcStar_lt : ∀ i, cStar i < 1 := Fin.forall_fin_two.mpr
    ⟨by linarith [hlam_ioo.2], by linarith [hglam_lt]⟩
  have hvalid_eq : validCandidates dominatedCandidateGrid R = dominatedCandidateGrid := by
    ext z; rw [mem_validCandidates_iff, and_iff_left_iff_imp]; intro hz
    exact (fuzzyObjective_parabolicRulesF4_eq_zero_iff hcStar hcStar_lt
      (embeddedCriteria_mem_Icc hg (dominatedCandidateGrid_subset_designSpace hz))).1
  have hval : (validCandidates dominatedCandidateGrid R).Nonempty := by
    rw [hvalid_eq]; exact dominatedCandidateGrid_nonempty
  have hvf : validityFraction dominatedCandidateGrid R = 1 := by
    rw [validityFraction_def, hvalid_eq,
      div_self (Nat.cast_ne_zero.mpr dominatedCandidateGrid_nonempty.card_pos.ne')]
  have href_val : refDesign lam ∈ validCandidates dominatedCandidateGrid R := by
    rw [hvalid_eq]; exact refDesign_mem_dominatedCandidateGrid hlam
  have hf_ref : fuzzyObjective (R (refDesign lam)) = 0 :=
    (fuzzyObjective_parabolicRulesF4_eq_zero_iff hcStar hcStar_lt hcStar).2.mpr fun _ ↦ le_rfl
  have hf_nn : ∀ z ∈ validCandidates dominatedCandidateGrid R, 0 ≤ fuzzyObjective (R z) := by
    intro z hz; obtain ⟨hRd, hRt, hRu⟩ := strength_parabolicRulesF4 cStar (embeddedCriteria g z)
    have hgrid : z ∈ dominatedCandidateGrid := by rwa [← hvalid_eq]
    have hc := embeddedCriteria_mem_Icc hg (dominatedCandidateGrid_subset_designSpace hgrid)
    have h916 := nine_sixteenths_le_parabolicRefTolerable_mul hcStar hc
    have hu0 := parabolicRefUndesirable_nonneg (cStar 0) (embeddedCriteria g z 0)
    have hu1 := parabolicRefUndesirable_nonneg (cStar 1) (embeddedCriteria g z 1)
    exact (fuzzyObjective_mem_Icc (fun k ↦ by cases k <;> linarith)
      (mem_validCandidates_iff.mp hz).2).1
  have hmin : minFuzzyObjective dominatedCandidateGrid R hval = 0 := by
    refine le_antisymm (hf_ref ▸ minFuzzyObjective_le hval href_val) ?_
    rw [minFuzzyObjective_def, Finset.le_inf'_iff]; exact hf_nn
  have htie_lt : tieFraction dominatedCandidateGrid R hval 0 < tieHigh := by
    have hsub : tiedMinimizers dominatedCandidateGrid R hval 0 ⊆
        insert (refDesign lam) lowerHalfCandidateGrid := by
      intro z hz; rw [mem_tiedMinimizers_iff_le, hmin, add_zero] at hz
      have hgrid : z ∈ dominatedCandidateGrid := by have hv := hz.1; rwa [hvalid_eq] at hv
      have hz_ds := dominatedCandidateGrid_subset_designSpace hgrid
      have hle : ∀ i, embeddedCriteria g z i ≤ cStar i :=
        (fuzzyObjective_parabolicRulesF4_eq_zero_iff hcStar hcStar_lt
          (embeddedCriteria_mem_Icc hg hz_ds)).2.mp (le_antisymm hz.2 (hf_nn z hz.1))
      have hle0 : z.1 + 1 / 2 * z.2 * (1 - z.1) ≤ lam + 1 / 4 * (1 - lam) := by
        have h := hle 0; rwa [embeddedCriteria_zero_coord, eta_eq, hcStar0] at h
      have hle1 : g z.1 + 1 / 2 * z.2 * (1 - g z.1) ≤ g lam + 1 / 4 * (1 - g lam) := by
        have h := hle 1; rwa [embeddedCriteria_one_coord, eta_eq, hcStar1] at h
      have hx2_le : z.2 ≤ 1 / 2 := by
        by_contra hgt; push Not at hgt
        rcases le_or_gt z.1 lam with hx1 | hx1
        · rcases eq_or_lt_of_le hz_ds.1.1 with hx0 | hx0
          · rw [← hx0, h0] at hle1; linarith [hglam_lt]
          · have hgz : g lam ≤ g z.1 := eq_or_lt_of_le hx1 |>.elim (fun heq ↦ heq ▸ le_rfl)
              fun hlt ↦ (hanti hz_ds.1 hlam_icc hlt).le
            have hgz_lt : g z.1 < 1 := h0 ▸ hanti (Set.left_mem_Icc.mpr zero_le_one) hz_ds.1 hx0
            nlinarith
        · nlinarith [hz_ds.1.2]
      rcases eq_or_lt_of_le hx2_le with hx2_eq | hx2_lt
      · have hx1_eq : z.1 = lam := by
          rcases lt_trichotomy z.1 lam with hlt | heq | hgt
          · have hgz : g lam < g z.1 := hanti hz_ds.1 hlam_icc hlt
            rw [hx2_eq] at hle1; linarith
          · exact heq
          · rw [hx2_eq] at hle0; linarith
        exact Finset.mem_insert.mpr (Or.inl (Prod.ext hx1_eq hx2_eq))
      · rcases mem_dominatedCandidateGrid_iff.mp hgrid with ⟨⟨i, hi, hzi⟩, ⟨j, _, hzj⟩⟩
        have hj_lt : j < 100 := by exact_mod_cast (by linarith : (j : ℝ) < 100)
        exact Finset.mem_insert_of_mem (mem_lowerHalfCandidateGrid_of_lt hi hzi hj_lt hzj)
    have hcard_le : (tiedMinimizers dominatedCandidateGrid R hval 0).card ≤ 100101 :=
      (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
        (by rw [card_lowerHalfCandidateGrid]))
    have hc_real : ((tiedMinimizers dominatedCandidateGrid R hval 0).card : ℝ) ≤ 100101 := by
      exact_mod_cast hcard_le
    have hv_card : (validCandidates dominatedCandidateGrid R).card = 201201 := by
      rw [hvalid_eq, card_dominatedCandidateGrid]
    rw [tieFraction_def, tieHigh_def, hv_card]; push_cast; linarith
  refine ⟨hval, hvf, hmin, htie_lt, fun {ε_f} hε ↦ ?_⟩
  have href_tied : refDesign lam ∈ tiedMinimizers dominatedCandidateGrid R hval ε_f := by
    rw [mem_tiedMinimizers_iff_le, hmin, hf_ref, zero_add]; exact ⟨href_val, hε⟩
  have hOpt_ref : IsTieBrokenOptimum dominatedCandidateGrid R hval ε_f (embeddedCriteria g)
      cStar (refDesign lam) :=
    ⟨href_tied, fun z _ ↦ by rw [refDistSq_eq_zero_iff.mpr rfl]; exact refDistSq_nonneg _ _ z⟩
  have hinj : Set.InjOn (embeddedCriteria g) ↑(validCandidates dominatedCandidateGrid R) :=
    (injOn_embeddedCriteria hanti h0).mono fun z hz ↦
      dominatedCandidateGrid_subset_designSpace (validCandidates_subset _ _ hz)
  exact ⟨hOpt_ref, fun zOpt hOpt ↦ hOpt.eq_of_injOn href_tied rfl hinj⟩

/-- **Mechanism 2 (Aggregated `RL` for `parabolicRulesF4`)**: whenever every
`lam ∈ dominatedRefParams` selects `zOpt lam = refDesign lam` with `tau lam < tieHigh`,
`empiricalDominatedMetrics` has `dominanceRate = 0`, `meanViolation = 0`, `meanImprovement = 0`,
`paretoRate = 0`, `stagnationRate = 1`, `meanTie < tieHigh`, and classifies as `.rl`. -/
theorem classifyDominatedBehavior_parabolicF4_eq_rl (g : ℝ → ℝ)
    {zOpt : ℝ → ℝ × ℝ} {tau : ℝ → ℝ}
    (hzOpt : ∀ lam ∈ dominatedRefParams, zOpt lam = refDesign lam)
    (htau : ∀ lam ∈ dominatedRefParams, tau lam < tieHigh) :
    let M := empiricalDominatedMetrics g dominatedRefParams zOpt tau
    M.dominanceRate = 0 ∧ M.meanViolation = 0 ∧ M.meanImprovement = 0 ∧
      M.paretoRate = 0 ∧ M.stagnationRate = 1 ∧ M.meanTie < tieHigh ∧
      classifyDominatedBehavior M = .rl := by
  dsimp only
  obtain ⟨hdom, hviol, himp, hpar, hstag, _, _⟩ :=
    classifyDominatedBehavior_singleConsequent_eq_rsp g hzOpt (tau := fun _ ↦ 1) (fun _ _ ↦ rfl)
  simp only [empiricalDominatedMetrics_dominanceRate, empiricalDominatedMetrics_meanViolation,
    empiricalDominatedMetrics_meanImprovement, empiricalDominatedMetrics_paretoRate,
    empiricalDominatedMetrics_stagnationRate] at hdom hviol himp hpar hstag ⊢
  have htie : (empiricalDominatedMetrics g dominatedRefParams zOpt tau).meanTie < tieHigh :=
    meanOver_lt_of_forall_lt dominatedRefParams_nonempty htau
  refine ⟨hdom, hviol, himp, hpar, hstag, htie, ?_⟩
  rw [classifyDominatedBehavior_eq_rl_iff, isNearReference_iff, hasNoImprovement_iff,
    isNotPlateau_iff, empiricalDominatedMetrics_stagnationRate,
    empiricalDominatedMetrics_meanImprovement, hstag, himp]
  exact ⟨by norm_num, by norm_num, htie⟩

/-- Unconditional `RL` corollary on `convexFront` for `parabolicRulesF4`. -/
theorem parabolicRulesF4_convexFront_rl {lam : ℝ} (hlam : lam ∈ dominatedRefParams) :
    let cStar := embeddedCriteria convexFront (refDesign lam)
    let R : ℝ × ℝ → OutputClass → ℝ := fun z ↦
      accumulatedStrength configC4.useImplicit (parabolicRefMemberships cStar)
        (parabolicRulesF4 cStar) (embeddedCriteria convexFront z)
    ∃ hval : (validCandidates dominatedCandidateGrid R).Nonempty,
      validityFraction dominatedCandidateGrid R = 1 ∧
      minFuzzyObjective dominatedCandidateGrid R hval = 0 ∧
      tieFraction dominatedCandidateGrid R hval 0 < tieHigh ∧
      ∀ zOpt, IsTieBrokenOptimum dominatedCandidateGrid R hval 0 (embeddedCriteria convexFront)
        cStar zOpt → zOpt = refDesign lam := by
  obtain ⟨hval, hvf, hmin, htie, hopt⟩ := parabolicRulesF4_pointwise_rl
    (fun _ ht ↦ convexFront_mem_Icc ht) strictAntiOn_convexFront convexFront_zero hlam
  exact ⟨hval, hvf, hmin, htie, (hopt le_rfl).2⟩

/-- Unconditional `RL` corollary on `concaveFront` for `parabolicRulesF4`. -/
theorem parabolicRulesF4_concaveFront_rl {lam : ℝ} (hlam : lam ∈ dominatedRefParams) :
    let cStar := embeddedCriteria concaveFront (refDesign lam)
    let R : ℝ × ℝ → OutputClass → ℝ := fun z ↦
      accumulatedStrength configC4.useImplicit (parabolicRefMemberships cStar)
        (parabolicRulesF4 cStar) (embeddedCriteria concaveFront z)
    ∃ hval : (validCandidates dominatedCandidateGrid R).Nonempty,
      validityFraction dominatedCandidateGrid R = 1 ∧
      minFuzzyObjective dominatedCandidateGrid R hval = 0 ∧
      tieFraction dominatedCandidateGrid R hval 0 < tieHigh ∧
      ∀ zOpt, IsTieBrokenOptimum dominatedCandidateGrid R hval 0 (embeddedCriteria concaveFront)
        cStar zOpt → zOpt = refDesign lam := by
  obtain ⟨hval, hvf, hmin, htie, hopt⟩ := parabolicRulesF4_pointwise_rl
    (fun _ ht ↦ concaveFront_mem_Icc ht) strictAntiOn_concaveFront concaveFront_zero hlam
  exact ⟨hval, hvf, hmin, htie, (hopt le_rfl).2⟩

/-! #### Mechanism 3 (`PRI`): Three-class Pareto reference improvement `parabolicRulesF6` -/

/-- Concrete parabolic three-class rule base `F6` (explicit rules only):
better-than-reference simultaneous desirable activation maps to `.desirable`, simultaneous
tolerable activation maps to `.tolerable`, and single-criterion undesirable activations map to
`.undesirable`. -/
noncomputable def parabolicRulesF6 (cStar : Fin 2 → ℝ) : List (FuzzyRule 2) :=
  [{ consequent := .desirable
     activation := fun c ↦
       parabolicRefDesirable (cStar 0) (c 0) * parabolicRefDesirable (cStar 1) (c 1) },
   { consequent := .tolerable
     activation := fun c ↦
       parabolicRefTolerable (cStar 0) (c 0) * parabolicRefTolerable (cStar 1) (c 1) },
   { consequent := .undesirable, activation := fun c ↦ parabolicRefUndesirable (cStar 0) (c 0) },
   { consequent := .undesirable, activation := fun c ↦ parabolicRefUndesirable (cStar 1) (c 1) }]
/-- Definitional unfolding of `parabolicRulesF6`. -/
lemma parabolicRulesF6_def (cStar : Fin 2 → ℝ) :
    parabolicRulesF6 cStar =
      [{ consequent := .desirable
         activation := fun c ↦
           parabolicRefDesirable (cStar 0) (c 0) * parabolicRefDesirable (cStar 1) (c 1) },
       { consequent := .tolerable
         activation := fun c ↦
           parabolicRefTolerable (cStar 0) (c 0) * parabolicRefTolerable (cStar 1) (c 1) },
       { consequent := .undesirable,
         activation := fun c ↦ parabolicRefUndesirable (cStar 0) (c 0) },
       { consequent := .undesirable,
         activation := fun c ↦ parabolicRefUndesirable (cStar 1) (c 1) }] := rfl

private lemma strength_parabolicRulesF6 (cStar c : Fin 2 → ℝ) :
    let R := accumulatedStrength configC4.useImplicit (parabolicRefMemberships cStar)
      (parabolicRulesF6 cStar) c
    R .desirable = parabolicRefDesirable (cStar 0) (c 0) * parabolicRefDesirable (cStar 1) (c 1) ∧
    R .tolerable = parabolicRefTolerable (cStar 0) (c 0) * parabolicRefTolerable (cStar 1) (c 1) ∧
    R .undesirable =
      parabolicRefUndesirable (cStar 0) (c 0) + parabolicRefUndesirable (cStar 1) (c 1) := by
  change explicitStrength (parabolicRulesF6 cStar) c .desirable = _ ∧
    explicitStrength (parabolicRulesF6 cStar) c .tolerable = _ ∧
    explicitStrength (parabolicRulesF6 cStar) c .undesirable = _
  rw [parabolicRulesF6_def]
  simp only [explicitStrength_cons, explicitStrength_nil, reduceCtorEq, ↓reduceIte]
  exact ⟨by ring, by ring, by ring⟩

private lemma parabolicRefRatio_strictAnti {ref a b : ℝ} (href : ref ∈ Set.Ioo 0 1)
    (ha : 0 ≤ a) (hab : a < b) (hb : b < ref) :
    parabolicRefTolerable ref b / parabolicRefDesirable ref b >
      parabolicRefTolerable ref a / parabolicRefDesirable ref a := by
  have hd_a : parabolicRefDesirable ref a = ((ref - a) / ref) ^ 2 := by
    rw [parabolicRefDesirable_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd (hab.trans hb) h
  have hd_b : parabolicRefDesirable ref b = ((ref - b) / ref) ^ 2 := by
    rw [parabolicRefDesirable_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hb h
  have hda_pos : 0 < parabolicRefDesirable ref a := by
    rw [hd_a]; exact sq_pos_of_pos (div_pos (by linarith) href.1)
  have hdb_pos : 0 < parabolicRefDesirable ref b := by
    rw [hd_b]; exact sq_pos_of_pos (div_pos (by linarith) href.1)
  have htb_pos : 0 < parabolicRefTolerable ref b := by
    linarith [(parabolicRefTolerable_mem_Icc_three_fourths ⟨href.1.le, href.2.le⟩
      ⟨ha.trans hab.le, hb.le.trans href.2.le⟩).1]
  rw [gt_iff_lt, div_lt_div_iff₀ hda_pos hdb_pos]
  have htol_lt : parabolicRefTolerable ref a < parabolicRefTolerable ref b := by
    rw [parabolicRefTolerable_apply, parabolicRefTolerable_apply]; nlinarith
  have hdes_lt : parabolicRefDesirable ref b < parabolicRefDesirable ref a := by
    rw [hd_a, hd_b, div_pow, div_pow]
    exact div_lt_div_of_pos_right (by nlinarith) (sq_pos_of_pos href.1)
  exact lt_trans (mul_lt_mul_of_pos_right htol_lt hdb_pos) (mul_lt_mul_of_pos_left hdes_lt htb_pos)

/-- **Key structural mechanism lemma for `parabolicRulesF6`**: across `designSpace`,
`totalStrength > 0`, `fuzzyObjective < 1 / 2` iff `c 0 < cStar 0 ∧ c 1 < cStar 1`, and for `0 < z.2`
in the strict dominance cone, projecting to `(z.1, 0)` strictly decreases `fuzzyObjective`. -/
theorem parabolicRulesF6_strict_dominance_and_pareto_descent {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc 0 1, g t ∈ Set.Icc 0 1) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1)
    (hglam_lt : g lam < 1) :
    let cStar := embeddedCriteria g (refDesign lam)
    let R : ℝ × ℝ → OutputClass → ℝ := fun z ↦
      accumulatedStrength configC4.useImplicit (parabolicRefMemberships cStar)
        (parabolicRulesF6 cStar) (embeddedCriteria g z)
    (∀ z ∈ designSpace, 0 < totalStrength (R z)) ∧
    (∀ z ∈ designSpace, fuzzyObjective (R z) < 1 / 2 ↔
      embeddedCriteria g z 0 < cStar 0 ∧ embeddedCriteria g z 1 < cStar 1) ∧
    (∀ z ∈ designSpace, 0 < z.2 →
      embeddedCriteria g z 0 < cStar 0 → embeddedCriteria g z 1 < cStar 1 →
      fuzzyObjective (R (z.1, 0)) < fuzzyObjective (R z)) := by
  intro cStar R
  have hlam_icc : lam ∈ Set.Icc 0 1 := ⟨hlam.1.le, hlam.2.le⟩
  have hglam := hg lam hlam_icc
  have hcStar_ioo : ∀ i, cStar i ∈ Set.Ioo 0 1 := Fin.forall_fin_two.mpr ⟨by
    change embeddedCriteria g (refDesign lam) 0 ∈ Set.Ioo 0 1
    rw [embeddedCriteria_zero_coord, refDesign_fst, refDesign_snd, eta_eq]
    exact ⟨by linarith [hlam.1], by linarith [hlam.2]⟩, by
    change embeddedCriteria g (refDesign lam) 1 ∈ Set.Ioo 0 1
    rw [embeddedCriteria_one_coord, refDesign_fst, refDesign_snd, eta_eq]
    exact ⟨by linarith [hglam.1], by linarith [hglam_lt]⟩⟩
  have hcStar : ∀ i, cStar i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hcStar_ioo i).1.le, (hcStar_ioo i).2.le⟩
  have hstr : ∀ z, R z .desirable = parabolicRefDesirable (cStar 0) (embeddedCriteria g z 0) *
        parabolicRefDesirable (cStar 1) (embeddedCriteria g z 1) ∧
      R z .tolerable = parabolicRefTolerable (cStar 0) (embeddedCriteria g z 0) *
        parabolicRefTolerable (cStar 1) (embeddedCriteria g z 1) ∧
      R z .undesirable = parabolicRefUndesirable (cStar 0) (embeddedCriteria g z 0) +
        parabolicRefUndesirable (cStar 1) (embeddedCriteria g z 1) :=
    fun z ↦ strength_parabolicRulesF6 cStar (embeddedCriteria g z)
  have htot_pos : ∀ z ∈ designSpace, 0 < totalStrength (R z) := fun z hz ↦ by
    obtain ⟨hRd, hRt, hRu⟩ := hstr z
    have h916 :=
      nine_sixteenths_le_parabolicRefTolerable_mul hcStar (embeddedCriteria_mem_Icc hg hz)
    have hd0 := mul_nonneg (parabolicRefDesirable_nonneg (cStar 0) (embeddedCriteria g z 0))
      (parabolicRefDesirable_nonneg (cStar 1) (embeddedCriteria g z 1))
    have hu0 := parabolicRefUndesirable_nonneg (cStar 0) (embeddedCriteria g z 0)
    have hu1 := parabolicRefUndesirable_nonneg (cStar 1) (embeddedCriteria g z 1)
    rw [totalStrength_def]; linarith
  refine ⟨htot_pos, fun z hz ↦ ?_, fun z hz hz2_pos hc0_lt hc1_lt ↦ ?_⟩
  · have htot := htot_pos z hz; obtain ⟨hRd, hRt, hRu⟩ := hstr z
    have hu0 := parabolicRefUndesirable_nonneg (cStar 0) (embeddedCriteria g z 0)
    have hu1 := parabolicRefUndesirable_nonneg (cStar 1) (embeddedCriteria g z 1)
    rw [fuzzyObjective_eq_half_tolerable_add_undesirable htot.ne', div_lt_iff₀ htot,
      totalStrength_def]
    refine ⟨fun hlt ↦ ?_, fun ⟨hl0, hl1⟩ ↦ ?_⟩
    · have hd_pos : 0 < R z .desirable := by linarith
      rw [hRd] at hd_pos
      have hd0 : 0 < parabolicRefDesirable (cStar 0) (embeddedCriteria g z 0) := by
        by_contra hle
        rw [le_antisymm (not_lt.mp hle) (parabolicRefDesirable_nonneg _ _), zero_mul] at hd_pos
        exact lt_irrefl 0 hd_pos
      have hd1 : 0 < parabolicRefDesirable (cStar 1) (embeddedCriteria g z 1) := by
        by_contra hle
        rw [le_antisymm (not_lt.mp hle) (parabolicRefDesirable_nonneg _ _), mul_zero] at hd_pos
        exact lt_irrefl 0 hd_pos
      rw [parabolicRefDesirable_def] at hd0 hd1
      exact ⟨by by_contra hge; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge] at hd0;
                  exact lt_irrefl 0 hd0,
             by by_contra hge; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge] at hd1;
                  exact lt_irrefl 0 hd1⟩
    · have hu_eq0 : R z .undesirable = 0 := by
        rw [hRu, (parabolicRefUndesirable_eq_zero_iff (hcStar_ioo 0).2).mpr hl0.le,
          (parabolicRefUndesirable_eq_zero_iff (hcStar_ioo 1).2).mpr hl1.le, add_zero]
      have hd0_pos : 0 < parabolicRefDesirable (cStar 0) (embeddedCriteria g z 0) := by
        rw [parabolicRefDesirable_def, ite_eq_left_iff.mpr fun h ↦ absurd hl0 h]
        exact sq_pos_of_pos (div_pos (by linarith) (hcStar_ioo 0).1)
      have hd1_pos : 0 < parabolicRefDesirable (cStar 1) (embeddedCriteria g z 1) := by
        rw [parabolicRefDesirable_def, ite_eq_left_iff.mpr fun h ↦ absurd hl1 h]
        exact sq_pos_of_pos (div_pos (by linarith) (hcStar_ioo 1).1)
      have hd_pos : 0 < R z .desirable := by rw [hRd]; exact mul_pos hd0_pos hd1_pos
      linarith
  · have hz0_ds : (z.1, (0 : ℝ)) ∈ designSpace := ⟨hz.1, ⟨le_rfl, zero_le_one⟩⟩
    have htot := htot_pos z hz; have htot0 := htot_pos (z.1, 0) hz0_ds
    obtain ⟨hRd, hRt, hRu⟩ := hstr z; obtain ⟨hRd0, hRt0, hRu0⟩ := hstr (z.1, 0)
    have hgz := hg z.1 hz.1
    have heta_pos : 0 < eta z.2 := by rw [eta_eq]; linarith
    have hc_le : ∀ i, embeddedCriteria g (z.1, 0) i ≤ embeddedCriteria g z i :=
      Fin.forall_fin_two.mpr ⟨by
        rw [embeddedCriteria_zero_coord, embeddedCriteria_zero_coord, eta_zero]; nlinarith [hz.1.2],
        by rw [embeddedCriteria_one_coord, embeddedCriteria_one_coord, eta_zero]; nlinarith [hgz.2]⟩
    have hc0_lt' : embeddedCriteria g (z.1, 0) 0 < cStar 0 := (hc_le 0).trans_lt hc0_lt
    have hc1_lt' : embeddedCriteria g (z.1, 0) 1 < cStar 1 := (hc_le 1).trans_lt hc1_lt
    have hu_z : R z .undesirable = 0 := by
      rw [hRu, (parabolicRefUndesirable_eq_zero_iff (hcStar_ioo 0).2).mpr hc0_lt.le,
        (parabolicRefUndesirable_eq_zero_iff (hcStar_ioo 1).2).mpr hc1_lt.le, add_zero]
    have hu_z0 : R (z.1, 0) .undesirable = 0 := by
      rw [hRu0, (parabolicRefUndesirable_eq_zero_iff (hcStar_ioo 0).2).mpr hc0_lt'.le,
        (parabolicRefUndesirable_eq_zero_iff (hcStar_ioo 1).2).mpr hc1_lt'.le, add_zero]
    have hx1_lt1 : z.1 < 1 := by
      by_contra hge; have hx1_eq : z.1 = 1 := le_antisymm hz.1.2 (not_lt.mp hge)
      have hc0_one : embeddedCriteria g z 0 = 1 := by
        rw [embeddedCriteria_zero_coord, hx1_eq]; ring
      linarith [(hcStar_ioo 0).2]
    have hc0_strict : embeddedCriteria g (z.1, 0) 0 < embeddedCriteria g z 0 := by
      rw [embeddedCriteria_zero_coord, embeddedCriteria_zero_coord, eta_zero]; nlinarith
    have hrat0 := parabolicRefRatio_strictAnti (hcStar_ioo 0)
      (embeddedCriteria_mem_Icc hg hz0_ds 0).1 hc0_strict hc0_lt
    have hrat1 : parabolicRefTolerable (cStar 1) (embeddedCriteria g (z.1, 0) 1) /
        parabolicRefDesirable (cStar 1) (embeddedCriteria g (z.1, 0) 1) ≤
        parabolicRefTolerable (cStar 1) (embeddedCriteria g z 1) /
        parabolicRefDesirable (cStar 1) (embeddedCriteria g z 1) :=
      eq_or_lt_of_le (hc_le 1) |>.elim (fun heq1 ↦ by rw [heq1]) fun hlt1 ↦
        (parabolicRefRatio_strictAnti (hcStar_ioo 1)
          (embeddedCriteria_mem_Icc hg hz0_ds 1).1 hlt1 hc1_lt).le
    have hd_pos_at : ∀ w : ℝ × ℝ, embeddedCriteria g w 0 < cStar 0 →
        embeddedCriteria g w 1 < cStar 1 →
        0 < parabolicRefDesirable (cStar 0) (embeddedCriteria g w 0) ∧
        0 < parabolicRefDesirable (cStar 1) (embeddedCriteria g w 1) := fun w hw0 hw1 ↦
      ⟨by rw [parabolicRefDesirable_def, ite_eq_left_iff.mpr fun h ↦ absurd hw0 h];
          exact sq_pos_of_pos (div_pos (by linarith) (hcStar_ioo 0).1),
       by rw [parabolicRefDesirable_def, ite_eq_left_iff.mpr fun h ↦ absurd hw1 h];
          exact sq_pos_of_pos (div_pos (by linarith) (hcStar_ioo 1).1)⟩
    obtain ⟨hd0_z0, hd1_z0⟩ := hd_pos_at (z.1, 0) hc0_lt' hc1_lt'
    obtain ⟨hd0_z, hd1_z⟩ := hd_pos_at z hc0_lt hc1_lt
    have ht0_z0 : 0 < parabolicRefTolerable (cStar 0) (embeddedCriteria g (z.1, 0) 0) := by
      linarith [(parabolicRefTolerable_mem_Icc_three_fourths (hcStar 0)
        (embeddedCriteria_mem_Icc hg hz0_ds 0)).1]
    have ht1_z : 0 < parabolicRefTolerable (cStar 1) (embeddedCriteria g z 1) := by
      linarith [(parabolicRefTolerable_mem_Icc_three_fourths (hcStar 1)
        (embeddedCriteria_mem_Icc hg hz 1)).1]
    have hRd0_pos : 0 < R (z.1, 0) .desirable := by rw [hRd0]; exact mul_pos hd0_z0 hd1_z0
    have hRd_pos : 0 < R z .desirable := by rw [hRd]; exact mul_pos hd0_z hd1_z
    have hprod_lt : (R (z.1, 0) .tolerable / R (z.1, 0) .desirable) <
        (R z .tolerable / R z .desirable) := by
      rw [hRt0, hRd0, hRt, hRd, mul_div_mul_comm, mul_div_mul_comm]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrat1 (div_pos ht0_z0 hd0_z0).le)
        (mul_lt_mul_of_pos_right hrat0 (div_pos ht1_z hd1_z))
    rw [div_lt_div_iff₀ hRd0_pos hRd_pos] at hprod_lt
    rw [fuzzyObjective_eq_half_tolerable_add_undesirable htot0.ne',
      fuzzyObjective_eq_half_tolerable_add_undesirable htot.ne', hu_z0, hu_z, add_zero, add_zero,
      div_lt_div_iff₀ htot0 htot, totalStrength_def, totalStrength_def, hu_z0, hu_z]
    linarith

/-- **Mechanism 3 (Pointwise `PRI` for `parabolicRulesF6`)**: for any strictly decreasing front `g`
mapping `[0, 1]` into `[0, 1]` with `g 0 = 1` and any `lam ∈ dominatedRefParams`,
`parabolicRulesF6` achieves `validityFraction = 1`, `minFuzzyObjective < 1 / 2`,
`tieFraction ≤ tieLow` at exact minimization (`ε_f = 0`), and every tie-broken optimum `zOpt` lies
on the Pareto slice `zOpt.2 = 0` (`IsParetoRecovered paretoTol`), avoids reference stagnation, has
zero reference violation, strongly dominates `cStar`, and satisfies `DominatesWithTol domTol`. -/
theorem parabolicRulesF6_pointwise_pri {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc 0 1, g t ∈ Set.Icc 0 1) (hanti : StrictAntiOn g (Set.Icc 0 1))
    (h0 : g 0 = 1) {lam : ℝ} (hlam : lam ∈ dominatedRefParams) :
    let cStar := embeddedCriteria g (refDesign lam)
    let R : ℝ × ℝ → OutputClass → ℝ := fun z ↦
      accumulatedStrength configC4.useImplicit (parabolicRefMemberships cStar)
        (parabolicRulesF6 cStar) (embeddedCriteria g z)
    ∃ hval : (validCandidates dominatedCandidateGrid R).Nonempty,
      validityFraction dominatedCandidateGrid R = 1 ∧
      minFuzzyObjective dominatedCandidateGrid R hval < 1 / 2 ∧
      tieFraction dominatedCandidateGrid R hval 0 ≤ tieLow ∧
      ∀ zOpt, IsTieBrokenOptimum dominatedCandidateGrid R hval 0 (embeddedCriteria g) cStar zOpt →
        zOpt.2 = 0 ∧ IsParetoRecovered paretoTol zOpt ∧
        ¬ IsRefStagnant stagnationTol zOpt (refDesign lam) ∧
        refViolation (embeddedCriteria g zOpt) cStar = 0 ∧
        Multiobjective.StronglyDominates (embeddedCriteria g zOpt) cStar ∧
        DominatesWithTol domTol (embeddedCriteria g zOpt) cStar := by
  intro cStar R
  have hlam_ioo := dominatedRefParams_subset_Ioo hlam
  have hlam_icc := dominatedRefParams_subset_Icc hlam
  have hglam_lt : g lam < 1 := h0 ▸ hanti (Set.left_mem_Icc.mpr zero_le_one) hlam_icc hlam_ioo.1
  obtain ⟨htot_pos, hcone_iff, hdescent⟩ :=
    parabolicRulesF6_strict_dominance_and_pareto_descent hg hlam_ioo hglam_lt
  have hvalid_eq : validCandidates dominatedCandidateGrid R = dominatedCandidateGrid := by
    ext z; rw [mem_validCandidates_iff, and_iff_left_iff_imp]; intro hz
    exact htot_pos z (dominatedCandidateGrid_subset_designSpace hz)
  have hval : (validCandidates dominatedCandidateGrid R).Nonempty := by
    rw [hvalid_eq]; exact dominatedCandidateGrid_nonempty
  have hvf : validityFraction dominatedCandidateGrid R = 1 := by
    rw [validityFraction_def, hvalid_eq,
      div_self (Nat.cast_ne_zero.mpr dominatedCandidateGrid_nonempty.card_pos.ne')]
  have hslice_val : (lam, (0 : ℝ)) ∈ validCandidates dominatedCandidateGrid R := by
    rw [hvalid_eq]; exact paretoSlice_mem_dominatedCandidateGrid hlam
  have hslice_ds : (lam, (0 : ℝ)) ∈ designSpace := ⟨hlam_icc, ⟨le_rfl, zero_le_one⟩⟩
  have hf_slice : fuzzyObjective (R (lam, 0)) < 1 / 2 := (hcone_iff (lam, 0) hslice_ds).mpr ⟨by
    rw [embeddedCriteria_zero_coord, embeddedCriteria_zero_coord, refDesign_fst, refDesign_snd,
      eta_zero, eta_eq]; linarith [hlam_ioo.2], by
    rw [embeddedCriteria_one_coord, embeddedCriteria_one_coord, refDesign_fst, refDesign_snd,
      eta_zero, eta_eq]; linarith [hglam_lt]⟩
  have hmin_lt : minFuzzyObjective dominatedCandidateGrid R hval < 1 / 2 :=
    (minFuzzyObjective_le hval hslice_val).trans_lt hf_slice
  have htied_z2 : ∀ z ∈ tiedMinimizers dominatedCandidateGrid R hval 0,
      z.2 = 0 ∧ embeddedCriteria g z 0 < cStar 0 ∧ embeddedCriteria g z 1 < cStar 1 := by
    intro z hz; rw [mem_tiedMinimizers_iff_le, add_zero] at hz
    have hgrid : z ∈ dominatedCandidateGrid := by have hv := hz.1; rwa [hvalid_eq] at hv
    have hz_ds := dominatedCandidateGrid_subset_designSpace hgrid
    have ⟨hc0_lt, hc1_lt⟩ := (hcone_iff z hz_ds).mp (hz.2.trans_lt hmin_lt)
    refine ⟨?_, hc0_lt, hc1_lt⟩
    rcases eq_or_lt_of_le hz_ds.2.1 with hz2 | hz2_pos
    · exact hz2.symm
    · exfalso
      have hz0_val : (z.1, (0 : ℝ)) ∈ validCandidates dominatedCandidateGrid R := by
        rw [hvalid_eq]; exact fst_zero_mem_dominatedCandidateGrid hgrid
      linarith [minFuzzyObjective_le hval hz0_val, hdescent z hz_ds hz2_pos hc0_lt hc1_lt]
  have htie_le : tieFraction dominatedCandidateGrid R hval 0 ≤ tieLow := by
    have hsub : tiedMinimizers dominatedCandidateGrid R hval 0 ⊆ paretoSliceCandidateGrid :=
      fun z hz ↦ by
        have hz2 := (htied_z2 z hz).1
        have hgrid : z ∈ dominatedCandidateGrid := by
          have hv := (mem_tiedMinimizers_iff.mp hz).1; rwa [hvalid_eq] at hv
        rcases mem_dominatedCandidateGrid_iff.mp hgrid with ⟨⟨i, hi, hzi⟩, _⟩
        exact mem_paretoSliceCandidateGrid_of_snd_zero hi hzi hz2
    have hc_real : ((tiedMinimizers dominatedCandidateGrid R hval 0).card : ℝ) ≤ 1001 := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq card_paretoSliceCandidateGrid
    have hv_card : (validCandidates dominatedCandidateGrid R).card = 201201 := by
      rw [hvalid_eq, card_dominatedCandidateGrid]
    rw [tieFraction_def, tieLow_def, hv_card]; push_cast; linarith
  refine ⟨hval, hvf, hmin_lt, htie_le, fun zOpt hOpt ↦ ?_⟩
  obtain ⟨hz2, hc0_lt, hc1_lt⟩ := htied_z2 zOpt hOpt.1
  have hgrid : zOpt ∈ dominatedCandidateGrid := by
    have hv := (mem_tiedMinimizers_iff.mp hOpt.1).1; rwa [hvalid_eq] at hv
  have hpar : IsParetoRecovered paretoTol zOpt := by
    rw [isParetoRecovered_iff, hz2]; exact paretoTol_pos.le
  have hc0_zOpt : embeddedCriteria g zOpt 0 = zOpt.1 := by
    rw [embeddedCriteria_zero_coord, hz2, eta_zero]; ring
  have hsep0 := fst_le_ref_sub_inv_two_thousand g hgrid hlam (hc0_zOpt ▸ hc0_lt)
  have hdom : DominatesWithTol domTol (embeddedCriteria g zOpt) cStar := by
    refine ⟨Fin.forall_fin_two.mpr ⟨by linarith [domTol_pos], by linarith [domTol_pos]⟩, ⟨0, ?_⟩⟩
    rw [hc0_zOpt]; linarith [show domTol < 1 / 2000 by rw [domTol_def]; norm_num]
  exact ⟨hz2, hpar, fun hS ↦ not_isParetoRecovered_and_isRefStagnant_refDesign lam zOpt ⟨hpar, hS⟩,
    refViolation_eq_zero_iff.mpr (Pi.le_def.mpr (Fin.forall_fin_two.mpr ⟨hc0_lt.le, hc1_lt.le⟩)),
    Multiobjective.stronglyDominates_iff.mpr (Fin.forall_fin_two.mpr ⟨hc0_lt, hc1_lt⟩), hdom⟩

/-- **Mechanism 3 (Aggregated `PRI` for `parabolicRulesF6`)**: whenever every
`lam ∈ dominatedRefParams` selects a Pareto-slice design `zOpt lam` with `(zOpt lam).2 = 0`,
`DominatesWithTol domTol`, `refViolation = 0`, and `tau lam ≤ tieLow`, `empiricalDominatedMetrics`
has `dominanceRate = 1`, `meanViolation = 0`, `paretoRate = 1`, `stagnationRate = 0`,
`meanTie ≤ tieLow`, and classifies as `.pri`. -/
theorem classifyDominatedBehavior_parabolicF6_eq_pri (g : ℝ → ℝ)
    {zOpt : ℝ → ℝ × ℝ} {tau : ℝ → ℝ}
    (hz2 : ∀ lam ∈ dominatedRefParams, (zOpt lam).2 = 0)
    (hdom_pt : ∀ lam ∈ dominatedRefParams,
      DominatesWithTol domTol (embeddedCriteria g (zOpt lam)) (embeddedCriteria g (refDesign lam)))
    (hviol_pt : ∀ lam ∈ dominatedRefParams,
      refViolation (embeddedCriteria g (zOpt lam)) (embeddedCriteria g (refDesign lam)) = 0)
    (htau : ∀ lam ∈ dominatedRefParams, tau lam ≤ tieLow) :
    let M := empiricalDominatedMetrics g dominatedRefParams zOpt tau
    M.dominanceRate = 1 ∧ M.meanViolation = 0 ∧ M.paretoRate = 1 ∧
      M.stagnationRate = 0 ∧ M.meanTie ≤ tieLow ∧ classifyDominatedBehavior M = .pri := by
  dsimp only; have hne := dominatedRefParams_nonempty
  have hpar_pt : ∀ lam ∈ dominatedRefParams, IsParetoRecovered paretoTol (zOpt lam) :=
    fun lam hlam ↦ by rw [isParetoRecovered_iff, hz2 lam hlam]; exact paretoTol_pos.le
  have hdom : (empiricalDominatedMetrics g dominatedRefParams zOpt tau).dominanceRate = 1 := by
    have h1 : ∀ lam ∈ dominatedRefParams,
        dominanceIndicator domTol (embeddedCriteria g (zOpt lam))
          (embeddedCriteria g (refDesign lam)) = 1 := fun lam hlam ↦
      dominanceIndicator_eq_one (hdom_pt lam hlam)
    rw [empiricalDominatedMetrics_dominanceRate, meanOver_def, Finset.sum_congr rfl h1,
      ← meanOver_def, meanOver_const hne]
  have hviol : (empiricalDominatedMetrics g dominatedRefParams zOpt tau).meanViolation = 0 := by
    rw [empiricalDominatedMetrics_meanViolation, meanOver_def,
      Finset.sum_eq_zero hviol_pt, zero_div]
  have hpar : (empiricalDominatedMetrics g dominatedRefParams zOpt tau).paretoRate = 1 := by
    have h1 : ∀ lam ∈ dominatedRefParams, paretoIndicator paretoTol (zOpt lam) = 1 :=
      fun lam hlam ↦ paretoIndicator_eq_one (hpar_pt lam hlam)
    rw [empiricalDominatedMetrics_paretoRate, meanOver_def, Finset.sum_congr rfl h1,
      ← meanOver_def, meanOver_const hne]
  have hstag : (empiricalDominatedMetrics g dominatedRefParams zOpt tau).stagnationRate = 0 := by
    have h0 : ∀ lam ∈ dominatedRefParams,
        stagnationIndicator stagnationTol (zOpt lam) (refDesign lam) = 0 := fun lam hlam ↦
      stagnationIndicator_eq_zero fun hS ↦
        not_isParetoRecovered_and_isRefStagnant_refDesign lam (zOpt lam) ⟨hpar_pt lam hlam, hS⟩
    rw [empiricalDominatedMetrics_stagnationRate, meanOver_def, Finset.sum_eq_zero h0, zero_div]
  have htie : (empiricalDominatedMetrics g dominatedRefParams zOpt tau).meanTie ≤ tieLow :=
    meanOver_le_of_forall_le hne htau
  refine ⟨hdom, hviol, hpar, hstag, htie, ?_⟩
  rw [classifyDominatedBehavior_eq_pri_iff_of_rate_sum_le_one
    (empiricalDominatedMetrics_rate_sum_le_one g hne zOpt tau),
    dominatesReference_iff, hasNoViolation_iff, isParetoRecoveredRate_iff, isLowTie_iff,
    hdom, hviol, hpar]
  exact ⟨by norm_num, by norm_num, by norm_num, htie⟩

/-- Unconditional `PRI` corollary on `convexFront` for `parabolicRulesF6`. -/
theorem parabolicRulesF6_convexFront_pri {lam : ℝ} (hlam : lam ∈ dominatedRefParams) :
    let cStar := embeddedCriteria convexFront (refDesign lam)
    let R : ℝ × ℝ → OutputClass → ℝ := fun z ↦
      accumulatedStrength configC4.useImplicit (parabolicRefMemberships cStar)
        (parabolicRulesF6 cStar) (embeddedCriteria convexFront z)
    ∃ hval : (validCandidates dominatedCandidateGrid R).Nonempty,
      validityFraction dominatedCandidateGrid R = 1 ∧
      minFuzzyObjective dominatedCandidateGrid R hval < 1 / 2 ∧
      tieFraction dominatedCandidateGrid R hval 0 ≤ tieLow ∧
      ∀ zOpt, IsTieBrokenOptimum dominatedCandidateGrid R hval 0 (embeddedCriteria convexFront)
        cStar zOpt →
        zOpt.2 = 0 ∧ IsParetoRecovered paretoTol zOpt ∧
        ¬ IsRefStagnant stagnationTol zOpt (refDesign lam) ∧
        refViolation (embeddedCriteria convexFront zOpt) cStar = 0 ∧
        DominatesWithTol domTol (embeddedCriteria convexFront zOpt) cStar := by
  obtain ⟨hval, hvf, hmin, htie, hopt⟩ := parabolicRulesF6_pointwise_pri
    (fun _ ht ↦ convexFront_mem_Icc ht) strictAntiOn_convexFront convexFront_zero hlam
  exact ⟨hval, hvf, hmin, htie, fun zOpt hz ↦
    let ⟨h1, h2, h3, h4, _, h6⟩ := hopt zOpt hz; ⟨h1, h2, h3, h4, h6⟩⟩

/-- Unconditional `PRI` corollary on `concaveFront` for `parabolicRulesF6`. -/
theorem parabolicRulesF6_concaveFront_pri {lam : ℝ} (hlam : lam ∈ dominatedRefParams) :
    let cStar := embeddedCriteria concaveFront (refDesign lam)
    let R : ℝ × ℝ → OutputClass → ℝ := fun z ↦
      accumulatedStrength configC4.useImplicit (parabolicRefMemberships cStar)
        (parabolicRulesF6 cStar) (embeddedCriteria concaveFront z)
    ∃ hval : (validCandidates dominatedCandidateGrid R).Nonempty,
      validityFraction dominatedCandidateGrid R = 1 ∧
      minFuzzyObjective dominatedCandidateGrid R hval < 1 / 2 ∧
      tieFraction dominatedCandidateGrid R hval 0 ≤ tieLow ∧
      ∀ zOpt, IsTieBrokenOptimum dominatedCandidateGrid R hval 0 (embeddedCriteria concaveFront)
        cStar zOpt →
        zOpt.2 = 0 ∧ IsParetoRecovered paretoTol zOpt ∧
        ¬ IsRefStagnant stagnationTol zOpt (refDesign lam) ∧
        refViolation (embeddedCriteria concaveFront zOpt) cStar = 0 ∧
        DominatesWithTol domTol (embeddedCriteria concaveFront zOpt) cStar := by
  obtain ⟨hval, hvf, hmin, htie, hopt⟩ := parabolicRulesF6_pointwise_pri
    (fun _ ht ↦ concaveFront_mem_Icc ht) strictAntiOn_concaveFront concaveFront_zero hlam
  exact ⟨hval, hvf, hmin, htie, fun zOpt hz ↦
    let ⟨h1, h2, h3, h4, _, h6⟩ := hopt zOpt hz; ⟨h1, h2, h3, h4, h6⟩⟩

end Papers.arxiv_2607_20731
