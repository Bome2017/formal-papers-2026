module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kupavskii, Fedor Noskov, Georgy
   Sokolov, Nikolai Terekhov, "Families that intersect in an arithmetic progression",
   arXiv:2610.26243 (v1), https://arxiv.org/abs/2610.26243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2610_26243/README.md.
-/

public import Papers.arxiv_2610_26243.AdaptiveProcess
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: The Inverse Weight Supermartingale

Formalizes Section 4 of Andrey Kupavskii, Fedor Noskov, Georgy Sokolov, and Nikolai Terekhov,
*Families that intersect in an arithmetic progression* (`arXiv:2610.26243v1`):

- Defines the inverse weight process `APIntersecting.invWeight 𝒞 i ω = μ_n(𝒞) / W_i(X(ω))`
  (`L_i`), proves strict positivity, `L_0 = 1`, and `L_n = μ_n(𝒞) / W(X)`.
- Proves the drift identity `L_i - E[L_{i+1} | ℱ_i] = δ(r_{i+1}) L_i`, deduces that
  `(L_i)_{i ≥ 0}` is a `MeasureTheory.Supermartingale`, and proves the one-step marked and
  energy bounds.
- Telescopes the quadratic estimate to prove the conditional tail-energy bound
  `E[∑_{j=t}^{n-1} L_{j+1} p_j^2 | ℱ_t] ≤ 2 (L_t - E[L_n | ℱ_t]) ≤ 2 L_t` and total energy
  bound `∑_{j=0}^{n-1} E[L_{j+1} p_j^2] ≤ 2`.

## Main declarations

- `APIntersecting.invWeight`, `APIntersecting.invWeight_def`, `APIntersecting.invWeight_pos`,
  `APIntersecting.invWeight_nonneg`, `APIntersecting.invWeight_zero`, `APIntersecting.invWeight_n`,
  `APIntersecting.invWeight_eq_self_of_le`, `APIntersecting.invWeight_congr_prefix`,
  `APIntersecting.invWeight_stronglyMeasurable`, `APIntersecting.invWeight_stronglyAdapted`,
  `APIntersecting.invWeight_succ`.
- `APIntersecting.condExp_invWeight_succ`, `APIntersecting.invWeight_drift_eq`,
  `APIntersecting.invWeight_supermartingale`, `APIntersecting.invWeight_condExp_le`,
  `APIntersecting.invWeight_one_mark_le`, `APIntersecting.invWeight_one_energy_le`.
- `APIntersecting.tail_energy_condExp_le_sub`, `APIntersecting.tail_energy_condExp_le`,
  `APIntersecting.total_energy_le`.

## Source correspondence

From `Families_that_intersect_in_an_arithmetic_progression.tex`
(`arXiv:2610.26243v1`,  lines 331–348 and ):

- Definition and endpoints , :
  `APIntersecting.invWeight`, `APIntersecting.invWeight_zero`, `APIntersecting.invWeight_n`,
  `APIntersecting.invWeight_succ`.
- : `APIntersecting.invWeight_drift_eq`,
  `APIntersecting.invWeight_supermartingale`, `APIntersecting.invWeight_one_mark_le`,
  `APIntersecting.invWeight_one_energy_le`.
- :
  `APIntersecting.tail_energy_condExp_le_sub`, `APIntersecting.tail_energy_condExp_le`,
  `APIntersecting.total_energy_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace APIntersecting

open MeasureTheory

/-! ### 1. Inverse weight process `L_i` -/

section InvWeight

/-- The inverse weight process `L_i(ω) = μ_n(𝒞) / W_i(X(ω))`. -/
noncomputable def invWeight {n : ℕ} (𝒞 : Finset (Finset (Fin n))) (i : ℕ)
    (ω : AdaptiveOutcome n) : ℝ :=
  Finset.uniformCubeMeasure n 𝒞 / surviveProb n 𝒞 i (sampleSet ω)

/-- Definitional unfolding of `APIntersecting.invWeight`. -/
theorem invWeight_def {n : ℕ} (𝒞 : Finset (Finset (Fin n))) (i : ℕ)
    (ω : AdaptiveOutcome n) :
    invWeight 𝒞 i ω = Finset.uniformCubeMeasure n 𝒞 / surviveProb n 𝒞 i (sampleSet ω) := rfl

/-- For nonempty lower sets `𝒞`, `0 < invWeight 𝒞 i ω`. -/
theorem invWeight_pos {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (i : ℕ) (ω : AdaptiveOutcome n) : 0 < invWeight 𝒞 i ω := by
  rw [invWeight_def, Finset.uniformCubeMeasure_def]
  exact div_pos (div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr h𝒞_ne)) (by positivity))
    (surviveProb_pos h𝒞_low h𝒞_ne i (sampleSet ω))

/-- For nonempty lower sets `𝒞`, `0 ≤ invWeight 𝒞 i ω`. -/
theorem invWeight_nonneg {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (i : ℕ) (ω : AdaptiveOutcome n) : 0 ≤ invWeight 𝒞 i ω :=
  (invWeight_pos h𝒞_low h𝒞_ne i ω).le

/-- Initial value `L_0 = 1`. -/
theorem invWeight_zero {n : ℕ} {𝒞 : Finset (Finset (Fin n))} (h𝒞_ne : 𝒞.Nonempty)
    (ω : AdaptiveOutcome n) : invWeight 𝒞 0 ω = 1 := by
  rw [invWeight_def, surviveProb_zero, div_self]
  rw [Finset.uniformCubeMeasure_def]
  exact (div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr h𝒞_ne)) (by positivity)).ne'

/-- Terminal value `L_n = μ_n(𝒞) / W(X)`. -/
theorem invWeight_n {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (ω : AdaptiveOutcome n) :
    invWeight 𝒞 n ω = Finset.uniformCubeMeasure n 𝒞 /
      condSurviveProb (adaptiveMeasure h𝒞_low h𝒞_ne) sampleSet deletionSet 𝒞 ω := by
  rw [invWeight_def, condSurviveProb_eq_surviveProb h𝒞_low h𝒞_ne]

/-- For `n ≤ i`, `invWeight 𝒞 i ω = invWeight 𝒞 n ω`. -/
theorem invWeight_eq_self_of_le {n : ℕ} (𝒞 : Finset (Finset (Fin n))) {i : ℕ} (hi : n ≤ i)
    (ω : AdaptiveOutcome n) : invWeight 𝒞 i ω = invWeight 𝒞 n ω := by
  rw [invWeight_def, invWeight_def, surviveProb_eq_self_of_le 𝒞 hi (sampleSet ω)]

/-- Prefix invariance of `invWeight 𝒞 i`: depends only on `prefixFilter i (sampleSet ω)`. -/
theorem invWeight_congr_prefix {n : ℕ} (𝒞 : Finset (Finset (Fin n))) (i : ℕ)
    {ω₁ ω₂ : AdaptiveOutcome n}
    (hx : prefixFilter i (sampleSet ω₁) = prefixFilter i (sampleSet ω₂)) :
    invWeight 𝒞 i ω₁ = invWeight 𝒞 i ω₂ := by
  rw [invWeight_def, invWeight_def, surviveProb_congr_prefix 𝒞 i hx]

/-- `invWeight 𝒞 i` is strongly measurable with respect to `cubeFiltration n i`. -/
theorem invWeight_stronglyMeasurable {n : ℕ} (𝒞 : Finset (Finset (Fin n))) (i : ℕ) :
    StronglyMeasurable[cubeFiltration n i] (invWeight 𝒞 i) := by
  have heq : invWeight 𝒞 i = fun ω ↦
      Finset.uniformCubeMeasure n 𝒞 / surviveProb n 𝒞 i (prefixFilter i (sampleSet ω)) := by
    funext ω
    rw [invWeight_def,
      surviveProb_congr_prefix 𝒞 i (prefixFilter_prefixFilter le_rfl (sampleSet ω))]
  rw [heq]
  exact stronglyMeasurable_prefixFilter i
    (fun p ↦ Finset.uniformCubeMeasure n 𝒞 / surviveProb n 𝒞 i p)

/-- `invWeight 𝒞` is strongly adapted to `cubeFiltration n`. -/
theorem invWeight_stronglyAdapted {n : ℕ} (𝒞 : Finset (Finset (Fin n))) :
    StronglyAdapted (cubeFiltration n) (invWeight 𝒞) :=
  invWeight_stronglyMeasurable 𝒞

/-- One-step recursion for `L_{i+1}`. -/
theorem invWeight_succ {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {i : ℕ} (hi : i < n) (ω : AdaptiveOutcome n) :
    invWeight 𝒞 (i + 1) ω =
      if ⟨i, hi⟩ ∈ sampleSet ω then
        invWeight 𝒞 i ω / weightStep (relGap n 𝒞 i hi (sampleSet ω))
      else
        invWeight 𝒞 i ω / (1 + relGap n 𝒞 i hi (sampleSet ω)) := by
  rw [invWeight_def, invWeight_def, surviveProb_succ h𝒞_low h𝒞_ne hi (sampleSet ω)]
  split_ifs <;> rw [div_mul_eq_div_div_swap]

end InvWeight

/-! ### 2. Supermartingale property and one-step costs (`prop:supermartingale`) -/

section SupermartingaleProps

private lemma relGap_erase {n : ℕ} (𝒞 : Finset (Finset (Fin n))) {i : ℕ} (hi : i < n)
    (x : Finset (Fin n)) : relGap n 𝒞 i hi (x.erase ⟨i, hi⟩) = relGap n 𝒞 i hi x :=
  relGap_congr_prefix 𝒞 hi (prefixFilter_erase_of_le (le_refl i) x)

private lemma relGap_insert {n : ℕ} (𝒞 : Finset (Finset (Fin n))) {i : ℕ} (hi : i < n)
    (x : Finset (Fin n)) : relGap n 𝒞 i hi (insert ⟨i, hi⟩ x) = relGap n 𝒞 i hi x :=
  relGap_congr_prefix 𝒞 hi (prefixFilter_insert_of_le (le_refl i) x)

private lemma surviveProb_erase {n : ℕ} (𝒞 : Finset (Finset (Fin n))) {i : ℕ} (hi : i < n)
    (x : Finset (Fin n)) : surviveProb n 𝒞 i (x.erase ⟨i, hi⟩) = surviveProb n 𝒞 i x :=
  surviveProb_congr_prefix 𝒞 i (prefixFilter_erase_of_le (le_refl i) x)

private lemma surviveProb_insert {n : ℕ} (𝒞 : Finset (Finset (Fin n))) {i : ℕ} (hi : i < n)
    (x : Finset (Fin n)) : surviveProb n 𝒞 i (insert ⟨i, hi⟩ x) = surviveProb n 𝒞 i x :=
  surviveProb_congr_prefix 𝒞 i (prefixFilter_insert_of_le (le_refl i) x)

/-- Conditional expectation `E[L_{i+1} | ℱ_i] = (1 - δ(r_i)) L_i` for `i < n`. -/
theorem condExp_invWeight_succ {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {i : ℕ} (hi : i < n) (ω : AdaptiveOutcome n) :
    ((adaptiveMeasure h𝒞_low h𝒞_ne)[invWeight 𝒞 (i + 1) | cubeFiltration n i]) ω =
      (1 - driftGap (relGap n 𝒞 i hi (sampleSet ω))) * invWeight 𝒞 i ω := by
  let F : Finset (Fin n) → ℝ := fun x ↦ Finset.uniformCubeMeasure n 𝒞 / surviveProb n 𝒞 (i + 1) x
  have hF_pre : ∀ x₁ x₂ : Finset (Fin n),
      prefixFilter (i + 1) x₁ = prefixFilter (i + 1) x₂ → F x₁ = F x₂ := fun x₁ x₂ hx ↦ by
    dsimp [F]; rw [surviveProb_congr_prefix 𝒞 (i + 1) hx]
  have hinv_eq : invWeight 𝒞 (i + 1) = fun ω' ↦ F (sampleSet ω') := rfl
  rw [hinv_eq, condExp_prefixSucc_eq h𝒞_low h𝒞_ne hi F hF_pre]
  dsimp [F]
  rw [surviveProb_succ h𝒞_low h𝒞_ne hi (sampleSet ω |>.erase ⟨i, hi⟩),
    surviveProb_succ h𝒞_low h𝒞_ne hi (insert ⟨i, hi⟩ (sampleSet ω)),
    ite_eq_right (Finset.notMem_erase _ _), ite_eq_left (Finset.mem_insert_self _ _),
    relGap_erase 𝒞 hi, relGap_insert 𝒞 hi, surviveProb_erase 𝒞 hi, surviveProb_insert 𝒞 hi]
  let r := relGap n 𝒞 i hi (sampleSet ω)
  have hr0 : 0 ≤ r := (relGap_mem_Icc h𝒞_low h𝒞_ne hi (sampleSet ω)).1
  have hDpos : weightStep r ≠ 0 := (weightStep_pos hr0).ne'
  have hsum_pos : 1 + r ≠ 0 := by linarith
  have hWpos : surviveProb n 𝒞 i (sampleSet ω) ≠ 0 :=
    (surviveProb_pos h𝒞_low h𝒞_ne i (sampleSet ω)).ne'
  have havg := inv_one_add_add_inv_weightStep_div_two hr0
  rw [invWeight_def 𝒞 i ω, ← havg]
  change (Finset.uniformCubeMeasure n 𝒞 / ((1 + r) * surviveProb n 𝒞 i (sampleSet ω)) +
      Finset.uniformCubeMeasure n 𝒞 / (weightStep r * surviveProb n 𝒞 i (sampleSet ω))) / 2 =
    (1 / (2 * (1 + r)) + 1 / (2 * weightStep r)) *
      (Finset.uniformCubeMeasure n 𝒞 / surviveProb n 𝒞 i (sampleSet ω))
  field_simp

/-- Drift identity `L_i - E[L_{i+1} | ℱ_i] = δ(r_i) L_i`. -/
theorem invWeight_drift_eq {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {i : ℕ} (hi : i < n) (ω : AdaptiveOutcome n) :
    invWeight 𝒞 i ω -
        ((adaptiveMeasure h𝒞_low h𝒞_ne)[invWeight 𝒞 (i + 1) | cubeFiltration n i]) ω =
      driftGap (relGap n 𝒞 i hi (sampleSet ω)) * invWeight 𝒞 i ω := by
  rw [condExp_invWeight_succ h𝒞_low h𝒞_ne hi ω]
  ring

/-- Proposition `prop:supermartingale`: `(L_i)_{i ≥ 0}` is a `MeasureTheory.Supermartingale` with
respect to `(cubeFiltration n, adaptiveMeasure)`. -/
theorem invWeight_supermartingale {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty) :
    Supermartingale (invWeight 𝒞) (cubeFiltration n) (adaptiveMeasure h𝒞_low h𝒞_ne) := by
  refine supermartingale_nat (invWeight_stronglyAdapted 𝒞)
    (fun i ↦ integrable_adaptiveMeasure h𝒞_low h𝒞_ne (invWeight 𝒞 i)) fun i ↦ ?_
  by_cases hi : i < n
  · refine ae_of_all _ fun ω ↦ ?_
    rw [condExp_invWeight_succ h𝒞_low h𝒞_ne hi ω]
    have hr0 : 0 ≤ relGap n 𝒞 i hi (sampleSet ω) :=
      (relGap_mem_Icc h𝒞_low h𝒞_ne hi (sampleSet ω)).1
    have hdrift : 0 ≤ driftGap (relGap n 𝒞 i hi (sampleSet ω)) := driftGap_nonneg hr0
    exact mul_le_of_le_one_left (invWeight_nonneg h𝒞_low h𝒞_ne i ω) (by linarith)
  · have hni : n ≤ i := not_lt.mp hi
    have heq : invWeight 𝒞 (i + 1) = invWeight 𝒞 i := by
      funext ω
      rw [invWeight_eq_self_of_le 𝒞 (by omega) ω, invWeight_eq_self_of_le 𝒞 hni ω]
    rw [heq, condExp_of_stronglyMeasurable (cubeFiltration n |>.le i)
      (invWeight_stronglyMeasurable 𝒞 i) (integrable_adaptiveMeasure h𝒞_low h𝒞_ne _)]

/-- Pointwise supermartingale inequality `E[L_j | ℱ_i] ≤ L_i` for `i ≤ j`. -/
theorem invWeight_condExp_le {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {i j : ℕ} (hij : i ≤ j) (ω : AdaptiveOutcome n) :
    ((adaptiveMeasure h𝒞_low h𝒞_ne)[invWeight 𝒞 j | cubeFiltration n i]) ω ≤
      invWeight 𝒞 i ω :=
  le_of_ae_le_prefixFilter h𝒞_low h𝒞_ne stronglyMeasurable_condExp
    (invWeight_stronglyMeasurable 𝒞 i)
    ((invWeight_supermartingale h𝒞_low h𝒞_ne).condExp_ae_le hij) ω

/-- Marked one-step inequality `E[L_{i+1} p_i | ℱ_i] ≤ (1 / 4) L_i`. -/
theorem invWeight_one_mark_le {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {i : ℕ} (hi : i < n) (ω : AdaptiveOutcome n) :
    ((adaptiveMeasure h𝒞_low h𝒞_ne)[fun ω' : AdaptiveOutcome n ↦
        invWeight 𝒞 (i + 1) ω' * coordDelProb n 𝒞 i (sampleSet ω') | cubeFiltration n i]) ω ≤
      (1 / 4 : ℝ) * invWeight 𝒞 i ω := by
  let F : Finset (Fin n) → ℝ := fun x ↦
    (Finset.uniformCubeMeasure n 𝒞 / surviveProb n 𝒞 (i + 1) x) * coordDelProb n 𝒞 i x
  have hF_pre : ∀ x₁ x₂ : Finset (Fin n),
      prefixFilter (i + 1) x₁ = prefixFilter (i + 1) x₂ → F x₁ = F x₂ := fun x₁ x₂ hx ↦ by
    dsimp [F]
    rw [surviveProb_congr_prefix 𝒞 (i + 1) hx, coordDelProb_congr_prefix h𝒞_low h𝒞_ne i hx]
  have hfun : (fun ω' : AdaptiveOutcome n ↦
      invWeight 𝒞 (i + 1) ω' * coordDelProb n 𝒞 i (sampleSet ω')) =
      fun ω' ↦ F (sampleSet ω') := rfl
  rw [hfun, condExp_prefixSucc_eq h𝒞_low h𝒞_ne hi F hF_pre]
  dsimp [F]
  rw [coordDelProb_eq_zero_of_notMem h𝒞_low h𝒞_ne hi (Finset.notMem_erase _ _), mul_zero,
    zero_add, coordDelProb_eq_ite 𝒞 hi (insert ⟨i, hi⟩ (sampleSet ω)),
    ite_eq_left (Finset.mem_insert_self _ _),
    surviveProb_succ h𝒞_low h𝒞_ne hi (insert ⟨i, hi⟩ (sampleSet ω)),
    ite_eq_left (Finset.mem_insert_self _ _),
    relGap_insert 𝒞 hi, surviveProb_insert 𝒞 hi]
  let r := relGap n 𝒞 i hi (sampleSet ω)
  have hr0 : 0 ≤ r := (relGap_mem_Icc h𝒞_low h𝒞_ne hi (sampleSet ω)).1
  have hstep : delProb r / (2 * weightStep r) ≤ 1 / 4 := delProb_div_two_mul_weightStep_le hr0
  have hinv_nn : 0 ≤ invWeight 𝒞 i ω := invWeight_nonneg h𝒞_low h𝒞_ne i ω
  have heq : (Finset.uniformCubeMeasure n 𝒞 / (weightStep r * surviveProb n 𝒞 i (sampleSet ω)) *
      delProb r) / 2 = (delProb r / (2 * weightStep r)) * invWeight 𝒞 i ω := by
    rw [invWeight_def]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hstep hinv_nn

/-- Energy one-step inequality `E[L_{i+1} p_i^2 | ℱ_i] ≤ 2 (L_i - E[L_{i+1} | ℱ_i])`. -/
theorem invWeight_one_energy_le {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {i : ℕ} (hi : i < n) (ω : AdaptiveOutcome n) :
    ((adaptiveMeasure h𝒞_low h𝒞_ne)[fun ω' : AdaptiveOutcome n ↦
        invWeight 𝒞 (i + 1) ω' * coordDelProb n 𝒞 i (sampleSet ω') ^ 2 |
        cubeFiltration n i]) ω ≤
      2 * (invWeight 𝒞 i ω -
        ((adaptiveMeasure h𝒞_low h𝒞_ne)[invWeight 𝒞 (i + 1) | cubeFiltration n i]) ω) := by
  let F : Finset (Fin n) → ℝ := fun x ↦
    (Finset.uniformCubeMeasure n 𝒞 / surviveProb n 𝒞 (i + 1) x) * coordDelProb n 𝒞 i x ^ 2
  have hF_pre : ∀ x₁ x₂ : Finset (Fin n),
      prefixFilter (i + 1) x₁ = prefixFilter (i + 1) x₂ → F x₁ = F x₂ := fun x₁ x₂ hx ↦ by
    dsimp [F]
    rw [surviveProb_congr_prefix 𝒞 (i + 1) hx, coordDelProb_congr_prefix h𝒞_low h𝒞_ne i hx]
  have hfun : (fun ω' : AdaptiveOutcome n ↦
      invWeight 𝒞 (i + 1) ω' * coordDelProb n 𝒞 i (sampleSet ω') ^ 2) =
      fun ω' ↦ F (sampleSet ω') := rfl
  rw [hfun, condExp_prefixSucc_eq h𝒞_low h𝒞_ne hi F hF_pre, invWeight_drift_eq h𝒞_low h𝒞_ne hi ω]
  dsimp [F]
  rw [coordDelProb_eq_zero_of_notMem h𝒞_low h𝒞_ne hi (Finset.notMem_erase _ _),
    zero_pow (by norm_num), mul_zero, zero_add,
    coordDelProb_eq_ite 𝒞 hi (insert ⟨i, hi⟩ (sampleSet ω)),
    ite_eq_left (Finset.mem_insert_self _ _),
    surviveProb_succ h𝒞_low h𝒞_ne hi (insert ⟨i, hi⟩ (sampleSet ω)),
    ite_eq_left (Finset.mem_insert_self _ _),
    relGap_insert 𝒞 hi, surviveProb_insert 𝒞 hi]
  let r := relGap n 𝒞 i hi (sampleSet ω)
  have hr0 : 0 ≤ r := (relGap_mem_Icc h𝒞_low h𝒞_ne hi (sampleSet ω)).1
  have hstep : delProb r ^ 2 / (2 * weightStep r) ≤ 2 * driftGap r :=
    delProb_sq_div_two_mul_weightStep_le hr0
  have hinv_nn : 0 ≤ invWeight 𝒞 i ω := invWeight_nonneg h𝒞_low h𝒞_ne i ω
  have heq : (Finset.uniformCubeMeasure n 𝒞 / (weightStep r * surviveProb n 𝒞 i (sampleSet ω)) *
      delProb r ^ 2) / 2 = (delProb r ^ 2 / (2 * weightStep r)) * invWeight 𝒞 i ω := by
    rw [invWeight_def]
    ring
  rw [heq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hstep hinv_nn

end SupermartingaleProps

/-! ### 3. Conditional tail-energy and total-energy estimates (`cor:tail-energy`) -/

section TailEnergy

/-- Corollary `cor:tail-energy` (telescoped bound): for every `t ≤ n`,
`E[∑_{j=t}^{n-1} L_{j+1} p_j^2 | ℱ_t] ≤ 2 (L_t - E[L_n | ℱ_t])`. -/
theorem tail_energy_condExp_le_sub {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {t : ℕ} (ht : t ≤ n) (ω : AdaptiveOutcome n) :
    ((adaptiveMeasure h𝒞_low h𝒞_ne)[fun ω' : AdaptiveOutcome n ↦
        ∑ j ∈ Finset.Ico t n, invWeight 𝒞 (j + 1) ω' * coordDelProb n 𝒞 j (sampleSet ω') ^ 2 |
        cubeFiltration n t]) ω ≤
      2 * (invWeight 𝒞 t ω -
        ((adaptiveMeasure h𝒞_low h𝒞_ne)[invWeight 𝒞 n | cubeFiltration n t]) ω) := by
  let μ := adaptiveMeasure h𝒞_low h𝒞_ne
  let e : ℕ → AdaptiveOutcome n → ℝ := fun j ω' ↦
    invWeight 𝒞 (j + 1) ω' * coordDelProb n 𝒞 j (sampleSet ω') ^ 2
  have hsum_fn : (fun ω' : AdaptiveOutcome n ↦ ∑ j ∈ Finset.Ico t n, e j ω') =
      ∑ j ∈ Finset.Ico t n, e j := by
    funext ω'; simp
  have hlin : μ[∑ j ∈ Finset.Ico t n, e j | cubeFiltration n t] =ᵐ[μ]
      ∑ j ∈ Finset.Ico t n, μ[e j | cubeFiltration n t] :=
    condExp_finsetSum (fun j _ ↦ integrable_adaptiveMeasure h𝒞_low h𝒞_ne (e j)) _
  have hstep_ae : ∀ j : ℕ, j ∈ Finset.Ico t n →
      μ[e j | cubeFiltration n t] ≤ᵐ[μ]
        (2 : ℝ) • (μ[invWeight 𝒞 j | cubeFiltration n t] -
          μ[invWeight 𝒞 (j + 1) | cubeFiltration n t]) := fun j hj ↦ by
    have htj : t ≤ j := (Finset.mem_Ico.mp hj).1
    have hjn : j < n := (Finset.mem_Ico.mp hj).2
    have htower := condExp_condExp_of_le (μ := μ) ((cubeFiltration n).mono htj)
      ((cubeFiltration n).le j) (f := e j)
    have hmono := condExp_mono (m := cubeFiltration n t)
      (integrable_adaptiveMeasure h𝒞_low h𝒞_ne (μ[e j | cubeFiltration n j]))
      (integrable_adaptiveMeasure h𝒞_low h𝒞_ne
        (fun ω' ↦ 2 * (invWeight 𝒞 j ω' - μ[invWeight 𝒞 (j + 1) | cubeFiltration n j] ω')))
      (ae_of_all μ fun ω' ↦ invWeight_one_energy_le h𝒞_low h𝒞_ne hjn ω')
    have hsmul := condExp_smul (2 : ℝ)
      (invWeight 𝒞 j - μ[invWeight 𝒞 (j + 1) | cubeFiltration n j]) (cubeFiltration n t) (μ := μ)
    have hsub := condExp_sub (integrable_adaptiveMeasure h𝒞_low h𝒞_ne (invWeight 𝒞 j))
      (integrable_adaptiveMeasure h𝒞_low h𝒞_ne (μ[invWeight 𝒞 (j + 1) | cubeFiltration n j]))
      (cubeFiltration n t)
    have htower_L := condExp_condExp_of_le (μ := μ) ((cubeFiltration n).mono htj)
      ((cubeFiltration n).le j) (f := invWeight 𝒞 (j + 1))
    filter_upwards [htower, hmono, hsmul, hsub, htower_L] with ω' h1 h2 h3 h4 h5
    have hsmul_eq :
        (fun x ↦ 2 * (invWeight 𝒞 j x - μ[invWeight 𝒞 (j + 1) | cubeFiltration n j] x)) =
        (2 : ℝ) • (invWeight 𝒞 j - μ[invWeight 𝒞 (j + 1) | cubeFiltration n j]) := rfl
    rw [hsmul_eq] at h2
    calc μ[e j | cubeFiltration n t] ω'
        = μ[μ[e j | cubeFiltration n j] | cubeFiltration n t] ω' := h1.symm
      _ ≤ μ[(2 : ℝ) • (invWeight 𝒞 j - μ[invWeight 𝒞 (j + 1) | cubeFiltration n j]) |
            cubeFiltration n t] ω' := h2
      _ = 2 * μ[invWeight 𝒞 j - μ[invWeight 𝒞 (j + 1) | cubeFiltration n j] |
            cubeFiltration n t] ω' := by simpa [Pi.smul_apply, smul_eq_mul] using h3
      _ = 2 * (μ[invWeight 𝒞 j | cubeFiltration n t] ω' -
            μ[μ[invWeight 𝒞 (j + 1) | cubeFiltration n j] | cubeFiltration n t] ω') := by
          have h4' : μ[invWeight 𝒞 j - μ[invWeight 𝒞 (j + 1) | cubeFiltration n j] |
              cubeFiltration n t] ω' = μ[invWeight 𝒞 j | cubeFiltration n t] ω' -
              μ[μ[invWeight 𝒞 (j + 1) | cubeFiltration n j] | cubeFiltration n t] ω' := h4
          rw [h4']
      _ = 2 * (μ[invWeight 𝒞 j | cubeFiltration n t] ω' -
            μ[invWeight 𝒞 (j + 1) | cubeFiltration n t] ω') := by rw [h5]
  have hall_ae : ∀ᵐ ω' ∂μ, ∀ j ∈ Finset.Ico t n,
      μ[e j | cubeFiltration n t] ω' ≤
        2 * (μ[invWeight 𝒞 j | cubeFiltration n t] ω' -
          μ[invWeight 𝒞 (j + 1) | cubeFiltration n t] ω') :=
    ae_all_iff.mpr fun j ↦ by
      by_cases hj : j ∈ Finset.Ico t n
      · filter_upwards [hstep_ae j hj] with ω' hω' _ using hω'
      · exact ae_of_all μ fun _ hAbs ↦ absurd hAbs hj
  have ht_self : μ[invWeight 𝒞 t | cubeFiltration n t] = invWeight 𝒞 t :=
    condExp_of_stronglyMeasurable ((cubeFiltration n).le t)
      (invWeight_stronglyMeasurable 𝒞 t) (integrable_adaptiveMeasure h𝒞_low h𝒞_ne _)
  have hae : μ[fun ω' ↦ ∑ j ∈ Finset.Ico t n, e j ω' | cubeFiltration n t] ≤ᵐ[μ]
      fun ω' ↦ 2 * (invWeight 𝒞 t ω' - μ[invWeight 𝒞 n | cubeFiltration n t] ω') := by
    filter_upwards [hlin, hall_ae] with ω' hlin' hall'
    rw [hsum_fn]
    have hsum_apply : (∑ j ∈ Finset.Ico t n, μ[e j | cubeFiltration n t]) ω' =
        ∑ j ∈ Finset.Ico t n, μ[e j | cubeFiltration n t] ω' := by simp
    calc μ[∑ j ∈ Finset.Ico t n, e j | cubeFiltration n t] ω'
        = ∑ j ∈ Finset.Ico t n, μ[e j | cubeFiltration n t] ω' := by
          rw [← hsum_apply]; exact hlin'
      _ ≤ ∑ j ∈ Finset.Ico t n, 2 * (μ[invWeight 𝒞 j | cubeFiltration n t] ω' -
            μ[invWeight 𝒞 (j + 1) | cubeFiltration n t] ω') :=
          Finset.sum_le_sum fun j hj ↦ hall' j hj
      _ = 2 * ∑ j ∈ Finset.Ico t n, (μ[invWeight 𝒞 j | cubeFiltration n t] ω' -
            μ[invWeight 𝒞 (j + 1) | cubeFiltration n t] ω') := (Finset.mul_sum _ _ _).symm
      _ = 2 * (μ[invWeight 𝒞 t | cubeFiltration n t] ω' -
            μ[invWeight 𝒞 n | cubeFiltration n t] ω') := by
          congr 1
          rw [Finset.sum_Ico_eq_sum_range]
          have hshift : ∀ k : ℕ,
              (μ[invWeight 𝒞 (t + k) | cubeFiltration n t] ω' -
                μ[invWeight 𝒞 (t + k + 1) | cubeFiltration n t] ω') =
              μ[invWeight 𝒞 (t + k) | cubeFiltration n t] ω' -
                μ[invWeight 𝒞 (t + (k + 1)) | cubeFiltration n t] ω' := fun _ ↦ rfl
          simp_rw [hshift]
          rw [Finset.sum_range_sub' (fun k ↦ μ[invWeight 𝒞 (t + k) | cubeFiltration n t] ω')
            (n - t), Nat.add_zero, Nat.add_sub_of_le ht]
      _ = 2 * (invWeight 𝒞 t ω' - μ[invWeight 𝒞 n | cubeFiltration n t] ω') := by rw [ht_self]
  have hrhs_sm : StronglyMeasurable[cubeFiltration n t]
      (fun ω' ↦ 2 * (invWeight 𝒞 t ω' - μ[invWeight 𝒞 n | cubeFiltration n t] ω')) :=
    stronglyMeasurable_const.mul ((invWeight_stronglyMeasurable 𝒞 t).sub stronglyMeasurable_condExp)
  exact le_of_ae_le_prefixFilter h𝒞_low h𝒞_ne stronglyMeasurable_condExp hrhs_sm hae ω

/-- Corollary `cor:tail-energy` (upper bound): for every `t ≤ n`,
`E[∑_{j=t}^{n-1} L_{j+1} p_j^2 | ℱ_t] ≤ 2 L_t`. -/
theorem tail_energy_condExp_le {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {t : ℕ} (ht : t ≤ n) (ω : AdaptiveOutcome n) :
    ((adaptiveMeasure h𝒞_low h𝒞_ne)[fun ω' : AdaptiveOutcome n ↦
        ∑ j ∈ Finset.Ico t n, invWeight 𝒞 (j + 1) ω' * coordDelProb n 𝒞 j (sampleSet ω') ^ 2 |
        cubeFiltration n t]) ω ≤
      2 * invWeight 𝒞 t ω := by
  have hsub := tail_energy_condExp_le_sub h𝒞_low h𝒞_ne ht ω
  have hLn_nn : 0 ≤
      ((adaptiveMeasure h𝒞_low h𝒞_ne)[invWeight 𝒞 n | cubeFiltration n t]) ω := by
    have hnn_ae : 0 ≤ᵐ[adaptiveMeasure h𝒞_low h𝒞_ne]
        (adaptiveMeasure h𝒞_low h𝒞_ne)[invWeight 𝒞 n | cubeFiltration n t] :=
      condExp_nonneg (ae_of_all _ fun ω' ↦ invWeight_nonneg h𝒞_low h𝒞_ne n ω')
    exact le_of_ae_le_prefixFilter h𝒞_low h𝒞_ne stronglyMeasurable_const
      stronglyMeasurable_condExp hnn_ae ω
  linarith

/-- Equation `\eqref{eq:total-energy}`: total expected quadratic energy
`∑_{j : Fin n} E[L_{j+1} p_j^2] ≤ 2`. -/
theorem total_energy_le {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty) :
    ∑ j : Fin n, ∫ ω : AdaptiveOutcome n,
        invWeight 𝒞 (j.1 + 1) ω * coordDelProb n 𝒞 j.1 (sampleSet ω) ^ 2
        ∂(adaptiveMeasure h𝒞_low h𝒞_ne) ≤ 2 := by
  let μ := adaptiveMeasure h𝒞_low h𝒞_ne
  let e : ℕ → AdaptiveOutcome n → ℝ := fun j ω ↦
    invWeight 𝒞 (j + 1) ω * coordDelProb n 𝒞 j (sampleSet ω) ^ 2
  have hfin_sum : (∑ j : Fin n, ∫ ω, e j.1 ω ∂μ) =
      ∑ j ∈ Finset.Ico 0 n, ∫ ω, e j ω ∂μ := by
    rw [Nat.Ico_zero_eq_range, Fin.sum_univ_eq_sum_range (fun j ↦ ∫ ω, e j ω ∂μ) n]
  have hint_sum : (∑ j ∈ Finset.Ico 0 n, ∫ ω, e j ω ∂μ) =
      ∫ ω, ∑ j ∈ Finset.Ico 0 n, e j ω ∂μ :=
    (MeasureTheory.integral_finsetSum (Finset.Ico 0 n) fun j _ ↦
      integrable_adaptiveMeasure h𝒞_low h𝒞_ne (e j)).symm
  have hcond : ∫ ω, ∑ j ∈ Finset.Ico 0 n, e j ω ∂μ =
      ∫ ω, μ[fun ω' ↦ ∑ j ∈ Finset.Ico 0 n, e j ω' | cubeFiltration n 0] ω ∂μ :=
    (integral_condExp ((cubeFiltration n).le 0)).symm
  have hle : ∫ ω, μ[fun ω' ↦ ∑ j ∈ Finset.Ico 0 n, e j ω' | cubeFiltration n 0] ω ∂μ ≤
      ∫ ω : AdaptiveOutcome n, (2 : ℝ) * invWeight 𝒞 0 ω ∂μ :=
    integral_mono (integrable_adaptiveMeasure h𝒞_low h𝒞_ne _)
      (integrable_adaptiveMeasure h𝒞_low h𝒞_ne _)
      (fun ω ↦ tail_energy_condExp_le h𝒞_low h𝒞_ne (Nat.zero_le n) ω)
  have hconst : ∫ ω : AdaptiveOutcome n, (2 : ℝ) * invWeight 𝒞 0 ω ∂μ = 2 := by
    simp_rw [invWeight_zero h𝒞_ne, mul_one]
    simp
  rw [hfin_sum, hint_sum, hcond]
  exact hle.trans_eq hconst

end TailEnergy

end APIntersecting
