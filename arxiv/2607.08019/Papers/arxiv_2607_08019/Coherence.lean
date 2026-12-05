module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremie Houssineau, Badr-Eddine
   Chérief-Abdellatif, "From Bayes' Rule to Bayes Rules: Optimal Information Processing and
   Axiomatic Foundations Beyond Probability", arXiv:2607.08019,
   https://arxiv.org/abs/2607.08019. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08019.InformationProcessing
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Axiomatic Foundations: Possibilistic Coherence and the Maxitive Gibbs Posterior

This module formalizes View 2 (Axiomatic Approach), the axiom audit, and the complete derivation
of Theorem 1 from *From Bayes' Rule to Bayes Rules: Optimal Information Processing and Axiomatic
Foundations Beyond Probability* (`arXiv:2607.08019`) under standard Lean axioms:

1. **Subset restriction, admissibility, and possibilistic coherence axioms (A2.1–A2.5)**:
   `restrictPrior`, `restrictPriorExt`, `restrictLoss`, `IsPossibilisticCoherent`, and
   `isPossibilisticCoherent_maxBayesUpdate` (verifying that the sup-normalised Gibbs update
   satisfies A2.1–A2.5 for every `w > 0`).
2. **Pairwise odds, binary recovery, and triple multiplicativity (Lemmas 1–5)**:
   `pairwise_restrict_ratio` (`lem:pairwise-restrict`), `binary_odds_recovery`
   (`lem:binary-odds`), `binaryOddsMap` and `binaryOddsMap_spec` (`lem:phi-exists`),
   `binaryOddsMap_add_mul` (`lem:triple-multiplicative`), and `binaryOddsMap_eq_exp_neg_mul`
   (`lem:exponential`).
3. **Maxitive Gibbs representation theorem (Theorem 1, `thm:max-gibbs`) & log-loss corollary**:
   `max_gibbs_of_pos` (for strictly positive priors on any `Θ` with `3 ≤ ENat.card Θ`),
   `max_gibbs` (for general possibility functions including zeros), and `max_gibbs_neg_log`
   (recovering the tempered Bayesian update `(p θ ^ w * π θ) / sup_ϑ (p ϑ ^ w * π ϑ)`).
4. **Axiom-audit independence witnesses (Appendix D, `app:axiom-audit`) and A2.3 counterexample**:
   explicit witnesses separating A2.3 and A2.4, plus a compiling counterexample showing why the
   strict inequality in Assumption A2.3 (`\label{A3}`, lines 394–398) requires `A` to be finite
   and unsaturated (`sup_{θ ∈ A} ψ[ℓ, π](θ) < 1`).

## Main declarations

* `Papers.«arxiv-2607.08019».restrictPrior`,
  `Papers.«arxiv-2607.08019».restrictPriorExt`,
  `Papers.«arxiv-2607.08019».IsPossibilisticCoherent`,
  `Papers.«arxiv-2607.08019».isPossibilisticCoherent_maxBayesUpdate`.
* `Papers.«arxiv-2607.08019».pairwise_restrict_ratio`,
  `Papers.«arxiv-2607.08019».binary_odds_recovery`,
  `Papers.«arxiv-2607.08019».binaryOddsMap`,
  `Papers.«arxiv-2607.08019».binaryOddsMap_spec`,
  `Papers.«arxiv-2607.08019».binaryOddsMap_add_mul`,
  `Papers.«arxiv-2607.08019».binaryOddsMap_eq_exp_neg_mul`.
* `Papers.«arxiv-2607.08019».max_gibbs_of_pos`,
  `Papers.«arxiv-2607.08019».max_gibbs`,
  `Papers.«arxiv-2607.08019».max_gibbs_neg_log`.
* `Papers.«arxiv-2607.08019».A3_counterexample_on_gibbs_update`,
  `Papers.«arxiv-2607.08019».trivialUpdate_violates_A3`,
  `Papers.«arxiv-2607.08019».temperedPriorUpdate_violates_A4`.

## Source correspondence

Reference: `main.tex` (`arXiv:2607.08019`).

* Section 5 (`Assumptions A2.1–A2.5`, `\label{A1}`–`\label{A5}`, `\label{thm:max-gibbs}`,
  lines 376–440): `restrictPrior`, `restrictPriorExt`, `IsPossibilisticCoherent`,
  `isPossibilisticCoherent_maxBayesUpdate`, `max_gibbs_of_pos`, `max_gibbs`, `max_gibbs_neg_log`,
  `A3_counterexample_on_gibbs_update`.
* Appendix D (`\label{app:axiom-audit}`, lines 655–670): `trivialUpdate_violates_A3`,
  `temperedPriorUpdate_violates_A4`.
* Appendix E (`\label{sec:proof:max-gibbs}`, `\label{lem:pairwise-restrict}`,
  `\label{lem:binary-odds}`, `\label{lem:phi-exists}`, `\label{lem:triple-multiplicative}`,
  `\label{lem:exponential}`, lines 673–808): `pairwise_restrict_ratio`, `binary_odds_recovery`,
  `binaryOddsMap`, `binaryOddsMap_spec`, `binaryOddsMap_add_mul`, `binaryOddsMap_eq_exp_neg_mul`.

## Formalization notes

* Section 5, Assumption A2.3 (lines 394–398): stated without requiring `A` to be finite and
  unsaturated (`sup_{θ ∈ A} ψ[ℓ, π](θ) < 1`). For the paper's canonical sup-normalised Gibbs
  update on `Θ = Fin 3`, taking `A = Set.univ` (or `A = {0}` when `ψ[ℓ, π](0) = 1`) gives
  `sup_{θ ∈ A} ψ[ℓ, π](θ) = 1 = sup_{θ ∈ A} ψ[ℓ', π](θ)` whenever `ℓ > ℓ'` on `A`, refuting the
  strict inequality `<` (`A3_counterexample_on_gibbs_update`; see `README.md#formalization-notes`).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_08019

/-! ### 1. Subset restrictions, admissibility, and possibilistic coherence axioms (A2.1–A2.5) -/

section CoherenceDefinitions

/-- Restricted normalized prior `π_A(x) = π(x) / sup_{ϑ ∈ A} π(ϑ)` on `{x : Θ // x ∈ A}`. -/
noncomputable def restrictPrior {Θ : Type*} (π : Θ → ℝ) (A : Set Θ) (x : {x : Θ // x ∈ A}) : ℝ :=
  π x.1 / sSup (π '' A)
/-- Definitional unfolding of `restrictPrior`. -/
theorem restrictPrior_def {Θ : Type*} (π : Θ → ℝ) (A : Set Θ) :
    restrictPrior π A = fun x ↦ π x.1 / sSup (π '' A) := rfl
/-- Pointwise evaluation of `restrictPrior`. -/
@[simp, grind =] theorem restrictPrior_apply {Θ : Type*} (π : Θ → ℝ) (A : Set Θ)
    (x : {x : Θ // x ∈ A}) : restrictPrior π A x = π x.1 / sSup (π '' A) := rfl

/-- Indicator-extended restricted prior `π_A(θ) = 1_A(θ) π(θ) / sup_{ϑ ∈ A} π(ϑ)` on `Θ`
(equation (10) in `main.tex`). -/
noncomputable def restrictPriorExt {Θ : Type*} (π : Θ → ℝ) (A : Set Θ) [DecidablePred (· ∈ A)]
    (θ : Θ) : ℝ :=
  if θ ∈ A then π θ / sSup (π '' A) else 0

/-- Restricted loss `ℓ|_A` on `{x : Θ // x ∈ A}`. -/
def restrictLoss {Θ : Type*} (ℓ : Θ → ℝ) (A : Set Θ) (x : {x : Θ // x ∈ A}) : ℝ := ℓ x.1
/-- Pointwise evaluation of `restrictLoss`. -/
@[simp, grind =] theorem restrictLoss_apply {Θ : Type*} (ℓ : Θ → ℝ) (A : Set Θ)
    (x : {x : Θ // x ∈ A}) : restrictLoss ℓ A x = ℓ x.1 := rfl

/-- On any subset `A` with `0 < sSup (π '' A)`, `restrictPrior π A` is a possibility function on
`{x : Θ // x ∈ A}`. -/
theorem isPossibilityFunction_restrictPrior {Θ : Type*} {π : Θ → ℝ} (hπ : IsPossibilityFunction π)
    {A : Set Θ} (hA : 0 < sSup (π '' A)) : IsPossibilityFunction (restrictPrior π A) := by
  have hAne : (π '' A).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [h] at hA
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩⟩ := id hAne
  have hsub_nonempty : Nonempty {x : Θ // x ∈ A} := ⟨⟨x₀, hx₀⟩⟩
  have hAbdd : BddAbove (π '' A) := hπ.bddAbove.mono (Set.image_subset_range π A)
  have h0 : ∀ x : {x : Θ // x ∈ A}, 0 ≤ restrictPrior π A x := fun x ↦
    div_nonneg (hπ.nonneg x.1) hA.le
  have h1 : ∀ x : {x : Θ // x ∈ A}, restrictPrior π A x ≤ 1 := fun x ↦
    (div_le_one hA).mpr (le_csSup hAbdd (Set.mem_image_of_mem π x.2))
  have hbdd : BddAbove (Set.range (restrictPrior π A)) := ⟨1, by rintro _ ⟨x, rfl⟩; exact h1 x⟩
  refine ⟨h0, hbdd, le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h1 x))
    ?_⟩
  by_contra hlt; push Not at hlt
  have hsup_le : sSup (π '' A) ≤ sSup (Set.range (restrictPrior π A)) * sSup (π '' A) :=
    csSup_le hAne (by
      rintro _ ⟨x, hx, rfl⟩
      exact (div_le_iff₀ hA).mp
        (le_csSup hbdd (Set.mem_range_self (⟨x, hx⟩ : {x : Θ // x ∈ A}))))
  have hmul : sSup (Set.range (restrictPrior π A)) * sSup (π '' A) < sSup (π '' A) := by
    simpa using mul_lt_mul_of_pos_right hlt hA
  linarith

/-- Normalisability condition `0 < sup_{ϑ ∈ Θ} exp(-w * ℓ(ϑ)) * π(ϑ) < ∞` from Theorem 1. -/
def IsNormalisableGibbs {Θ : Type*} (π ℓ : Θ → ℝ) (w : ℝ) : Prop :=
  BddAbove (Set.range fun ϑ ↦ Real.exp (-w * ℓ ϑ) * π ϑ) ∧
    0 < sSup (Set.range fun ϑ ↦ Real.exp (-w * ℓ ϑ) * π ϑ)

/-- Every possibility function `π` and bounded-below loss `ℓ` satisfy `IsNormalisableGibbs π ℓ w`
for all `0 ≤ w`. -/
theorem isNormalisableGibbs_of_bddBelow {Θ : Type*} {π ℓ : Θ → ℝ}
    (hπ : IsPossibilityFunction π) (hℓ : BddBelow (Set.range ℓ)) {w : ℝ} (hw : 0 ≤ w) :
    IsNormalisableGibbs π ℓ w := by
  obtain ⟨m, hm⟩ := id hℓ
  have hLbdd : BddAbove (Set.range fun ϑ ↦ Real.exp (-w * ℓ ϑ)) := ⟨Real.exp (-w * m), by
    rintro _ ⟨ϑ, rfl⟩; apply Real.exp_le_exp.mpr; have hϑ : m ≤ ℓ ϑ := hm ⟨ϑ, rfl⟩; nlinarith⟩
  have hcomm : (fun ϑ ↦ Real.exp (-w * ℓ ϑ) * π ϑ) = fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ) := by
    ext ϑ; ring
  refine ⟨?_, ?_⟩
  · rw [hcomm]; exact bddAbove_mul_of_isPossibilityFunction hπ (fun _ ↦ Real.exp_nonneg _) hLbdd
  · rw [hcomm]; exact possibilisticConsistency_exp_neg_mul_pos hπ hℓ hw

/-- **Possibilistic coherence axioms A2.1–A2.5** (`Assumptions A2.1–A2.5`, Section 5) for a
polymorphic possibilistic updating rule `ψ` mapping a bounded-below loss `ℓ` and prior possibility
function `π` to a posterior possibility function `ψ ℓ π` with the same positive support
(with the sharp finite/unsaturated condition on A2.3 documented in
`README.md#formalization-notes`). -/
structure IsPossibilisticCoherent.{u}
    (ψ : ∀ {X : Type u}, (X → ℝ) → (X → ℝ) → (X → ℝ)) : Prop where
  /-- Posterior validity: `ψ ℓ π` is a possibility function whenever `π` is a possibility
  function and `ℓ` is bounded below. -/
  isPossibility : ∀ {X : Type u} {ℓ π : X → ℝ},
    BddBelow (Set.range ℓ) → IsPossibilityFunction π → IsPossibilityFunction (ψ ℓ π)
  /-- Support preservation: under a real-valued bounded-below loss, `0 < ψ ℓ π x ↔ 0 < π x`
  (Appendix E, lines 676 and 732). -/
  support_iff : ∀ {X : Type u} {ℓ π : X → ℝ},
    BddBelow (Set.range ℓ) → IsPossibilityFunction π → ∀ x : X, 0 < ψ ℓ π x ↔ 0 < π x
  /-- Relabeling invariance under bijections `X ≃ Y`. -/
  equiv_natural : ∀ {X Y : Type u} (e : X ≃ Y) (ℓ π : Y → ℝ) (x : X),
    ψ (ℓ ∘ e) (π ∘ e) x = ψ ℓ π (e x)
  /-- **A2.1 (Sequential coherence)**: `ψ ℓ' (ψ ℓ π) = ψ (ℓ + ℓ') π`. -/
  seq_coherence : ∀ {X : Type u} {ℓ ℓ' π : X → ℝ},
    BddBelow (Set.range ℓ) → BddBelow (Set.range ℓ') → IsPossibilityFunction π →
    ψ ℓ' (ψ ℓ π) = ψ (ℓ + ℓ') π
  /-- **A2.2 (Restriction compatibility / locality)**: for any subset `A` with `0 < sup_A π`,
  `ψ ℓ π θ / sup_A (ψ ℓ π) = ψ (ℓ|_A) (π_A) ⟨θ, hθ⟩`. -/
  restrict_compat : ∀ {X : Type u} {ℓ π : X → ℝ},
    BddBelow (Set.range ℓ) → IsPossibilityFunction π →
    ∀ (A : Set X), 0 < sSup (π '' A) → ∀ (x : {x : X // x ∈ A}),
    ψ ℓ π x.1 / sSup ((ψ ℓ π) '' A) = ψ (restrictLoss ℓ A) (restrictPrior π A) x
  /-- **A2.3 (Weak monotonicity in loss)**: if `0 < sup_A π`, `ℓ' θ ≤ ℓ θ` on `A`, and
  `ℓ θ = ℓ' θ` outside `A`, then `sup_A (ψ ℓ π) ≤ sup_A (ψ ℓ' π)`. -/
  loss_mono_le : ∀ {X : Type u} {ℓ ℓ' π : X → ℝ},
    BddBelow (Set.range ℓ) → BddBelow (Set.range ℓ') → IsPossibilityFunction π →
    ∀ (A : Set X), 0 < sSup (π '' A) →
      (∀ θ ∈ A, ℓ' θ ≤ ℓ θ) → (∀ θ ∉ A, ℓ θ = ℓ' θ) →
      sSup ((ψ ℓ π) '' A) ≤ sSup ((ψ ℓ' π) '' A)
  /-- **A2.3 (Strict monotonicity in loss on unsaturated finite sets)**: for finite `A` with
  `0 < sup_A π` and `sup_A (ψ ℓ π) < 1`, if `ℓ' θ < ℓ θ` on `A` and `ℓ θ = ℓ' θ` outside `A`,
  then `sup_A (ψ ℓ π) < sup_A (ψ ℓ' π)`. -/
  loss_mono_lt : ∀ {X : Type u} {ℓ ℓ' π : X → ℝ},
    BddBelow (Set.range ℓ) → BddBelow (Set.range ℓ') → IsPossibilityFunction π →
    ∀ (A : Set X), A.Finite → 0 < sSup (π '' A) → sSup ((ψ ℓ π) '' A) < 1 →
      (∀ θ ∈ A, ℓ' θ < ℓ θ) → (∀ θ ∉ A, ℓ θ = ℓ' θ) →
      sSup ((ψ ℓ π) '' A) < sSup ((ψ ℓ' π) '' A)
  /-- **A2.4 (Vacuous loss invariance)**: if `ℓ` is constant, then `ψ ℓ π = π`. -/
  const_loss : ∀ {X : Type u} {π : X → ℝ},
    IsPossibilityFunction π → ∀ c : ℝ, ψ (fun _ ↦ c) π = π
  /-- **A2.5 (Shift invariance)**: adding a constant `c` to `ℓ` leaves `ψ ℓ π` unchanged. -/
  shift_inv : ∀ {X : Type u} {ℓ π : X → ℝ},
    BddBelow (Set.range ℓ) → IsPossibilityFunction π → ∀ c : ℝ,
    ψ (fun θ ↦ ℓ θ + c) π = ψ ℓ π

private lemma sSup_image_const_mul {c : ℝ} {S : Set ℝ} (hc : 0 < c) (hSne : S.Nonempty)
    (hSbdd : BddAbove S) : sSup ((fun z ↦ c * z) '' S) = c * sSup S := by
  have hcbdd : BddAbove ((fun z ↦ c * z) '' S) := by
    obtain ⟨M, hM⟩ := hSbdd
    exact ⟨c * M, by rintro _ ⟨z, hz, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hz) hc.le⟩
  refine le_antisymm (csSup_le (hSne.image _) (by
    rintro _ ⟨z, hz, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup hSbdd hz) hc.le)) ?_
  have hle : sSup S ≤ c⁻¹ * sSup ((fun z ↦ c * z) '' S) := csSup_le hSne (by
    intro z hz; calc z = c⁻¹ * (c * z) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * sSup ((fun z ↦ c * z) '' S) :=
          mul_le_mul_of_nonneg_left (le_csSup hcbdd ⟨z, hz, rfl⟩) (inv_nonneg.mpr hc.le))
  calc c * sSup S ≤ c * (c⁻¹ * sSup ((fun z ↦ c * z) '' S)) := mul_le_mul_of_nonneg_left hle hc.le
    _ = sSup ((fun z ↦ c * z) '' S) := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- The sup-normalised Gibbs update `maxBayesUpdate π (fun θ ↦ exp (-w * ℓ θ))` satisfies all
possibilistic coherence axioms A2.1–A2.5 for every `w > 0`. -/
theorem isPossibilisticCoherent_maxBayesUpdate.{u} {w : ℝ} (hw : 0 < w) :
    IsPossibilisticCoherent.{u} (fun ℓ π ↦ maxBayesUpdate π (fun θ ↦ Real.exp (-w * ℓ θ))) where
  isPossibility hℓ hπ := isPossibilityFunction_maxBayesUpdate_exp_neg_mul hπ hℓ hw.le
  support_iff hℓ hπ x := by
    have hc := possibilisticConsistency_exp_neg_mul_pos hπ hℓ hw.le
    rw [maxBayesUpdate_eq_div_possibilisticConsistency, div_pos_iff_of_pos_right hc,
      mul_pos_iff_of_pos_right (Real.exp_pos _)]
  equiv_natural {X Y} e ℓ π x := by
    have hrange : (Set.range fun ϑ : X ↦ π (e ϑ) * Real.exp (-w * ℓ (e ϑ))) =
        Set.range fun ϑ : Y ↦ π ϑ * Real.exp (-w * ℓ ϑ) := by
      rw [show (fun ϑ : X ↦ π (e ϑ) * Real.exp (-w * ℓ (e ϑ))) =
            (fun ϑ : Y ↦ π ϑ * Real.exp (-w * ℓ ϑ)) ∘ e from rfl,
        Set.range_comp, e.surjective.range_eq, Set.image_univ]
    simp only [maxBayesUpdate_apply, Function.comp_apply, hrange]
  seq_coherence {X ℓ ℓ' π} hℓ hℓ' hπ := by
    have hc₁ := possibilisticConsistency_exp_neg_mul_pos hπ hℓ hw.le
    have hc₁_ne : sSup (Set.range fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) ≠ 0 := hc₁.ne'
    ext θ; simp only [maxBayesUpdate_apply, Pi.add_apply]
    have hnum : ((π θ * Real.exp (-w * ℓ θ)) /
          sSup (Set.range fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ))) * Real.exp (-w * ℓ' θ) =
        (sSup (Set.range fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)))⁻¹ *
          (π θ * Real.exp (-w * (ℓ θ + ℓ' θ))) := by
      rw [mul_add, Real.exp_add]; field_simp [hc₁_ne]
    have hden_eq : sSup (Set.range fun ϑ ↦ ((π ϑ * Real.exp (-w * ℓ ϑ)) /
          sSup (Set.range fun ϑ' ↦ π ϑ' * Real.exp (-w * ℓ ϑ'))) * Real.exp (-w * ℓ' ϑ)) =
        (sSup (Set.range fun ϑ' ↦ π ϑ' * Real.exp (-w * ℓ ϑ')))⁻¹ *
          sSup (Set.range fun ϑ ↦ π ϑ * Real.exp (-w * (ℓ ϑ + ℓ' ϑ))) := by
      have h1 : (fun ϑ ↦ ((π ϑ * Real.exp (-w * ℓ ϑ)) /
            sSup (Set.range fun ϑ' ↦ π ϑ' * Real.exp (-w * ℓ ϑ'))) * Real.exp (-w * ℓ' ϑ)) =
          fun ϑ ↦ π ϑ * ((sSup (Set.range fun ϑ' ↦ π ϑ' * Real.exp (-w * ℓ ϑ')))⁻¹ *
            Real.exp (-w * (ℓ ϑ + ℓ' ϑ))) := by
        ext ϑ; rw [mul_add, Real.exp_add]; field_simp [hc₁_ne]
      rw [h1]
      exact possibilisticConsistency_const_mul_right π
        (fun ϑ ↦ Real.exp (-w * (ℓ ϑ + ℓ' ϑ))) (inv_pos.mpr hc₁)
    rw [hnum, hden_eq, mul_div_mul_left _ _ (inv_ne_zero hc₁_ne)]
  restrict_compat {X ℓ π} hℓ hπ A hA x := by
    have hc := possibilisticConsistency_exp_neg_mul_pos hπ hℓ hw.le
    have hAne : (π '' A).Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [h] at hA
    obtain ⟨_, ⟨ϑ₀, hϑ₀, rfl⟩⟩ := hAne
    have hbdd_comm : BddAbove (Set.range fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) := by
      simpa only [mul_comm] using (isNormalisableGibbs_of_bddBelow hπ hℓ hw.le).1
    have hS_ne : ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) '' A).Nonempty := ⟨_, ϑ₀, hϑ₀, rfl⟩
    have hS_bdd : BddAbove ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) '' A) :=
      hbdd_comm.mono (Set.image_subset_range _ A)
    have hS_pos : 0 < sSup ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) '' A) := by
      have hposA : ∃ ϑ ∈ A, 0 < π ϑ := by
        by_contra h; push Not at h
        have : sSup (π '' A) ≤ 0 :=
          csSup_le ⟨_, ϑ₀, hϑ₀, rfl⟩ (by rintro _ ⟨ϑ, hϑ, rfl⟩; exact h ϑ hϑ)
        linarith
      obtain ⟨ϑ₁, hϑ₁, hπ₁⟩ := hposA
      exact (mul_pos hπ₁ (Real.exp_pos _)).trans_le (le_csSup hS_bdd ⟨ϑ₁, hϑ₁, rfl⟩)
    have hrangeA : (Set.range fun y : {y : X // y ∈ A} ↦
          restrictPrior π A y * Real.exp (-w * restrictLoss ℓ A y)) =
        (fun z ↦ (sSup (π '' A))⁻¹ * z) '' ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) '' A) := by
      ext r; constructor
      · rintro ⟨y, rfl⟩
        exact ⟨π y.1 * Real.exp (-w * ℓ y.1), ⟨y.1, y.2, rfl⟩, by
          simp only [restrictPrior_apply, restrictLoss_apply]; ring⟩
      · rintro ⟨_, ⟨ϑ, hϑ, rfl⟩, rfl⟩
        exact ⟨⟨ϑ, hϑ⟩, by simp only [restrictPrior_apply, restrictLoss_apply]; ring⟩
    have hpostA_eq : (fun θ ↦ maxBayesUpdate π (fun ϑ ↦ Real.exp (-w * ℓ ϑ)) θ) '' A =
        (fun z ↦ (possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ ϑ)))⁻¹ * z) ''
          ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) '' A) := by
      ext r
      simp only [Set.mem_image, maxBayesUpdate_eq_div_possibilisticConsistency, div_eq_inv_mul]
      constructor
      · rintro ⟨ϑ, hϑ, rfl⟩; exact ⟨_, ⟨ϑ, hϑ, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨ϑ, hϑ, rfl⟩, rfl⟩; exact ⟨ϑ, hϑ, rfl⟩
    rw [maxBayesUpdate_apply, maxBayesUpdate_apply, restrictPrior_apply, restrictLoss_apply,
      hrangeA, sSup_image_const_mul (inv_pos.mpr hA) hS_ne hS_bdd, hpostA_eq,
      sSup_image_const_mul (inv_pos.mpr hc) hS_ne hS_bdd]
    simp only [possibilisticConsistency_def]
    field_simp [hc.ne', hA.ne', hS_pos.ne']
    rw [mul_comm (sSup (Set.range _))]
    exact mul_div_mul_right _ _ (by simpa only [neg_mul, possibilisticConsistency_def] using hc.ne')
  loss_mono_le {X ℓ ℓ' π} hℓ hℓ' hπ A hA hle heq := by
    have hAne : (π '' A).Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [h] at hA
    obtain ⟨_, ⟨θ₀, hθ₀, rfl⟩⟩ := hAne
    have hc := possibilisticConsistency_exp_neg_mul_pos hπ hℓ hw.le
    have hc' := possibilisticConsistency_exp_neg_mul_pos hπ hℓ' hw.le
    have hbdd : BddAbove (Set.range fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) := by
      simpa only [mul_comm] using (isNormalisableGibbs_of_bddBelow hπ hℓ hw.le).1
    have hbdd' : BddAbove (Set.range fun ϑ ↦ π ϑ * Real.exp (-w * ℓ' ϑ)) := by
      simpa only [mul_comm] using (isNormalisableGibbs_of_bddBelow hπ hℓ' hw.le).1
    have hle_pt : ∀ ϑ : X, π ϑ * Real.exp (-w * ℓ ϑ) ≤ π ϑ * Real.exp (-w * ℓ' ϑ) := by
      intro ϑ; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hπ.nonneg ϑ)
      by_cases hϑ : ϑ ∈ A
      · have := hle ϑ hϑ; nlinarith
      · rw [heq ϑ hϑ]
    have hS_ne : ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) '' A).Nonempty := ⟨_, θ₀, hθ₀, rfl⟩
    have hS'_ne : ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ' ϑ)) '' A).Nonempty := ⟨_, θ₀, hθ₀, rfl⟩
    have hS_bdd : BddAbove ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) '' A) :=
      hbdd.mono (Set.image_subset_range _ A)
    have hS'_bdd : BddAbove ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ' ϑ)) '' A) :=
      hbdd'.mono (Set.image_subset_range _ A)
    have hSA_le : sSup ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) '' A) ≤
        sSup ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ' ϑ)) '' A) :=
      csSup_le hS_ne (by
        rintro _ ⟨ϑ, hϑ, rfl⟩; exact (hle_pt ϑ).trans (le_csSup hS'_bdd ⟨ϑ, hϑ, rfl⟩))
    have hc'_le_max : possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ' ϑ)) ≤
        max (possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ ϑ)))
          (sSup ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ' ϑ)) '' A)) := by
      refine csSup_le ⟨_, ⟨θ₀, rfl⟩⟩ ?_
      rintro _ ⟨ϑ, rfl⟩
      by_cases hϑ : ϑ ∈ A
      · exact (le_csSup hS'_bdd ⟨ϑ, hϑ, rfl⟩).trans (le_max_right _ _)
      · dsimp only; rw [← heq ϑ hϑ]
        exact (le_csSup hbdd (Set.mem_range_self ϑ)).trans (le_max_left _ _)
    have hc_le_c' : possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ ϑ)) ≤
        possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ' ϑ)) := by
      refine csSup_le ⟨_, ⟨θ₀, rfl⟩⟩ ?_
      rintro _ ⟨ϑ, rfl⟩; exact (hle_pt ϑ).trans (le_csSup hbdd' (Set.mem_range_self ϑ))
    have hpostA_eq : sSup ((fun θ ↦ maxBayesUpdate π (fun ϑ ↦ Real.exp (-w * ℓ ϑ)) θ) '' A) =
        (possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ ϑ)))⁻¹ *
          sSup ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) '' A) := by
      have him : ((fun θ ↦ maxBayesUpdate π (fun ϑ ↦ Real.exp (-w * ℓ ϑ)) θ) '' A) =
          (fun z ↦ (possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ ϑ)))⁻¹ * z) ''
            ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) '' A) := by
        ext r
        simp only [Set.mem_image, maxBayesUpdate_eq_div_possibilisticConsistency, div_eq_inv_mul]
        constructor
        · rintro ⟨ϑ, hϑ, rfl⟩; exact ⟨_, ⟨ϑ, hϑ, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨ϑ, hϑ, rfl⟩, rfl⟩; exact ⟨ϑ, hϑ, rfl⟩
      rw [him, sSup_image_const_mul (inv_pos.mpr hc) hS_ne hS_bdd]
    have hpost'A_eq : sSup ((fun θ ↦ maxBayesUpdate π (fun ϑ ↦ Real.exp (-w * ℓ' ϑ)) θ) '' A) =
        (possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ' ϑ)))⁻¹ *
          sSup ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ' ϑ)) '' A) := by
      have him : ((fun θ ↦ maxBayesUpdate π (fun ϑ ↦ Real.exp (-w * ℓ' ϑ)) θ) '' A) =
          (fun z ↦ (possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ' ϑ)))⁻¹ * z) ''
            ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ' ϑ)) '' A) := by
        ext r
        simp only [Set.mem_image, maxBayesUpdate_eq_div_possibilisticConsistency, div_eq_inv_mul]
        constructor
        · rintro ⟨ϑ, hϑ, rfl⟩; exact ⟨_, ⟨ϑ, hϑ, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨ϑ, hϑ, rfl⟩, rfl⟩; exact ⟨ϑ, hϑ, rfl⟩
      rw [him, sSup_image_const_mul (inv_pos.mpr hc') hS'_ne hS'_bdd]
    rw [hpostA_eq, hpost'A_eq]
    rcases le_max_iff.mp hc'_le_max with h_le_c | h_le_SA'
    · have hc_eq : possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ ϑ)) =
          possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ' ϑ)) := le_antisymm hc_le_c' h_le_c
      rw [← hc_eq]; exact mul_le_mul_of_nonneg_left hSA_le (inv_nonneg.mpr hc.le)
    · have hSA'_pos : 0 < sSup ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ' ϑ)) '' A) :=
        lt_of_lt_of_le (by
          have hposA : ∃ ϑ ∈ A, 0 < π ϑ := by
            by_contra h; push Not at h
            have : sSup (π '' A) ≤ 0 :=
              csSup_le ⟨_, θ₀, hθ₀, rfl⟩ (by rintro _ ⟨ϑ, hϑ, rfl⟩; exact h ϑ hϑ)
            linarith
          obtain ⟨ϑ₁, hϑ₁, hπ₁⟩ := hposA
          exact (mul_pos hπ₁ (Real.exp_pos _)).trans_le (le_csSup hS_bdd ⟨ϑ₁, hϑ₁, rfl⟩)) hSA_le
      have hc'_eq : possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ' ϑ)) =
          sSup ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ' ϑ)) '' A) :=
        le_antisymm h_le_SA' (csSup_le hS'_ne
          (by rintro _ ⟨ϑ, hϑ, rfl⟩; exact le_csSup hbdd' (Set.mem_range_self ϑ)))
      rw [hc'_eq, inv_mul_cancel₀ hSA'_pos.ne', ← div_eq_inv_mul, div_le_one hc]
      exact csSup_le hS_ne (by rintro _ ⟨ϑ, hϑ, rfl⟩; exact le_csSup hbdd (Set.mem_range_self ϑ))
  loss_mono_lt {X ℓ ℓ' π} hℓ hℓ' hπ A hAfin hA hunsat hlt heq := by
    have hAne : (π '' A).Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [h] at hA
    obtain ⟨_, ⟨θ₀, hθ₀, rfl⟩⟩ := hAne
    have hc := possibilisticConsistency_exp_neg_mul_pos hπ hℓ hw.le
    have hc' := possibilisticConsistency_exp_neg_mul_pos hπ hℓ' hw.le
    have hbdd : BddAbove (Set.range fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) := by
      simpa only [mul_comm] using (isNormalisableGibbs_of_bddBelow hπ hℓ hw.le).1
    have hbdd' : BddAbove (Set.range fun ϑ ↦ π ϑ * Real.exp (-w * ℓ' ϑ)) := by
      simpa only [mul_comm] using (isNormalisableGibbs_of_bddBelow hπ hℓ' hw.le).1
    have hle_pt : ∀ ϑ : X, π ϑ * Real.exp (-w * ℓ ϑ) ≤ π ϑ * Real.exp (-w * ℓ' ϑ) := by
      intro ϑ; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hπ.nonneg ϑ)
      by_cases hϑ : ϑ ∈ A
      · have := hlt ϑ hϑ; nlinarith
      · rw [heq ϑ hϑ]
    have hS_ne : ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) '' A).Nonempty := ⟨_, θ₀, hθ₀, rfl⟩
    have hS'_ne : ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ' ϑ)) '' A).Nonempty := ⟨_, θ₀, hθ₀, rfl⟩
    have hS_bdd : BddAbove ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) '' A) :=
      hbdd.mono (Set.image_subset_range _ A)
    have hS'_bdd : BddAbove ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ' ϑ)) '' A) :=
      hbdd'.mono (Set.image_subset_range _ A)
    have hSA_pos : 0 < sSup ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) '' A) := by
      have hposA : ∃ ϑ ∈ A, 0 < π ϑ := by
        by_contra h; push Not at h
        have : sSup (π '' A) ≤ 0 :=
          csSup_le ⟨_, θ₀, hθ₀, rfl⟩ (by rintro _ ⟨ϑ, hϑ, rfl⟩; exact h ϑ hϑ)
        linarith
      obtain ⟨ϑ₁, hϑ₁, hπ₁⟩ := hposA
      exact (mul_pos hπ₁ (Real.exp_pos _)).trans_le (le_csSup hS_bdd ⟨ϑ₁, hϑ₁, rfl⟩)
    let : Nonempty A := ⟨⟨θ₀, hθ₀⟩⟩
    obtain ⟨⟨θ_max, hθ_max_mem⟩, hmax_eq⟩ :=
      hAfin.exists_max (fun ϑ : A ↦ π ϑ.1 * Real.exp (-w * ℓ ϑ.1))
    have hS_eq_max : sSup ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) '' A) =
        π θ_max * Real.exp (-w * ℓ θ_max) :=
      le_antisymm (csSup_le hS_ne (by rintro _ ⟨ϑ, hϑ, rfl⟩; exact hmax_eq ⟨ϑ, hϑ⟩))
        (le_csSup hS_bdd ⟨θ_max, hθ_max_mem, rfl⟩)
    have hπ_max_pos : 0 < π θ_max := by
      by_contra hle; have h0 : π θ_max = 0 := le_antisymm (not_lt.mp hle) (hπ.nonneg θ_max)
      rw [hS_eq_max, h0, zero_mul] at hSA_pos; exact lt_irrefl 0 hSA_pos
    have hstrict_A : sSup ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) '' A) <
        sSup ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ' ϑ)) '' A) := by
      rw [hS_eq_max]
      refine lt_of_lt_of_le (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hπ_max_pos)
        (le_csSup hS'_bdd ⟨θ_max, hθ_max_mem, rfl⟩)
      have := hlt θ_max hθ_max_mem; nlinarith
    have hpostA_eq : sSup ((fun θ ↦ maxBayesUpdate π (fun ϑ ↦ Real.exp (-w * ℓ ϑ)) θ) '' A) =
        (possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ ϑ)))⁻¹ *
          sSup ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) '' A) := by
      have him : ((fun θ ↦ maxBayesUpdate π (fun ϑ ↦ Real.exp (-w * ℓ ϑ)) θ) '' A) =
          (fun z ↦ (possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ ϑ)))⁻¹ * z) ''
            ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ ϑ)) '' A) := by
        ext r
        simp only [Set.mem_image, maxBayesUpdate_eq_div_possibilisticConsistency, div_eq_inv_mul]
        constructor
        · rintro ⟨ϑ, hϑ, rfl⟩; exact ⟨_, ⟨ϑ, hϑ, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨ϑ, hϑ, rfl⟩, rfl⟩; exact ⟨ϑ, hϑ, rfl⟩
      rw [him, sSup_image_const_mul (inv_pos.mpr hc) hS_ne hS_bdd]
    have hpost'A_eq : sSup ((fun θ ↦ maxBayesUpdate π (fun ϑ ↦ Real.exp (-w * ℓ' ϑ)) θ) '' A) =
        (possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ' ϑ)))⁻¹ *
          sSup ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ' ϑ)) '' A) := by
      have him : ((fun θ ↦ maxBayesUpdate π (fun ϑ ↦ Real.exp (-w * ℓ' ϑ)) θ) '' A) =
          (fun z ↦ (possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ' ϑ)))⁻¹ * z) ''
            ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ' ϑ)) '' A) := by
        ext r
        simp only [Set.mem_image, maxBayesUpdate_eq_div_possibilisticConsistency, div_eq_inv_mul]
        constructor
        · rintro ⟨ϑ, hϑ, rfl⟩; exact ⟨_, ⟨ϑ, hϑ, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨ϑ, hϑ, rfl⟩, rfl⟩; exact ⟨ϑ, hϑ, rfl⟩
      rw [him, sSup_image_const_mul (inv_pos.mpr hc') hS'_ne hS'_bdd]
    have hc'_le_max : possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ' ϑ)) ≤
        max (possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ ϑ)))
          (sSup ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ' ϑ)) '' A)) := by
      refine csSup_le ⟨_, ⟨θ₀, rfl⟩⟩ ?_
      rintro _ ⟨ϑ, rfl⟩
      by_cases hϑ : ϑ ∈ A
      · exact (le_csSup hS'_bdd ⟨ϑ, hϑ, rfl⟩).trans (le_max_right _ _)
      · dsimp only; rw [← heq ϑ hϑ]
        exact (le_csSup hbdd (Set.mem_range_self ϑ)).trans (le_max_left _ _)
    have hc_le_c' : possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ ϑ)) ≤
        possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ' ϑ)) := by
      refine csSup_le ⟨_, ⟨θ₀, rfl⟩⟩ ?_
      rintro _ ⟨ϑ, rfl⟩; exact (hle_pt ϑ).trans (le_csSup hbdd' (Set.mem_range_self ϑ))
    rw [hpostA_eq] at hunsat
    rw [hpostA_eq, hpost'A_eq]
    rcases le_max_iff.mp hc'_le_max with h_le_c | h_le_SA'
    · have hc_eq : possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ ϑ)) =
          possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ' ϑ)) := le_antisymm hc_le_c' h_le_c
      rw [← hc_eq]; exact mul_lt_mul_of_pos_left hstrict_A (inv_pos.mpr hc)
    · have hSA'_pos : 0 < sSup ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ' ϑ)) '' A) :=
        hSA_pos.trans hstrict_A
      have hc'_eq : possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ' ϑ)) =
          sSup ((fun ϑ ↦ π ϑ * Real.exp (-w * ℓ' ϑ)) '' A) :=
        le_antisymm h_le_SA' (csSup_le hS'_ne
          (by rintro _ ⟨ϑ, hϑ, rfl⟩; exact le_csSup hbdd' (Set.mem_range_self ϑ)))
      rw [hc'_eq, inv_mul_cancel₀ hSA'_pos.ne']; exact hunsat
  const_loss {X π} hπ c := by
    ext θ; rw [maxBayesUpdate_apply]; dsimp only
    have h1 : (fun _ : X ↦ Real.exp (-w * c)) = fun _ ↦ Real.exp (-w * c) * 1 := by ext _; ring
    rw [← possibilisticConsistency_def, h1,
      possibilisticConsistency_const_mul_right π (fun _ ↦ (1 : ℝ)) (Real.exp_pos (-w * c)),
      show possibilisticConsistency π (fun _ ↦ (1 : ℝ)) = sSup (Set.range π) by simp,
      hπ.sSup_eq_one, mul_one, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  shift_inv {X ℓ π} hℓ hπ c := by
    ext θ; rw [maxBayesUpdate_apply, maxBayesUpdate_apply]; dsimp only
    have hfun : (fun ϑ ↦ Real.exp (-w * (ℓ ϑ + c))) =
        fun ϑ ↦ Real.exp (-w * c) * Real.exp (-w * ℓ ϑ) := by
      ext ϑ; rw [mul_add, Real.exp_add]; ring
    rw [← possibilisticConsistency_def, ← possibilisticConsistency_def, hfun,
      possibilisticConsistency_const_mul_right π
        (fun ϑ ↦ Real.exp (-w * ℓ ϑ)) (Real.exp_pos (-w * c)),
      congrFun hfun θ, ← mul_assoc, mul_comm (π θ), mul_assoc,
      mul_div_mul_left _ _ (Real.exp_pos _).ne']

end CoherenceDefinitions

/-! ### 2. Lemmas 1–5 (pairwise odds, binary recovery, triple multiplicativity, exponential form) -/

section DerivationLemmas

/-- **Lemma 1 (`lem:pairwise-restrict`)**: under Assumption A2.2, for any `a ≠ b` in `Θ` with
`0 < π a` and `0 < π b`, the posterior odds ratio on `Θ` equals the posterior odds ratio in the
restricted two-point problem `{a, b}`. -/
theorem pairwise_restrict_ratio.{u}
    {ψ : ∀ {X : Type u}, (X → ℝ) → (X → ℝ) → (X → ℝ)}
    (hψ : IsPossibilisticCoherent.{u} ψ) {Θ : Type u} {ℓ π : Θ → ℝ}
    (hℓ : BddBelow (Set.range ℓ)) (hπ : IsPossibilityFunction π)
    {a b : Θ} (hπa : 0 < π a) (hπb : 0 < π b) :
    ψ ℓ π a / ψ ℓ π b =
      ψ (restrictLoss ℓ ({a, b} : Set Θ)) (restrictPrior π ({a, b} : Set Θ)) ⟨a, Or.inl rfl⟩ /
        ψ (restrictLoss ℓ ({a, b} : Set Θ)) (restrictPrior π ({a, b} : Set Θ)) ⟨b, Or.inr rfl⟩ := by
  let A : Set Θ := {a, b}
  have hAbdd : BddAbove (π '' A) := hπ.bddAbove.mono (Set.image_subset_range π A)
  have hApos : 0 < sSup (π '' A) := hπa.trans_le (le_csSup hAbdd ⟨a, Or.inl rfl, rfl⟩)
  have hres_prior := isPossibilityFunction_restrictPrior hπ hApos
  have hres_loss : BddBelow (Set.range (restrictLoss ℓ A)) :=
    hℓ.mono (by rintro _ ⟨x, rfl⟩; exact ⟨x.1, rfl⟩)
  have hψb_res : 0 < ψ (restrictLoss ℓ A) (restrictPrior π A) ⟨b, Or.inr rfl⟩ :=
    (hψ.support_iff hres_loss hres_prior ⟨b, Or.inr rfl⟩).mpr (div_pos hπb hApos)
  have ha := hψ.restrict_compat hℓ hπ A hApos ⟨a, Or.inl rfl⟩
  have hb := hψ.restrict_compat hℓ hπ A hApos ⟨b, Or.inr rfl⟩
  have hsup_ne : sSup ((ψ ℓ π) '' A) ≠ 0 := by
    intro h0; rw [h0, div_zero] at hb; linarith
  rw [← ha, ← hb, div_div_div_cancel_right₀ hsup_ne]

/-- **Lemma 2 (`lem:binary-odds`)**: on `Fin 2`, a possibility function `f` with `0 < f 0`,
`0 < f 1`, and odds ratio `t = f 0 / f 1` satisfies `f 0 = min t 1` and `f 1 = min t⁻¹ 1`. -/
theorem binary_odds_recovery {f : Fin 2 → ℝ} (hf : IsPossibilityFunction f)
    (hf0 : 0 < f 0) (hf1 : 0 < f 1) :
    f 0 = min (f 0 / f 1) 1 ∧ f 1 = min ((f 0 / f 1)⁻¹) 1 := by
  have hsup : max (f 0) (f 1) = 1 := by
    have hrange : Set.range f = {f 0, f 1} := by
      ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [← hf.sSup_eq_one, hrange, csSup_pair]
  set t := f 0 / f 1
  have ht_pos : 0 < t := div_pos hf0 hf1
  rcases le_total 1 t with ht | ht
  · have hle : f 1 ≤ f 0 := (one_le_div hf1).mp ht
    have hf0_eq : f 0 = 1 := by rwa [max_eq_left hle] at hsup
    have hf1_eq : f 1 = t⁻¹ := by simp [t, hf0_eq]
    refine ⟨?_, ?_⟩
    · rw [hf0_eq, min_eq_right ht]
    · rw [hf1_eq, min_eq_left (inv_le_one_of_one_le₀ ht)]
  · have hle : f 0 ≤ f 1 := (div_le_one hf1).mp ht
    have hf1_one : f 1 = 1 := by rwa [max_eq_right hle] at hsup
    have hf0_eq : f 0 = t := by simp [t, hf1_one]
    refine ⟨?_, ?_⟩
    · rw [hf0_eq, min_eq_left ht]
    · rw [hf1_one, min_eq_right ((one_le_inv₀ ht_pos).mpr ht)]

/-- Canonical binary possibility function on `ULift.{u} (Fin 2)` with odds ratio `t > 0`. -/
noncomputable def twoPointPrior.{u} (t : ℝ) (x : ULift.{u} (Fin 2)) : ℝ :=
  if x.down = 0 then min t 1 else min t⁻¹ 1

private lemma isPossibilityFunction_twoPointPrior.{u} {t : ℝ} (ht : 0 < t) :
    IsPossibilityFunction (twoPointPrior.{u} t) := by
  have h0 : ∀ x : ULift.{u} (Fin 2), 0 ≤ twoPointPrior.{u} t x := by
    intro ⟨i⟩; fin_cases i <;> simp [twoPointPrior, ht.le, inv_nonneg.mpr ht.le]
  have h1 : ∀ x : ULift.{u} (Fin 2), twoPointPrior.{u} t x ≤ 1 := by
    intro ⟨i⟩; fin_cases i <;> simp [twoPointPrior]
  rcases le_total 1 t with ht1 | ht1
  · exact IsPossibilityFunction.of_exists_eq_one h0 h1
      ⟨⟨0⟩, by simp [twoPointPrior, min_eq_right ht1]⟩
  · exact IsPossibilityFunction.of_exists_eq_one h0 h1
      ⟨⟨1⟩, by simp [twoPointPrior, min_eq_right ((one_le_inv₀ ht).mpr ht1)]⟩

private lemma twoPointPrior_pos.{u} {t : ℝ} (ht : 0 < t) (x : ULift.{u} (Fin 2)) :
    0 < twoPointPrior.{u} t x := by
  rcases x with ⟨i⟩; fin_cases i <;> simp [twoPointPrior, ht, inv_pos.mpr ht]

private lemma twoPointPrior_ratio.{u} {t : ℝ} (ht : 0 < t) :
    twoPointPrior.{u} t ⟨0⟩ / twoPointPrior.{u} t ⟨1⟩ = t := by
  simp only [twoPointPrior, ↓reduceIte, one_ne_zero]
  rcases le_total 1 t with ht1 | ht1
  · rw [min_eq_right ht1, min_eq_left (inv_le_one_of_one_le₀ ht1), div_inv_eq_mul, one_mul]
  · rw [min_eq_left ht1, min_eq_right ((one_le_inv₀ ht).mpr ht1), div_one]

private lemma eq_twoPointPrior_of_ratio.{u} {π : ULift.{u} (Fin 2) → ℝ}
    (hπ : IsPossibilityFunction π) (hπ0 : 0 < π ⟨0⟩) (hπ1 : 0 < π ⟨1⟩) :
    π = twoPointPrior.{u} (π ⟨0⟩ / π ⟨1⟩) := by
  let f : Fin 2 → ℝ := fun i ↦ π ⟨i⟩
  have hf : IsPossibilityFunction f := ⟨fun i ↦ hπ.nonneg ⟨i⟩,
    ⟨1, by rintro _ ⟨i, rfl⟩; exact hπ.le_one ⟨i⟩⟩, by
    have hr : Set.range f = Set.range π := by
      ext x; simp only [Set.mem_range, f]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i⟩, hi⟩, fun ⟨⟨i⟩, hi⟩ ↦ ⟨i, hi⟩⟩
    rw [hr, hπ.sSup_eq_one]⟩
  obtain ⟨h0, h1⟩ := binary_odds_recovery hf hπ0 hπ1
  ext ⟨i⟩; fin_cases i
  · simpa [f, twoPointPrior] using h0
  · simpa [f, twoPointPrior] using h1

/-- Canonical binary loss on `ULift.{u} (Fin 2)` with loss difference `Δ = ℓ ⟨0⟩ - ℓ ⟨1⟩`. -/
def twoPointLoss.{u} (Δ : ℝ) (x : ULift.{u} (Fin 2)) : ℝ :=
  if x.down = 0 then Δ else 0

private lemma bddBelow_range_twoPointLoss.{u} (Δ : ℝ) :
    BddBelow (Set.range (twoPointLoss.{u} Δ)) :=
  ⟨min Δ 0, by
    rintro _ ⟨⟨i⟩, rfl⟩
    fin_cases i
    · exact min_le_left Δ 0
    · exact min_le_right Δ 0⟩

/-- Binary posterior odds map `Φ(Δ, t)` induced by a coherent updating rule `ψ` (Lemma 3,
`\label{lem:phi-exists}`). -/
noncomputable def binaryOddsMap.{u}
    (ψ : ∀ {X : Type u}, (X → ℝ) → (X → ℝ) → (X → ℝ)) (Δ t : ℝ) : ℝ :=
  ψ (twoPointLoss.{u} Δ) (twoPointPrior.{u} t) ⟨0⟩ /
    ψ (twoPointLoss.{u} Δ) (twoPointPrior.{u} t) ⟨1⟩

private noncomputable def pairEquiv.{u} {Θ : Type u} {a b : Θ} (hab : a ≠ b) :
    ULift.{u} (Fin 2) ≃ {x : Θ // x ∈ ({a, b} : Set Θ)} where
  toFun x := if x.down = 0 then ⟨a, Or.inl rfl⟩ else ⟨b, Or.inr rfl⟩
  invFun x := by classical exact if x.1 = a then ⟨0⟩ else ⟨1⟩
  left_inv := by
    intro ⟨i⟩; fin_cases i
    · simp
    · simp [hab.symm]
  right_inv := by
    rintro ⟨x, hx | hx⟩
    · subst hx; simp
    · subst hx; simp [hab.symm]

private lemma binary_ratio_eq_binaryOddsMap.{u}
    {ψ : ∀ {X : Type u}, (X → ℝ) → (X → ℝ) → (X → ℝ)}
    (hψ : IsPossibilisticCoherent.{u} ψ) {ℓ π : ULift.{u} (Fin 2) → ℝ}
    (hπ : IsPossibilityFunction π) (hπ0 : 0 < π ⟨0⟩) (hπ1 : 0 < π ⟨1⟩) :
    ψ ℓ π ⟨0⟩ / ψ ℓ π ⟨1⟩ = binaryOddsMap.{u} ψ (ℓ ⟨0⟩ - ℓ ⟨1⟩) (π ⟨0⟩ / π ⟨1⟩) := by
  have hℓ : BddBelow (Set.range ℓ) := ⟨min (ℓ ⟨0⟩) (ℓ ⟨1⟩), by
    rintro _ ⟨⟨i⟩, rfl⟩; fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _⟩
  have hshift : (fun x : ULift.{u} (Fin 2) ↦ ℓ x + (-ℓ ⟨1⟩)) =
      twoPointLoss.{u} (ℓ ⟨0⟩ - ℓ ⟨1⟩) := by
    ext ⟨i⟩; fin_cases i <;> simp [twoPointLoss, sub_eq_add_neg]
  have hℓ_eq : ψ ℓ π = ψ (twoPointLoss.{u} (ℓ ⟨0⟩ - ℓ ⟨1⟩)) π := by
    rw [← hshift, hψ.shift_inv hℓ hπ (-ℓ ⟨1⟩)]
  rw [hℓ_eq]
  conv_lhs => rw [eq_twoPointPrior_of_ratio hπ hπ0 hπ1]
  rfl

/-- **Lemma 3 (`lem:phi-exists`)**: for every coherent updating rule `ψ`, `binaryOddsMap ψ`
represents all pairwise posterior ratios on distinct positive-prior points, is strictly positive,
satisfies `Φ(0, t) = t`, `Φ(Δ₂, Φ(Δ₁, t)) = Φ(Δ₁ + Δ₂, t)`, and is antitone in `Δ` (strictly
decreasing whenever `Φ(Δ₂, t) < 1`). -/
theorem binaryOddsMap_spec.{u}
    {ψ : ∀ {X : Type u}, (X → ℝ) → (X → ℝ) → (X → ℝ)}
    (hψ : IsPossibilisticCoherent.{u} ψ) :
    (∀ {Θ : Type u} {ℓ π : Θ → ℝ}, BddBelow (Set.range ℓ) → IsPossibilityFunction π →
      ∀ {a b : Θ}, a ≠ b → 0 < π a → 0 < π b →
        ψ ℓ π a / ψ ℓ π b = binaryOddsMap.{u} ψ (ℓ a - ℓ b) (π a / π b)) ∧
    (∀ Δ t : ℝ, 0 < t → 0 < binaryOddsMap.{u} ψ Δ t) ∧
    (∀ t : ℝ, 0 < t → binaryOddsMap.{u} ψ 0 t = t) ∧
    (∀ Δ₁ Δ₂ t : ℝ, 0 < t →
      binaryOddsMap.{u} ψ Δ₂ (binaryOddsMap.{u} ψ Δ₁ t) = binaryOddsMap.{u} ψ (Δ₁ + Δ₂) t) ∧
    (∀ Δ₁ Δ₂ t : ℝ, 0 < t → Δ₁ ≤ Δ₂ → binaryOddsMap.{u} ψ Δ₂ t ≤ binaryOddsMap.{u} ψ Δ₁ t) ∧
    (∀ Δ₁ Δ₂ t : ℝ, 0 < t → Δ₁ < Δ₂ → binaryOddsMap.{u} ψ Δ₂ t < 1 →
      binaryOddsMap.{u} ψ Δ₂ t < binaryOddsMap.{u} ψ Δ₁ t) := by
  have hpos_map : ∀ Δ t : ℝ, 0 < t → 0 < binaryOddsMap.{u} ψ Δ t := fun Δ t ht ↦ by
    have hπ := isPossibilityFunction_twoPointPrior.{u} ht
    have hℓ : BddBelow (Set.range (twoPointLoss.{u} Δ)) := bddBelow_range_twoPointLoss Δ
    exact div_pos ((hψ.support_iff hℓ hπ ⟨0⟩).mpr (twoPointPrior_pos ht ⟨0⟩))
      ((hψ.support_iff hℓ hπ ⟨1⟩).mpr (twoPointPrior_pos ht ⟨1⟩))
  refine ⟨?_, hpos_map, ?_, ?_, ?_, ?_⟩
  · intro Θ ℓ π hℓ hπ a b hab hπa hπb
    rw [pairwise_restrict_ratio hψ hℓ hπ hπa hπb]
    let e := pairEquiv.{u} hab
    have hAbdd : BddAbove (π '' ({a, b} : Set Θ)) :=
      hπ.bddAbove.mono (Set.image_subset_range π _)
    have hApos : 0 < sSup (π '' ({a, b} : Set Θ)) :=
      hπa.trans_le (le_csSup hAbdd ⟨a, Or.inl rfl, rfl⟩)
    have hres_prior := isPossibilityFunction_restrictPrior hπ hApos
    have hcomp_prior : IsPossibilityFunction (restrictPrior π ({a, b} : Set Θ) ∘ e) :=
      ⟨fun x ↦ hres_prior.nonneg (e x), ⟨1, by rintro _ ⟨x, rfl⟩; exact hres_prior.le_one (e x)⟩, by
        rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, hres_prior.sSup_eq_one]⟩
    have h0_nat : ψ (restrictLoss ℓ ({a, b} : Set Θ)) (restrictPrior π ({a, b} : Set Θ))
          ⟨a, Or.inl rfl⟩ =
        ψ (restrictLoss ℓ ({a, b} : Set Θ) ∘ e) (restrictPrior π ({a, b} : Set Θ) ∘ e) ⟨0⟩ := by
      simpa [e, pairEquiv] using (hψ.equiv_natural e _ _ ⟨0⟩).symm
    have h1_nat : ψ (restrictLoss ℓ ({a, b} : Set Θ)) (restrictPrior π ({a, b} : Set Θ))
          ⟨b, Or.inr rfl⟩ =
        ψ (restrictLoss ℓ ({a, b} : Set Θ) ∘ e) (restrictPrior π ({a, b} : Set Θ) ∘ e) ⟨1⟩ := by
      simpa [e, pairEquiv] using (hψ.equiv_natural e _ _ ⟨1⟩).symm
    have hcomp0 : 0 < (restrictPrior π ({a, b} : Set Θ) ∘ e) ⟨0⟩ := by
      simp only [Function.comp_apply, e, pairEquiv, restrictPrior_apply]
      exact div_pos hπa hApos
    have hcomp1 : 0 < (restrictPrior π ({a, b} : Set Θ) ∘ e) ⟨1⟩ := by
      simp only [Function.comp_apply, e, pairEquiv, restrictPrior_apply]
      exact div_pos hπb hApos
    rw [h0_nat, h1_nat, binary_ratio_eq_binaryOddsMap hψ hcomp_prior hcomp0 hcomp1]
    have hdiff : (restrictLoss ℓ ({a, b} : Set Θ) ∘ e) ⟨0⟩ -
        (restrictLoss ℓ ({a, b} : Set Θ) ∘ e) ⟨1⟩ = ℓ a - ℓ b := by simp [e, pairEquiv]
    have he0 : (pairEquiv.{u} hab ⟨0⟩).1 = a := rfl
    have he1 : (pairEquiv.{u} hab ⟨1⟩).1 = b := by simp [pairEquiv]
    have hrat : (restrictPrior π ({a, b} : Set Θ) ∘ e) ⟨0⟩ /
        (restrictPrior π ({a, b} : Set Θ) ∘ e) ⟨1⟩ = π a / π b := by
      simp only [Function.comp_apply, e, restrictPrior_apply, he0, he1]
      exact div_div_div_cancel_right₀ hApos.ne' (π a) (π b)
    rw [hdiff, hrat]
  · intro t ht
    have h0 : twoPointLoss.{u} 0 = fun _ : ULift.{u} (Fin 2) ↦ 0 := by
      ext ⟨i⟩; fin_cases i <;> simp [twoPointLoss]
    rw [binaryOddsMap, h0, hψ.const_loss (isPossibilityFunction_twoPointPrior ht) 0,
      twoPointPrior_ratio ht]
  · intro Δ₁ Δ₂ t ht
    have hπ := isPossibilityFunction_twoPointPrior.{u} ht
    have hℓ₁ : BddBelow (Set.range (twoPointLoss.{u} Δ₁)) := bddBelow_range_twoPointLoss Δ₁
    have hℓ₂ : BddBelow (Set.range (twoPointLoss.{u} Δ₂)) := bddBelow_range_twoPointLoss Δ₂
    have hpost₁ := hψ.isPossibility hℓ₁ hπ
    have hpost₁_0 : 0 < ψ (twoPointLoss.{u} Δ₁) (twoPointPrior.{u} t) ⟨0⟩ :=
      (hψ.support_iff hℓ₁ hπ ⟨0⟩).mpr (twoPointPrior_pos ht ⟨0⟩)
    have hpost₁_1 : 0 < ψ (twoPointLoss.{u} Δ₁) (twoPointPrior.{u} t) ⟨1⟩ :=
      (hψ.support_iff hℓ₁ hπ ⟨1⟩).mpr (twoPointPrior_pos ht ⟨1⟩)
    have hsum : twoPointLoss.{u} Δ₁ + twoPointLoss.{u} Δ₂ = twoPointLoss.{u} (Δ₁ + Δ₂) := by
      ext ⟨i⟩; fin_cases i <;> simp [twoPointLoss]
    simp only [binaryOddsMap]
    rw [← eq_twoPointPrior_of_ratio hpost₁ hpost₁_0 hpost₁_1,
      hψ.seq_coherence hℓ₁ hℓ₂ hπ, hsum]
  · intro Δ₁ Δ₂ t ht hle
    have hπ := isPossibilityFunction_twoPointPrior.{u} ht
    have hℓ₁ : BddBelow (Set.range (twoPointLoss.{u} Δ₁)) := bddBelow_range_twoPointLoss Δ₁
    have hℓ₂ : BddBelow (Set.range (twoPointLoss.{u} Δ₂)) := bddBelow_range_twoPointLoss Δ₂
    have hpost₁ := hψ.isPossibility hℓ₁ hπ
    have hpost₂ := hψ.isPossibility hℓ₂ hπ
    let A0 : Set (ULift.{u} (Fin 2)) := {⟨0⟩}
    have hA0_pos : 0 < sSup ((twoPointPrior.{u} t) '' A0) := by
      have : (twoPointPrior.{u} t) '' A0 = {twoPointPrior.{u} t ⟨0⟩} := Set.image_singleton
      rw [this, csSup_singleton]; exact twoPointPrior_pos ht ⟨0⟩
    have h0_le : ψ (twoPointLoss.{u} Δ₂) (twoPointPrior.{u} t) ⟨0⟩ ≤
        ψ (twoPointLoss.{u} Δ₁) (twoPointPrior.{u} t) ⟨0⟩ := by
      have hm := hψ.loss_mono_le hℓ₂ hℓ₁ hπ A0 hA0_pos
        (by
          rintro ⟨i⟩ hi
          have hi0 : i = 0 := congrArg ULift.down (Set.mem_singleton_iff.mp hi)
          subst hi0; simpa [twoPointLoss] using hle)
        (by
          rintro ⟨i⟩ hi; fin_cases i
          · exact absurd rfl hi
          · simp [twoPointLoss])
      have im2 : (ψ (twoPointLoss.{u} Δ₂) (twoPointPrior.{u} t)) '' A0 =
          {ψ (twoPointLoss.{u} Δ₂) (twoPointPrior.{u} t) ⟨0⟩} := Set.image_singleton
      have im1 : (ψ (twoPointLoss.{u} Δ₁) (twoPointPrior.{u} t)) '' A0 =
          {ψ (twoPointLoss.{u} Δ₁) (twoPointPrior.{u} t) ⟨0⟩} := Set.image_singleton
      rw [im2, im1, csSup_singleton, csSup_singleton] at hm; exact hm
    let B1 : Set (ULift.{u} (Fin 2)) := {⟨1⟩}
    have hB1_pos : 0 < sSup ((twoPointPrior.{u} t) '' B1) := by
      have : (twoPointPrior.{u} t) '' B1 = {twoPointPrior.{u} t ⟨1⟩} := Set.image_singleton
      rw [this, csSup_singleton]; exact twoPointPrior_pos ht ⟨1⟩
    let ℓ₁' : ULift.{u} (Fin 2) → ℝ := fun x ↦ twoPointLoss.{u} Δ₁ x + (Δ₂ - Δ₁)
    have hℓ₁' : BddBelow (Set.range ℓ₁') := ⟨min Δ₁ 0 + (Δ₂ - Δ₁), by
      rintro _ ⟨⟨i⟩, rfl⟩; fin_cases i
      · exact add_le_add_left (min_le_left Δ₁ 0) _
      · exact add_le_add_left (min_le_right Δ₁ 0) _⟩
    have h1_le : ψ (twoPointLoss.{u} Δ₁) (twoPointPrior.{u} t) ⟨1⟩ ≤
        ψ (twoPointLoss.{u} Δ₂) (twoPointPrior.{u} t) ⟨1⟩ := by
      rw [← hψ.shift_inv hℓ₁ hπ (Δ₂ - Δ₁)]
      have hm := hψ.loss_mono_le hℓ₁' hℓ₂ hπ B1 hB1_pos
        (by
          rintro ⟨i⟩ hi
          have hi1 : i = 1 := congrArg ULift.down (Set.mem_singleton_iff.mp hi)
          subst hi1; simp only [ℓ₁', twoPointLoss, one_ne_zero, ↓reduceIte, zero_add]; linarith)
        (by
          rintro ⟨i⟩ hi; fin_cases i
          · simp [ℓ₁', twoPointLoss]
          · exact absurd rfl hi)
      have im1 : (ψ ℓ₁' (twoPointPrior.{u} t)) '' B1 =
          {ψ ℓ₁' (twoPointPrior.{u} t) ⟨1⟩} := Set.image_singleton
      have im2 : (ψ (twoPointLoss.{u} Δ₂) (twoPointPrior.{u} t)) '' B1 =
          {ψ (twoPointLoss.{u} Δ₂) (twoPointPrior.{u} t) ⟨1⟩} := Set.image_singleton
      rw [im1, im2, csSup_singleton, csSup_singleton] at hm; exact hm
    have hden₂ : 0 < ψ (twoPointLoss.{u} Δ₂) (twoPointPrior.{u} t) ⟨1⟩ :=
      (hψ.support_iff hℓ₂ hπ ⟨1⟩).mpr (twoPointPrior_pos ht ⟨1⟩)
    have hden₁ : 0 < ψ (twoPointLoss.{u} Δ₁) (twoPointPrior.{u} t) ⟨1⟩ :=
      (hψ.support_iff hℓ₁ hπ ⟨1⟩).mpr (twoPointPrior_pos ht ⟨1⟩)
    exact div_le_div₀ (hpost₁.nonneg ⟨0⟩) h0_le hden₁ h1_le
  · intro Δ₁ Δ₂ t ht hlt hunsat
    have hπ := isPossibilityFunction_twoPointPrior.{u} ht
    have hℓ₁ : BddBelow (Set.range (twoPointLoss.{u} Δ₁)) := bddBelow_range_twoPointLoss Δ₁
    have hℓ₂ : BddBelow (Set.range (twoPointLoss.{u} Δ₂)) := bddBelow_range_twoPointLoss Δ₂
    have hpost₁ := hψ.isPossibility hℓ₁ hπ
    have hpost₂ := hψ.isPossibility hℓ₂ hπ
    have hden₂ : 0 < ψ (twoPointLoss.{u} Δ₂) (twoPointPrior.{u} t) ⟨1⟩ :=
      (hψ.support_iff hℓ₂ hπ ⟨1⟩).mpr (twoPointPrior_pos ht ⟨1⟩)
    have hden₁ : 0 < ψ (twoPointLoss.{u} Δ₁) (twoPointPrior.{u} t) ⟨1⟩ :=
      (hψ.support_iff hℓ₁ hπ ⟨1⟩).mpr (twoPointPrior_pos ht ⟨1⟩)
    have h0_lt_1 : ψ (twoPointLoss.{u} Δ₂) (twoPointPrior.{u} t) ⟨0⟩ < 1 :=
      ((div_lt_one hden₂).mp hunsat).trans_le (hpost₂.le_one ⟨1⟩)
    let A0 : Set (ULift.{u} (Fin 2)) := {⟨0⟩}
    have hA0_pos : 0 < sSup ((twoPointPrior.{u} t) '' A0) := by
      have : (twoPointPrior.{u} t) '' A0 = {twoPointPrior.{u} t ⟨0⟩} := Set.image_singleton
      rw [this, csSup_singleton]; exact twoPointPrior_pos ht ⟨0⟩
    have him2 : (ψ (twoPointLoss.{u} Δ₂) (twoPointPrior.{u} t)) '' A0 =
        {ψ (twoPointLoss.{u} Δ₂) (twoPointPrior.{u} t) ⟨0⟩} := Set.image_singleton
    have him1 : (ψ (twoPointLoss.{u} Δ₁) (twoPointPrior.{u} t)) '' A0 =
        {ψ (twoPointLoss.{u} Δ₁) (twoPointPrior.{u} t) ⟨0⟩} := Set.image_singleton
    have h0_lt : ψ (twoPointLoss.{u} Δ₂) (twoPointPrior.{u} t) ⟨0⟩ <
        ψ (twoPointLoss.{u} Δ₁) (twoPointPrior.{u} t) ⟨0⟩ := by
      have hm := hψ.loss_mono_lt hℓ₂ hℓ₁ hπ A0 (Set.finite_singleton _) hA0_pos
        (by rw [him2, csSup_singleton]; exact h0_lt_1)
        (by
          rintro ⟨i⟩ hi
          have hi0 : i = 0 := congrArg ULift.down (Set.mem_singleton_iff.mp hi)
          subst hi0; simpa [twoPointLoss] using hlt)
        (by
          rintro ⟨i⟩ hi; fin_cases i
          · exact absurd rfl hi
          · simp [twoPointLoss])
      rw [him2, him1, csSup_singleton, csSup_singleton] at hm; exact hm
    let B1 : Set (ULift.{u} (Fin 2)) := {⟨1⟩}
    have hB1_pos : 0 < sSup ((twoPointPrior.{u} t) '' B1) := by
      have : (twoPointPrior.{u} t) '' B1 = {twoPointPrior.{u} t ⟨1⟩} := Set.image_singleton
      rw [this, csSup_singleton]; exact twoPointPrior_pos ht ⟨1⟩
    let ℓ₁' : ULift.{u} (Fin 2) → ℝ := fun x ↦ twoPointLoss.{u} Δ₁ x + (Δ₂ - Δ₁)
    have hℓ₁' : BddBelow (Set.range ℓ₁') := ⟨min Δ₁ 0 + (Δ₂ - Δ₁), by
      rintro _ ⟨⟨i⟩, rfl⟩; fin_cases i
      · exact add_le_add_left (min_le_left Δ₁ 0) _
      · exact add_le_add_left (min_le_right Δ₁ 0) _⟩
    have h1_le : ψ (twoPointLoss.{u} Δ₁) (twoPointPrior.{u} t) ⟨1⟩ ≤
        ψ (twoPointLoss.{u} Δ₂) (twoPointPrior.{u} t) ⟨1⟩ := by
      rw [← hψ.shift_inv hℓ₁ hπ (Δ₂ - Δ₁)]
      have hm := hψ.loss_mono_le hℓ₁' hℓ₂ hπ B1 hB1_pos
        (by
          rintro ⟨i⟩ hi
          have hi1 : i = 1 := congrArg ULift.down (Set.mem_singleton_iff.mp hi)
          subst hi1; simp only [ℓ₁', twoPointLoss, one_ne_zero, ↓reduceIte, zero_add]; linarith)
        (by
          rintro ⟨i⟩ hi; fin_cases i
          · simp [ℓ₁', twoPointLoss]
          · exact absurd rfl hi)
      have im1 : (ψ ℓ₁' (twoPointPrior.{u} t)) '' B1 =
          {ψ ℓ₁' (twoPointPrior.{u} t) ⟨1⟩} := Set.image_singleton
      have im2 : (ψ (twoPointLoss.{u} Δ₂) (twoPointPrior.{u} t)) '' B1 =
          {ψ (twoPointLoss.{u} Δ₂) (twoPointPrior.{u} t) ⟨1⟩} := Set.image_singleton
      rw [im1, im2, csSup_singleton, csSup_singleton] at hm; exact hm
    exact div_lt_div₀ h0_lt h1_le (hpost₁.nonneg ⟨0⟩) hden₁

private lemma binaryOddsMap_add_mul_aux.{u}
    {ψ : ∀ {X : Type u}, (X → ℝ) → (X → ℝ) → (X → ℝ)}
    (hψ : IsPossibilisticCoherent.{u} ψ) {Δ₁ Δ₂ t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    binaryOddsMap.{u} ψ (Δ₁ + Δ₂) (t₁ * t₂) =
      binaryOddsMap.{u} ψ Δ₁ t₁ * binaryOddsMap.{u} ψ Δ₂ t₂ := by
  obtain ⟨hrep, _, _, _, _, _⟩ := binaryOddsMap_spec hψ
  let M : ℝ := max (max (t₁ * t₂) t₂) 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  let π : ULift.{u} (Fin 3) → ℝ := fun x ↦
    match x.down with
    | 0 => (t₁ * t₂) / M
    | 1 => t₂ / M
    | 2 => 1 / M
  have hπ0 : ∀ x : ULift.{u} (Fin 3), 0 ≤ π x := by
    intro ⟨i⟩; fin_cases i <;> dsimp [π] <;> positivity
  have hπ1 : ∀ x : ULift.{u} (Fin 3), π x ≤ 1 := by
    intro ⟨i⟩; fin_cases i <;> dsimp [π] <;> rw [div_le_one hM_pos]
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact le_max_right _ _
  have hπ_max : ∃ x : ULift.{u} (Fin 3), π x = 1 := by
    rcases le_max_iff.mp (le_rfl : M ≤ M) with h12 | h3
    · rcases le_max_iff.mp h12 with h1 | h2
      · refine ⟨⟨0⟩, ?_⟩; dsimp [π]
        rw [le_antisymm ((le_max_left _ _).trans (le_max_left _ _)) h1, div_self hM_pos.ne']
      · refine ⟨⟨1⟩, ?_⟩; dsimp [π]
        rw [le_antisymm ((le_max_right _ _).trans (le_max_left _ _)) h2, div_self hM_pos.ne']
    · have hM1 : M = 1 := le_antisymm h3 (le_max_right _ _)
      refine ⟨⟨2⟩, ?_⟩; dsimp [π]; rw [hM1, div_one]
  have hπ : IsPossibilityFunction π := IsPossibilityFunction.of_exists_eq_one hπ0 hπ1 hπ_max
  let ℓ : ULift.{u} (Fin 3) → ℝ := fun x ↦
    match x.down with
    | 0 => Δ₁ + Δ₂
    | 1 => Δ₂
    | 2 => 0
  have hℓ : BddBelow (Set.range ℓ) := ⟨min (min (Δ₁ + Δ₂) Δ₂) 0, by
    rintro _ ⟨⟨i⟩, rfl⟩; fin_cases i <;> dsimp [ℓ]
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact le_trans (min_le_left (min (Δ₁ + Δ₂) Δ₂) 0) (min_le_right (Δ₁ + Δ₂) Δ₂)
    · exact min_le_right _ _⟩
  have hπ_pos : ∀ x : ULift.{u} (Fin 3), 0 < π x := by
    intro ⟨i⟩; fin_cases i <;> dsimp [π] <;> positivity
  have hψ_pos : ∀ x : ULift.{u} (Fin 3), 0 < ψ ℓ π x := fun x ↦
    (hψ.support_iff hℓ hπ x).mpr (hπ_pos x)
  have h01 := hrep hℓ hπ (by decide : (⟨0⟩ : ULift.{u} (Fin 3)) ≠ ⟨1⟩) (hπ_pos ⟨0⟩) (hπ_pos ⟨1⟩)
  have h12 := hrep hℓ hπ (by decide : (⟨1⟩ : ULift.{u} (Fin 3)) ≠ ⟨2⟩) (hπ_pos ⟨1⟩) (hπ_pos ⟨2⟩)
  have h02 := hrep hℓ hπ (by decide : (⟨0⟩ : ULift.{u} (Fin 3)) ≠ ⟨2⟩) (hπ_pos ⟨0⟩) (hπ_pos ⟨2⟩)
  have hℓ01 : ℓ ⟨0⟩ - ℓ ⟨1⟩ = Δ₁ := by simp [ℓ]
  have hℓ12 : ℓ ⟨1⟩ - ℓ ⟨2⟩ = Δ₂ := by simp [ℓ]
  have hℓ02 : ℓ ⟨0⟩ - ℓ ⟨2⟩ = Δ₁ + Δ₂ := by simp [ℓ]
  have hp01 : π ⟨0⟩ / π ⟨1⟩ = t₁ := by
    dsimp [π]; rw [div_div_div_cancel_right₀ hM_pos.ne', mul_div_cancel_right₀ _ ht₂.ne']
  have hp12 : π ⟨1⟩ / π ⟨2⟩ = t₂ := by
    dsimp [π]; rw [div_div_div_cancel_right₀ hM_pos.ne', div_one]
  have hp02 : π ⟨0⟩ / π ⟨2⟩ = t₁ * t₂ := by
    dsimp [π]; rw [div_div_div_cancel_right₀ hM_pos.ne', div_one]
  rw [hℓ01, hp01] at h01
  rw [hℓ12, hp12] at h12
  rw [hℓ02, hp02] at h02
  rw [← h02, ← h01, ← h12]
  field_simp [(hψ_pos ⟨1⟩).ne', (hψ_pos ⟨2⟩).ne']

/-- **Lemma 4 (`lem:triple-multiplicative`)**: triple compatibility on `{0, 1, 2}` forces
`Φ(Δ₁ + Δ₂, t₁ * t₂) = Φ(Δ₁, t₁) * Φ(Δ₂, t₂)` and `Φ(Δ, t) = Φ(Δ, 1) * t`. -/
theorem binaryOddsMap_add_mul.{u}
    {ψ : ∀ {X : Type u}, (X → ℝ) → (X → ℝ) → (X → ℝ)}
    (hψ : IsPossibilisticCoherent.{u} ψ) {Δ₁ Δ₂ t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    binaryOddsMap.{u} ψ (Δ₁ + Δ₂) (t₁ * t₂) =
        binaryOddsMap.{u} ψ Δ₁ t₁ * binaryOddsMap.{u} ψ Δ₂ t₂ ∧
      binaryOddsMap.{u} ψ Δ₁ t₁ = binaryOddsMap.{u} ψ Δ₁ 1 * t₁ := by
  obtain ⟨_, _, hid, _, _, _⟩ := binaryOddsMap_spec hψ
  refine ⟨binaryOddsMap_add_mul_aux hψ ht₁ ht₂, ?_⟩
  have h1t := binaryOddsMap_add_mul_aux hψ zero_lt_one ht₁ (Δ₁ := Δ₁) (Δ₂ := 0)
  simpa [hid t₁ ht₁] using h1t

/-- **Lemma 5 (`lem:exponential`)**: there exists a unique constant `w > 0` such that
`binaryOddsMap ψ Δ t = Real.exp (-w * Δ) * t` for all `Δ : ℝ` and `0 < t`. -/
theorem binaryOddsMap_eq_exp_neg_mul.{u}
    {ψ : ∀ {X : Type u}, (X → ℝ) → (X → ℝ) → (X → ℝ)}
    (hψ : IsPossibilisticCoherent.{u} ψ) :
    ∃ w : ℝ, 0 < w ∧ ∀ Δ t : ℝ, 0 < t → binaryOddsMap.{u} ψ Δ t = Real.exp (-w * Δ) * t := by
  obtain ⟨_, hpos, hid, _, hanti, hstrict⟩ := binaryOddsMap_spec hψ
  let g : ℝ → ℝ := fun Δ ↦ binaryOddsMap.{u} ψ Δ 1
  have hg_pos : ∀ Δ : ℝ, 0 < g Δ := fun Δ ↦ hpos Δ 1 zero_lt_one
  have hg0 : g 0 = 1 := hid 1 zero_lt_one
  have hg_add : ∀ Δ₁ Δ₂ : ℝ, g (Δ₁ + Δ₂) = g Δ₁ * g Δ₂ := fun Δ₁ Δ₂ ↦ by
    have h := (binaryOddsMap_add_mul hψ zero_lt_one zero_lt_one (Δ₁ := Δ₁) (Δ₂ := Δ₂)).1
    simpa [g] using h
  have hg_anti : Antitone g := fun Δ₁ Δ₂ hle ↦ hanti Δ₁ Δ₂ 1 zero_lt_one hle
  have hg_lt_one : ∀ {δ : ℝ}, 0 < δ → g δ < 1 := by
    intro δ hδ
    have hle : g δ ≤ 1 := hg0 ▸ hg_anti hδ.le
    have hhalf_lt1 : binaryOddsMap.{u} ψ δ (1 / 2) < 1 := by
      rw [(binaryOddsMap_add_mul hψ (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
        (Δ₁ := δ) (Δ₂ := 0)).2]
      linarith
    have hst := hstrict 0 δ (1 / 2) (by norm_num) hδ hhalf_lt1
    rw [hid (1 / 2) (by norm_num),
      (binaryOddsMap_add_mul hψ (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
        (Δ₁ := δ) (Δ₂ := 0)).2] at hst
    linarith
  have hg_strictAnti : StrictAnti g := by
    intro Δ₁ Δ₂ hlt
    have hδ : 0 < Δ₂ - Δ₁ := sub_pos.mpr hlt
    have heq : g Δ₂ = g Δ₁ * g (Δ₂ - Δ₁) := by
      rw [← hg_add, add_sub_cancel]
    rw [heq]; nlinarith [hg_pos Δ₁, hg_lt_one hδ]
  let h : ℝ → ℝ := fun Δ ↦ Real.log (g Δ)
  have hh_add : ∀ Δ₁ Δ₂ : ℝ, h (Δ₁ + Δ₂) = h Δ₁ + h Δ₂ := fun Δ₁ Δ₂ ↦ by
    simp only [h, hg_add, Real.log_mul (hg_pos Δ₁).ne' (hg_pos Δ₂).ne']
  have hh_strictAnti : StrictAnti h := fun Δ₁ Δ₂ hlt ↦
    (Real.log_lt_log_iff (hg_pos Δ₂) (hg_pos Δ₁)).mpr (hg_strictAnti hlt)
  obtain ⟨w, hw, hhw⟩ := additive_strictAnti_eq_neg_mul hh_add hh_strictAnti
  refine ⟨w, hw, fun Δ t ht ↦ ?_⟩
  have hg_eq : binaryOddsMap.{u} ψ Δ 1 = Real.exp (-w * Δ) := by
    change g Δ = Real.exp (-w * Δ)
    rw [← Real.exp_log (hg_pos Δ)]; exact congrArg Real.exp (hhw Δ)
  rw [(binaryOddsMap_add_mul hψ ht zero_lt_one (Δ₁ := Δ) (Δ₂ := 0)).2, hg_eq]

end DerivationLemmas

/-! ### 3. Main Representation Theorem (Theorem 1, `thm:max-gibbs`) & Log-Loss Corollary -/

section MainTheorem

private lemma exists_three_distinct_of_three_le_enatCard {Θ : Type*} (hcard : 3 ≤ ENat.card Θ) :
    ∃ a b c : Θ, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  by_contra h; push Not at h
  have hle2 : ENat.card Θ ≤ 2 := by
    rcases isEmpty_or_nonempty Θ with hE | ⟨⟨a⟩⟩
    · have h0 : ENat.card Θ = 0 := (ENat.card_eq_zero_iff_empty Θ).mpr hE
      simp [h0]
    · by_cases hb : ∃ b : Θ, b ≠ a
      · obtain ⟨b, hba⟩ := hb
        let f : Θ → Fin 2 := fun c ↦ by classical exact if c = a then 0 else 1
        have hinj : Function.Injective f := by
          intro c₁ c₂ hc
          dsimp only [f] at hc
          by_cases h1 : c₁ = a <;> by_cases h2 : c₂ = a
          · rw [h1, h2]
          · simp [h1, h2] at hc
          · simp [h1, h2] at hc
          · have hb1 : b = c₁ := h a b c₁ hba.symm (Ne.symm h1)
            have hb2 : b = c₂ := h a b c₂ hba.symm (Ne.symm h2)
            rw [← hb1, ← hb2]
        calc ENat.card Θ ≤ ENat.card (Fin 2) := ENat.card_le_card_of_injective hinj
          _ = 2 := by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; rfl
      · push Not at hb
        have hsub : Subsingleton Θ := ⟨fun x y ↦ by rw [hb x, hb y]⟩
        exact ((ENat.card_le_one_iff_subsingleton Θ).mpr hsub).trans (by norm_num)
  exact not_lt_of_ge hle2 (lt_of_lt_of_le (by norm_num : (2 : ℕ∞) < 3) hcard)

/-- **Theorem 1 (`thm:max-gibbs`, strictly positive priors)**: under the possibilistic coherence
axioms A2.1–A2.5, if `3 ≤ ENat.card Θ`, then there exists `w > 0` such that for every bounded-below
loss `ℓ : Θ → ℝ` and every strictly positive possibility function `π` on `Θ`,
`ψ ℓ π θ = (exp(-w * ℓ θ) * π θ) / sup_ϑ (exp(-w * ℓ ϑ) * π ϑ)`. -/
theorem max_gibbs_of_pos.{u}
    {ψ : ∀ {X : Type u}, (X → ℝ) → (X → ℝ) → (X → ℝ)}
    (hψ : IsPossibilisticCoherent.{u} ψ) :
    ∃ w : ℝ, 0 < w ∧ ∀ {Θ : Type u}, 3 ≤ ENat.card Θ →
      ∀ {ℓ π : Θ → ℝ}, BddBelow (Set.range ℓ) → IsPossibilityFunction π →
        (∀ θ : Θ, 0 < π θ) →
        ∀ θ : Θ, ψ ℓ π θ =
          (Real.exp (-w * ℓ θ) * π θ) / sSup (Set.range fun ϑ ↦ Real.exp (-w * ℓ ϑ) * π ϑ) := by
  obtain ⟨w, hw, hΦ⟩ := binaryOddsMap_eq_exp_neg_mul hψ
  obtain ⟨hrep, _, _, _, _, _⟩ := binaryOddsMap_spec hψ
  refine ⟨w, hw, fun {Θ} hcard {ℓ π} hℓ hπ hπ_pos θ ↦ ?_⟩
  obtain ⟨θ₀, _, _, _, _, _⟩ := exists_three_distinct_of_three_le_enatCard hcard
  have hpost := hψ.isPossibility hℓ hπ
  have hψ₀ : 0 < ψ ℓ π θ₀ := (hψ.support_iff hℓ hπ θ₀).mpr (hπ_pos θ₀)
  let C : ℝ := (ψ ℓ π θ₀ * Real.exp (w * ℓ θ₀)) / π θ₀
  have hC_pos : 0 < C := div_pos (mul_pos hψ₀ (Real.exp_pos _)) (hπ_pos θ₀)
  have hpt : ∀ ϑ : Θ, ψ ℓ π ϑ = C * (Real.exp (-w * ℓ ϑ) * π ϑ) := by
    intro ϑ
    by_cases hϑ : ϑ = θ₀
    · subst hϑ
      dsimp [C]
      have hexp : Real.exp (w * ℓ ϑ) * Real.exp (-w * ℓ ϑ) = 1 := by
        rw [← Real.exp_add]; simp
      field_simp [(hπ_pos ϑ).ne']
      simpa using hexp.symm
    · have hratio := hrep hℓ hπ hϑ (hπ_pos ϑ) (hπ_pos θ₀)
      rw [hΦ (ℓ ϑ - ℓ θ₀) (π ϑ / π θ₀) (div_pos (hπ_pos ϑ) (hπ_pos θ₀))] at hratio
      have hψ₀_ne : ψ ℓ π θ₀ ≠ 0 := hψ₀.ne'
      have hπ₀_ne : π θ₀ ≠ 0 := (hπ_pos θ₀).ne'
      have hmul := (div_eq_iff hψ₀_ne).mp hratio
      rw [hmul]
      dsimp [C]
      have hexp : Real.exp (-w * (ℓ ϑ - ℓ θ₀)) =
          Real.exp (w * ℓ θ₀) * Real.exp (-w * ℓ ϑ) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; field_simp [hπ₀_ne]
  have hnorm := isNormalisableGibbs_of_bddBelow hπ hℓ hw.le
  have hZ_pos : 0 < sSup (Set.range fun ϑ ↦ Real.exp (-w * ℓ ϑ) * π ϑ) := hnorm.2
  have hfun_eq : ψ ℓ π = fun ϑ ↦ C * (Real.exp (-w * ℓ ϑ) * π ϑ) := funext hpt
  have hsup_eq : 1 = C * sSup (Set.range fun ϑ ↦ Real.exp (-w * ℓ ϑ) * π ϑ) := by
    have h1 := hpost.sSup_eq_one
    rw [hfun_eq] at h1
    have hrange : (Set.range fun ϑ ↦ C * (Real.exp (-w * ℓ ϑ) * π ϑ)) =
        (fun z ↦ C * z) '' Set.range fun ϑ ↦ Real.exp (-w * ℓ ϑ) * π ϑ := by
      ext r; simp only [Set.mem_range, Set.mem_image]
      exact ⟨fun ⟨ϑ, hϑ⟩ ↦ ⟨_, ⟨ϑ, rfl⟩, hϑ⟩, fun ⟨_, ⟨ϑ, rfl⟩, hϑ⟩ ↦ ⟨ϑ, hϑ⟩⟩
    have hne : (Set.range fun ϑ ↦ Real.exp (-w * ℓ ϑ) * π ϑ).Nonempty := ⟨_, ⟨θ₀, rfl⟩⟩
    rw [hrange, sSup_image_const_mul hC_pos hne hnorm.1] at h1
    exact h1.symm
  have hmul1 : C * sSup (Set.range fun ϑ ↦ Real.exp (-w * ℓ ϑ) * π ϑ) = 1 := hsup_eq.symm
  have hC_eq : C = (sSup (Set.range fun ϑ ↦ Real.exp (-w * ℓ ϑ) * π ϑ))⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul1
  rw [hpt θ, hC_eq, inv_mul_eq_div]

/-- **Theorem 1 (`thm:max-gibbs`, general priors including zeros)**: extending `max_gibbs_of_pos`
to arbitrary possibility functions `π` (allowing `π θ = 0`) on any parameter space `Θ : Type u`. -/
theorem max_gibbs.{u}
    {ψ : ∀ {X : Type u}, (X → ℝ) → (X → ℝ) → (X → ℝ)}
    (hψ : IsPossibilisticCoherent.{u} ψ) :
    ∃ w : ℝ, 0 < w ∧ ∀ {Θ : Type u} {ℓ π : Θ → ℝ},
      BddBelow (Set.range ℓ) → IsPossibilityFunction π →
      ∀ θ : Θ, ψ ℓ π θ =
        (Real.exp (-w * ℓ θ) * π θ) / sSup (Set.range fun ϑ ↦ Real.exp (-w * ℓ ϑ) * π ϑ) := by
  obtain ⟨w, hw, hΦ⟩ := binaryOddsMap_eq_exp_neg_mul hψ
  obtain ⟨hrep, _, _, _, _, _⟩ := binaryOddsMap_spec hψ
  refine ⟨w, hw, fun {Θ ℓ π} hℓ hπ θ ↦ ?_⟩
  have hpost := hψ.isPossibility hℓ hπ
  have hnorm := isNormalisableGibbs_of_bddBelow hπ hℓ hw.le
  have hZ_pos : 0 < sSup (Set.range fun ϑ ↦ Real.exp (-w * ℓ ϑ) * π ϑ) := hnorm.2
  -- Find an anchor `θ₀` with `0 < π θ₀`
  obtain ⟨θ₀, hθ₀_gt⟩ := hπ.exists_gt (by norm_num : (1 / 2 : ℝ) < 1)
  have hπ₀ : 0 < π θ₀ := by linarith
  have hψ₀ : 0 < ψ ℓ π θ₀ := (hψ.support_iff hℓ hπ θ₀).mpr hπ₀
  let C : ℝ := (ψ ℓ π θ₀ * Real.exp (w * ℓ θ₀)) / π θ₀
  have hC_pos : 0 < C := div_pos (mul_pos hψ₀ (Real.exp_pos _)) hπ₀
  have hpt : ∀ ϑ : Θ, ψ ℓ π ϑ = C * (Real.exp (-w * ℓ ϑ) * π ϑ) := by
    intro ϑ
    by_cases hπϑ : 0 < π ϑ
    · by_cases hϑ : ϑ = θ₀
      · subst hϑ; dsimp [C]
        have hexp : Real.exp (w * ℓ ϑ) * Real.exp (-w * ℓ ϑ) = 1 := by
          rw [← Real.exp_add]; simp
        field_simp [hπ₀.ne']
        simpa using hexp.symm
      · have hratio := hrep hℓ hπ hϑ hπϑ hπ₀
        rw [hΦ (ℓ ϑ - ℓ θ₀) (π ϑ / π θ₀) (div_pos hπϑ hπ₀)] at hratio
        have hmul := (div_eq_iff hψ₀.ne').mp hratio
        rw [hmul]; dsimp [C]
        have hexp : Real.exp (-w * (ℓ ϑ - ℓ θ₀)) =
            Real.exp (w * ℓ θ₀) * Real.exp (-w * ℓ ϑ) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; field_simp [hπ₀.ne']
    · have hπ0_eq : π ϑ = 0 := le_antisymm (not_lt.mp hπϑ) (hπ.nonneg ϑ)
      have hψ0_eq : ψ ℓ π ϑ = 0 := by
        have hnot : ¬ 0 < ψ ℓ π ϑ := fun h ↦ hπϑ ((hψ.support_iff hℓ hπ ϑ).mp h)
        exact le_antisymm (not_lt.mp hnot) (hpost.nonneg ϑ)
      simp [hπ0_eq, hψ0_eq]
  have hfun_eq : ψ ℓ π = fun ϑ ↦ C * (Real.exp (-w * ℓ ϑ) * π ϑ) := funext hpt
  have hsup_eq : 1 = C * sSup (Set.range fun ϑ ↦ Real.exp (-w * ℓ ϑ) * π ϑ) := by
    have h1 := hpost.sSup_eq_one
    rw [hfun_eq] at h1
    have hrange : (Set.range fun ϑ ↦ C * (Real.exp (-w * ℓ ϑ) * π ϑ)) =
        (fun z ↦ C * z) '' Set.range fun ϑ ↦ Real.exp (-w * ℓ ϑ) * π ϑ := by
      ext r; simp only [Set.mem_range, Set.mem_image]
      exact ⟨fun ⟨ϑ, hϑ⟩ ↦ ⟨_, ⟨ϑ, rfl⟩, hϑ⟩, fun ⟨_, ⟨ϑ, rfl⟩, hϑ⟩ ↦ ⟨ϑ, hϑ⟩⟩
    have hne : (Set.range fun ϑ ↦ Real.exp (-w * ℓ ϑ) * π ϑ).Nonempty := ⟨_, ⟨θ₀, rfl⟩⟩
    rw [hrange, sSup_image_const_mul hC_pos hne hnorm.1] at h1
    exact h1.symm
  have hmul1 : C * sSup (Set.range fun ϑ ↦ Real.exp (-w * ℓ ϑ) * π ϑ) = 1 := hsup_eq.symm
  have hC_eq : C = (sSup (Set.range fun ϑ ↦ Real.exp (-w * ℓ ϑ) * π ϑ))⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul1
  rw [hpt θ, hC_eq, inv_mul_eq_div]

/-- **Log-loss tempered Bayesian update corollary** (Section 5, lines 430–434): substituting the
log-loss `ℓ θ = -Real.log (p θ)` for a positive bounded-above likelihood `p` into Theorem 1 yields
`ψ (fun ϑ ↦ -Real.log (p ϑ)) π θ = (p θ ^ w * π θ) / sup_ϑ (p ϑ ^ w * π ϑ)`. -/
theorem max_gibbs_neg_log.{u}
    {ψ : ∀ {X : Type u}, (X → ℝ) → (X → ℝ) → (X → ℝ)}
    (hψ : IsPossibilisticCoherent.{u} ψ) :
    ∃ w : ℝ, 0 < w ∧ ∀ {Θ : Type u} {p π : Θ → ℝ},
      (∀ θ, 0 < p θ) → BddAbove (Set.range p) → IsPossibilityFunction π →
      ∀ θ : Θ, ψ (fun ϑ ↦ -Real.log (p ϑ)) π θ =
        (p θ ^ w * π θ) / sSup (Set.range fun ϑ ↦ p ϑ ^ w * π ϑ) := by
  obtain ⟨w, hw, hgibbs⟩ := max_gibbs hψ
  refine ⟨w, hw, fun {Θ p π} hp hpbdd hπ θ ↦ ?_⟩
  obtain ⟨M, hM⟩ := hpbdd
  have hℓ : BddBelow (Set.range fun ϑ ↦ -Real.log (p ϑ)) := ⟨-Real.log M, by
    rintro _ ⟨ϑ, rfl⟩; exact neg_le_neg (Real.log_le_log (hp ϑ) (hM ⟨ϑ, rfl⟩))⟩
  rw [hgibbs hℓ hπ θ]
  have hprod : (fun ϑ ↦ Real.exp (-w * -Real.log (p ϑ)) * π ϑ) = fun ϑ ↦ p ϑ ^ w * π ϑ := by
    ext ϑ; rw [Real.rpow_def_of_pos (hp ϑ) w]; congr 2; ring
  rw [congrFun hprod θ, hprod]

end MainTheorem

/-! ### 4. Source erratum counterexample (A2.3) & Appendix D axiom-independence witnesses -/

section CounterexamplesAndAudit

/-- **Source Erratum Counterexample (Assumption A2.3, `\label{A3}`, lines 394–398)**:
On `Θ = Fin 3` (`3 ≤ ENat.card (Fin 3)`), under the paper's canonical unit-rate (`w = 1 > 0`)
sup-normalised Gibbs update `ψ[ℓ, π] = maxBayesUpdate π (fun θ ↦ exp (-ℓ θ))`, take the uniform
prior `π ≡ 1`, `A = Set.univ`, `ℓ ≡ 1`, and `ℓ' ≡ 0`. Then `0 < sup_{θ ∈ A} π(θ)`, `ℓ(θ) > ℓ'(θ)`
for all `θ ∈ A`, and `ℓ(θ) = ℓ'(θ)` for all `θ ∉ A` (vacuously), yet
`sup_{θ ∈ A} ψ[ℓ, π](θ) = 1 = sup_{θ ∈ A} ψ[ℓ', π](θ)`, directly refuting the strict inequality
`sup_{θ ∈ A} ψ[ℓ, π](θ) < sup_{θ ∈ A} ψ[ℓ', π](θ)` stated in Assumption A2.3. -/
theorem A3_counterexample_on_gibbs_update :
    let ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun ℓ π ↦ maxBayesUpdate π (fun θ ↦ Real.exp (-1 * ℓ θ))
    let π : Fin 3 → ℝ := fun _ ↦ 1
    let ℓ : Fin 3 → ℝ := fun _ ↦ 1
    let ℓ' : Fin 3 → ℝ := fun _ ↦ 0
    let A : Set (Fin 3) := Set.univ
    IsPossibilityFunction π ∧
      0 < sSup (π '' A) ∧
      (∀ θ ∈ A, ℓ' θ < ℓ θ) ∧
      (∀ θ ∉ A, ℓ θ = ℓ' θ) ∧
      sSup ((ψ ℓ π) '' A) = sSup ((ψ ℓ' π) '' A) := by
  intro ψ π ℓ ℓ' A
  have hπ : IsPossibilityFunction π := isPossibilityFunction_ignorancePossibility
  have hA : 0 < sSup (π '' A) := by simp [A, π, Set.image_univ]
  have hℓ : BddBelow (Set.range ℓ) := ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  have hℓ' : BddBelow (Set.range ℓ') := ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  have hpost : IsPossibilityFunction (ψ ℓ π) :=
    isPossibilityFunction_maxBayesUpdate_exp_neg_mul hπ hℓ zero_le_one
  have hpost' : IsPossibilityFunction (ψ ℓ' π) :=
    isPossibilityFunction_maxBayesUpdate_exp_neg_mul hπ hℓ' zero_le_one
  refine ⟨hπ, hA, fun _ _ ↦ zero_lt_one, fun _ h ↦ absurd (Set.mem_univ _) h, ?_⟩
  simp only [A, Set.image_univ, hpost.sSup_eq_one, hpost'.sSup_eq_one]

/-- **Appendix D Axiom-Audit Witness 1 (Necessity of A2.3, lines 665–666)**:
The `w = 0` trivial update `ψ_0[ℓ, π] = π` satisfies A2.1, A2.2, A2.4, and A2.5, yet violates
monotonicity in loss (A2.3) even on unsaturated finite sets (`A = {0}` in `Fin 3`). -/
theorem trivialUpdate_violates_A3 :
    let ψ₀ : ∀ {X : Type}, (X → ℝ) → (X → ℝ) → (X → ℝ) := fun _ π ↦ π
    let π : Fin 3 → ℝ := fun _ ↦ 1
    let ℓ : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let ℓ' : Fin 3 → ℝ := fun _ ↦ 0
    let A : Set (Fin 3) := {0}
    (∀ {X : Type} {ℓ₁ ℓ₂ π₀ : X → ℝ}, ψ₀ ℓ₂ (ψ₀ ℓ₁ π₀) = ψ₀ (ℓ₁ + ℓ₂) π₀) ∧
      (∀ {X : Type} {π₀ : X → ℝ} (c : ℝ), ψ₀ (fun _ ↦ c) π₀ = π₀) ∧
      (∀ {X : Type} {ℓ₀ π₀ : X → ℝ} (c : ℝ), ψ₀ (fun x ↦ ℓ₀ x + c) π₀ = ψ₀ ℓ₀ π₀) ∧
      sSup ((ψ₀ ℓ π) '' A) = sSup ((ψ₀ ℓ' π) '' A) := by
  refine ⟨fun {_ _ _ _} ↦ rfl, fun {_ _} _ ↦ rfl, fun {_ _ _} _ ↦ rfl, ?_⟩
  simp [Set.image_singleton]

/-- **Appendix D Axiom-Audit Witness 2 (Necessity of A2.4, lines 667–668)**:
Squaring the prior before updating (`ψ_sq[ℓ, π] = maxBayesUpdate (temperPossibility 2 π) exp(-ℓ)`)
satisfies shift invariance (A2.5) and restriction compatibility (A2.2), yet violates vacuous-loss
invariance (A2.4) on `π = (1, 1/2, 1/2)`. -/
theorem temperedPriorUpdate_violates_A4 :
    let ψ_sq : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun ℓ π ↦ maxBayesUpdate (temperPossibility 2 π) (fun θ ↦ Real.exp (-ℓ θ))
    let π : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 1 / 2
    IsPossibilityFunction π ∧
      (∀ (ℓ : Fin 3 → ℝ) (c : ℝ), ψ_sq (fun θ ↦ ℓ θ + c) π = ψ_sq ℓ π) ∧
      ψ_sq (fun _ ↦ 0) π 1 ≠ π 1 := by
  intro ψ_sq π
  have hπ : IsPossibilityFunction π := IsPossibilityFunction.of_exists_eq_one
    (fun i ↦ by fin_cases i <;> norm_num [π]) (fun i ↦ by fin_cases i <;> norm_num [π])
    ⟨0, by simp [π]⟩
  refine ⟨hπ, fun ℓ c ↦ ?_, ?_⟩
  · ext θ; simp only [ψ_sq, maxBayesUpdate_apply, neg_add, Real.exp_add]
    have hbdd : BddAbove (Set.range fun ϑ : Fin 3 ↦ temperPossibility 2 π ϑ * Real.exp (-ℓ ϑ)) :=
      (Set.finite_range _).bddAbove
    have hrange : (Set.range fun ϑ : Fin 3 ↦
          temperPossibility 2 π ϑ * (Real.exp (-ℓ ϑ) * Real.exp (-c))) =
        (fun z ↦ Real.exp (-c) * z) ''
          Set.range fun ϑ : Fin 3 ↦ temperPossibility 2 π ϑ * Real.exp (-ℓ ϑ) := by
      ext r; simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨ϑ, rfl⟩; exact ⟨_, ⟨ϑ, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨ϑ, rfl⟩, rfl⟩; exact ⟨ϑ, by ring⟩
    rw [hrange, sSup_image_const_mul (Real.exp_pos _) (Set.range_nonempty _) hbdd,
      show temperPossibility 2 π θ * (Real.exp (-ℓ θ) * Real.exp (-c)) =
        Real.exp (-c) * (temperPossibility 2 π θ * Real.exp (-ℓ θ)) by ring,
      mul_div_mul_left _ _ (Real.exp_pos _).ne']
  · have hsup : sSup (Set.range fun ϑ : Fin 3 ↦ temperPossibility 2 π ϑ) = 1 := by
      have hbdd : BddAbove (Set.range fun ϑ : Fin 3 ↦ temperPossibility 2 π ϑ) :=
        ⟨1, by
          rintro _ ⟨i, rfl⟩
          fin_cases i <;> simp only [π, temperPossibility_apply] <;> norm_num⟩
      refine le_antisymm (csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨i, rfl⟩
        fin_cases i <;> simp only [π, temperPossibility_apply] <;> norm_num)) ?_
      exact (show (1 : ℝ) = temperPossibility 2 π 0 by
        simp only [π, temperPossibility_apply]; norm_num).trans_le
        (le_csSup hbdd (Set.mem_range_self 0))
    simp only [ψ_sq, maxBayesUpdate_apply, neg_zero, Real.exp_zero, mul_one]
    rw [hsup, div_one]
    simp only [π, temperPossibility_apply]
    norm_num

end CounterexamplesAndAudit

end Papers.arxiv_2607_08019
