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

public import PaperLib.Probability.Possibility.Distribution
public import PaperLib.Probability.Possibility.Pushforward
public import PaperLib.Probability.Possibility.SupIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Possibility Functions, Tempered Evidence, Regulariser Scaling, and Predictive Upper Probability

This module formalizes the foundational calculus of possibility functions, loss-derived relative
and tempered evidence, product independence, epistemic-strength non-identifiability, regulariser
reparametrisation, and posterior predictive upper probabilities from *From Bayes' Rule to Bayes
Rules: Optimal Information Processing and Axiomatic Foundations Beyond Probability*
(`arXiv:2607.08019`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.08019».IsPossibilityFunction`,
  `Papers.«arxiv-2607.08019».ignorancePossibility`,
  `Papers.«arxiv-2607.08019».MoreInformative`,
  `Papers.«arxiv-2607.08019».temperPossibility`,
  `Papers.«arxiv-2607.08019».isPossibilityFunction_temperPossibility`,
  `Papers.«arxiv-2607.08019».decentralised_split_fusion`: normalized possibility functions
  $\mathcal{F}(\Theta)$ grounded in `ProbabilityTheory.IsRealPossibilityDist`, total-ignorance top
  element, pointwise informativeness order, closure under nonnegative powers $f^w$, and exact
  decentralised split/fusion $f^w \cdot f^{1-w} = f$ on $w \in [0, 1]$.
* `Papers.«arxiv-2607.08019».possibilisticConsistency`,
  `Papers.«arxiv-2607.08019».maxBayesUpdate`,
  `Papers.«arxiv-2607.08019».lossInf`,
  `Papers.«arxiv-2607.08019».relativeEvidence`,
  `Papers.«arxiv-2607.08019».temperedEvidence`,
  `Papers.«arxiv-2607.08019».maxBayesUpdate_temperedEvidence_neg_log`: sup-normalised possibilistic
  Bayes update, relative/tempered evidence $h_y^w \in \mathcal{F}(\Theta)$, shift invariance, and
  log-loss tempered Bayes specialization.
* `Papers.«arxiv-2607.08019».productPossibility`,
  `Papers.«arxiv-2607.08019».IsProductIndependent`,
  `Papers.«arxiv-2607.08019».diagonalConditioning_productPossibility`: joint product independence
  on $\Theta \times \Theta'$, marginal recovery, and diagonal conditioning recovery of
  `maxBayesUpdate`.
* `Papers.«arxiv-2607.08019».temperedConsistency`,
  `Papers.«arxiv-2607.08019».temperedConsistency_eq_exp_neg_sInf`,
  `Papers.«arxiv-2607.08019».temperedConsistency_anti`,
  `Papers.«arxiv-2607.08019».regulariserPrior`,
  `Papers.«arxiv-2607.08019».penalisedObjective`,
  `Papers.«arxiv-2607.08019».maxBayesUpdate_regulariserPrior_eq_temperPossibility`,
  `Papers.«arxiv-2607.08019».setOf_maxBayesUpdate_regulariserPrior_eq_one`,
  `Papers.«arxiv-2607.08019».alphaCut_regulariserPrior_posterior`,
  `Papers.«arxiv-2607.08019».alphaCut_regulariserPrior_posterior_antitone`: strength
  non-identifiability from consistency $c(y)$, $(\lambda, s)$ regulariser-loss power
  decomposition, mode invariance in $s > 0$, and $\alpha$-cut contraction.
* `Papers.«arxiv-2607.08019».posteriorPredictiveUpperProb`: posterior predictive upper probability
  $\bar{P}(B \mid y) = \sup_\theta \pi(\theta \mid y) P_\theta(B)$ and upper-probability
  properties.

## Source correspondence

Reference: `main.tex` (`arXiv:2607.08019`).

* Section 1 (`\label{eq:maxBayesRule}`, lines 118–129) & Section 4.1 (lines 214–220):
  `IsPossibilityFunction`, `ignorancePossibility`, `MoreInformative`, `possibilisticConsistency`,
  `maxBayesUpdate`, `isPossibilityFunction_maxBayesUpdate`.
* Section 3 (`\label{sec:possibility_theory}`, `\label{eq:relative-evidence}`, lines 156–190) &
  Section 4.2–5 (`\label{eq:BayesByCombination}`, lines 284–300, 430–434):
  `lossInf`, `relativeEvidence`, `temperedEvidence`, `isPossibilityFunction_relativeEvidence`,
  `isPossibilityFunction_temperedEvidence`, `temperPossibility`,
  `isPossibilityFunction_temperPossibility`, `decentralised_split_fusion`,
  `maxBayesUpdate_temperedEvidence_eq`, `relativeEvidence_neg_log`,
  `maxBayesUpdate_temperedEvidence_neg_log`, `productPossibility`, `IsProductIndependent`,
  `diagonalConditioning`, `diagonalConditioning_productPossibility`, `temperedConsistency`,
  `temperedConsistency_eq_exp_neg_sInf`, `temperedConsistency_anti`.
* Section 6 (Discussion, lines 446–453): `posteriorPredictiveUpperProb`.
* Appendix A (`\label{app:losses-regularisers}`, lines 485–498): `regulariserPrior`,
  `penalisedObjective`, `isPossibilityFunction_regulariserPrior`,
  `maxBayesUpdate_regulariserPrior_eq_exp`,
  `maxBayesUpdate_regulariserPrior_eq_temperPossibility`,
  `setOf_isMinOn_const_mul_penalisedObjective`,
  `setOf_maxBayesUpdate_regulariserPrior_eq_one`, `alphaCut`,
  `alphaCut_regulariserPrior_posterior`, `alphaCut_regulariserPrior_posterior_antitone`.

-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_08019

/-! ### Internal supremum and infimum calculus helpers -/

private lemma sSup_range_const_mul {Θ : Type*} (f : Θ → ℝ) {a : ℝ} (ha : 0 < a) :
    sSup (Set.range fun θ ↦ a * f θ) = a * sSup (Set.range f) := by
  rcases isEmpty_or_nonempty Θ with hE | hNE
  · simp [Set.range_eq_empty]
  · by_cases hbdd : BddAbove (Set.range f)
    · obtain ⟨M, hM⟩ := hbdd
      have hbdd_af : BddAbove (Set.range fun θ ↦ a * f θ) :=
        ⟨a * M, by rintro _ ⟨θ, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨θ, rfl⟩) ha.le⟩
      refine le_antisymm (csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨θ, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup ⟨M, hM⟩ ⟨θ, rfl⟩) ha.le)) ?_
      have hle : sSup (Set.range f) ≤ a⁻¹ * sSup (Set.range fun θ ↦ a * f θ) :=
        csSup_le (Set.range_nonempty _) (by
          rintro _ ⟨θ, rfl⟩
          calc f θ = a⁻¹ * (a * f θ) := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
            _ ≤ a⁻¹ * sSup (Set.range fun θ ↦ a * f θ) := mul_le_mul_of_nonneg_left
                (le_csSup hbdd_af ⟨θ, rfl⟩) (inv_nonneg.mpr ha.le))
      calc a * sSup (Set.range f)
          ≤ a * (a⁻¹ * sSup (Set.range fun θ ↦ a * f θ)) := mul_le_mul_of_nonneg_left hle ha.le
        _ = sSup (Set.range fun θ ↦ a * f θ) := by
            rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    · have hnot : ¬ BddAbove (Set.range fun θ ↦ a * f θ) := by
        intro ⟨M, hM⟩; refine hbdd ⟨a⁻¹ * M, by
          rintro _ ⟨θ, rfl⟩
          calc f θ = a⁻¹ * (a * f θ) := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
            _ ≤ a⁻¹ * M := mul_le_mul_of_nonneg_left (hM ⟨θ, rfl⟩) (inv_nonneg.mpr ha.le)⟩
      rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnot, mul_zero]

private lemma sSup_range_const_mul_nonneg {Θ : Type*} {f : Θ → ℝ}
    (_hbdd : BddAbove (Set.range f)) {a : ℝ} (ha : 0 ≤ a) :
    sSup (Set.range fun θ ↦ a * f θ) = a * sSup (Set.range f) := by
  rcases ha.eq_or_lt with rfl | hpos
  · rcases isEmpty_or_nonempty Θ with hE | hNE <;> simp [Set.range_eq_empty]
  · exact sSup_range_const_mul f hpos

private lemma sInf_range_const_mul_nonneg {Θ : Type*} [Nonempty Θ] {g : Θ → ℝ}
    (hbdd : BddBelow (Set.range g)) {a : ℝ} (ha : 0 ≤ a) :
    sInf (Set.range fun θ ↦ a * g θ) = a * sInf (Set.range g) := by
  rcases ha.eq_or_lt with rfl | hpos
  · simp
  · obtain ⟨m, hm⟩ := hbdd
    have hbdd_ag : BddBelow (Set.range fun θ ↦ a * g θ) :=
      ⟨a * m, by rintro _ ⟨θ, rfl⟩; exact mul_le_mul_of_nonneg_left (hm ⟨θ, rfl⟩) hpos.le⟩
    refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) (by
      rintro _ ⟨θ, rfl⟩; exact mul_le_mul_of_nonneg_left (csInf_le ⟨m, hm⟩ ⟨θ, rfl⟩) hpos.le))
    have hle : a⁻¹ * sInf (Set.range fun θ ↦ a * g θ) ≤ sInf (Set.range g) :=
      le_csInf (Set.range_nonempty g) (by
        rintro _ ⟨θ, rfl⟩
        calc a⁻¹ * sInf (Set.range fun θ ↦ a * g θ) ≤ a⁻¹ * (a * g θ) :=
              mul_le_mul_of_nonneg_left (csInf_le hbdd_ag ⟨θ, rfl⟩) (inv_nonneg.mpr hpos.le)
          _ = g θ := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul])
    calc sInf (Set.range fun θ ↦ a * g θ)
        = a * (a⁻¹ * sInf (Set.range fun θ ↦ a * g θ)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      _ ≤ a * sInf (Set.range g) := mul_le_mul_of_nonneg_left hle hpos.le

private lemma sSup_range_exp_neg {Θ : Type*} [Nonempty Θ] {g : Θ → ℝ}
    (hbdd : BddBelow (Set.range g)) :
    sSup (Set.range fun θ ↦ Real.exp (-g θ)) = Real.exp (-sInf (Set.range g)) := by
  have hbdd_exp : BddAbove (Set.range fun θ ↦ Real.exp (-g θ)) :=
    ⟨Real.exp (-sInf (Set.range g)), by
      rintro _ ⟨θ, rfl⟩
      exact Real.exp_le_exp.mpr (neg_le_neg (csInf_le hbdd (Set.mem_range_self θ)))⟩
  refine le_antisymm (csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨θ, rfl⟩; exact Real.exp_le_exp.mpr (neg_le_neg (csInf_le hbdd ⟨θ, rfl⟩)))) ?_
  obtain ⟨θ₀⟩ := (inferInstance : Nonempty Θ)
  have hpos : 0 < sSup (Set.range fun θ ↦ Real.exp (-g θ)) :=
    (Real.exp_pos (-g θ₀)).trans_le (le_csSup hbdd_exp (Set.mem_range_self θ₀))
  have hlog : -Real.log (sSup (Set.range fun θ ↦ Real.exp (-g θ))) ≤ sInf (Set.range g) := by
    refine le_csInf (Set.range_nonempty g) ?_
    rintro _ ⟨θ, rfl⟩
    have hle := (Real.log_le_log_iff (Real.exp_pos (-g θ)) hpos).mpr
      (le_csSup hbdd_exp (Set.mem_range_self θ))
    rw [Real.log_exp] at hle; linarith
  have hexp := Real.exp_le_exp.mpr (show -sInf (Set.range g) ≤
      Real.log (sSup (Set.range fun θ ↦ Real.exp (-g θ))) by linarith)
  rwa [Real.exp_log hpos] at hexp

/-! ### 1. Possibility functions, informativeness order, tempering, and decentralised fusion -/

section PossibilityFunctions
variable {Θ : Type*}

/-- A real-valued possibility function $\pi \in \mathcal{F}(\Theta)$ on $\Theta$, defined directly
as `ProbabilityTheory.IsRealPossibilityDist π`. -/
def IsPossibilityFunction (π : Θ → ℝ) : Prop := ProbabilityTheory.IsRealPossibilityDist π
/-- Definitional bridge from `IsPossibilityFunction` to `ProbabilityTheory.IsRealPossibilityDist`.
-/
theorem isPossibilityFunction_def (π : Θ → ℝ) :
    IsPossibilityFunction π = ProbabilityTheory.IsRealPossibilityDist π := rfl
/-- Characterization of `IsPossibilityFunction π` by nonnegativity, upper boundedness, and unit
supremum. -/
@[simp, grind =] theorem isPossibilityFunction_iff {π : Θ → ℝ} :
    IsPossibilityFunction π ↔
      (∀ θ, 0 ≤ π θ) ∧ BddAbove (Set.range π) ∧ sSup (Set.range π) = 1 :=
  ProbabilityTheory.isRealPossibilityDist_iff
/-- Unit-interval characterization of `IsPossibilityFunction`. -/
theorem isPossibilityFunction_iff_bounds {π : Θ → ℝ} :
    IsPossibilityFunction π ↔ (∀ θ, 0 ≤ π θ ∧ π θ ≤ 1) ∧ sSup (Set.range π) = 1 :=
  ⟨fun h ↦ ⟨fun θ ↦ ⟨h.nonneg θ, h.le_one θ⟩, h.sSup_range⟩,
    fun ⟨hb, hs⟩ ↦ ⟨fun θ ↦ (hb θ).1, ⟨1, by rintro _ ⟨θ, rfl⟩; exact (hb θ).2⟩, hs⟩⟩
/-- Set-membership characterization `(∀ θ, π θ ∈ Set.Icc 0 1) ∧ sSup (Set.range π) = 1`. -/
theorem isPossibilityFunction_iff_Icc {π : Θ → ℝ} :
    IsPossibilityFunction π ↔ (∀ θ, π θ ∈ Set.Icc 0 1) ∧ sSup (Set.range π) = 1 :=
  isPossibilityFunction_iff_bounds
/-- Pointwise nonnegativity `0 ≤ π θ` of a possibility function. -/
theorem IsPossibilityFunction.nonneg {π : Θ → ℝ} (h : IsPossibilityFunction π) (θ : Θ) :
    0 ≤ π θ := ProbabilityTheory.IsRealPossibilityDist.nonneg h θ
/-- Pointwise upper bound `π θ ≤ 1` of a possibility function. -/
theorem IsPossibilityFunction.le_one {π : Θ → ℝ} (h : IsPossibilityFunction π) (θ : Θ) :
    π θ ≤ 1 := ProbabilityTheory.IsRealPossibilityDist.le_one h θ
/-- Every value `π θ` of a possibility function lies in `Set.Icc 0 1`. -/
theorem IsPossibilityFunction.mem_Icc {π : Θ → ℝ} (h : IsPossibilityFunction π) (θ : Θ) :
    π θ ∈ Set.Icc 0 1 := ProbabilityTheory.IsRealPossibilityDist.mem_Icc h θ
/-- `Set.range π` is bounded above for any possibility function `π`. -/
theorem IsPossibilityFunction.bddAbove {π : Θ → ℝ} (h : IsPossibilityFunction π) :
    BddAbove (Set.range π) := ProbabilityTheory.IsRealPossibilityDist.bddAbove h
/-- Normalization `sSup (Set.range π) = 1` of a possibility function. -/
theorem IsPossibilityFunction.sSup_eq_one {π : Θ → ℝ} (h : IsPossibilityFunction π) :
    sSup (Set.range π) = 1 := ProbabilityTheory.IsRealPossibilityDist.sSup_range h
/-- Existence of a possibility function on `Θ` implies `Nonempty Θ`. -/
theorem IsPossibilityFunction.nonempty {π : Θ → ℝ} (h : IsPossibilityFunction π) :
    Nonempty Θ := ProbabilityTheory.IsRealPossibilityDist.nonempty h
/-- For any `c < 1` and possibility function `π`, some `θ : Θ` satisfies `c < π θ`. -/
theorem IsPossibilityFunction.exists_gt {π : Θ → ℝ} (h : IsPossibilityFunction π) {c : ℝ}
    (hc : c < 1) : ∃ θ : Θ, c < π θ := by
  by_contra hle; push Not at hle; have := h.nonempty
  have hsup : sSup (Set.range π) ≤ c :=
    csSup_le (Set.range_nonempty π) (by rintro _ ⟨θ, rfl⟩; exact hle θ)
  linarith [h.sSup_eq_one]
/-- Sufficient criterion for `IsPossibilityFunction`: values in `[0, 1]` with a mode `1`. -/
theorem IsPossibilityFunction.of_exists_eq_one {π : Θ → ℝ}
    (h0 : ∀ θ, 0 ≤ π θ) (h1 : ∀ θ, π θ ≤ 1) (hex : ∃ θ, π θ = 1) : IsPossibilityFunction π := by
  obtain ⟨θ₀, hθ₀⟩ := hex
  have hbdd : BddAbove (Set.range π) := ⟨1, by rintro _ ⟨θ, rfl⟩; exact h1 θ⟩
  exact ⟨h0, hbdd, le_antisymm (csSup_le ⟨π θ₀, ⟨θ₀, rfl⟩⟩ (by rintro _ ⟨θ, rfl⟩; exact h1 θ))
    (hθ₀ ▸ le_csSup hbdd (Set.mem_range_self θ₀))⟩
/-- On `[Finite Θ]`, every possibility function attains `1`. -/
theorem IsPossibilityFunction.exists_eq_one [Finite Θ] {π : Θ → ℝ}
    (h : IsPossibilityFunction π) : ∃ θ : Θ, π θ = 1 :=
  ProbabilityTheory.IsRealPossibilityDist.exists_eq_one h
/-- The set function `ProbabilityTheory.possSetReal π` induced by `π` is a possibility measure. -/
theorem IsPossibilityFunction.isPossibilityMeasure_possSetReal {π : Θ → ℝ}
    (h : IsPossibilityFunction π) :
    ProbabilityTheory.IsPossibilityMeasure (ProbabilityTheory.possSetReal π) :=
  ProbabilityTheory.IsRealPossibilityDist.isPossibilityMeasure_possSetReal h

/-- The constant-`1` possibility function on `Θ` representing total epistemic ignorance. -/
def ignorancePossibility (Θ : Type*) : Θ → ℝ := fun _ ↦ 1
/-- Function-level unfolding of `ignorancePossibility`. -/
theorem ignorancePossibility_def (Θ : Type*) : ignorancePossibility Θ = fun _ ↦ 1 := rfl
/-- Pointwise evaluation of `ignorancePossibility`. -/
@[simp, grind =] theorem ignorancePossibility_apply (Θ : Type*) (θ : Θ) :
    ignorancePossibility Θ θ = 1 := rfl
/-- On `[Nonempty Θ]`, `ignorancePossibility Θ` is a possibility function. -/
theorem isPossibilityFunction_ignorancePossibility [Nonempty Θ] :
    IsPossibilityFunction (ignorancePossibility Θ) := by
  obtain ⟨θ₀⟩ := (inferInstance : Nonempty Θ)
  exact IsPossibilityFunction.of_exists_eq_one (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) ⟨θ₀, rfl⟩

/-- Pointwise informativeness preorder `f ≼ g` (`∀ θ, f θ ≤ g θ`). -/
def MoreInformative (f g : Θ → ℝ) : Prop := f ≤ g
/-- Function-level unfolding of `MoreInformative`. -/
theorem moreInformative_def (f g : Θ → ℝ) : MoreInformative f g = (f ≤ g) := rfl
/-- Pointwise characterization of `MoreInformative f g`. -/
@[simp, grind =] theorem moreInformative_iff {f g : Θ → ℝ} :
    MoreInformative f g ↔ ∀ θ, f θ ≤ g θ := Iff.rfl
/-- Reflexivity of `MoreInformative`. -/
theorem MoreInformative.refl (f : Θ → ℝ) : MoreInformative f f := le_rfl
/-- Transitivity of `MoreInformative`. -/
theorem MoreInformative.trans {f g h : Θ → ℝ}
    (hfg : MoreInformative f g) (hgh : MoreInformative g h) : MoreInformative f h :=
  le_trans hfg hgh
/-- Antisymmetry of `MoreInformative`. -/
theorem MoreInformative.antisymm {f g : Θ → ℝ}
    (hfg : MoreInformative f g) (hgf : MoreInformative g f) : f = g := le_antisymm hfg hgf
/-- `ignorancePossibility Θ` is the greatest element above every possibility function. -/
theorem IsPossibilityFunction.le_ignorancePossibility {π : Θ → ℝ}
    (h : IsPossibilityFunction π) : π ≤ ignorancePossibility Θ := fun θ ↦ h.le_one θ
/-- Every possibility function is weakly more informative than `ignorancePossibility Θ`. -/
theorem IsPossibilityFunction.moreInformative_ignorancePossibility {π : Θ → ℝ}
    (h : IsPossibilityFunction π) : MoreInformative π (ignorancePossibility Θ) :=
  h.le_ignorancePossibility

/-- Power tempering $(f^w)(\theta) = f(\theta)^w$ of a possibility profile at strength $w \in
\mathbb{R}$. -/
noncomputable def temperPossibility (w : ℝ) (f : Θ → ℝ) (θ : Θ) : ℝ := f θ ^ w
/-- Function-level unfolding of `temperPossibility`. -/
theorem temperPossibility_def (w : ℝ) (f : Θ → ℝ) :
    temperPossibility w f = fun θ ↦ f θ ^ w := rfl
/-- Pointwise evaluation of `temperPossibility`. -/
@[simp, grind =] theorem temperPossibility_apply (w : ℝ) (f : Θ → ℝ) (θ : Θ) :
    temperPossibility w f θ = f θ ^ w := rfl
/-- Tempering at zero strength yields total ignorance `ignorancePossibility Θ`. -/
theorem temperPossibility_zero (f : Θ → ℝ) :
    temperPossibility 0 f = ignorancePossibility Θ := by ext θ; simp
/-- Tempering at unit strength acts as the identity. -/
theorem temperPossibility_one (f : Θ → ℝ) : temperPossibility 1 f = f := by ext θ; simp
/-- Iterated tempering composes multiplicatively on nonnegative profiles. -/
theorem temperPossibility_temperPossibility {f : Θ → ℝ} (hf : ∀ θ, 0 ≤ f θ) (w₁ w₂ : ℝ) :
    temperPossibility w₂ (temperPossibility w₁ f) = temperPossibility (w₁ * w₂) f := by
  ext θ; simp [← Real.rpow_mul (hf θ)]

/-- On `[0, 1]`-valued profiles, increasing `w ≥ 0` decreases possibility values pointwise. -/
theorem temperPossibility_anti_exponent {f : Θ → ℝ}
    (hf0 : ∀ θ, 0 ≤ f θ) (hf1 : ∀ θ, f θ ≤ 1) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) (θ : Θ) :
    temperPossibility w₂ f θ ≤ temperPossibility w₁ f θ := by
  simp only [temperPossibility_apply]
  rcases (hf0 θ).eq_or_lt with h0 | hpos
  · rw [← h0]; rcases hw₁.eq_or_lt with rfl | hw₁_pos
    · rcases hw.eq_or_lt with rfl | hw₂_pos
      · simp
      · rw [Real.zero_rpow hw₂_pos.ne', Real.rpow_zero]; exact zero_le_one
    · rw [Real.zero_rpow (hw₁_pos.trans_le hw).ne', Real.zero_rpow hw₁_pos.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hpos (hf1 θ) hw

/-- Possibility functions are closed under arbitrary nonnegative real powers $f^w$ ($w \ge 0$). -/
theorem isPossibilityFunction_temperPossibility {f : Θ → ℝ} {w : ℝ}
    (hw : 0 ≤ w) (hf : IsPossibilityFunction f) :
    IsPossibilityFunction (temperPossibility w f) := by
  have := hf.nonempty
  rcases hw.eq_or_lt with rfl | hw_pos
  · rw [temperPossibility_zero]; exact isPossibilityFunction_ignorancePossibility
  · have h0 : ∀ θ, 0 ≤ temperPossibility w f θ := fun θ ↦ Real.rpow_nonneg (hf.nonneg θ) w
    have h1 : ∀ θ, temperPossibility w f θ ≤ 1 := fun θ ↦
      Real.rpow_le_one (hf.nonneg θ) (hf.le_one θ) hw_pos.le
    have hbdd : BddAbove (Set.range (temperPossibility w f)) :=
      ⟨1, by rintro _ ⟨θ, rfl⟩; exact h1 θ⟩
    refine ⟨h0, hbdd, le_antisymm
      (csSup_le (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact h1 θ)) ?_⟩
    by_contra hlt; push Not at hlt; obtain ⟨θ₀⟩ := hf.nonempty
    have hs0 : 0 ≤ sSup (Set.range (temperPossibility w f)) :=
      (h0 θ₀).trans (le_csSup hbdd (Set.mem_range_self θ₀))
    have hpow_lt : sSup (Set.range (temperPossibility w f)) ^ w⁻¹ < 1 :=
      (Real.rpow_lt_rpow hs0 hlt (inv_pos.mpr hw_pos)).trans_eq (Real.one_rpow w⁻¹)
    obtain ⟨θ, hθ⟩ := hf.exists_gt hpow_lt
    have hcontra : sSup (Set.range (temperPossibility w f)) < temperPossibility w f θ := by
      calc sSup (Set.range (temperPossibility w f))
          = (sSup (Set.range (temperPossibility w f)) ^ w⁻¹) ^ w := by
            rw [← Real.rpow_mul hs0, inv_mul_cancel₀ hw_pos.ne', Real.rpow_one]
        _ < f θ ^ w := Real.rpow_lt_rpow (Real.rpow_nonneg hs0 w⁻¹) hθ hw_pos
    exact not_lt_of_ge (le_csSup hbdd (Set.mem_range_self θ)) hcontra

/-- Exact multiplicative fusion $f(\theta)^w \cdot f(\theta)^{1 - w} = f(\theta)$ for
nonnegative $f \ge 0$ and $w \in [0, 1]$. -/
theorem temperPossibility_mul_sub {f : Θ → ℝ} (hf : ∀ θ, 0 ≤ f θ) {w : ℝ}
    (hw : w ∈ Set.Icc 0 1) (θ : Θ) :
    temperPossibility w f θ * temperPossibility (1 - w) f θ = f θ := by
  simp only [temperPossibility_apply]
  rcases (hf θ).eq_or_lt with h0 | hpos
  · rw [← h0]; rcases hw.1.eq_or_lt with rfl | hw_pos
    · simp
    · rw [Real.zero_rpow hw_pos.ne', zero_mul]
  · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]

/-- Decentralised possibilistic split and exact fusion: for $w \in [0, 1]$ and possibility
function $f$, $f^w$ and $f^{1-w}$ are possibility functions whose product recovers $f$. -/
theorem decentralised_split_fusion {f : Θ → ℝ} (hf : IsPossibilityFunction f) {w : ℝ}
    (hw : w ∈ Set.Icc 0 1) :
    IsPossibilityFunction (temperPossibility w f) ∧
      IsPossibilityFunction (temperPossibility (1 - w) f) ∧
      ∀ θ, temperPossibility w f θ * temperPossibility (1 - w) f θ = f θ :=
  ⟨isPossibilityFunction_temperPossibility hw.1 hf,
    isPossibilityFunction_temperPossibility (sub_nonneg.mpr hw.2) hf,
    temperPossibility_mul_sub hf.nonneg hw⟩

end PossibilityFunctions

/-! ### 2. Sup-normalised possibilistic Bayes' rule, relative evidence, and independence -/

section BayesRuleAndEvidence
variable {Θ Θ' : Type*}

/-- Possibilistic normalising consistency $c = \sup_{\vartheta \in \Theta} \pi(\vartheta)
L(\vartheta)$. -/
noncomputable def possibilisticConsistency (π L : Θ → ℝ) : ℝ :=
  sSup (Set.range fun ϑ ↦ π ϑ * L ϑ)
/-- Definitional unfolding of `possibilisticConsistency`. -/
theorem possibilisticConsistency_def (π L : Θ → ℝ) :
    possibilisticConsistency π L = sSup (Set.range fun ϑ ↦ π ϑ * L ϑ) := rfl
/-- Simp evaluation of `possibilisticConsistency`. -/
@[simp, grind =] theorem possibilisticConsistency_apply (π L : Θ → ℝ) :
    possibilisticConsistency π L = sSup (Set.range fun ϑ ↦ π ϑ * L ϑ) := rfl
/-- Bridge connecting `possibilisticConsistency` to `ProbabilityTheory.supIntegralReal`. -/
theorem possibilisticConsistency_eq_supIntegralReal (π L : Θ → ℝ) :
    possibilisticConsistency π L = ProbabilityTheory.supIntegralReal L π := rfl
/-- Symmetry `possibilisticConsistency π L = possibilisticConsistency L π`. -/
theorem possibilisticConsistency_comm (π L : Θ → ℝ) :
    possibilisticConsistency π L = possibilisticConsistency L π := by
  simp only [possibilisticConsistency_def, mul_comm]
/-- Pointwise bound `π θ * L θ ≤ possibilisticConsistency π L` when bounded above. -/
theorem le_possibilisticConsistency {π L : Θ → ℝ}
    (hbdd : BddAbove (Set.range fun ϑ ↦ π ϑ * L ϑ)) (θ : Θ) :
    π θ * L θ ≤ possibilisticConsistency π L := le_csSup hbdd (Set.mem_range_self θ)
/-- Strict positivity of `possibilisticConsistency π L` implies `Nonempty Θ`. -/
theorem nonempty_of_possibilisticConsistency_pos {π L : Θ → ℝ}
    (hc : 0 < possibilisticConsistency π L) : Nonempty Θ := by
  by_contra h; rw [not_nonempty_iff] at h
  have h0 : possibilisticConsistency π L = 0 := by
    rw [possibilisticConsistency_def]; simp [Set.range_eq_empty]
  linarith
/-- Upper boundedness of `ϑ ↦ π ϑ * L ϑ` when `π` is a possibility function and `L` is nonnegative
and bounded above. -/
theorem bddAbove_mul_of_isPossibilityFunction {π L : Θ → ℝ}
    (hπ : IsPossibilityFunction π) (hL0 : ∀ θ, 0 ≤ L θ) (hLbdd : BddAbove (Set.range L)) :
    BddAbove (Set.range fun ϑ ↦ π ϑ * L ϑ) := by
  obtain ⟨M, hM⟩ := hLbdd
  refine ⟨max M 0, by
    rintro _ ⟨ϑ, rfl⟩
    exact ((mul_le_mul_of_nonneg_right (hπ.le_one ϑ) (hL0 ϑ)).trans_eq (one_mul _)).trans
      ((hM ⟨ϑ, rfl⟩).trans (le_max_left M 0))⟩
/-- Strict positivity of `possibilisticConsistency π L` when `π` is a possibility function and `L`
is strictly positive and bounded above. -/
theorem possibilisticConsistency_pos_of_pos {π L : Θ → ℝ}
    (hπ : IsPossibilityFunction π) (hL : ∀ θ, 0 < L θ) (hLbdd : BddAbove (Set.range L)) :
    0 < possibilisticConsistency π L := by
  obtain ⟨θ₀, hθ₀⟩ := hπ.exists_gt (by norm_num : (1 / 2 : ℝ) < 1)
  exact (mul_pos (by linarith) (hL θ₀)).trans_le
    (le_possibilisticConsistency
      (bddAbove_mul_of_isPossibilityFunction hπ (fun θ ↦ (hL θ).le) hLbdd) θ₀)
/-- Positive right-factor scaling homogeneity of `possibilisticConsistency`. -/
theorem possibilisticConsistency_const_mul_right (π L : Θ → ℝ) {a : ℝ} (ha : 0 < a) :
    possibilisticConsistency π (fun θ ↦ a * L θ) = a * possibilisticConsistency π L := by
  have hfun : (fun ϑ ↦ π ϑ * (a * L ϑ)) = fun ϑ ↦ a * (π ϑ * L ϑ) := by ext ϑ; ring
  rw [possibilisticConsistency_def, possibilisticConsistency_def, hfun, sSup_range_const_mul _ ha]

/-- Sup-normalised possibilistic Bayes' rule
$\pi(\theta \mid y) = \frac{\pi(\theta) L(\theta)}{\sup_{\vartheta \in \Theta} \pi(\vartheta)
L(\vartheta)}$. -/
noncomputable def maxBayesUpdate (π L : Θ → ℝ) (θ : Θ) : ℝ :=
  (π θ * L θ) / sSup (Set.range fun ϑ ↦ π ϑ * L ϑ)
/-- Function-level unfolding of `maxBayesUpdate`. -/
theorem maxBayesUpdate_def (π L : Θ → ℝ) :
    maxBayesUpdate π L = fun θ ↦ (π θ * L θ) / sSup (Set.range fun ϑ ↦ π ϑ * L ϑ) := rfl
/-- Pointwise evaluation of `maxBayesUpdate`. -/
@[simp, grind =] theorem maxBayesUpdate_apply (π L : Θ → ℝ) (θ : Θ) :
    maxBayesUpdate π L θ = (π θ * L θ) / sSup (Set.range fun ϑ ↦ π ϑ * L ϑ) := rfl
/-- Expression of `maxBayesUpdate` with denominator `possibilisticConsistency π L`. -/
theorem maxBayesUpdate_eq_div_possibilisticConsistency (π L : Θ → ℝ) (θ : Θ) :
    maxBayesUpdate π L θ = (π θ * L θ) / possibilisticConsistency π L := rfl
/-- Multiplicative symmetry of prior and likelihood in `maxBayesUpdate`. -/
theorem maxBayesUpdate_comm (π L : Θ → ℝ) : maxBayesUpdate π L = maxBayesUpdate L π := by
  ext θ; simp only [maxBayesUpdate_apply, mul_comm]
/-- Invariance of `maxBayesUpdate` under positive scalar rescaling `L ↦ a • L` (`0 < a`). -/
theorem maxBayesUpdate_const_mul_right (π L : Θ → ℝ) {a : ℝ} (ha : 0 < a) :
    maxBayesUpdate π (fun θ ↦ a * L θ) = maxBayesUpdate π L := by
  ext θ
  rw [maxBayesUpdate_eq_div_possibilisticConsistency,
    maxBayesUpdate_eq_div_possibilisticConsistency, possibilisticConsistency_const_mul_right π L ha,
    show π θ * (a * L θ) = a * (π θ * L θ) by ring, mul_div_mul_left _ _ ha.ne']

/-- Whenever `π, L ≥ 0` have bounded-above product and strictly positive normalising consistency,
`maxBayesUpdate π L` is a possibility function. -/
theorem isPossibilityFunction_maxBayesUpdate {π L : Θ → ℝ}
    (hπ : ∀ θ, 0 ≤ π θ) (hL : ∀ θ, 0 ≤ L θ)
    (hbdd : BddAbove (Set.range fun ϑ ↦ π ϑ * L ϑ)) (hc : 0 < possibilisticConsistency π L) :
    IsPossibilityFunction (maxBayesUpdate π L) := by
  have := nonempty_of_possibilisticConsistency_pos hc
  have h0 : ∀ θ, 0 ≤ maxBayesUpdate π L θ := fun θ ↦
    div_nonneg (mul_nonneg (hπ θ) (hL θ)) hc.le
  have h1 : ∀ θ, maxBayesUpdate π L θ ≤ 1 := fun θ ↦
    (div_le_one hc).mpr (le_possibilisticConsistency hbdd θ)
  have hbdd_u : BddAbove (Set.range (maxBayesUpdate π L)) :=
    ⟨1, by rintro _ ⟨θ, rfl⟩; exact h1 θ⟩
  refine ⟨h0, hbdd_u, le_antisymm (csSup_le (Set.range_nonempty _)
    (by rintro _ ⟨θ, rfl⟩; exact h1 θ)) ?_⟩
  by_contra hlt; push Not at hlt
  have hmul : sSup (Set.range (maxBayesUpdate π L)) * possibilisticConsistency π L <
      possibilisticConsistency π L := by simpa using mul_lt_mul_of_pos_right hlt hc
  have hle : possibilisticConsistency π L ≤
      sSup (Set.range (maxBayesUpdate π L)) * possibilisticConsistency π L :=
    csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨θ, rfl⟩; exact (div_le_iff₀ hc).mp (le_csSup hbdd_u (Set.mem_range_self θ)))
  linarith

/-- Specialization of `isPossibilityFunction_maxBayesUpdate` for `IsPossibilityFunction π`. -/
theorem IsPossibilityFunction.isPossibilityFunction_maxBayesUpdate {π L : Θ → ℝ}
    (hπ : IsPossibilityFunction π) (hL0 : ∀ θ, 0 ≤ L θ) (hLbdd : BddAbove (Set.range L))
    (hc : 0 < possibilisticConsistency π L) : IsPossibilityFunction (maxBayesUpdate π L) :=
  Papers.arxiv_2607_08019.isPossibilityFunction_maxBayesUpdate hπ.nonneg hL0
    (bddAbove_mul_of_isPossibilityFunction hπ hL0 hLbdd) hc
/-- If `π` is a possibility function and `L` is strictly positive and bounded above, then
`maxBayesUpdate π L` is a possibility function. -/
theorem isPossibilityFunction_maxBayesUpdate_of_pos {π L : Θ → ℝ}
    (hπ : IsPossibilityFunction π) (hL : ∀ θ, 0 < L θ) (hLbdd : BddAbove (Set.range L)) :
    IsPossibilityFunction (maxBayesUpdate π L) :=
  hπ.isPossibilityFunction_maxBayesUpdate (fun θ ↦ (hL θ).le) hLbdd
    (possibilisticConsistency_pos_of_pos hπ hL hLbdd)
/-- Sup-normalised possibilistic fusion of `f ^ w` and `f ^ (1 - w)` recovers `f` on `[0, 1]`. -/
theorem decentralised_fusion_maxBayesUpdate {f : Θ → ℝ} (hf : IsPossibilityFunction f)
    {w : ℝ} (hw : w ∈ Set.Icc 0 1) :
    maxBayesUpdate (temperPossibility w f) (temperPossibility (1 - w) f) = f := by
  ext θ
  have hmul : (fun ϑ ↦ temperPossibility w f ϑ * temperPossibility (1 - w) f ϑ) = f :=
    funext (temperPossibility_mul_sub hf.nonneg hw)
  rw [maxBayesUpdate_apply, congrFun hmul θ, hmul, hf.sSup_eq_one, div_one]

/-- The infimum loss $m(y) = \inf_{\theta \in \Theta} \ell(\theta)$ over the parameter space. -/
noncomputable def lossInf (ℓ : Θ → ℝ) : ℝ := sInf (Set.range ℓ)
/-- Definitional unfolding of `lossInf`. -/
theorem lossInf_def (ℓ : Θ → ℝ) : lossInf ℓ = sInf (Set.range ℓ) := rfl
/-- Shifted loss nonnegativity `0 ≤ ℓ θ - lossInf ℓ` for any bounded-below loss `ℓ`. -/
theorem sub_lossInf_nonneg {ℓ : Θ → ℝ} (hℓ : BddBelow (Set.range ℓ)) (θ : Θ) :
    0 ≤ ℓ θ - lossInf ℓ := sub_nonneg.mpr (csInf_le hℓ (Set.mem_range_self θ))
/-- On `[Nonempty Θ]`, subtracting `lossInf ℓ` normalizes the infimum of `ℓ` to zero. -/
theorem sInf_range_sub_lossInf [Nonempty Θ] {ℓ : Θ → ℝ} (hℓ : BddBelow (Set.range ℓ)) :
    sInf (Set.range fun θ ↦ ℓ θ - lossInf ℓ) = 0 := by
  have hbdd : BddBelow (Set.range fun θ ↦ ℓ θ - lossInf ℓ) :=
    ⟨0, by rintro _ ⟨θ, rfl⟩; exact sub_lossInf_nonneg hℓ θ⟩
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) (by
    rintro _ ⟨θ, rfl⟩; exact sub_lossInf_nonneg hℓ θ))
  by_contra hgt; push Not at hgt
  have hle : lossInf ℓ + sInf (Set.range fun θ ↦ ℓ θ - lossInf ℓ) ≤ lossInf ℓ :=
    le_csInf (Set.range_nonempty ℓ) (by
      rintro _ ⟨θ, rfl⟩; have := csInf_le hbdd (Set.mem_range_self θ); linarith)
  linarith

/-- Relative evidence $h_y(\theta) = \exp(-(\ell(\theta) - \inf_\vartheta \ell(\vartheta)))$. -/
noncomputable def relativeEvidence (ℓ : Θ → ℝ) (θ : Θ) : ℝ := Real.exp (-(ℓ θ - lossInf ℓ))
/-- Function-level unfolding of `relativeEvidence`. -/
theorem relativeEvidence_def (ℓ : Θ → ℝ) :
    relativeEvidence ℓ = fun θ ↦ Real.exp (-(ℓ θ - lossInf ℓ)) := rfl
/-- Pointwise evaluation of `relativeEvidence`. -/
@[simp, grind =] theorem relativeEvidence_apply (ℓ : Θ → ℝ) (θ : Θ) :
    relativeEvidence ℓ θ = Real.exp (-(ℓ θ - lossInf ℓ)) := rfl
/-- Strict positivity `0 < relativeEvidence ℓ θ`. -/
theorem relativeEvidence_pos (ℓ : Θ → ℝ) (θ : Θ) : 0 < relativeEvidence ℓ θ := Real.exp_pos _
/-- Upper bound `relativeEvidence ℓ θ ≤ 1` for bounded-below losses. -/
theorem relativeEvidence_le_one {ℓ : Θ → ℝ} (hℓ : BddBelow (Set.range ℓ)) (θ : Θ) :
    relativeEvidence ℓ θ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_lossInf_nonneg hℓ θ))
/-- Every value of `relativeEvidence ℓ` lies in `Set.Ioc 0 1` when `ℓ` is bounded below. -/
theorem relativeEvidence_mem_Ioc {ℓ : Θ → ℝ} (hℓ : BddBelow (Set.range ℓ)) (θ : Θ) :
    relativeEvidence ℓ θ ∈ Set.Ioc 0 1 :=
  ⟨relativeEvidence_pos ℓ θ, relativeEvidence_le_one hℓ θ⟩
/-- On `[Nonempty Θ]`, `relativeEvidence ℓ` is a possibility function when `ℓ` is bounded below. -/
theorem isPossibilityFunction_relativeEvidence [Nonempty Θ] {ℓ : Θ → ℝ}
    (hℓ : BddBelow (Set.range ℓ)) : IsPossibilityFunction (relativeEvidence ℓ) := by
  have hbdd_sub : BddBelow (Set.range fun θ ↦ ℓ θ - lossInf ℓ) :=
    ⟨0, by rintro _ ⟨θ, rfl⟩; exact sub_lossInf_nonneg hℓ θ⟩
  refine isPossibilityFunction_iff_bounds.mpr ⟨fun θ ↦
    ⟨(relativeEvidence_pos ℓ θ).le, relativeEvidence_le_one hℓ θ⟩, ?_⟩
  rw [relativeEvidence_def, sSup_range_exp_neg hbdd_sub, sInf_range_sub_lossInf hℓ, neg_zero,
    Real.exp_zero]

/-- Tempered loss-based evidence $h_y^w(\theta) = \exp(-w(\ell(\theta) - \inf_\vartheta
\ell(\vartheta)))$. -/
noncomputable def temperedEvidence (w : ℝ) (ℓ : Θ → ℝ) (θ : Θ) : ℝ :=
  Real.exp (-w * (ℓ θ - lossInf ℓ))
/-- Function-level unfolding of `temperedEvidence`. -/
theorem temperedEvidence_def (w : ℝ) (ℓ : Θ → ℝ) :
    temperedEvidence w ℓ = fun θ ↦ Real.exp (-w * (ℓ θ - lossInf ℓ)) := rfl
/-- Pointwise evaluation of `temperedEvidence`. -/
@[simp, grind =] theorem temperedEvidence_apply (w : ℝ) (ℓ : Θ → ℝ) (θ : Θ) :
    temperedEvidence w ℓ θ = Real.exp (-w * (ℓ θ - lossInf ℓ)) := rfl
/-- Zero-strength tempered evidence equals `ignorancePossibility Θ`. -/
theorem temperedEvidence_zero (ℓ : Θ → ℝ) :
    temperedEvidence 0 ℓ = ignorancePossibility Θ := by ext θ; simp
/-- Unit-strength tempered evidence coincides with `relativeEvidence ℓ`. -/
theorem temperedEvidence_one (ℓ : Θ → ℝ) :
    temperedEvidence 1 ℓ = relativeEvidence ℓ := by ext θ; simp
/-- Power identity `temperedEvidence w ℓ = temperPossibility w (relativeEvidence ℓ)`. -/
theorem temperedEvidence_eq_temperPossibility_relativeEvidence (w : ℝ) (ℓ : Θ → ℝ) :
    temperedEvidence w ℓ = temperPossibility w (relativeEvidence ℓ) := by
  ext θ
  simp only [temperedEvidence_apply, temperPossibility_apply, relativeEvidence_apply,
    ← Real.exp_mul]
  ring_nf
/-- Strict positivity `0 < temperedEvidence w ℓ θ`. -/
theorem temperedEvidence_pos (w : ℝ) (ℓ : Θ → ℝ) (θ : Θ) :
    0 < temperedEvidence w ℓ θ := Real.exp_pos _
/-- Upper bound `temperedEvidence w ℓ θ ≤ 1` for bounded-below `ℓ` and `0 ≤ w`. -/
theorem temperedEvidence_le_one {w : ℝ} (hw : 0 ≤ w) {ℓ : Θ → ℝ}
    (hℓ : BddBelow (Set.range ℓ)) (θ : Θ) : temperedEvidence w ℓ θ ≤ 1 := by
  rw [temperedEvidence_apply, Real.exp_le_one_iff]; have := sub_lossInf_nonneg hℓ θ; nlinarith
/-- For bounded-below `ℓ` and `0 ≤ w`, `temperedEvidence w ℓ` takes values in `Set.Ioc 0 1`. -/
theorem temperedEvidence_mem_Ioc {w : ℝ} (hw : 0 ≤ w) {ℓ : Θ → ℝ}
    (hℓ : BddBelow (Set.range ℓ)) (θ : Θ) : temperedEvidence w ℓ θ ∈ Set.Ioc 0 1 :=
  ⟨temperedEvidence_pos w ℓ θ, temperedEvidence_le_one hw hℓ θ⟩
/-- Antitonicity of `temperedEvidence w ℓ θ` in `w` when `ℓ` is bounded below. -/
theorem temperedEvidence_anti_exponent {ℓ : Θ → ℝ} (hℓ : BddBelow (Set.range ℓ))
    {w₁ w₂ : ℝ} (hw : w₁ ≤ w₂) (θ : Θ) :
    temperedEvidence w₂ ℓ θ ≤ temperedEvidence w₁ ℓ θ := by
  rw [temperedEvidence_apply, temperedEvidence_apply]
  apply Real.exp_le_exp.mpr; have := sub_lossInf_nonneg hℓ θ; nlinarith
/-- On `[Nonempty Θ]`, `temperedEvidence w ℓ` is a possibility function for bounded-below `ℓ` and
`0 ≤ w`. -/
theorem isPossibilityFunction_temperedEvidence [Nonempty Θ] {w : ℝ} (hw : 0 ≤ w)
    {ℓ : Θ → ℝ} (hℓ : BddBelow (Set.range ℓ)) : IsPossibilityFunction (temperedEvidence w ℓ) := by
  rw [temperedEvidence_eq_temperPossibility_relativeEvidence]
  exact isPossibilityFunction_temperPossibility hw (isPossibilityFunction_relativeEvidence hℓ)

/-- Scale-shift invariance: updating `π` with `temperedEvidence w ℓ` agrees with the unshifted
Gibbs factor `θ ↦ exp (-w * ℓ θ)`. -/
theorem maxBayesUpdate_temperedEvidence_eq (π : Θ → ℝ) (w : ℝ) (ℓ : Θ → ℝ) :
    maxBayesUpdate π (temperedEvidence w ℓ) = maxBayesUpdate π (fun θ ↦ Real.exp (-w * ℓ θ)) := by
  have hfac : temperedEvidence w ℓ =
      fun θ ↦ Real.exp (w * lossInf ℓ) * Real.exp (-w * ℓ θ) := by
    ext θ; rw [temperedEvidence_apply, ← Real.exp_add]; congr 1; ring
  rw [hfac, maxBayesUpdate_const_mul_right π _ (Real.exp_pos (w * lossInf ℓ))]
/-- Strictly positive unshifted Gibbs normalising constant whenever `π` is a possibility function,
`ℓ` is bounded below, and `0 ≤ w`. -/
theorem possibilisticConsistency_exp_neg_mul_pos {π ℓ : Θ → ℝ}
    (hπ : IsPossibilityFunction π) (hℓ : BddBelow (Set.range ℓ)) {w : ℝ} (hw : 0 ≤ w) :
    0 < possibilisticConsistency π (fun θ ↦ Real.exp (-w * ℓ θ)) := by
  obtain ⟨m, hm⟩ := hℓ
  have hbdd : BddAbove (Set.range fun θ ↦ Real.exp (-w * ℓ θ)) := ⟨Real.exp (-w * m), by
    rintro _ ⟨θ, rfl⟩; apply Real.exp_le_exp.mpr; have hθ : m ≤ ℓ θ := hm ⟨θ, rfl⟩; nlinarith⟩
  exact possibilisticConsistency_pos_of_pos hπ (fun θ ↦ Real.exp_pos _) hbdd
/-- The sup-normalised Gibbs posterior with unshifted factor `θ ↦ exp (-w * ℓ θ)` is a possibility
function whenever `π` is a possibility function, `ℓ` is bounded below, and `0 ≤ w`. -/
theorem isPossibilityFunction_maxBayesUpdate_exp_neg_mul {π ℓ : Θ → ℝ}
    (hπ : IsPossibilityFunction π) (hℓ : BddBelow (Set.range ℓ)) {w : ℝ} (hw : 0 ≤ w) :
    IsPossibilityFunction (maxBayesUpdate π (fun θ ↦ Real.exp (-w * ℓ θ))) := by
  have := hπ.nonempty; rw [← maxBayesUpdate_temperedEvidence_eq]
  exact isPossibilityFunction_maxBayesUpdate_of_pos hπ (temperedEvidence_pos w ℓ)
    (isPossibilityFunction_temperedEvidence hw hℓ).bddAbove
/-- The sup-normalised posterior `maxBayesUpdate π (temperedEvidence w ℓ)` is a possibility
function whenever `π` is a possibility function, `ℓ` is bounded below, and `0 ≤ w`. -/
theorem isPossibilityFunction_maxBayesUpdate_temperedEvidence {π ℓ : Θ → ℝ}
    (hπ : IsPossibilityFunction π) (hℓ : BddBelow (Set.range ℓ)) {w : ℝ} (hw : 0 ≤ w) :
    IsPossibilityFunction (maxBayesUpdate π (temperedEvidence w ℓ)) := by
  rw [maxBayesUpdate_temperedEvidence_eq]
  exact isPossibilityFunction_maxBayesUpdate_exp_neg_mul hπ hℓ hw

/-- For a positive bounded-above likelihood `p` on `[Nonempty Θ]`, the log-loss `θ ↦ -log (p θ)`
has minimum `-log (sSup (Set.range p))`. -/
theorem lossInf_neg_log [Nonempty Θ] {p : Θ → ℝ}
    (hp : ∀ θ, 0 < p θ) (hbdd : BddAbove (Set.range p)) :
    lossInf (fun θ ↦ -Real.log (p θ)) = -Real.log (sSup (Set.range p)) := by
  obtain ⟨θ₀⟩ := (inferInstance : Nonempty Θ)
  have hsup_pos : 0 < sSup (Set.range p) :=
    (hp θ₀).trans_le (le_csSup hbdd (Set.mem_range_self θ₀))
  have hbdd_loss : BddBelow (Set.range fun θ ↦ -Real.log (p θ)) :=
    ⟨-Real.log (sSup (Set.range p)), by
      rintro _ ⟨θ, rfl⟩; exact neg_le_neg (Real.log_le_log (hp θ) (le_csSup hbdd ⟨θ, rfl⟩))⟩
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) (by
    rintro _ ⟨θ, rfl⟩; exact neg_le_neg (Real.log_le_log (hp θ) (le_csSup hbdd ⟨θ, rfl⟩))))
  have hsup_le : sSup (Set.range p) ≤ Real.exp (-lossInf (fun θ ↦ -Real.log (p θ))) := by
    refine csSup_le (Set.range_nonempty p) ?_
    rintro _ ⟨θ, rfl⟩
    have hθ : lossInf (fun θ ↦ -Real.log (p θ)) ≤ -Real.log (p θ) :=
      csInf_le hbdd_loss (Set.mem_range_self θ)
    rw [← Real.exp_log (hp θ)]; exact Real.exp_le_exp.mpr (by linarith)
  have hlog := (Real.log_le_log_iff hsup_pos (Real.exp_pos _)).mpr hsup_le
  rw [Real.log_exp] at hlog; linarith

/-- Under log-loss `ℓ θ = -log (p θ)` for positive bounded-above `p`, `relativeEvidence` recovers
`p θ / sSup (Set.range p)`. -/
theorem relativeEvidence_neg_log {p : Θ → ℝ}
    (hp : ∀ θ, 0 < p θ) (hbdd : BddAbove (Set.range p)) (θ : Θ) :
    relativeEvidence (fun ϑ ↦ -Real.log (p ϑ)) θ = p θ / sSup (Set.range p) := by
  have : Nonempty Θ := ⟨θ⟩
  have hsup_pos : 0 < sSup (Set.range p) := (hp θ).trans_le (le_csSup hbdd (Set.mem_range_self θ))
  rw [relativeEvidence_apply, lossInf_neg_log hp hbdd,
    show -(-Real.log (p θ) - -Real.log (sSup (Set.range p))) =
      Real.log (p θ) - Real.log (sSup (Set.range p)) by ring,
    Real.exp_sub, Real.exp_log (hp θ), Real.exp_log hsup_pos]
/-- Under log-loss `ℓ θ = -log (p θ)` for positive bounded-above `p`, `temperedEvidence w` equals
`(p θ / sSup (Set.range p)) ^ w`. -/
theorem temperedEvidence_neg_log {p : Θ → ℝ}
    (hp : ∀ θ, 0 < p θ) (hbdd : BddAbove (Set.range p)) (w : ℝ) (θ : Θ) :
    temperedEvidence w (fun ϑ ↦ -Real.log (p ϑ)) θ = (p θ / sSup (Set.range p)) ^ w := by
  rw [temperedEvidence_eq_temperPossibility_relativeEvidence, temperPossibility_apply,
    relativeEvidence_neg_log hp hbdd]
/-- Under log-loss `ℓ θ = -log (p θ)` with `p > 0`, `maxBayesUpdate` reduces to the tempered
prior-likelihood update `(p θ ^ w * π θ) / sup_ϑ (p ϑ ^ w * π ϑ)`. -/
theorem maxBayesUpdate_temperedEvidence_neg_log (π : Θ → ℝ) {p : Θ → ℝ}
    (hp : ∀ θ, 0 < p θ) (w : ℝ) (θ : Θ) :
    maxBayesUpdate π (temperedEvidence w (fun ϑ ↦ -Real.log (p ϑ))) θ =
      (p θ ^ w * π θ) / sSup (Set.range fun ϑ ↦ p ϑ ^ w * π ϑ) := by
  rw [maxBayesUpdate_temperedEvidence_eq, maxBayesUpdate_apply]
  have hprod : (fun ϑ ↦ π ϑ * Real.exp (-w * -Real.log (p ϑ))) =
      fun ϑ ↦ p ϑ ^ w * π ϑ := by
    ext ϑ; rw [mul_comm, Real.rpow_def_of_pos (hp ϑ) w]; congr 2; ring
  rw [congrFun hprod θ, hprod]
/-- Under log-loss `ℓ θ = -log (p θ)` with positive bounded-above `p` and `0 ≤ w`, the tempered
Bayes update of a possibility function `π` is a possibility function. -/
theorem isPossibilityFunction_maxBayesUpdate_neg_log {π p : Θ → ℝ}
    (hπ : IsPossibilityFunction π) (hp : ∀ θ, 0 < p θ) (hbdd : BddAbove (Set.range p))
    {w : ℝ} (hw : 0 ≤ w) :
    IsPossibilityFunction (maxBayesUpdate π (temperedEvidence w (fun ϑ ↦ -Real.log (p ϑ)))) := by
  obtain ⟨M, hM⟩ := hbdd
  have hℓ : BddBelow (Set.range fun ϑ ↦ -Real.log (p ϑ)) := ⟨-Real.log M, by
    rintro _ ⟨ϑ, rfl⟩; exact neg_le_neg (Real.log_le_log (hp ϑ) (hM ⟨ϑ, rfl⟩))⟩
  exact isPossibilityFunction_maxBayesUpdate_temperedEvidence hπ hℓ hw

/-- The Cartesian-product possibility profile `(f₁ ⊗ f₂)(θ, θ') = f₁ θ * f₂ θ'` on `Θ × Θ'`. -/
def productPossibility (f₁ : Θ → ℝ) (f₂ : Θ' → ℝ) (p : Θ × Θ') : ℝ := f₁ p.1 * f₂ p.2
/-- Function-level unfolding of `productPossibility`. -/
theorem productPossibility_def (f₁ : Θ → ℝ) (f₂ : Θ' → ℝ) :
    productPossibility f₁ f₂ = fun p ↦ f₁ p.1 * f₂ p.2 := rfl
/-- Pointwise evaluation of `productPossibility`. -/
@[simp, grind =] theorem productPossibility_apply (f₁ : Θ → ℝ) (f₂ : Θ' → ℝ) (p : Θ × Θ') :
    productPossibility f₁ f₂ p = f₁ p.1 * f₂ p.2 := rfl
/-- Product independence of a joint possibility profile `f : Θ × Θ' → ℝ`. -/
def IsProductIndependent (f : Θ × Θ' → ℝ) : Prop :=
  ∃ (f₁ : Θ → ℝ) (f₂ : Θ' → ℝ),
    IsPossibilityFunction f₁ ∧ IsPossibilityFunction f₂ ∧ ∀ p, f p = f₁ p.1 * f₂ p.2
/-- Definitional unfolding of `IsProductIndependent`. -/
theorem isProductIndependent_def (f : Θ × Θ' → ℝ) :
    IsProductIndependent f =
      ∃ (f₁ : Θ → ℝ) (f₂ : Θ' → ℝ),
        IsPossibilityFunction f₁ ∧ IsPossibilityFunction f₂ ∧ ∀ p, f p = f₁ p.1 * f₂ p.2 := rfl
/-- Characterization of `IsProductIndependent`. -/
@[simp, grind =] theorem isProductIndependent_iff {f : Θ × Θ' → ℝ} :
    IsProductIndependent f ↔
      ∃ (f₁ : Θ → ℝ) (f₂ : Θ' → ℝ),
        IsPossibilityFunction f₁ ∧ IsPossibilityFunction f₂ ∧ ∀ p, f p = f₁ p.1 * f₂ p.2 := Iff.rfl

/-- The product `productPossibility f₁ f₂` of two possibility functions is a joint possibility
function on `Θ × Θ'`. -/
theorem isPossibilityFunction_productPossibility {f₁ : Θ → ℝ} {f₂ : Θ' → ℝ}
    (hf₁ : IsPossibilityFunction f₁) (hf₂ : IsPossibilityFunction f₂) :
    IsPossibilityFunction (productPossibility f₁ f₂) := by
  have := hf₁.nonempty; have := hf₂.nonempty
  have h0 : ∀ p : Θ × Θ', 0 ≤ productPossibility f₁ f₂ p :=
    fun p ↦ mul_nonneg (hf₁.nonneg p.1) (hf₂.nonneg p.2)
  have h1 : ∀ p : Θ × Θ', productPossibility f₁ f₂ p ≤ 1 := fun p ↦
    (mul_le_of_le_one_left (hf₂.nonneg p.2) (hf₁.le_one p.1)).trans (hf₂.le_one p.2)
  have hbdd : BddAbove (Set.range (productPossibility f₁ f₂)) :=
    ⟨1, by rintro _ ⟨p, rfl⟩; exact h1 p⟩
  refine ⟨h0, hbdd, le_antisymm
    (csSup_le (Set.range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact h1 p)) ?_⟩
  by_contra hlt; push Not at hlt; obtain ⟨θ₀⟩ := hf₁.nonempty; obtain ⟨θ'₀⟩ := hf₂.nonempty
  have hs0 : 0 ≤ sSup (Set.range (productPossibility f₁ f₂)) :=
    (h0 (θ₀, θ'₀)).trans (le_csSup hbdd (Set.mem_range_self (θ₀, θ'₀)))
  have hsqrt_lt : Real.sqrt (sSup (Set.range (productPossibility f₁ f₂))) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  obtain ⟨θ, hθ⟩ := hf₁.exists_gt hsqrt_lt; obtain ⟨θ', hθ'⟩ := hf₂.exists_gt hsqrt_lt
  have hprod_gt : sSup (Set.range (productPossibility f₁ f₂)) < f₁ θ * f₂ θ' := by
    calc sSup (Set.range (productPossibility f₁ f₂))
        = Real.sqrt (sSup (Set.range (productPossibility f₁ f₂))) *
            Real.sqrt (sSup (Set.range (productPossibility f₁ f₂))) :=
          (Real.mul_self_sqrt hs0).symm
      _ < f₁ θ * f₂ θ' := mul_lt_mul'' hθ hθ' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact not_lt_of_ge (le_csSup hbdd (Set.mem_range_self (θ, θ'))) hprod_gt

/-- Every product-independent joint profile on `Θ × Θ'` is a possibility function. -/
theorem IsProductIndependent.isPossibilityFunction {f : Θ × Θ' → ℝ}
    (hf : IsProductIndependent f) : IsPossibilityFunction f := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfg⟩ := hf
  rw [show f = productPossibility f₁ f₂ from funext hfg]
  exact isPossibilityFunction_productPossibility hf₁ hf₂
/-- Taking the supremum over the second coordinate of `productPossibility f₁ f₂` recovers `f₁`. -/
theorem marginalFst_productPossibility {f₁ : Θ → ℝ} {f₂ : Θ' → ℝ}
    (hf₁ : ∀ θ, 0 ≤ f₁ θ) (hf₂ : IsPossibilityFunction f₂) (θ : Θ) :
    sSup (Set.range fun θ' ↦ productPossibility f₁ f₂ (θ, θ')) = f₁ θ := by
  simp only [productPossibility_apply]
  rw [sSup_range_const_mul_nonneg hf₂.bddAbove (hf₁ θ), hf₂.sSup_eq_one, mul_one]
/-- Taking the supremum over the first coordinate of `productPossibility f₁ f₂` recovers `f₂`. -/
theorem marginalSnd_productPossibility {f₁ : Θ → ℝ} {f₂ : Θ' → ℝ}
    (hf₁ : IsPossibilityFunction f₁) (hf₂ : ∀ θ', 0 ≤ f₂ θ') (θ' : Θ') :
    sSup (Set.range fun θ ↦ productPossibility f₁ f₂ (θ, θ')) = f₂ θ' := by
  have hcomm : (fun θ ↦ productPossibility f₁ f₂ (θ, θ')) = fun θ ↦ f₂ θ' * f₁ θ := by
    ext θ; simp [mul_comm]
  rw [hcomm, sSup_range_const_mul_nonneg hf₁.bddAbove (hf₂ θ'), hf₁.sSup_eq_one, mul_one]
/-- `ProbabilityTheory.marginalPossibilityFstReal` of `productPossibility f₁ f₂` recovers `f₁`. -/
theorem marginalPossibilityFstReal_productPossibility {f₁ : Θ → ℝ} {f₂ : Θ' → ℝ}
    (hf₁ : ∀ θ, 0 ≤ f₁ θ) (hf₂ : IsPossibilityFunction f₂) :
    ProbabilityTheory.marginalPossibilityFstReal (productPossibility f₁ f₂) = f₁ := by
  ext θ
  rw [ProbabilityTheory.marginalPossibilityFstReal_apply, ← marginalFst_productPossibility hf₁ hf₂]
/-- `ProbabilityTheory.marginalPossibilitySndReal` of `productPossibility f₁ f₂` recovers `f₂`. -/
theorem marginalPossibilitySndReal_productPossibility {f₁ : Θ → ℝ} {f₂ : Θ' → ℝ}
    (hf₁ : IsPossibilityFunction f₁) (hf₂ : ∀ θ', 0 ≤ f₂ θ') :
    ProbabilityTheory.marginalPossibilitySndReal (productPossibility f₁ f₂) = f₂ := by
  ext θ'
  rw [ProbabilityTheory.marginalPossibilitySndReal_apply, ← marginalSnd_productPossibility hf₁ hf₂]
/-- Factors `f₁, f₂` in a product-independent decomposition are uniquely the marginals of `f`. -/
theorem IsProductIndependent.eq_marginals {f : Θ × Θ' → ℝ} {f₁ : Θ → ℝ} {f₂ : Θ' → ℝ}
    (hf₁ : IsPossibilityFunction f₁) (hf₂ : IsPossibilityFunction f₂)
    (hfg : ∀ p, f p = f₁ p.1 * f₂ p.2) :
    f₁ = (fun θ ↦ sSup (Set.range fun θ' ↦ f (θ, θ'))) ∧
      f₂ = (fun θ' ↦ sSup (Set.range fun θ ↦ f (θ, θ'))) := by
  have heq : f = productPossibility f₁ f₂ := funext hfg; subst heq
  exact ⟨funext fun θ ↦ (marginalFst_productPossibility hf₁.nonneg hf₂ θ).symm,
    funext fun θ' ↦ (marginalSnd_productPossibility hf₁ hf₂.nonneg θ').symm⟩
/-- Diagonal possibility of `productPossibility f₁ f₂` equals `possibilisticConsistency f₁ f₂`. -/
theorem possSetReal_diagonal_productPossibility (f₁ f₂ : Θ → ℝ) :
    ProbabilityTheory.possSetReal (productPossibility f₁ f₂) {p : Θ × Θ | p.1 = p.2} =
      possibilisticConsistency f₁ f₂ := by
  rw [ProbabilityTheory.possSetReal_apply, possibilisticConsistency_def]; congr 1; ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, productPossibility_apply]
  refine ⟨?_, fun ⟨a, hy⟩ ↦ ⟨(a, a), rfl, hy⟩⟩
  rintro ⟨⟨a, b⟩, hab, hy⟩; dsimp only at hab; subst hab; exact ⟨a, hy⟩
/-- Sup-normalised conditioning of a joint profile `J : Θ × Θ → ℝ` on `{p | p.1 = p.2}`. -/
noncomputable def diagonalConditioning (J : Θ × Θ → ℝ) (θ : Θ) : ℝ :=
  J (θ, θ) / ProbabilityTheory.possSetReal J {p : Θ × Θ | p.1 = p.2}
/-- Function-level unfolding of `diagonalConditioning`. -/
theorem diagonalConditioning_def (J : Θ × Θ → ℝ) :
    diagonalConditioning J =
      fun θ ↦ J (θ, θ) / ProbabilityTheory.possSetReal J {p : Θ × Θ | p.1 = p.2} := rfl
/-- Pointwise evaluation of `diagonalConditioning`. -/
@[simp, grind =] theorem diagonalConditioning_apply (J : Θ × Θ → ℝ) (θ : Θ) :
    diagonalConditioning J θ =
      J (θ, θ) / ProbabilityTheory.possSetReal J {p : Θ × Θ | p.1 = p.2} := rfl
/-- Conditioning `productPossibility f₁ f₂` on the diagonal recovers `maxBayesUpdate f₁ f₂`. -/
theorem diagonalConditioning_productPossibility (f₁ f₂ : Θ → ℝ) :
    diagonalConditioning (productPossibility f₁ f₂) = maxBayesUpdate f₁ f₂ := by
  ext θ; rw [diagonalConditioning_apply, possSetReal_diagonal_productPossibility,
    productPossibility_apply, maxBayesUpdate_eq_div_possibilisticConsistency]
/-- Combining independent `temperedEvidence w ℓ` and `π` on the diagonal recovers `maxBayesUpdate
π (temperedEvidence w ℓ)`. -/
theorem diagonalConditioning_temperedEvidence_prior (π ℓ : Θ → ℝ) (w : ℝ) :
    diagonalConditioning (productPossibility (temperedEvidence w ℓ) π) =
      maxBayesUpdate π (temperedEvidence w ℓ) := by
  rw [diagonalConditioning_productPossibility, maxBayesUpdate_comm]

end BayesRuleAndEvidence

/-! ### 3. Non-identifiability of epistemic strength from consistency -/

section StrengthNonIdentifiability
variable {Θ : Type*}

/-- Tempered normalising consistency $c(\beta, w) = \sup_{\theta \in \Theta} \pi(\theta)^\beta
h_y(\theta)^w$ for prior strength $\beta$ and evidence strength $w$. -/
noncomputable def temperedConsistency (π ℓ : Θ → ℝ) (β w : ℝ) : ℝ :=
  possibilisticConsistency (temperPossibility β π) (temperedEvidence w ℓ)
/-- Definitional unfolding of `temperedConsistency`. -/
theorem temperedConsistency_def (π ℓ : Θ → ℝ) (β w : ℝ) :
    temperedConsistency π ℓ β w =
      possibilisticConsistency (temperPossibility β π) (temperedEvidence w ℓ) := rfl
/-- Strict positivity `0 < temperedConsistency π ℓ β w` for `IsPossibilityFunction π`,
bounded-below `ℓ`, and `β, w ≥ 0`. -/
theorem temperedConsistency_pos {π ℓ : Θ → ℝ} (hπ : IsPossibilityFunction π)
    (hℓ : BddBelow (Set.range ℓ)) {β w : ℝ} (hβ : 0 ≤ β) (hw : 0 ≤ w) :
    0 < temperedConsistency π ℓ β w := by
  have := hπ.nonempty
  exact possibilisticConsistency_pos_of_pos (isPossibilityFunction_temperPossibility hβ hπ)
    (temperedEvidence_pos w ℓ) (isPossibilityFunction_temperedEvidence hw hℓ).bddAbove
/-- Upper bound `temperedConsistency π ℓ β w ≤ 1` for `IsPossibilityFunction π`, bounded-below
`ℓ`, and `β, w ≥ 0`. -/
theorem temperedConsistency_le_one {π ℓ : Θ → ℝ} (hπ : IsPossibilityFunction π)
    (hℓ : BddBelow (Set.range ℓ)) {β w : ℝ} (hβ : 0 ≤ β) (hw : 0 ≤ w) :
    temperedConsistency π ℓ β w ≤ 1 := by
  have := hπ.nonempty
  have hπβ := isPossibilityFunction_temperPossibility hβ hπ
  have hℓw := isPossibilityFunction_temperedEvidence hw hℓ
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨θ, rfl⟩
  exact (mul_le_of_le_one_left (hℓw.nonneg θ) (hπβ.le_one θ)).trans (hℓw.le_one θ)
/-- `temperedConsistency π ℓ β w ∈ Set.Ioc 0 1` for `IsPossibilityFunction π`, bounded-below `ℓ`,
and `β, w ≥ 0`. -/
theorem temperedConsistency_mem_Ioc {π ℓ : Θ → ℝ} (hπ : IsPossibilityFunction π)
    (hℓ : BddBelow (Set.range ℓ)) {β w : ℝ} (hβ : 0 ≤ β) (hw : 0 ≤ w) :
    temperedConsistency π ℓ β w ∈ Set.Ioc 0 1 :=
  ⟨temperedConsistency_pos hπ hℓ hβ hw, temperedConsistency_le_one hπ hℓ hβ hw⟩
/-- At `β = 0` and `w = 0`, `temperedConsistency π ℓ 0 0 = 1` on `[Nonempty Θ]`. -/
theorem temperedConsistency_zero_zero [Nonempty Θ] (π ℓ : Θ → ℝ) :
    temperedConsistency π ℓ 0 0 = 1 := by
  rw [temperedConsistency_def, temperPossibility_zero, temperedEvidence_zero]
  have h1 : (fun ϑ : Θ ↦ ignorancePossibility Θ ϑ * ignorancePossibility Θ ϑ) =
      ignorancePossibility Θ := by ext ϑ; simp
  rw [possibilisticConsistency_def, h1, isPossibilityFunction_ignorancePossibility.sSup_eq_one]

/-- Log-infimum representation $c(\beta, w) = \exp(-\inf_{\theta \in \Theta} [\beta(-\log
\pi(\theta)) + w(\ell(\theta) - \inf \ell)])$ for $\pi > 0$ and bounded-below $\ell$. -/
theorem temperedConsistency_eq_exp_neg_sInf {π ℓ : Θ → ℝ}
    (hπ : IsPossibilityFunction π) (hπ_pos : ∀ θ, 0 < π θ)
    (hℓ : BddBelow (Set.range ℓ)) {β w : ℝ} (hβ : 0 ≤ β) (hw : 0 ≤ w) :
    temperedConsistency π ℓ β w =
      Real.exp (-sInf (Set.range fun θ ↦ β * (-Real.log (π θ)) + w * (ℓ θ - lossInf ℓ))) := by
  have := hπ.nonempty
  have hR0 : ∀ θ, 0 ≤ -Real.log (π θ) :=
    fun θ ↦ neg_nonneg.mpr (Real.log_nonpos (hπ_pos θ).le (hπ.le_one θ))
  have hobj_bdd : BddBelow (Set.range fun θ ↦ β * (-Real.log (π θ)) + w * (ℓ θ - lossInf ℓ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨θ, rfl⟩
    exact add_nonneg (mul_nonneg hβ (hR0 θ)) (mul_nonneg hw (sub_lossInf_nonneg hℓ θ))
  have hfun : (fun ϑ ↦ temperPossibility β π ϑ * temperedEvidence w ℓ ϑ) =
      fun ϑ ↦ Real.exp (-(β * (-Real.log (π ϑ)) + w * (ℓ ϑ - lossInf ℓ))) := by
    ext ϑ; rw [temperPossibility_apply, temperedEvidence_apply,
      Real.rpow_def_of_pos (hπ_pos ϑ) β, ← Real.exp_add]; congr 1; ring
  rw [temperedConsistency_def, possibilisticConsistency_def, hfun, sSup_range_exp_neg hobj_bdd]

/-- Joint antitonicity of `temperedConsistency π ℓ β w` in `β ≥ 0` and `w ≥ 0` for arbitrary
possibility functions `π` (allowing zeros) and bounded-below `ℓ`. -/
theorem temperedConsistency_anti {π ℓ : Θ → ℝ} (hπ : IsPossibilityFunction π)
    (hℓ : BddBelow (Set.range ℓ)) {β₁ β₂ w₁ w₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) :
    temperedConsistency π ℓ β₂ w₂ ≤ temperedConsistency π ℓ β₁ w₁ := by
  have := hπ.nonempty
  have hπ₁ := isPossibilityFunction_temperPossibility hβ₁ hπ
  have hℓ₁ := isPossibilityFunction_temperedEvidence hw₁ hℓ
  have hbdd₁ := bddAbove_mul_of_isPossibilityFunction hπ₁ hℓ₁.nonneg hℓ₁.bddAbove
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨θ, rfl⟩
  exact (mul_le_mul (temperPossibility_anti_exponent hπ.nonneg hπ.le_one hβ₁ hβ θ)
    (temperedEvidence_anti_exponent hℓ hw θ) (temperedEvidence_pos w₂ ℓ θ).le
    (hπ₁.nonneg θ)).trans (le_csSup hbdd₁ (Set.mem_range_self θ))
/-- Antitonicity of `temperedConsistency` in the prior strength `β ≥ 0`. -/
theorem temperedConsistency_anti_left {π ℓ : Θ → ℝ} (hπ : IsPossibilityFunction π)
    (hℓ : BddBelow (Set.range ℓ)) {β₁ β₂ w : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hw : 0 ≤ w) :
    temperedConsistency π ℓ β₂ w ≤ temperedConsistency π ℓ β₁ w :=
  temperedConsistency_anti hπ hℓ hβ₁ hβ hw le_rfl
/-- Antitonicity of `temperedConsistency` in the evidence learning rate `w ≥ 0`. -/
theorem temperedConsistency_anti_right {π ℓ : Θ → ℝ} (hπ : IsPossibilityFunction π)
    (hℓ : BddBelow (Set.range ℓ)) {β w₁ w₂ : ℝ} (hβ : 0 ≤ β) (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) :
    temperedConsistency π ℓ β w₂ ≤ temperedConsistency π ℓ β w₁ :=
  temperedConsistency_anti hπ hℓ hβ le_rfl hw₁ hw
/-- `temperedConsistency` attains its global maximum `1` at `β = 0, w = 0`. -/
theorem temperedConsistency_le_zero_zero {π ℓ : Θ → ℝ} (hπ : IsPossibilityFunction π)
    (hℓ : BddBelow (Set.range ℓ)) {β w : ℝ} (hβ : 0 ≤ β) (hw : 0 ≤ w) :
    temperedConsistency π ℓ β w ≤ temperedConsistency π ℓ 0 0 := by
  have := hπ.nonempty
  simpa [temperedConsistency_zero_zero] using temperedConsistency_le_one hπ hℓ hβ hw

end StrengthNonIdentifiability

/-! ### 4. Regulariser priors, `(λ, s)` reparametrisation, mode invariance, and `α`-cuts -/

section RegulariserReparametrisation
variable {Θ : Type*}

/-- Regulariser-induced prior profile $\pi_\beta(\theta) = \exp(-\beta R(\theta))$. -/
noncomputable def regulariserPrior (R : Θ → ℝ) (β : ℝ) (θ : Θ) : ℝ := Real.exp (-β * R θ)
/-- Function-level unfolding of `regulariserPrior`. -/
theorem regulariserPrior_def (R : Θ → ℝ) (β : ℝ) :
    regulariserPrior R β = fun θ ↦ Real.exp (-β * R θ) := rfl
/-- Pointwise evaluation of `regulariserPrior`. -/
@[simp, grind =] theorem regulariserPrior_apply (R : Θ → ℝ) (β : ℝ) (θ : Θ) :
    regulariserPrior R β θ = Real.exp (-β * R θ) := rfl
/-- Strict positivity `0 < regulariserPrior R β θ`. -/
theorem regulariserPrior_pos (R : Θ → ℝ) (β : ℝ) (θ : Θ) :
    0 < regulariserPrior R β θ := Real.exp_pos _
/-- Upper bound `regulariserPrior R β θ ≤ 1` for `R ≥ 0` and `β ≥ 0`. -/
theorem regulariserPrior_le_one {R : Θ → ℝ} (hR0 : ∀ θ, 0 ≤ R θ) {β : ℝ} (hβ : 0 ≤ β) (θ : Θ) :
    regulariserPrior R β θ ≤ 1 := by
  rw [regulariserPrior_apply, Real.exp_le_one_iff]; have := hR0 θ; nlinarith
/-- On `[Nonempty Θ]`, for `R ≥ 0` with `sInf (Set.range R) = 0` and `β ≥ 0`, `regulariserPrior R β`
is a possibility function. -/
theorem isPossibilityFunction_regulariserPrior [Nonempty Θ] {R : Θ → ℝ}
    (hR0 : ∀ θ, 0 ≤ R θ) (hRinf : sInf (Set.range R) = 0) {β : ℝ} (hβ : 0 ≤ β) :
    IsPossibilityFunction (regulariserPrior R β) := by
  have hRbdd : BddBelow (Set.range R) := ⟨0, by rintro _ ⟨θ, rfl⟩; exact hR0 θ⟩
  have hβR_bdd : BddBelow (Set.range fun θ ↦ β * R θ) :=
    ⟨0, by rintro _ ⟨θ, rfl⟩; exact mul_nonneg hβ (hR0 θ)⟩
  refine isPossibilityFunction_iff_bounds.mpr
    ⟨fun θ ↦ ⟨(regulariserPrior_pos R β θ).le, regulariserPrior_le_one hR0 hβ θ⟩, ?_⟩
  have hfun : regulariserPrior R β = fun θ ↦ Real.exp (-(β * R θ)) := by
    ext θ; rw [regulariserPrior_apply]; ring_nf
  rw [hfun, sSup_range_exp_neg hβR_bdd, sInf_range_const_mul_nonneg hRbdd hβ, hRinf, mul_zero,
    neg_zero, Real.exp_zero]

/-- The relative-weight penalised objective $Q_\lambda(\theta) = \lambda R(\theta) + (\ell(\theta)
- \inf_\vartheta \ell(\vartheta))$. -/
noncomputable def penalisedObjective (R ℓ : Θ → ℝ) (lam : ℝ) (θ : Θ) : ℝ :=
  lam * R θ + (ℓ θ - lossInf ℓ)
/-- Function-level unfolding of `penalisedObjective`. -/
theorem penalisedObjective_def (R ℓ : Θ → ℝ) (lam : ℝ) :
    penalisedObjective R ℓ lam = fun θ ↦ lam * R θ + (ℓ θ - lossInf ℓ) := rfl
/-- Pointwise evaluation of `penalisedObjective`. -/
@[simp, grind =] theorem penalisedObjective_apply (R ℓ : Θ → ℝ) (lam : ℝ) (θ : Θ) :
    penalisedObjective R ℓ lam θ = lam * R θ + (ℓ θ - lossInf ℓ) := rfl
/-- Pointwise nonnegativity `0 ≤ penalisedObjective R ℓ lam θ` for `R ≥ 0`, bounded-below `ℓ`, and
`lam ≥ 0`. -/
theorem penalisedObjective_nonneg {R ℓ : Θ → ℝ} (hR0 : ∀ θ, 0 ≤ R θ)
    (hℓ : BddBelow (Set.range ℓ)) {lam : ℝ} (hlam : 0 ≤ lam) (θ : Θ) :
    0 ≤ penalisedObjective R ℓ lam θ :=
  add_nonneg (mul_nonneg hlam (hR0 θ)) (sub_lossInf_nonneg hℓ θ)
/-- Lower boundedness of `Set.range (penalisedObjective R ℓ lam)`. -/
theorem bddBelow_range_penalisedObjective {R ℓ : Θ → ℝ} (hR0 : ∀ θ, 0 ≤ R θ)
    (hℓ : BddBelow (Set.range ℓ)) {lam : ℝ} (hlam : 0 ≤ lam) :
    BddBelow (Set.range (penalisedObjective R ℓ lam)) :=
  ⟨0, by rintro _ ⟨θ, rfl⟩; exact penalisedObjective_nonneg hR0 hℓ hlam θ⟩

/-- Exact exponential representation of the $(\lambda, s)$-reparametrised posterior:
$\pi(\theta \mid y) = \exp(-s [Q_\lambda(\theta) - \inf_\vartheta Q_\lambda(\vartheta)])$. -/
theorem maxBayesUpdate_regulariserPrior_eq_exp {R ℓ : Θ → ℝ}
    (hR0 : ∀ θ, 0 ≤ R θ) (hℓ : BddBelow (Set.range ℓ))
    {lam s : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s) (θ : Θ) :
    maxBayesUpdate (regulariserPrior R (lam * s)) (temperedEvidence s ℓ) θ =
      Real.exp (-s * (penalisedObjective R ℓ lam θ -
        sInf (Set.range (penalisedObjective R ℓ lam)))) := by
  have : Nonempty Θ := ⟨θ⟩
  have hQbdd := bddBelow_range_penalisedObjective hR0 hℓ hlam
  have hsQbdd : BddBelow (Set.range fun ϑ ↦ s * penalisedObjective R ℓ lam ϑ) :=
    ⟨0, by rintro _ ⟨ϑ, rfl⟩; exact mul_nonneg hs (penalisedObjective_nonneg hR0 hℓ hlam ϑ)⟩
  have hprod : (fun ϑ ↦ regulariserPrior R (lam * s) ϑ * temperedEvidence s ℓ ϑ) =
      fun ϑ ↦ Real.exp (-(s * penalisedObjective R ℓ lam ϑ)) := by
    ext ϑ; rw [regulariserPrior_apply, temperedEvidence_apply, penalisedObjective_apply,
      ← Real.exp_add]; congr 1; ring
  rw [maxBayesUpdate_apply, congrFun hprod θ, hprod, sSup_range_exp_neg hsQbdd,
    sInf_range_const_mul_nonneg hQbdd hs, ← Real.exp_sub]; congr 1; ring
/-- Unit-strength specialization ($s = 1$) of the regulariser-loss posterior. -/
theorem maxBayesUpdate_regulariserPrior_unit {R ℓ : Θ → ℝ}
    (hR0 : ∀ θ, 0 ≤ R θ) (hℓ : BddBelow (Set.range ℓ)) {lam : ℝ} (hlam : 0 ≤ lam) (θ : Θ) :
    maxBayesUpdate (regulariserPrior R lam) (temperedEvidence 1 ℓ) θ =
      Real.exp (-(penalisedObjective R ℓ lam θ -
        sInf (Set.range (penalisedObjective R ℓ lam)))) := by
  simpa using maxBayesUpdate_regulariserPrior_eq_exp hR0 hℓ hlam zero_le_one θ
/-- Exact $(\lambda, s)$ power decomposition: the posterior at $(\beta = \lambda s, w = s)$ equals
the $s$-th power of the unit-strength posterior determined by $\lambda$ alone. -/
theorem maxBayesUpdate_regulariserPrior_eq_temperPossibility {R ℓ : Θ → ℝ}
    (hR0 : ∀ θ, 0 ≤ R θ) (hℓ : BddBelow (Set.range ℓ))
    {lam s : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s) (θ : Θ) :
    maxBayesUpdate (regulariserPrior R (lam * s)) (temperedEvidence s ℓ) θ =
      temperPossibility s (maxBayesUpdate (regulariserPrior R lam) (temperedEvidence 1 ℓ)) θ := by
  rw [maxBayesUpdate_regulariserPrior_eq_exp hR0 hℓ hlam hs θ, temperPossibility_apply,
    maxBayesUpdate_regulariserPrior_unit hR0 hℓ hlam θ, ← Real.exp_mul]; congr 1; ring
/-- Function-level $(\lambda, s)$ power decomposition of the regulariser-loss posterior. -/
theorem maxBayesUpdate_regulariserPrior_eq_temperPossibility_fun {R ℓ : Θ → ℝ}
    (hR0 : ∀ θ, 0 ≤ R θ) (hℓ : BddBelow (Set.range ℓ))
    {lam s : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s) :
    maxBayesUpdate (regulariserPrior R (lam * s)) (temperedEvidence s ℓ) =
      temperPossibility s (maxBayesUpdate (regulariserPrior R lam) (temperedEvidence 1 ℓ)) :=
  funext (maxBayesUpdate_regulariserPrior_eq_temperPossibility hR0 hℓ hlam hs)

/-- Rescaling `penalisedObjective R ℓ lam` by `s > 0` preserves global minimisers pointwise. -/
theorem isMinOn_const_mul_penalisedObjective_iff (R ℓ : Θ → ℝ) (lam : ℝ) {s : ℝ} (hs : 0 < s)
    (θ : Θ) :
    IsMinOn (fun ϑ ↦ s * penalisedObjective R ℓ lam ϑ) Set.univ θ ↔
      IsMinOn (penalisedObjective R ℓ lam) Set.univ θ := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left]
  exact ⟨fun h ϑ ↦ (mul_le_mul_iff_right₀ hs).mp (h ϑ),
    fun h ϑ ↦ mul_le_mul_of_nonneg_left (h ϑ) hs.le⟩
/-- Mode invariance in `s > 0`: the minimiser set of `ϑ ↦ s * penalisedObjective R ℓ lam ϑ`
depends solely on `lam`. -/
theorem setOf_isMinOn_const_mul_penalisedObjective (R ℓ : Θ → ℝ) (lam : ℝ) {s : ℝ} (hs : 0 < s) :
    {θ : Θ | IsMinOn (fun ϑ ↦ s * penalisedObjective R ℓ lam ϑ) Set.univ θ} =
      {θ : Θ | IsMinOn (penalisedObjective R ℓ lam) Set.univ θ} := by
  ext θ; exact isMinOn_const_mul_penalisedObjective_iff R ℓ lam hs θ
/-- For `s > 0`, `θ` attains posterior possibility `1` iff `θ` minimises `penalisedObjective`. -/
theorem maxBayesUpdate_regulariserPrior_eq_one_iff_isMinOn {R ℓ : Θ → ℝ}
    (hR0 : ∀ θ, 0 ≤ R θ) (hℓ : BddBelow (Set.range ℓ))
    {lam s : ℝ} (hlam : 0 ≤ lam) (hs : 0 < s) (θ : Θ) :
    maxBayesUpdate (regulariserPrior R (lam * s)) (temperedEvidence s ℓ) θ = 1 ↔
      IsMinOn (penalisedObjective R ℓ lam) Set.univ θ := by
  have hQbdd := bddBelow_range_penalisedObjective hR0 hℓ hlam
  rw [maxBayesUpdate_regulariserPrior_eq_exp hR0 hℓ hlam hs.le θ, Real.exp_eq_one_iff,
    mul_eq_zero, neg_eq_zero, sub_eq_zero]
  simp only [hs.ne', false_or, IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ,
    forall_true_left]
  refine ⟨fun h ϑ ↦ h ▸ csInf_le hQbdd (Set.mem_range_self ϑ), fun h ↦ le_antisymm ?_ ?_⟩
  · exact le_csInf ⟨penalisedObjective R ℓ lam θ, ⟨θ, rfl⟩⟩ (by rintro _ ⟨ϑ, rfl⟩; exact h ϑ)
  · exact csInf_le hQbdd (Set.mem_range_self θ)
/-- The set of posterior modes `{θ | post_s θ = 1}` equals `arg min (penalisedObjective R ℓ lam)`
for every `s > 0`. -/
theorem setOf_maxBayesUpdate_regulariserPrior_eq_one {R ℓ : Θ → ℝ}
    (hR0 : ∀ θ, 0 ≤ R θ) (hℓ : BddBelow (Set.range ℓ))
    {lam s : ℝ} (hlam : 0 ≤ lam) (hs : 0 < s) :
    {θ : Θ | maxBayesUpdate (regulariserPrior R (lam * s)) (temperedEvidence s ℓ) θ = 1} =
      {θ : Θ | IsMinOn (penalisedObjective R ℓ lam) Set.univ θ} := by
  ext θ; exact maxBayesUpdate_regulariserPrior_eq_one_iff_isMinOn hR0 hℓ hlam hs θ
/-- Posterior-mode invariance across positive overall strengths `s₁, s₂ > 0`. -/
theorem setOf_maxBayesUpdate_regulariserPrior_eq_one_indep {R ℓ : Θ → ℝ}
    (hR0 : ∀ θ, 0 ≤ R θ) (hℓ : BddBelow (Set.range ℓ))
    {lam s₁ s₂ : ℝ} (hlam : 0 ≤ lam) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    {θ : Θ | maxBayesUpdate (regulariserPrior R (lam * s₁)) (temperedEvidence s₁ ℓ) θ = 1} =
      {θ : Θ | maxBayesUpdate (regulariserPrior R (lam * s₂)) (temperedEvidence s₂ ℓ) θ = 1} := by
  rw [setOf_maxBayesUpdate_regulariserPrior_eq_one hR0 hℓ hlam hs₁,
    setOf_maxBayesUpdate_regulariserPrior_eq_one hR0 hℓ hlam hs₂]

/-- Upper $\alpha$-cut $\{\theta \in \Theta : \alpha \le \pi(\theta)\}$ at level $\alpha$. -/
def alphaCut (π : Θ → ℝ) (α : ℝ) : Set Θ := {θ : Θ | α ≤ π θ}
/-- Definitional unfolding of `alphaCut`. -/
theorem alphaCut_def (π : Θ → ℝ) (α : ℝ) : alphaCut π α = {θ : Θ | α ≤ π θ} := rfl
/-- Membership characterization `θ ∈ alphaCut π α ↔ α ≤ π θ`. -/
@[simp, grind =] theorem mem_alphaCut_iff {π : Θ → ℝ} {α : ℝ} {θ : Θ} :
    θ ∈ alphaCut π α ↔ α ≤ π θ := Iff.rfl
/-- Nestedness of `alphaCut π α` as `α` increases. -/
theorem alphaCut_antitone_level (π : Θ → ℝ) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    alphaCut π α₂ ⊆ alphaCut π α₁ := fun _ hθ ↦ hα.trans hθ
/-- Monotonicity of `alphaCut` with respect to `π₁ ≤ π₂`. -/
theorem alphaCut_mono_profile {π₁ π₂ : Θ → ℝ} (hπ : π₁ ≤ π₂) (α : ℝ) :
    alphaCut π₁ α ⊆ alphaCut π₂ α := fun θ hθ ↦ hθ.trans (hπ θ)

/-- Sublevel-set characterization of the $\alpha$-cut of the $(\lambda, s)$ posterior for
$\alpha > 0$ and $s > 0$. -/
theorem alphaCut_regulariserPrior_posterior {R ℓ : Θ → ℝ}
    (hR0 : ∀ θ, 0 ≤ R θ) (hℓ : BddBelow (Set.range ℓ))
    {lam s α : ℝ} (hlam : 0 ≤ lam) (hs : 0 < s) (hα : 0 < α) :
    alphaCut (maxBayesUpdate (regulariserPrior R (lam * s)) (temperedEvidence s ℓ)) α =
      {θ : Θ | penalisedObjective R ℓ lam θ -
        sInf (Set.range (penalisedObjective R ℓ lam)) ≤ -Real.log α / s} := by
  ext θ
  rw [mem_alphaCut_iff, maxBayesUpdate_regulariserPrior_eq_exp hR0 hℓ hlam hs.le θ,
    ← Real.log_le_iff_le_exp hα]
  simp only [Set.mem_ofPred_eq]; rw [le_div_iff₀' hs]
  constructor <;> intro h <;> linarith
/-- Specialization of `alphaCut_regulariserPrior_posterior` for levels $\alpha \in (0, 1)$. -/
theorem alphaCut_regulariserPrior_posterior_Ioo {R ℓ : Θ → ℝ}
    (hR0 : ∀ θ, 0 ≤ R θ) (hℓ : BddBelow (Set.range ℓ))
    {lam s α : ℝ} (hlam : 0 ≤ lam) (hs : 0 < s) (hα : α ∈ Set.Ioo 0 1) :
    alphaCut (maxBayesUpdate (regulariserPrior R (lam * s)) (temperedEvidence s ℓ)) α =
      {θ : Θ | penalisedObjective R ℓ lam θ -
        sInf (Set.range (penalisedObjective R ℓ lam)) ≤ -Real.log α / s} ∧
      0 < -Real.log α / s :=
  ⟨alphaCut_regulariserPrior_posterior hR0 hℓ hlam hs hα.1,
    div_pos (neg_pos.mpr (Real.log_neg hα.1 hα.2)) hs⟩
/-- Contraction (antitonicity) of posterior $\alpha$-cuts as $s$ increases ($0 \le s_1 \le s_2$). -/
theorem alphaCut_regulariserPrior_posterior_antitone {R ℓ : Θ → ℝ}
    (hR0 : ∀ θ, 0 ≤ R θ) (hℓ : BddBelow (Set.range ℓ))
    {lam s₁ s₂ : ℝ} (hlam : 0 ≤ lam) (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) (α : ℝ) :
    alphaCut (maxBayesUpdate (regulariserPrior R (lam * s₂)) (temperedEvidence s₂ ℓ)) α ⊆
      alphaCut (maxBayesUpdate (regulariserPrior R (lam * s₁)) (temperedEvidence s₁ ℓ)) α := by
  have hs₂ : 0 ≤ s₂ := hs₁.trans hs
  rw [maxBayesUpdate_regulariserPrior_eq_temperPossibility_fun hR0 hℓ hlam hs₁,
    maxBayesUpdate_regulariserPrior_eq_temperPossibility_fun hR0 hℓ hlam hs₂]
  have hpost0 : ∀ θ, 0 ≤ maxBayesUpdate (regulariserPrior R lam) (temperedEvidence 1 ℓ) θ :=
    fun θ ↦ by rw [maxBayesUpdate_regulariserPrior_unit hR0 hℓ hlam θ]; exact (Real.exp_pos _).le
  have hpost1 : ∀ θ, maxBayesUpdate (regulariserPrior R lam) (temperedEvidence 1 ℓ) θ ≤ 1 :=
    fun θ ↦ by
      have : Nonempty Θ := ⟨θ⟩
      rw [maxBayesUpdate_regulariserPrior_unit hR0 hℓ hlam θ, Real.exp_le_one_iff]
      have hle := csInf_le (bddBelow_range_penalisedObjective hR0 hℓ hlam) (Set.mem_range_self θ)
      linarith
  exact alphaCut_mono_profile (temperPossibility_anti_exponent hpost0 hpost1 hs₁ hs) α
/-- For $\alpha \in (0, 1)$, the threshold $-(\log \alpha) / s$ is strictly decreasing in $s > 0$.
-/
theorem alphaCut_threshold_strictAnti {α s₁ s₂ : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hs₁ : 0 < s₁) (hs : s₁ < s₂) :
    -Real.log α / s₂ < -Real.log α / s₁ :=
  div_lt_div_of_pos_left (neg_pos.mpr (Real.log_neg hα.1 hα.2)) hs₁ hs

end RegulariserReparametrisation

/-! ### 5. Posterior predictive upper probability -/

section PosteriorPredictive
variable {Θ Y : Type*} [MeasurableSpace Y]

/-- Posterior predictive upper probability
$\bar{P}(B \mid y) = \sup_{\theta \in \Theta} \pi(\theta \mid y) P_\theta(B)$. -/
noncomputable def posteriorPredictiveUpperProb (π_post : Θ → ℝ) (P : Θ → Measure Y)
    (B : Set Y) : ℝ := sSup (Set.range fun θ ↦ π_post θ * (P θ).real B)
/-- Function-level unfolding of `posteriorPredictiveUpperProb`. -/
theorem posteriorPredictiveUpperProb_def (π_post : Θ → ℝ) (P : Θ → Measure Y) :
    posteriorPredictiveUpperProb π_post P =
      fun B ↦ sSup (Set.range fun θ ↦ π_post θ * (P θ).real B) := rfl
/-- Pointwise evaluation of `posteriorPredictiveUpperProb`. -/
@[simp, grind =] theorem posteriorPredictiveUpperProb_apply (π_post : Θ → ℝ)
    (P : Θ → Measure Y) (B : Set Y) :
    posteriorPredictiveUpperProb π_post P B =
      sSup (Set.range fun θ ↦ π_post θ * (P θ).real B) := rfl
/-- Integral representation $\bar{P}(B \mid y) = \sup_\theta \pi(\theta \mid y) \int
\mathbf{1}_B\,\mathrm{d}P_\theta$ for measurable $B$. -/
theorem posteriorPredictiveUpperProb_eq_sSup_integral_indicator (π_post : Θ → ℝ)
    (P : Θ → Measure Y) {B : Set Y} (hB : MeasurableSet B) :
    posteriorPredictiveUpperProb π_post P B =
      sSup (Set.range fun θ ↦ π_post θ * ∫ y', B.indicator (1 : Y → ℝ) y' ∂(P θ)) := by
  simp only [posteriorPredictiveUpperProb_apply, MeasureTheory.integral_indicator_one hB]
/-- The posterior predictive upper probability of the empty event is `0`. -/
theorem posteriorPredictiveUpperProb_empty (π_post : Θ → ℝ) (P : Θ → Measure Y) :
    posteriorPredictiveUpperProb π_post P ∅ = 0 := by
  rcases isEmpty_or_nonempty Θ with hE | hNE <;>
    simp [posteriorPredictiveUpperProb_apply, Set.range_eq_empty]
/-- For a possibility function `π_post` and probability family `P`, `Set.univ` has upper
probability `1`. -/
theorem posteriorPredictiveUpperProb_univ {π_post : Θ → ℝ} (hπ : IsPossibilityFunction π_post)
    {P : Θ → Measure Y} (hP : ∀ θ, IsProbabilityMeasure (P θ)) :
    posteriorPredictiveUpperProb π_post P Set.univ = 1 := by
  have hfun : (fun θ ↦ π_post θ * (P θ).real Set.univ) = π_post := by
    ext θ; have := hP θ; simp
  rw [posteriorPredictiveUpperProb_apply, hfun, hπ.sSup_eq_one]

private lemma bddAbove_posteriorPredictive_terms {π_post : Θ → ℝ}
    (hπ : IsPossibilityFunction π_post) {P : Θ → Measure Y}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) (B : Set Y) :
    BddAbove (Set.range fun θ ↦ π_post θ * (P θ).real B) := by
  refine ⟨1, by
    rintro _ ⟨θ, rfl⟩; have := hP θ
    have hPB : (P θ).real B ≤ 1 := (measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ
    exact (mul_le_of_le_one_left measureReal_nonneg (hπ.le_one θ)).trans hPB⟩
/-- Pointwise bound `π_post θ₀ * (P θ₀).real B ≤ posteriorPredictiveUpperProb π_post P B`. -/
theorem mul_measureReal_le_posteriorPredictiveUpperProb {π_post : Θ → ℝ}
    (hπ : IsPossibilityFunction π_post) {P : Θ → Measure Y}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) (θ₀ : Θ) (B : Set Y) :
    π_post θ₀ * (P θ₀).real B ≤ posteriorPredictiveUpperProb π_post P B :=
  le_csSup (bddAbove_posteriorPredictive_terms hπ hP B) (Set.mem_range_self θ₀)
/-- Nonnegativity `0 ≤ posteriorPredictiveUpperProb π_post P B`. -/
theorem posteriorPredictiveUpperProb_nonneg {π_post : Θ → ℝ}
    (hπ : IsPossibilityFunction π_post) {P : Θ → Measure Y}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) (B : Set Y) :
    0 ≤ posteriorPredictiveUpperProb π_post P B := by
  obtain ⟨θ₀⟩ := hπ.nonempty
  exact (mul_nonneg (hπ.nonneg θ₀) measureReal_nonneg).trans
    (mul_measureReal_le_posteriorPredictiveUpperProb hπ hP θ₀ B)
/-- Upper bound `posteriorPredictiveUpperProb π_post P B ≤ 1`. -/
theorem posteriorPredictiveUpperProb_le_one {π_post : Θ → ℝ}
    (hπ : IsPossibilityFunction π_post) {P : Θ → Measure Y}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) (B : Set Y) :
    posteriorPredictiveUpperProb π_post P B ≤ 1 := by
  have := hπ.nonempty; refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨θ, rfl⟩; have := hP θ
  have hPB : (P θ).real B ≤ 1 := (measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ
  exact (mul_le_of_le_one_left measureReal_nonneg (hπ.le_one θ)).trans hPB
/-- Every event `B` has `posteriorPredictiveUpperProb π_post P B ∈ Set.Icc 0 1`. -/
theorem posteriorPredictiveUpperProb_mem_Icc {π_post : Θ → ℝ}
    (hπ : IsPossibilityFunction π_post) {P : Θ → Measure Y}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) (B : Set Y) :
    posteriorPredictiveUpperProb π_post P B ∈ Set.Icc 0 1 :=
  ⟨posteriorPredictiveUpperProb_nonneg hπ hP B, posteriorPredictiveUpperProb_le_one hπ hP B⟩
/-- Monotonicity of `posteriorPredictiveUpperProb` with respect to event inclusion `B₁ ⊆ B₂`. -/
theorem posteriorPredictiveUpperProb_mono {π_post : Θ → ℝ}
    (hπ : IsPossibilityFunction π_post) {P : Θ → Measure Y}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) {B₁ B₂ : Set Y} (hB : B₁ ⊆ B₂) :
    posteriorPredictiveUpperProb π_post P B₁ ≤ posteriorPredictiveUpperProb π_post P B₂ := by
  have := hπ.nonempty; refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨θ, rfl⟩; have := hP θ
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hB) (hπ.nonneg θ)).trans
    (mul_measureReal_le_posteriorPredictiveUpperProb hπ hP θ B₂)
/-- Monotonicity of `posteriorPredictiveUpperProb` with respect to `π₁ ≤ π₂`. -/
theorem posteriorPredictiveUpperProb_mono_prior {π₁ π₂ : Θ → ℝ}
    (hπ₁ : IsPossibilityFunction π₁) (hπ₂ : IsPossibilityFunction π₂)
    (hle : π₁ ≤ π₂) {P : Θ → Measure Y} (hP : ∀ θ, IsProbabilityMeasure (P θ)) (B : Set Y) :
    posteriorPredictiveUpperProb π₁ P B ≤ posteriorPredictiveUpperProb π₂ P B := by
  have := hπ₁.nonempty; refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨θ, rfl⟩
  exact (mul_le_mul_of_nonneg_right (hle θ) measureReal_nonneg).trans
    (mul_measureReal_le_posteriorPredictiveUpperProb hπ₂ hP θ B)
/-- At any posterior mode `π_post θ₀ = 1`, `posteriorPredictiveUpperProb` dominates `(P θ₀).real
B`. -/
theorem measureReal_le_posteriorPredictiveUpperProb_of_eq_one {π_post : Θ → ℝ}
    (hπ : IsPossibilityFunction π_post) {P : Θ → Measure Y}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) {θ₀ : Θ} (hmode : π_post θ₀ = 1) (B : Set Y) :
    (P θ₀).real B ≤ posteriorPredictiveUpperProb π_post P B := by
  simpa [hmode] using mul_measureReal_le_posteriorPredictiveUpperProb hπ hP θ₀ B
/-- Finite subadditivity $\bar{P}(B_1 \cup B_2 \mid y) \le \bar{P}(B_1 \mid y) + \bar{P}(B_2 \mid
y)$. -/
theorem posteriorPredictiveUpperProb_union_le {π_post : Θ → ℝ}
    (hπ : IsPossibilityFunction π_post) {P : Θ → Measure Y}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) (B₁ B₂ : Set Y) :
    posteriorPredictiveUpperProb π_post P (B₁ ∪ B₂) ≤
      posteriorPredictiveUpperProb π_post P B₁ + posteriorPredictiveUpperProb π_post P B₂ := by
  have := hπ.nonempty; refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨θ, rfl⟩
  calc π_post θ * (P θ).real (B₁ ∪ B₂)
      ≤ π_post θ * ((P θ).real B₁ + (P θ).real B₂) :=
        mul_le_mul_of_nonneg_left (measureReal_union_le B₁ B₂) (hπ.nonneg θ)
    _ = π_post θ * (P θ).real B₁ + π_post θ * (P θ).real B₂ := mul_add _ _ _
    _ ≤ posteriorPredictiveUpperProb π_post P B₁ + posteriorPredictiveUpperProb π_post P B₂ :=
        add_le_add (mul_measureReal_le_posteriorPredictiveUpperProb hπ hP θ B₁)
          (mul_measureReal_le_posteriorPredictiveUpperProb hπ hP θ B₂)
/-- Conjugate lower-to-upper probability coherence $1 - \bar{P}(B^c \mid y) \le \bar{P}(B \mid
y)$. -/
theorem one_sub_posteriorPredictiveUpperProb_compl_le {π_post : Θ → ℝ}
    (hπ : IsPossibilityFunction π_post) {P : Θ → Measure Y}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) (B : Set Y) :
    1 - posteriorPredictiveUpperProb π_post P Bᶜ ≤ posteriorPredictiveUpperProb π_post P B := by
  have h1 : 1 ≤ posteriorPredictiveUpperProb π_post P B +
      posteriorPredictiveUpperProb π_post P Bᶜ := by
    calc (1 : ℝ) = posteriorPredictiveUpperProb π_post P Set.univ :=
          (posteriorPredictiveUpperProb_univ hπ hP).symm
      _ = posteriorPredictiveUpperProb π_post P (B ∪ Bᶜ) := by rw [Set.union_compl_self]
      _ ≤ posteriorPredictiveUpperProb π_post P B + posteriorPredictiveUpperProb π_post P Bᶜ :=
          posteriorPredictiveUpperProb_union_le hπ hP B Bᶜ
  linarith
/-- Under `ignorancePossibility Θ`, `posteriorPredictiveUpperProb` equals $\sup_\theta
P_\theta(B)$. -/
theorem posteriorPredictiveUpperProb_ignorancePossibility (P : Θ → Measure Y) (B : Set Y) :
    posteriorPredictiveUpperProb (ignorancePossibility Θ) P B =
      sSup (Set.range fun θ ↦ (P θ).real B) := by simp [posteriorPredictiveUpperProb_apply]
/-- Every posterior predictive upper probability is bounded by $\sup_\theta P_\theta(B)$. -/
theorem posteriorPredictiveUpperProb_le_sSup_measureReal {π_post : Θ → ℝ}
    (hπ : IsPossibilityFunction π_post) {P : Θ → Measure Y}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) (B : Set Y) :
    posteriorPredictiveUpperProb π_post P B ≤ sSup (Set.range fun θ ↦ (P θ).real B) := by
  have := hπ.nonempty; rw [← posteriorPredictiveUpperProb_ignorancePossibility]
  exact posteriorPredictiveUpperProb_mono_prior hπ isPossibilityFunction_ignorancePossibility
    hπ.le_ignorancePossibility hP B

end PosteriorPredictive

/-! ### 6. Non-vacuity benchmark on a continuous parameter space (`ℝ`) -/

section NonVacuity

/-- Concrete non-vacuity witness on `Θ = ℝ`: quadratic regulariser `R θ = θ ^ 2`, quadratic loss
`ℓ θ = (θ - 1) ^ 2`, and Dirac predictive family `P θ = Measure.dirac θ`. -/
theorem real_quadratic_benchmark_nonvacuous :
    let R : ℝ → ℝ := fun θ ↦ θ ^ 2
    let ℓ : ℝ → ℝ := fun θ ↦ (θ - 1) ^ 2
    let P : ℝ → Measure ℝ := fun θ ↦ Measure.dirac θ
    IsPossibilityFunction (regulariserPrior R 1) ∧
      IsPossibilityFunction (temperedEvidence 1 ℓ) ∧
      IsPossibilityFunction (maxBayesUpdate (regulariserPrior R 1) (temperedEvidence 1 ℓ)) ∧
      {θ : ℝ | maxBayesUpdate (regulariserPrior R 2) (temperedEvidence 2 ℓ) θ = 1} =
        {θ : ℝ | maxBayesUpdate (regulariserPrior R 1) (temperedEvidence 1 ℓ) θ = 1} ∧
      posteriorPredictiveUpperProb
        (maxBayesUpdate (regulariserPrior R 1) (temperedEvidence 1 ℓ)) P Set.univ = 1 := by
  intro R ℓ P
  have hR0 : ∀ θ : ℝ, 0 ≤ R θ := fun θ ↦ sq_nonneg θ
  have hRbdd : BddBelow (Set.range R) := ⟨0, by rintro _ ⟨θ, rfl⟩; exact hR0 θ⟩
  have hRinf : sInf (Set.range R) = 0 := le_antisymm
    ((csInf_le hRbdd (Set.mem_range_self (0 : ℝ))).trans_eq (by simp [R]))
    (le_csInf (Set.range_nonempty R) (by rintro _ ⟨θ, rfl⟩; exact hR0 θ))
  have hℓbdd : BddBelow (Set.range ℓ) := ⟨0, by rintro _ ⟨θ, rfl⟩; exact sq_nonneg (θ - 1)⟩
  have hπ := isPossibilityFunction_regulariserPrior hR0 hRinf zero_le_one
  have hev := isPossibilityFunction_temperedEvidence zero_le_one hℓbdd
  have hpost := isPossibilityFunction_maxBayesUpdate_temperedEvidence hπ hℓbdd zero_le_one
  have hmode :
      {θ : ℝ | maxBayesUpdate (regulariserPrior R (1 * 2)) (temperedEvidence 2 ℓ) θ = 1} =
        {θ : ℝ | maxBayesUpdate (regulariserPrior R (1 * 1)) (temperedEvidence 1 ℓ) θ = 1} :=
    setOf_maxBayesUpdate_regulariserPrior_eq_one_indep hR0 hℓbdd zero_le_one
      (by norm_num) zero_lt_one
  simp only [one_mul] at hmode
  exact ⟨hπ, hev, hpost, hmode,
    posteriorPredictiveUpperProb_univ hpost (fun θ ↦ Measure.dirac.isProbabilityMeasure)⟩

end NonVacuity

end Papers.arxiv_2607_08019
