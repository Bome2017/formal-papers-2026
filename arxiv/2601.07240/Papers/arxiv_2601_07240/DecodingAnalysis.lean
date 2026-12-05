module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Bias-Aware BP Decoding
   of Quantum Codes via Directional Degeneracy", arXiv:2601.07240 (v1),
   https://arxiv.org/abs/2601.07240. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07240.AnisotropicDecoding

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Decoding Analysis: Log-Likelihood Sign Analysis, Tilted-Prior Admissibility, and Forest BP

This module formalizes the negative log-likelihood sign analysis, moderate-`\beta` admissibility
bounds and large-`\beta` counterexample for exponentially tilted priors, unconditional forest
min-sum belief-propagation optimality, and a concrete coset-posterior witness for Section 5 and
the Appendix of Mohammad Rowshan, *Bias-Aware BP Decoding of Quantum Codes via Directional
Degeneracy* (`arXiv:2601.07240v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_07240.neg_log_bernoulliPatternProb_sign_erratum`,
  `Papers.arxiv_2601_07240.neg_log_bernoulliPatternProb_sign_erratum_witness`:
  identity and counterexample for `\sum_i E_i \log(p_i / (1 - p_i))` with a concrete `Fin 2`
  witness.
* `Papers.arxiv_2601_07240.tiltedErrorProb_lt_iff`,
  `Papers.arxiv_2601_07240.tiltedErrorProb_lt_one_of_le`,
  `Papers.arxiv_2601_07240.tiltedErrorProb_lt_half_of_le`,
  `Papers.arxiv_2601_07240.exists_tiltedErrorProb_gt_one`:
  threshold equivalence, moderate-`β` admissibility bounds for Eq., and a
  large-`β` counterexample on `Fin 4` exceeding `1`.
* `Papers.arxiv_2601_07240.isMin_minSumBelief_iff_isMin_minMarginal_on_forest`:
  unconditional forest min-sum belief vs. min-marginal equivalence for Theorem 2.
* `Papers.arxiv_2601_07240.cosetPosterior_chainCheckMatrix_witness`:
  concrete witness for Proposition 3 on `chainCheckMatrix`.

## Source correspondence

Compiled source: `Anisotropic_Decoding_qLDPC_short.tex`
(`arXiv:2601.07240v1`), Section 5 and the Appendix.
-/

public section

namespace Papers.arxiv_2601_07240

open scoped BigOperators
open Finset Matrix

/-! ### 1. Section 5.1 and Appendix negative log-likelihood sign analysis -/

section SignErratum

/-- **Sign analysis of the intermediate negative log-likelihood display**: for `0 < p i < 1`, the
sum `\sum_i \log(p_i / (1 - p_i)) E_i` displayed in Section 5.1 and the Appendix equals
`-\Delta_{w^{\mathrm{MAP}}}(E)`, opposite in sign to `directionalCost (mapWeight p) E`. When
`p i ≠ 1 / 2` for some `i`, no pattern-independent constant `c` satisfies
`-\log \Pr(E) = \sum_i \log(p_i / (1 - p_i)) E_i + c` for all `E`. -/
theorem neg_log_bernoulliPatternProb_sign_erratum {ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) :
    (∀ E : ι → ZMod 2,
      ∑ i : ι, Real.log (p i / (1 - p i)) * ((E i).val : ℝ) =
        -directionalCost (mapWeight p) E) ∧
      ((∃ i : ι, p i ≠ 1 / 2) →
        ¬ ∃ c : ℝ, ∀ E : ι → ZMod 2,
          -Real.log (bernoulliPatternProb p E) =
            (∑ i : ι, Real.log (p i / (1 - p i)) * ((E i).val : ℝ)) + c) := by
  have hsum : ∀ E : ι → ZMod 2,
      ∑ i : ι, Real.log (p i / (1 - p i)) * ((E i).val : ℝ) =
        -directionalCost (mapWeight p) E := by
    intro E
    rw [directionalCost_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlog : Real.log (p i / (1 - p i)) = -mapWeight p i := by
      rw [mapWeight_def, ← Real.log_inv, inv_div]
    rw [hlog, neg_mul]
  refine ⟨hsum, ?_⟩
  rintro ⟨i₀, hi₀⟩ ⟨c, hc⟩
  classical
  have hc0 := hc 0
  rw [neg_log_bernoulliPatternProb_eq hp 0, hsum 0, directionalCost_zero, zero_sub, neg_zero,
    zero_add] at hc0
  let E₁ : ι → ZMod 2 := fun j ↦ if j = i₀ then 1 else 0
  have hc1 := hc E₁
  rw [neg_log_bernoulliPatternProb_eq hp E₁, hsum E₁, ← hc0] at hc1
  have hcost_zero : directionalCost (mapWeight p) E₁ = 0 := by linarith
  have hcost_eq : directionalCost (mapWeight p) E₁ = mapWeight p i₀ := by
    rw [directionalCost_def]
    have hv1 : (1 : ZMod 2).val = 1 := by decide
    calc
      ∑ j : ι, mapWeight p j * ((E₁ j).val : ℝ)
          = ∑ j : ι, if j = i₀ then mapWeight p i₀ else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hj : j = i₀
              · subst hj; simp [E₁, hv1]
              · simp [E₁, hj]
      _ = mapWeight p i₀ := by simp
  have hlog_zero : Real.log ((1 - p i₀) / p i₀) = 0 := by
    rw [← mapWeight_def, ← hcost_eq, hcost_zero]
  have hratio_pos : 0 < (1 - p i₀) / p i₀ :=
    div_pos (sub_pos.mpr (hp i₀).2) (hp i₀).1
  have hratio_one : (1 - p i₀) / p i₀ = 1 := by
    rw [← Real.exp_log hratio_pos, hlog_zero, Real.exp_zero]
  rw [div_eq_one_iff_eq (hp i₀).1.ne'] at hratio_one
  exact hi₀ (by linarith)

/-- Concrete non-degenerate witness on `Fin 2` with `p = ![1 / 4, 1 / 3]` (`0 < p i < 1 / 2`)
refuting the displayed intermediate sign identity for `-\log \Pr(E)`. -/
theorem neg_log_bernoulliPatternProb_sign_erratum_witness :
    let p : Fin 2 → ℝ := ![1 / 4, 1 / 3]
    (∀ i, 0 < p i ∧ p i < 1 / 2) ∧
      ¬ ∃ c : ℝ, ∀ E : Fin 2 → ZMod 2,
        -Real.log (bernoulliPatternProb p E) =
          (∑ i : Fin 2, Real.log (p i / (1 - p i)) * ((E i).val : ℝ)) + c := by
  intro p
  have hp_half : ∀ i : Fin 2, 0 < p i ∧ p i < 1 / 2 := by
    intro i; fin_cases i <;> constructor <;> norm_num [p]
  have hp01 : ∀ i : Fin 2, 0 < p i ∧ p i < 1 := by
    intro i; fin_cases i <;> constructor <;> norm_num [p]
  exact ⟨hp_half, (neg_log_bernoulliPatternProb_sign_erratum hp01).2 ⟨0, by norm_num [p]⟩⟩

end SignErratum

/-! ### 2. Tilted-prior probability admissibility and large-`β` counterexample -/

section TiltedAdmissibility

private lemma tiltedDenom_pos {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ) (β : ℝ) :
    0 < (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (β * w j) := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  exact mul_pos (inv_pos.mpr hcard)
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- Sharp threshold characterization for the exponentially tilted error probability
`tiltedErrorProb` to lie below a threshold `B`. -/
theorem tiltedErrorProb_lt_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (p₀ β B : ℝ) (i : ι) :
    tiltedErrorProb w p₀ β i < B ↔
      p₀ * Real.exp (β * w i) <
        B * ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (β * w j)) := by
  rw [tiltedErrorProb_def]
  exact div_lt_iff₀ (tiltedDenom_pos w β)

private lemma tiltedErrorProb_lt_of_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) {p₀ β B : ℝ} (hp₀ : 0 < p₀) (hβ : 0 ≤ β) (hB : 0 ≤ B)
    (hbound : p₀ * Real.exp (β * (weightMax w - weightMin w)) < B) (i : ι) :
    tiltedErrorProb w p₀ β i < B := by
  rw [tiltedErrorProb_lt_iff]
  have hnum : p₀ * Real.exp (β * w i) ≤
      (p₀ * Real.exp (β * (weightMax w - weightMin w))) * Real.exp (β * weightMin w) := by
    have hexp_le : Real.exp (β * w i) ≤ Real.exp (β * weightMax w) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_weightMax w i) hβ)
    have hsplit : Real.exp (β * weightMax w) =
        Real.exp (β * (weightMax w - weightMin w)) * Real.exp (β * weightMin w) := by
      rw [← Real.exp_add]
      ring_nf
    calc
      p₀ * Real.exp (β * w i)
          ≤ p₀ * Real.exp (β * weightMax w) := mul_le_mul_of_nonneg_left hexp_le hp₀.le
      _ = (p₀ * Real.exp (β * (weightMax w - weightMin w))) * Real.exp (β * weightMin w) := by
            rw [hsplit, mul_assoc]
  have hmid :
      (p₀ * Real.exp (β * (weightMax w - weightMin w))) * Real.exp (β * weightMin w) <
        B * Real.exp (β * weightMin w) :=
    mul_lt_mul_of_pos_right hbound (Real.exp_pos _)
  have hden :
      Real.exp (β * weightMin w) ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (β * w j) := by
    have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    rw [le_inv_mul_iff₀ hcard]
    calc
      (Fintype.card ι : ℝ) * Real.exp (β * weightMin w)
          = ∑ _j : ι, Real.exp (β * weightMin w) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ j : ι, Real.exp (β * w j) :=
            Finset.sum_le_sum fun j _ ↦
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (weightMin_le w j) hβ)
  exact lt_of_le_of_lt hnum (lt_of_lt_of_le hmid (mul_le_mul_of_nonneg_left hden hB))

/-- **Moderate-`β` probability admissibility for Eq.**: when `0 < p₀`,
`0 ≤ β`, and `p₀ * exp(β * (weightMax w - weightMin w)) < 1`, every tilted error probability
satisfies `0 < tiltedErrorProb w p₀ β i < 1`. -/
theorem tiltedErrorProb_lt_one_of_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) {p₀ β : ℝ} (hp₀ : 0 < p₀) (hβ : 0 ≤ β)
    (hbound : p₀ * Real.exp (β * (weightMax w - weightMin w)) < 1) :
    ∀ i : ι, 0 < tiltedErrorProb w p₀ β i ∧ tiltedErrorProb w p₀ β i < 1 :=
  fun i ↦ ⟨tiltedErrorProb_pos w hp₀ β i,
    tiltedErrorProb_lt_of_bound w hp₀ hβ zero_le_one hbound i⟩

/-- **Moderate-`β` positive-LLR admissibility**: when `0 < p₀`, `0 ≤ β`, and
`p₀ * exp(β * (weightMax w - weightMin w)) < 1 / 2`, every tilted error probability satisfies
`0 < tiltedErrorProb w p₀ β i < 1 / 2` and `0 < tiltedLLR w p₀ β i`. -/
theorem tiltedErrorProb_lt_half_of_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) {p₀ β : ℝ} (hp₀ : 0 < p₀) (hβ : 0 ≤ β)
    (hbound : p₀ * Real.exp (β * (weightMax w - weightMin w)) < 1 / 2) :
    ∀ i : ι, 0 < tiltedErrorProb w p₀ β i ∧ tiltedErrorProb w p₀ β i < 1 / 2 ∧
      0 < tiltedLLR w p₀ β i := by
  intro i
  have hpos := tiltedErrorProb_pos w hp₀ β i
  have hhalf := tiltedErrorProb_lt_of_bound w hp₀ hβ (by norm_num) hbound i
  exact ⟨hpos, hhalf, mapWeight_pos_of_lt_half hpos hhalf⟩

/-- Concrete witness on `Fin 4` (`w = ![0, 0, 0, 2]`, `p₀ = 1 / 3`, `β = 2`) showing that
`0 < p₀ < 1 / 2` and `0 < β` alone do not prevent `1 < tiltedErrorProb w p₀ β (Fin.last 3)` when
`β` exceeds the moderate-`β` admissibility regime. -/
theorem exists_tiltedErrorProb_gt_one :
    ∃ (w : Fin 4 → ℝ) (p₀ β : ℝ),
      (0 < p₀ ∧ p₀ < 1 / 2) ∧ 0 < β ∧ 1 < tiltedErrorProb w p₀ β (Fin.last 3) := by
  refine ⟨![0, 0, 0, 2], 1 / 3, 2, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  rw [tiltedErrorProb_def, one_lt_div (tiltedDenom_pos _ _)]
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hexp4 : (16 : ℝ) < Real.exp 4 := by
    have hpow := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num : 4 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    exact hpow
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Fin.last, mul_zero, Real.exp_zero,
    Fintype.card_fin]
  norm_num
  linarith

end TiltedAdmissibility

/-! ### 3. Unconditional forest min-marginal optimality and coset posterior witness -/

section ForestOptimalityAndWitness

/-- **Unconditional forest min-marginal equivalence (Theorem 2)**: on any acyclic parity-check
factor graph (`IsAcyclic`) with nonempty `syndromeSolutionSet H s`, min-sum belief propagation
preserves the exact min-marginal ordering at every qubit `i` and for all `b₁, b₂ : ZMod 2`, without
requiring uniqueness of the global MAP minimizer. -/
theorem isMin_minSumBelief_iff_isMin_minMarginal_on_forest {m ι : Type*}
    [Fintype ι] [Fintype m] (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2) (w : ι → ℝ)
    (hacyc : (parityCheckFactorGraph H s w).IsAcyclic)
    (hs : (syndromeSolutionSet H s).Nonempty) (i : ι) (b₁ b₂ : ZMod 2) :
    (parityCheckFactorGraph H s w).minSumBelief i b₁ ≤
        (parityCheckFactorGraph H s w).minSumBelief i b₂ ↔
      (parityCheckFactorGraph H s w).minMarginal i b₁ ≤
        (parityCheckFactorGraph H s w).minMarginal i b₂ := by
  classical
  let FG := parityCheckFactorGraph H s w
  change FG.minSumBelief i b₁ ≤ FG.minSumBelief i b₂ ↔ FG.minMarginal i b₁ ≤ FG.minMarginal i b₂
  obtain ⟨E₀, hE₀⟩ := hs
  have henergy_ne_top : FG.energy E₀ ≠ ⊤ := by
    dsimp only [FG]
    rw [parityCheckFactorGraph_energy_eq, ite_eq_left_iff.mpr fun h ↦ absurd hE₀ h]
    exact WithTop.coe_ne_top
  have hmarg_ne_top : FG.minMarginal i (E₀ i) ≠ ⊤ :=
    fun h ↦ henergy_ne_top (top_le_iff.mp (h ▸ FG.minMarginal_le_energy i E₀))
  have hoff_ne_top : FG.offComponentMinEnergy i ≠ ⊤ := by
    intro htop
    have heq := FG.minMarginal_eq_minSumBelief_add_offComponent hacyc i (E₀ i)
    rw [htop, add_top] at heq
    exact hmarg_ne_top heq
  rw [FG.minMarginal_eq_minSumBelief_add_offComponent hacyc i b₁,
    FG.minMarginal_eq_minSumBelief_add_offComponent hacyc i b₂]
  cases hoff : FG.offComponentMinEnergy i with
  | top => exact False.elim (hoff_ne_top hoff)
  | coe c =>
    cases hb₁ : FG.minSumBelief i b₁ with
    | top =>
      cases hb₂ : FG.minSumBelief i b₂ with
      | top => simp
      | coe r₂ => simp [← WithTop.coe_add]
    | coe r₁ =>
      cases hb₂ : FG.minSumBelief i b₂ with
      | top => simp
      | coe r₂ =>
        simp only [← WithTop.coe_add, WithTop.coe_le_coe]
        exact (add_le_add_iff_right c).symm

private lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  match b with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma chainCheckMatrix_eq :
    chainCheckMatrix = Matrix.of fun a i ↦
      if (a = 0 ∧ (i = 0 ∨ i = 1)) ∨ (a = 1 ∧ (i = 1 ∨ i = 2)) then 1 else 0 := rfl

private lemma chainSiteProbs_0 : chainSiteProbs 0 = 1 / 10 := rfl
private lemma chainSiteProbs_1 : chainSiteProbs 1 = 1 / 20 := rfl
private lemma chainSiteProbs_2 : chainSiteProbs 2 = 1 / 30 := rfl
private lemma chainTargetSyndrome_0 : chainTargetSyndrome 0 = 1 := rfl
private lemma chainTargetSyndrome_1 : chainTargetSyndrome 1 = 0 := rfl
private lemma chainMapEstimate_0 : chainMapEstimate 0 = 1 := rfl
private lemma chainMapEstimate_1 : chainMapEstimate 1 = 0 := rfl
private lemma chainMapEstimate_2 : chainMapEstimate 2 = 0 := rfl

/-- Concrete witness for Proposition 3 on `chainCheckMatrix` with
`chainTargetSyndrome` and `chainSiteProbs`: the singleton MAP coset `{chainMapEstimate}` lies in
`syndromeSolutionSet chainCheckMatrix chainTargetSyndrome` and has posterior probability
`551 / 560`, strictly between `1 / 2` and `1`. -/
theorem cosetPosterior_chainCheckMatrix_witness :
    ({chainMapEstimate} : Set (Fin 3 → ZMod 2)) ⊆
        syndromeSolutionSet chainCheckMatrix chainTargetSyndrome ∧
      1 / 2 < cosetPosterior chainSiteProbs chainCheckMatrix chainTargetSyndrome
        {chainMapEstimate} ∧
      cosetPosterior chainSiteProbs chainCheckMatrix chainTargetSyndrome
        {chainMapEstimate} < 1 := by
  let E₂ : Fin 3 → ZMod 2 := fun i ↦ if i = 0 then 0 else 1
  have hmem₁ : chainMapEstimate ∈ syndromeSolutionSet chainCheckMatrix chainTargetSyndrome := by
    rw [mem_syndromeSolutionSet_iff]
    ext a
    fin_cases a <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, chainCheckMatrix_eq,
        chainTargetSyndrome_0, chainTargetSyndrome_1,
        chainMapEstimate_0, chainMapEstimate_1, chainMapEstimate_2]
  have hmem₂ : E₂ ∈ syndromeSolutionSet chainCheckMatrix chainTargetSyndrome := by
    rw [mem_syndromeSolutionSet_iff]
    ext a
    fin_cases a
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Fin.isValue,
        chainCheckMatrix_eq, E₂]
      decide
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Fin.isValue,
        chainCheckMatrix_eq, E₂]
      decide
  have hne : chainMapEstimate ≠ E₂ := fun h ↦ by
    have h0 := congrFun h 0
    rw [chainMapEstimate_0] at h0
    simp [E₂] at h0
  have hsol : ∀ E : Fin 3 → ZMod 2,
      E ∈ syndromeSolutionSet chainCheckMatrix chainTargetSyndrome ↔
        E = chainMapEstimate ∨ E = E₂ := by
    intro E
    refine ⟨fun hE ↦ ?_, ?_⟩
    · have h0 : E 0 + E 1 = 1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, chainCheckMatrix_eq,
          chainTargetSyndrome_0] using congrFun hE 0
      have h1 : E 1 + E 2 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, chainCheckMatrix_eq,
          chainTargetSyndrome_1] using congrFun hE 1
      rcases zmod2_cases (E 1) with e1 | e1
      · rw [e1, add_zero] at h0
        rw [e1, zero_add] at h1
        left; ext i; fin_cases i
        · simp [chainMapEstimate_0, h0]
        · simp [chainMapEstimate_1, e1]
        · simp [chainMapEstimate_2, h1]
      · rw [e1] at h0 h1
        have e0 : E 0 = 0 := by simpa using h0
        have e2 : E 2 = 1 := by
          rcases zmod2_cases (E 2) with h | h
          · rw [h] at h1; exact absurd h1 (by decide)
          · exact h
        right; ext i; fin_cases i <;> simp [E₂, e0, e1, e2]
    · rintro (rfl | rfl)
      · exact hmem₁
      · exact hmem₂
  classical
  have hp₁ : bernoulliPatternProb chainSiteProbs chainMapEstimate = 551 / 6000 := by
    rw [bernoulliPatternProb_def, Fin.prod_univ_three]
    simp only [Fin.isValue, chainMapEstimate_0, chainMapEstimate_1, chainMapEstimate_2,
      one_ne_zero, ↓reduceIte, chainSiteProbs_0, chainSiteProbs_1, chainSiteProbs_2]
    norm_num
  have hp₂ : bernoulliPatternProb chainSiteProbs E₂ = 9 / 6000 := by
    rw [bernoulliPatternProb_def, Fin.prod_univ_three]
    simp only [Fin.isValue, E₂, ↓reduceIte, one_ne_zero,
      chainSiteProbs_0, chainSiteProbs_1, chainSiteProbs_2]
    norm_num
  have hfilter_sol :
      Finset.univ.filter (fun E : Fin 3 → ZMod 2 ↦
        E ∈ syndromeSolutionSet chainCheckMatrix chainTargetSyndrome) = {chainMapEstimate, E₂} := by
    ext E; simp [hsol]
  have hfilter_coset :
      Finset.univ.filter (fun v : Fin 3 → ZMod 2 ↦
        v ∈ ({chainMapEstimate} : Set (Fin 3 → ZMod 2))) = {chainMapEstimate} := by
    ext v; simp
  have hpost :
      cosetPosterior chainSiteProbs chainCheckMatrix chainTargetSyndrome {chainMapEstimate} =
        551 / 560 := by
    rw [cosetPosterior_def, hfilter_coset, Finset.sum_singleton,
      syndromePosterior_of_mem chainSiteProbs chainCheckMatrix chainTargetSyndrome hmem₁,
      hfilter_sol, Finset.sum_pair hne, hp₁, hp₂]
    norm_num
  refine ⟨Set.singleton_subset_iff.mpr hmem₁, ?_, ?_⟩ <;> rw [hpost] <;> norm_num

end ForestOptimalityAndWitness

end Papers.arxiv_2601_07240
