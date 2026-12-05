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

public import PaperLib.Probability.GraphicalModel.MinSum
public import Papers.arxiv_2601_07240.DirectionalEnumerator

/-!
# Anisotropic Site-Dependent Priors, Tree MAP Equivalence, and Coset Posteriors

This module formalizes the anisotropic decoding framework from Section 5 and the Appendix of
Mohammad Rowshan, *Bias-Aware BP Decoding of Quantum Codes via Directional Degeneracy*
(`arXiv:2601.07240v1`):

1. **Site-dependent priors and exponential tilting**:
   independent Bernoulli error pattern likelihoods, MAP log-likelihood ratio weights
   `w_i^{\mathrm{MAP}} = \log((1 - p_i) / p_i)`, exact negative log-likelihood decomposition
   in terms of `directionalCost`, and the one-parameter exponentially tilted prior family
   `p_i(\beta)` and log-likelihood ratios `\ell_i(\beta)`.
2. **MAP equivalence and exact min-sum belief propagation on forests**:
   equivalence between syndrome posterior maximization and weighted min-sum minimization on
   `syndromeSolutionSet H s`, representation of syndrome-constrained weighted decoding as a
   `ProbabilityTheory.DiscreteFactorGraph`, and exact recovery of the unique MAP estimate by
   min-sum belief propagation when the parity-check factor graph is a forest.
3. **Coset posterior proportionality**: exact formula for the
   posterior probability of any coset `C \subseteq \{E : H E = s\}` as the normalized Boltzmann sum
   over `C` with respect to `directionalCost (mapWeight p)`.
4. **Anisotropic BP+OSD candidate ranking**: selection of minimum-directional-cost patterns among
   syndrome-consistent candidates.

## Main declarations

* `Papers.arxiv_2601_07240.bernoulliPatternProb`,
  `Papers.arxiv_2601_07240.bernoulliPatternProb_pos`,
  `Papers.arxiv_2601_07240.sum_bernoulliPatternProb_eq_one`,
  `Papers.arxiv_2601_07240.mapWeight`,
  `Papers.arxiv_2601_07240.mapWeight_pos_of_lt_half`,
  `Papers.arxiv_2601_07240.neg_log_bernoulliPatternProb_eq`:
  independent memoryless channel error pattern probability, MAP weights, and negative
  log-likelihood decomposition.
* `Papers.arxiv_2601_07240.tiltedErrorProb`, `Papers.arxiv_2601_07240.tiltedLLR`,
  `Papers.arxiv_2601_07240.mean_tiltedErrorProb_eq`,
  `Papers.arxiv_2601_07240.tiltedErrorProb_zero`, `Papers.arxiv_2601_07240.tiltedLLR_zero`,
  `Papers.arxiv_2601_07240.tiltedErrorProb_mono_of_nonneg`:
  one-parameter exponentially tilted error probabilities and log-likelihood ratios.
* `Papers.arxiv_2601_07240.syndromeSolutionSet`,
  `Papers.arxiv_2601_07240.syndromePosterior`,
  `Papers.arxiv_2601_07240.map_eq_weighted_min_sum`,
  `Papers.arxiv_2601_07240.isMaxOn_syndromePosterior_iff_isMinOn_directionalCost`,
  `Papers.arxiv_2601_07240.parityCheckFactorGraph`,
  `Papers.arxiv_2601_07240.parityCheckFactorGraph_energy_eq`,
  `Papers.arxiv_2601_07240.min_sum_bp_eq_minMarginal_on_tree`,
  `Papers.arxiv_2601_07240.min_sum_bp_exact_on_forest`:
  MAP-to-weighted-min-sum equivalence, parity-check factor graph energy identity, and exact
  min-sum belief propagation on trees and forests.
* `Papers.arxiv_2601_07240.cosetPosterior`,
  `Papers.arxiv_2601_07240.coset_posterior_proportional`,
  `Papers.arxiv_2601_07240.degeneracyCosetSet`,
  `Papers.arxiv_2601_07240.cosetPosterior_degeneracyClassX`:
  syndrome-conditioned coset posterior proportionality and specialization to CSS degeneracy
  classes.
* `Papers.arxiv_2601_07240.selectBestDirectionalCandidate`,
  `Papers.arxiv_2601_07240.selectBestDirectionalCandidate_mem`,
  `Papers.arxiv_2601_07240.selectBestDirectionalCandidate_mem_syndromeSolutionSet`,
  `Papers.arxiv_2601_07240.selectBestDirectionalCandidate_le`,
  `Papers.arxiv_2601_07240.selectBestDirectionalCandidate_max_posterior`:
  minimum-directional-cost candidate selection for anisotropic BP+OSD post-processing.

## Source correspondence

Compiled source: `Anisotropic_Decoding_qLDPC_short.tex`
(`arXiv:2601.07240v1`):
* Section 5.1: `bernoulliPatternProb`,
  `bernoulliPatternProb_pos`, `sum_bernoulliPatternProb_eq_one`, `mapWeight`,
  `mapWeight_pos_of_lt_half`, `neg_log_bernoulliPatternProb_eq`, `tiltedErrorProb`, `tiltedLLR`,
  `mean_tiltedErrorProb_eq`, `tiltedErrorProb_zero`, `tiltedLLR_zero`,
  `tiltedErrorProb_mono_of_nonneg`.
* Section 5.2 and Appendix (, Theorem 2): `syndromeSolutionSet`,
  `syndromePosterior`, `map_eq_weighted_min_sum`,
  `isMaxOn_syndromePosterior_iff_isMinOn_directionalCost`, `parityCheckFactorGraph`,
  `parityCheckFactorGraph_energy_eq`, `min_sum_bp_eq_minMarginal_on_tree`,
  `min_sum_bp_exact_on_forest`, and concrete witness `chainCheckMatrix`.
* Section 5.2 (, Proposition 3): `cosetPosterior`,
  `coset_posterior_proportional`, `degeneracyCosetSet`, `cosetPosterior_degeneracyClassX`.
* Section 5.3 (Anisotropic BP+OSD candidate ranking): `selectBestDirectionalCandidate`,
  `selectBestDirectionalCandidate_mem`,
  `selectBestDirectionalCandidate_mem_syndromeSolutionSet`,
  `selectBestDirectionalCandidate_le`, `selectBestDirectionalCandidate_max_posterior`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_07240

open scoped BigOperators
open Finset Matrix

private lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma filter_univ_congr {α : Type*} [Fintype α] (P : α → Prop)
    (d₁ d₂ : DecidablePred P) :
    @Finset.filter α P d₁ Finset.univ = @Finset.filter α P d₂ Finset.univ := by
  ext x
  simp

/-! ### 1. Site-dependent priors and exponential tilting -/

section TiltedPriors

/-- Independent memoryless binary channel probability
`\Pr(E) = \prod_i p_i^{E_i} (1 - p_i)^{1 - E_i}` of a binary error pattern `E : ι → ZMod 2`. -/
def bernoulliPatternProb {ι : Type*} [Fintype ι] (p : ι → ℝ) (E : ι → ZMod 2) : ℝ :=
  ∏ i : ι, if E i = 0 then (1 - p i) else p i

/-- Definitional unfolding of `bernoulliPatternProb`. -/
theorem bernoulliPatternProb_def {ι : Type*} [Fintype ι] (p : ι → ℝ) (E : ι → ZMod 2) :
    bernoulliPatternProb p E = ∏ i : ι, if E i = 0 then (1 - p i) else p i := rfl

/-- When `0 < p i` and `p i < 1` at every qubit `i`, every binary error pattern has strictly
positive probability. -/
theorem bernoulliPatternProb_pos {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 < p i ∧ p i < 1) (E : ι → ZMod 2) :
    0 < bernoulliPatternProb p E := by
  rw [bernoulliPatternProb_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  split_ifs
  · exact sub_pos.mpr (hp i).2
  · exact (hp i).1

/-- The independent Bernoulli probabilities sum to `1` over all binary error patterns
`E : ι → ZMod 2`. -/
theorem sum_bernoulliPatternProb_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    ∑ E : ι → ZMod 2, bernoulliPatternProb p E = 1 := by
  simp only [bernoulliPatternProb_def]
  rw [← Fintype.prod_sum (fun (i : ι) (b : ZMod 2) ↦ if b = 0 then (1 - p i) else p i)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  simp

/-- The MAP log-likelihood ratio weight `w_i^{\mathrm{MAP}} = \log((1 - p_i) / p_i)` associated
with independent error probability `p i`. -/
noncomputable def mapWeight {ι : Type*} (p : ι → ℝ) (i : ι) : ℝ :=
  Real.log ((1 - p i) / p i)

/-- Definitional unfolding of `mapWeight`. -/
theorem mapWeight_def {ι : Type*} (p : ι → ℝ) (i : ι) :
    mapWeight p i = Real.log ((1 - p i) / p i) := rfl

/-- When `0 < p i` and `p i < 1 / 2`, the MAP weight `mapWeight p i` is strictly positive. -/
theorem mapWeight_pos_of_lt_half {ι : Type*} {p : ι → ℝ} {i : ι}
    (hp_pos : 0 < p i) (hp_half : p i < 1 / 2) :
    0 < mapWeight p i := by
  rw [mapWeight_def]
  apply Real.log_pos
  rw [one_lt_div hp_pos]
  linarith

/-- **Negative log-likelihood decomposition**: for `0 < p i < 1`,
`-\log \Pr(E) = \Delta_{w^{\mathrm{MAP}}}(E) - \sum_i \log(1 - p_i)`. -/
theorem neg_log_bernoulliPatternProb_eq {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 < p i ∧ p i < 1) (E : ι → ZMod 2) :
    -Real.log (bernoulliPatternProb p E) =
      directionalCost (mapWeight p) E - ∑ i : ι, Real.log (1 - p i) := by
  have hne : ∀ i ∈ (Finset.univ : Finset ι), (if E i = 0 then (1 - p i) else p i) ≠ 0 := by
    intro i _
    split_ifs
    · exact (sub_pos.mpr (hp i).2).ne'
    · exact (hp i).1.ne'
  rw [bernoulliPatternProb_def, Real.log_prod hne, directionalCost_def, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv0 : (0 : ZMod 2).val = 0 := by decide
  have hv1 : (1 : ZMod 2).val = 1 := by decide
  rcases zmod2_cases (E i) with h | h
  · simp [h, hv0]
  · simp only [h, one_ne_zero, ↓reduceIte, hv1, Nat.cast_one, mul_one, mapWeight_def]
    rw [Real.log_div (sub_pos.mpr (hp i).2).ne' (hp i).1.ne']
    ring

/-- Exponential representation of `bernoulliPatternProb` in terms of `directionalCost (mapWeight p)`
and the normalization constant `\exp(\sum_i \log(1 - p_i))`. -/
theorem bernoulliPatternProb_eq_exp_neg_directionalCost {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 < p i ∧ p i < 1) (E : ι → ZMod 2) :
    bernoulliPatternProb p E =
      Real.exp (∑ i : ι, Real.log (1 - p i)) * Real.exp (-directionalCost (mapWeight p) E) := by
  have hpos := bernoulliPatternProb_pos hp E
  have hlog : Real.log (bernoulliPatternProb p E) =
      (∑ i : ι, Real.log (1 - p i)) - directionalCost (mapWeight p) E := by
    have hneg := neg_log_bernoulliPatternProb_eq hp E
    linarith
  calc
    bernoulliPatternProb p E = Real.exp (Real.log (bernoulliPatternProb p E)) :=
      (Real.exp_log hpos).symm
    _ = Real.exp ((∑ i : ι, Real.log (1 - p i)) + -directionalCost (mapWeight p) E) := by
      rw [hlog, sub_eq_add_neg]
    _ = Real.exp (∑ i : ι, Real.log (1 - p i)) * Real.exp (-directionalCost (mapWeight p) E) :=
      Real.exp_add _ _

/-- The one-parameter exponentially tilted error probability
`p_i(\beta) = \frac{p_0 e^{\beta w_i}}{\frac{1}{n} \sum_{j=1}^n e^{\beta w_j}}`
parametrizing site-dependent priors from directional weights `w`. -/
noncomputable def tiltedErrorProb {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (p₀ β : ℝ) (i : ι) : ℝ :=
  p₀ * Real.exp (β * w i) / ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (β * w j))

/-- Definitional unfolding of `tiltedErrorProb`. -/
theorem tiltedErrorProb_def {ι : Type*} [Fintype ι] (w : ι → ℝ) (p₀ β : ℝ) (i : ι) :
    tiltedErrorProb w p₀ β i =
      p₀ * Real.exp (β * w i) / ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (β * w j)) := rfl

/-- The tilted log-likelihood ratio `\ell_i(\beta) = \log((1 - p_i(\beta)) / p_i(\beta))`. -/
noncomputable def tiltedLLR {ι : Type*} [Fintype ι] (w : ι → ℝ) (p₀ β : ℝ) (i : ι) : ℝ :=
  Real.log ((1 - tiltedErrorProb w p₀ β i) / tiltedErrorProb w p₀ β i)

/-- Definitional unfolding of `tiltedLLR`. -/
theorem tiltedLLR_def {ι : Type*} [Fintype ι] (w : ι → ℝ) (p₀ β : ℝ) (i : ι) :
    tiltedLLR w p₀ β i =
      Real.log ((1 - tiltedErrorProb w p₀ β i) / tiltedErrorProb w p₀ β i) := rfl

/-- `tiltedLLR w p₀ β` coincides with `mapWeight (tiltedErrorProb w p₀ β)`. -/
theorem tiltedLLR_eq_mapWeight {ι : Type*} [Fintype ι] (w : ι → ℝ) (p₀ β : ℝ) :
    tiltedLLR w p₀ β = mapWeight (tiltedErrorProb w p₀ β) := rfl

/-- When `0 < p₀`, every tilted error probability `tiltedErrorProb w p₀ β i` is strictly
positive. -/
theorem tiltedErrorProb_pos {ι : Type*} [Fintype ι] (w : ι → ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (β : ℝ) (i : ι) :
    0 < tiltedErrorProb w p₀ β i := by
  rw [tiltedErrorProb_def]
  have hden : 0 < (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (β * w j) := by
    have hcard : 0 < (Fintype.card ι : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
    exact mul_pos (inv_pos.mpr hcard) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨i, mem_univ i⟩)
  exact div_pos (mul_pos hp₀ (Real.exp_pos _)) hden

/-- **Mean error-rate preservation**: the spatial average `(1 / n) \sum_i p_i(\beta)` of the
tilted error probabilities equals the target baseline physical error rate `p₀`. -/
theorem mean_tiltedErrorProb_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (p₀ β : ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, tiltedErrorProb w p₀ β i = p₀ := by
  simp only [tiltedErrorProb_def, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (∑ j : ι, Real.exp (β * w j)) ≠ 0 :=
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  have hden : ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (β * w j)) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hcard) hsum
  calc
    (Fintype.card ι : ℝ)⁻¹ *
        ((p₀ * ∑ i : ι, Real.exp (β * w i)) *
          ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (β * w j))⁻¹)
      = p₀ * (((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (β * w j)) *
          ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (β * w j))⁻¹) := by ring
    _ = p₀ * 1 := by rw [mul_inv_cancel₀ hden]
    _ = p₀ := mul_one p₀

/-- At `\beta = 0`, `tiltedErrorProb w p₀ 0` reduces to the isotropic prior `p₀`. -/
@[simp]
theorem tiltedErrorProb_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (p₀ : ℝ) (i : ι) :
    tiltedErrorProb w p₀ 0 i = p₀ := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [tiltedErrorProb_def, hcard]

/-- At `\beta = 0`, `tiltedLLR w p₀ 0` reduces to the isotropic log-likelihood ratio
`\log((1 - p₀) / p₀)`. -/
@[simp]
theorem tiltedLLR_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (p₀ : ℝ) (i : ι) :
    tiltedLLR w p₀ 0 i = Real.log ((1 - p₀) / p₀) := by
  rw [tiltedLLR_def, tiltedErrorProb_zero]

/-- For `0 ≤ p₀` and `0 ≤ \beta`, larger directional weights `w i ≤ w j` yield larger tilted
error probabilities `tiltedErrorProb w p₀ \beta i ≤ tiltedErrorProb w p₀ \beta j`. -/
theorem tiltedErrorProb_mono_of_nonneg {ι : Type*} [Fintype ι] (w : ι → ℝ)
    {p₀ β : ℝ} (hp₀ : 0 ≤ p₀) (hβ : 0 ≤ β) {i j : ι} (hw : w i ≤ w j) :
    tiltedErrorProb w p₀ β i ≤ tiltedErrorProb w p₀ β j := by
  rw [tiltedErrorProb_def, tiltedErrorProb_def]
  have hden : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, Real.exp (β * w k) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  refine div_le_div_of_nonneg_right ?_ hden
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hβ)) hp₀

end TiltedPriors

/-! ### 2. MAP on forests and exact min-sum belief propagation -/

section MapAndForestBP

/-- The affine solution set `\mathcal{S}(s) = \{E \in \{0, 1\}^n : H E = s\}` of binary error
patterns consistent with syndrome `s`. -/
def syndromeSolutionSet {m ι : Type*} [Fintype ι]
    (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2) : Set (ι → ZMod 2) :=
  {E : ι → ZMod 2 | H *ᵥ E = s}

/-- Definitional unfolding of `syndromeSolutionSet`. -/
theorem syndromeSolutionSet_def {m ι : Type*} [Fintype ι]
    (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2) :
    syndromeSolutionSet H s = {E : ι → ZMod 2 | H *ᵥ E = s} := rfl

@[simp]
theorem mem_syndromeSolutionSet_iff {m ι : Type*} [Fintype ι]
    {H : Matrix m ι (ZMod 2)} {s : m → ZMod 2} {E : ι → ZMod 2} :
    E ∈ syndromeSolutionSet H s ↔ H *ᵥ E = s := Iff.rfl

/-- Posterior probability `\Pr(E \mid s)` of an error pattern `E` conditioned on the deterministic
syndrome event `H *ᵥ E = s`. -/
noncomputable def syndromePosterior {m ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2) (E : ι → ZMod 2) : ℝ := by
  classical
  exact if E ∈ syndromeSolutionSet H s then
    bernoulliPatternProb p E /
      ∑ E' ∈ Finset.univ.filter (fun E' ↦ E' ∈ syndromeSolutionSet H s),
        bernoulliPatternProb p E'
  else 0

/-- Definitional unfolding of `syndromePosterior` with explicit decidability instance. -/
theorem syndromePosterior_def {m ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2) (E : ι → ZMod 2)
    [DecidablePred (fun E' : ι → ZMod 2 ↦ E' ∈ syndromeSolutionSet H s)] :
    syndromePosterior p H s E =
      if E ∈ syndromeSolutionSet H s then
        bernoulliPatternProb p E /
          ∑ E' ∈ Finset.univ.filter (fun E' ↦ E' ∈ syndromeSolutionSet H s),
            bernoulliPatternProb p E'
      else 0 := by
  dsimp only [syndromePosterior]
  by_cases hE : E ∈ syndromeSolutionSet H s
  · simp only [hE, ↓reduceIte]
    congr 2
    exact filter_univ_congr (fun E' : ι → ZMod 2 ↦ E' ∈ syndromeSolutionSet H s) _ _
  · simp only [hE, ↓reduceIte]

/-- Evaluation of `syndromePosterior` on a syndrome-consistent error pattern `E`. -/
theorem syndromePosterior_of_mem {m ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2)
    [DecidablePred (fun E' : ι → ZMod 2 ↦ E' ∈ syndromeSolutionSet H s)]
    {E : ι → ZMod 2} (hE : E ∈ syndromeSolutionSet H s) :
    syndromePosterior p H s E =
      bernoulliPatternProb p E /
        ∑ E' ∈ Finset.univ.filter (fun E' ↦ E' ∈ syndromeSolutionSet H s),
          bernoulliPatternProb p E' := by
  rw [syndromePosterior_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hE h

/-- `syndromePosterior` vanishes outside `syndromeSolutionSet H s`. -/
theorem syndromePosterior_of_notMem {m ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2) {E : ι → ZMod 2}
    (hE : E ∉ syndromeSolutionSet H s) :
    syndromePosterior p H s E = 0 := by
  classical
  dsimp only [syndromePosterior]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hE

private lemma sum_syndromeSolutionSet_prob_pos {m ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1)
    (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2)
    [DecidablePred (fun E' : ι → ZMod 2 ↦ E' ∈ syndromeSolutionSet H s)]
    (hs : (syndromeSolutionSet H s).Nonempty) :
    0 < ∑ E' ∈ Finset.univ.filter (fun E' ↦ E' ∈ syndromeSolutionSet H s),
      bernoulliPatternProb p E' := by
  obtain ⟨E₀, hE₀⟩ := hs
  exact Finset.sum_pos (fun E' _ ↦ bernoulliPatternProb_pos hp E')
    ⟨E₀, Finset.mem_filter.mpr ⟨Finset.mem_univ E₀, hE₀⟩⟩

/-- When `0 < p i < 1` and `syndromeSolutionSet H s` is nonempty, `syndromePosterior p H s` sums
to `1`. -/
theorem sum_syndromePosterior_eq_one {m ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1)
    (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2) (hs : (syndromeSolutionSet H s).Nonempty) :
    ∑ E : ι → ZMod 2, syndromePosterior p H s E = 1 := by
  classical
  simp only [syndromePosterior_def, ← Finset.sum_filter, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (sum_syndromeSolutionSet_prob_pos hp H s hs).ne'

/-- **MAP vs. weighted min-sum order equivalence**: for `0 < p i < 1` and any two
syndrome-consistent patterns `E₁, E₂ \in \mathcal{S}(s)`, ordering by `bernoulliPatternProb p` or
`syndromePosterior p H s` reverses ordering by `directionalCost (mapWeight p)`. -/
theorem map_eq_weighted_min_sum {m ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1)
    (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2) {E₁ E₂ : ι → ZMod 2}
    (hE₁ : E₁ ∈ syndromeSolutionSet H s) (hE₂ : E₂ ∈ syndromeSolutionSet H s) :
    (bernoulliPatternProb p E₁ ≤ bernoulliPatternProb p E₂ ↔
        directionalCost (mapWeight p) E₂ ≤ directionalCost (mapWeight p) E₁) ∧
      (syndromePosterior p H s E₁ ≤ syndromePosterior p H s E₂ ↔
        directionalCost (mapWeight p) E₂ ≤ directionalCost (mapWeight p) E₁) := by
  classical
  have hpos₁ := bernoulliPatternProb_pos hp E₁
  have hpos₂ := bernoulliPatternProb_pos hp E₂
  have hprob : bernoulliPatternProb p E₁ ≤ bernoulliPatternProb p E₂ ↔
      directionalCost (mapWeight p) E₂ ≤ directionalCost (mapWeight p) E₁ := by
    rw [← Real.log_le_log_iff hpos₁ hpos₂, ← neg_le_neg_iff,
      neg_log_bernoulliPatternProb_eq hp E₁, neg_log_bernoulliPatternProb_eq hp E₂,
      sub_le_sub_iff_right]
  have hZ := sum_syndromeSolutionSet_prob_pos hp H s ⟨E₁, hE₁⟩
  have hpost : syndromePosterior p H s E₁ ≤ syndromePosterior p H s E₂ ↔
      bernoulliPatternProb p E₁ ≤ bernoulliPatternProb p E₂ := by
    rw [syndromePosterior_of_mem p H s hE₁, syndromePosterior_of_mem p H s hE₂,
      div_le_div_iff_of_pos_right hZ]
  exact ⟨hprob, hpost.trans hprob⟩

/-- Maximizing `syndromePosterior p H s` on `syndromeSolutionSet H s` is equivalent to minimizing
`directionalCost (mapWeight p)` on `syndromeSolutionSet H s`. -/
theorem isMaxOn_syndromePosterior_iff_isMinOn_directionalCost {m ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1)
    (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2) {EStar : ι → ZMod 2}
    (hEStar : EStar ∈ syndromeSolutionSet H s) :
    (∀ E ∈ syndromeSolutionSet H s, syndromePosterior p H s E ≤ syndromePosterior p H s EStar) ↔
      (∀ E ∈ syndromeSolutionSet H s,
        directionalCost (mapWeight p) EStar ≤ directionalCost (mapWeight p) E) := by
  refine ⟨fun hmax E hE ↦ ?_, fun hmin E hE ↦ ?_⟩
  · exact ((map_eq_weighted_min_sum hp H s hE hEStar).2).mp (hmax E hE)
  · exact ((map_eq_weighted_min_sum hp H s hE hEStar).2).mpr (hmin E hE)

/-- Factor graph over variable nodes `ι` and parity-check nodes `m` with binary alphabet `ZMod 2`,
unary costs `w i * b.val`, and hard parity-check indicator factors `0` when `(H *ᵥ E) a = s a`
and `\top` otherwise. -/
def parityCheckFactorGraph {m ι : Type*} [Fintype ι]
    (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2) (w : ι → ℝ) :
    ProbabilityTheory.DiscreteFactorGraph ι m (fun _ ↦ ZMod 2) where
  adj i a := H a i ≠ 0
  unary i b := ((w i * ((b.val : ℕ) : ℝ) : ℝ) : WithTop ℝ)
  factor a E := if (H *ᵥ E) a = s a then (0 : WithTop ℝ) else ⊤
  factor_local a x y hxy := by
    have hrow : (H *ᵥ x) a = (H *ᵥ y) a := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hai : H a i = 0
      · simp [hai]
      · rw [hxy i hai]
    simp [hrow]

@[simp]
theorem parityCheckFactorGraph_adj_iff {m ι : Type*} [Fintype ι]
    (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2) (w : ι → ℝ) (i : ι) (a : m) :
    (parityCheckFactorGraph H s w).adj i a ↔ H a i ≠ 0 := Iff.rfl

@[simp]
theorem parityCheckFactorGraph_unary {m ι : Type*} [Fintype ι]
    (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2) (w : ι → ℝ) (i : ι) (b : ZMod 2) :
    (parityCheckFactorGraph H s w).unary i b =
      ((w i * ((b.val : ℕ) : ℝ) : ℝ) : WithTop ℝ) := rfl

@[simp]
theorem parityCheckFactorGraph_factor {m ι : Type*} [Fintype ι]
    (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2) (w : ι → ℝ) (a : m) (E : ι → ZMod 2) :
    (parityCheckFactorGraph H s w).factor a E =
      if (H *ᵥ E) a = s a then (0 : WithTop ℝ) else ⊤ := rfl

/-- **Factor-graph energy identity**: the extended-real energy of `parityCheckFactorGraph H s w`
at `E` equals `(directionalCost w E : WithTop ℝ)` when `H *ᵥ E = s` and `\top` otherwise. -/
theorem parityCheckFactorGraph_energy_eq {m ι : Type*} [Fintype ι] [Fintype m]
    (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2) (w : ι → ℝ) (E : ι → ZMod 2)
    [DecidablePred (fun E' : ι → ZMod 2 ↦ E' ∈ syndromeSolutionSet H s)] :
    (parityCheckFactorGraph H s w).energy E =
      if E ∈ syndromeSolutionSet H s then ((directionalCost w E : ℝ) : WithTop ℝ) else ⊤ := by
  classical
  rw [ProbabilityTheory.DiscreteFactorGraph.energy_def, directionalCost_def]
  simp only [parityCheckFactorGraph_unary, parityCheckFactorGraph_factor]
  rw [← WithTop.coe_sum]
  by_cases hE : E ∈ syndromeSolutionSet H s
  · have hsum : (∑ a : m, (if (H *ᵥ E) a = s a then (0 : WithTop ℝ) else ⊤)) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [congrFun (mem_syndromeSolutionSet_iff.mp hE) a]
    simp [hE, hsum]
  · obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp (mt mem_syndromeSolutionSet_iff.mpr hE)
    have htop : (∑ a : m, (if (H *ᵥ E) a = s a then (0 : WithTop ℝ) else ⊤)) = ⊤ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀),
        ite_eq_right_iff.mpr (fun h ↦ absurd h ha₀), top_add]
    simp [hE, htop]

/-- On a connected tree factor graph (`(parityCheckFactorGraph H s w).IsTree`), the min-sum
belief at every qubit `i` and state `b` coincides identically with the exact min-marginal. -/
theorem min_sum_bp_eq_minMarginal_on_tree {m ι : Type*} [Fintype ι] [Fintype m]
    (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2) (w : ι → ℝ)
    (htree : (parityCheckFactorGraph H s w).IsTree) (i : ι) (b : ZMod 2) :
    (parityCheckFactorGraph H s w).minSumBelief i b =
      (parityCheckFactorGraph H s w).minMarginal i b :=
  (parityCheckFactorGraph H s w).minSumBelief_eq_minMarginal htree i b

/-- **MAP on forests equals weighted min-sum**: when `0 < p i < 1 / 2` and the factor graph of
`H` is acyclic (a forest), any unique minimizer `EStar \in \mathcal{S}(s)` of
`directionalCost (mapWeight p)` uniquely maximizes `syndromePosterior p H s` on
`\mathcal{S}(s)` and is strictly selected at every qubit `i` by min-sum belief propagation. -/
theorem min_sum_bp_exact_on_forest {m ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    {p : ι → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1 / 2)
    (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2)
    (hacyc : (parityCheckFactorGraph H s (mapWeight p)).IsAcyclic)
    {EStar : ι → ZMod 2} (hEStar_mem : EStar ∈ syndromeSolutionSet H s)
    (hEStar_min : ∀ E ∈ syndromeSolutionSet H s,
      directionalCost (mapWeight p) EStar ≤ directionalCost (mapWeight p) E)
    (hEStar_uniq : ∀ E ∈ syndromeSolutionSet H s,
      directionalCost (mapWeight p) E = directionalCost (mapWeight p) EStar → E = EStar) :
    (∀ (i : ι) (b : ZMod 2),
        (parityCheckFactorGraph H s (mapWeight p)).minMarginal i b =
          (parityCheckFactorGraph H s (mapWeight p)).minSumBelief i b +
            (parityCheckFactorGraph H s (mapWeight p)).offComponentMinEnergy i) ∧
      ((∀ E ∈ syndromeSolutionSet H s,
          syndromePosterior p H s E ≤ syndromePosterior p H s EStar) ∧
        (∀ E ∈ syndromeSolutionSet H s,
          syndromePosterior p H s E = syndromePosterior p H s EStar → E = EStar)) ∧
      (∀ (i : ι) {b : ZMod 2}, b ≠ EStar i →
        (parityCheckFactorGraph H s (mapWeight p)).minSumBelief i (EStar i) <
          (parityCheckFactorGraph H s (mapWeight p)).minSumBelief i b) := by
  classical
  have hp01 : ∀ i, 0 < p i ∧ p i < 1 := fun i ↦ ⟨(hp i).1, by linarith [(hp i).2]⟩
  let FG := parityCheckFactorGraph H s (mapWeight p)
  have hFG_min : ∀ E : ι → ZMod 2, FG.energy EStar ≤ FG.energy E := by
    intro E
    dsimp only [FG]
    rw [parityCheckFactorGraph_energy_eq, parityCheckFactorGraph_energy_eq,
      ite_eq_left_iff.mpr (fun h ↦ absurd hEStar_mem h)]
    split_ifs with hE
    · exact WithTop.coe_le_coe.mpr (hEStar_min E hE)
    · exact le_top
  have hFG_uniq : ∀ E : ι → ZMod 2, FG.energy E = FG.energy EStar → E = EStar := by
    intro E heq
    dsimp only [FG] at heq
    rw [parityCheckFactorGraph_energy_eq, parityCheckFactorGraph_energy_eq,
      ite_eq_left_iff.mpr (fun h ↦ absurd hEStar_mem h)] at heq
    split_ifs at heq with hE
    · exact hEStar_uniq E hE (WithTop.coe_inj.mp heq)
    · exact absurd heq WithTop.top_ne_coe
  refine ⟨fun i b ↦ FG.minMarginal_eq_minSumBelief_add_offComponent hacyc i b, ⟨?_, ?_⟩, ?_⟩
  · exact (isMaxOn_syndromePosterior_iff_isMinOn_directionalCost hp01 H s hEStar_mem).mpr hEStar_min
  · intro E hE heq
    have hcost : directionalCost (mapWeight p) E = directionalCost (mapWeight p) EStar :=
      le_antisymm
        (((map_eq_weighted_min_sum hp01 H s hEStar_mem hE).2).mp (le_of_eq heq.symm))
        (hEStar_min E hE)
    exact hEStar_uniq E hE hcost
  · intro i b hb
    exact FG.minSumBelief_lt_of_unique_isMin hacyc hFG_min hFG_uniq i hb

end MapAndForestBP

/-! ### 3. Coset posteriors -/

section CosetPosterior

/-- Posterior probability `\Pr(\mathcal{C} \mid s) = \sum_{v \in \mathcal{C}} \Pr(v \mid s)` of a
subset or coset `C : Set (ι → ZMod 2)` given syndrome `s`. -/
noncomputable def cosetPosterior {m ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2) (C : Set (ι → ZMod 2)) : ℝ := by
  classical
  exact ∑ v ∈ Finset.univ.filter (fun v : ι → ZMod 2 ↦ v ∈ C), syndromePosterior p H s v

/-- Definitional unfolding of `cosetPosterior` with explicit decidability instance. -/
theorem cosetPosterior_def {m ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2) (C : Set (ι → ZMod 2))
    [DecidablePred (fun v : ι → ZMod 2 ↦ v ∈ C)] :
    cosetPosterior p H s C =
      ∑ v ∈ Finset.univ.filter (fun v : ι → ZMod 2 ↦ v ∈ C), syndromePosterior p H s v := by
  dsimp only [cosetPosterior]
  congr 1
  exact filter_univ_congr (fun v : ι → ZMod 2 ↦ v ∈ C) _ _

/-- **Coset posterior proportionality**: for `0 < p i < 1`, nonempty `syndromeSolutionSet H s`,
and any coset `C \subseteq \mathcal{S}(s)`, `\Pr(\mathcal{C} \mid s)` equals the normalized
Boltzmann sum `\sum_{v \in \mathcal{C}} \exp(-\Delta_{w^{\mathrm{MAP}}}(v))` over
`\mathcal{S}(s)`. -/
theorem coset_posterior_proportional {m ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1)
    (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2)
    (hs : (syndromeSolutionSet H s).Nonempty)
    {C : Set (ι → ZMod 2)} (hC : C ⊆ syndromeSolutionSet H s)
    [DecidablePred (fun v : ι → ZMod 2 ↦ v ∈ C)]
    [DecidablePred (fun E : ι → ZMod 2 ↦ E ∈ syndromeSolutionSet H s)] :
    cosetPosterior p H s C =
      (∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ C),
        Real.exp (-directionalCost (mapWeight p) v)) /
      (∑ E ∈ Finset.univ.filter (fun E ↦ E ∈ syndromeSolutionSet H s),
        Real.exp (-directionalCost (mapWeight p) E)) := by
  let K : ℝ := Real.exp (∑ i : ι, Real.log (1 - p i))
  have hK : K ≠ 0 := (Real.exp_pos _).ne'
  have hZ_eq :
      (∑ E ∈ Finset.univ.filter (fun E ↦ E ∈ syndromeSolutionSet H s),
        bernoulliPatternProb p E) =
      K * ∑ E ∈ Finset.univ.filter (fun E ↦ E ∈ syndromeSolutionSet H s),
        Real.exp (-directionalCost (mapWeight p) E) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    exact bernoulliPatternProb_eq_exp_neg_directionalCost hp E
  rw [cosetPosterior_def]
  have hnum :
      (∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ C), syndromePosterior p H s v) =
      (∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ C),
        bernoulliPatternProb p v) /
      (∑ E ∈ Finset.univ.filter (fun E ↦ E ∈ syndromeSolutionSet H s),
        bernoulliPatternProb p E) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [syndromePosterior_of_mem p H s (hC (Finset.mem_filter.mp hv).2), div_eq_mul_inv]
  have hnum_K :
      (∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ C), bernoulliPatternProb p v) =
      K * ∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ C),
        Real.exp (-directionalCost (mapWeight p) v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact bernoulliPatternProb_eq_exp_neg_directionalCost hp v
  have hden_ne :
      (∑ E ∈ Finset.univ.filter (fun E ↦ E ∈ syndromeSolutionSet H s),
        Real.exp (-directionalCost (mapWeight p) E)) ≠ 0 := by
    intro h0
    have hpos := sum_syndromeSolutionSet_prob_pos hp H s hs
    rw [hZ_eq, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [hnum, hnum_K, hZ_eq, mul_div_mul_left _ _ hK]

/-- The set of `X`-error patterns belonging to a given `X`-degeneracy class
`c : DegeneracyClassX Q e₀`. -/
def degeneracyCosetSet {mX mZ ι : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
    (Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι)
    (e₀ : ι → ZMod 2) (c : DegeneracyClassX Q e₀) : Set (ι → ZMod 2) :=
  {v : ι → ZMod 2 | ∃ hv : v ∈ solutionSetX Q (Q.hZ *ᵥ e₀),
    mkDegeneracyClassX Q e₀ ⟨v, hv⟩ = c}

/-- Specialization of `coset_posterior_proportional` to any CSS degeneracy class
`c : DegeneracyClassX Q e₀`. -/
theorem cosetPosterior_degeneracyClassX {mX mZ ι : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype mX] [Fintype mZ]
    (Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι)
    {p : ι → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1)
    (e₀ : ι → ZMod 2) (c : DegeneracyClassX Q e₀)
    [DecidablePred (fun v : ι → ZMod 2 ↦ v ∈ degeneracyCosetSet Q e₀ c)]
    [DecidablePred (fun E : ι → ZMod 2 ↦ E ∈ syndromeSolutionSet Q.hZ (Q.hZ *ᵥ e₀))] :
    cosetPosterior p Q.hZ (Q.hZ *ᵥ e₀) (degeneracyCosetSet Q e₀ c) =
      (∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ degeneracyCosetSet Q e₀ c),
        Real.exp (-directionalCost (mapWeight p) v)) /
      (∑ E ∈ Finset.univ.filter (fun E ↦ E ∈ syndromeSolutionSet Q.hZ (Q.hZ *ᵥ e₀)),
        Real.exp (-directionalCost (mapWeight p) E)) :=
  coset_posterior_proportional hp Q.hZ (Q.hZ *ᵥ e₀) ⟨e₀, mem_syndromeSolutionSet_iff.mpr rfl⟩
    (by rintro _ ⟨hv, _⟩; exact hv)

end CosetPosterior

/-! ### 4. Anisotropic BP+OSD candidate ranking -/

section CandidateRanking

/-- Select a candidate error pattern minimizing `directionalCost w` over a nonempty finite set
`candidates` of syndrome-consistent patterns. -/
noncomputable def selectBestDirectionalCandidate {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (candidates : Finset (ι → ZMod 2)) (hcand : candidates.Nonempty) :
    ι → ZMod 2 :=
  Classical.choose (Finset.exists_mem_eq_inf' hcand (directionalCost w))

/-- `selectBestDirectionalCandidate` belongs to `candidates`. -/
theorem selectBestDirectionalCandidate_mem {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (candidates : Finset (ι → ZMod 2)) (hcand : candidates.Nonempty) :
    selectBestDirectionalCandidate w candidates hcand ∈ candidates :=
  (Classical.choose_spec (Finset.exists_mem_eq_inf' hcand (directionalCost w))).1

/-- Whenever every candidate in `candidates` lies in `syndromeSolutionSet H s`,
`selectBestDirectionalCandidate` is syndrome-consistent (`H *ᵥ E = s`). -/
theorem selectBestDirectionalCandidate_mem_syndromeSolutionSet {m ι : Type*} [Fintype ι]
    (w : ι → ℝ) (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2)
    (candidates : Finset (ι → ZMod 2)) (hcand : candidates.Nonempty)
    (hcand_synd : ∀ E ∈ candidates, E ∈ syndromeSolutionSet H s) :
    selectBestDirectionalCandidate w candidates hcand ∈ syndromeSolutionSet H s :=
  hcand_synd _ (selectBestDirectionalCandidate_mem w candidates hcand)

/-- `selectBestDirectionalCandidate` achieves the minimum `directionalCost w` among all
candidates in `candidates`. -/
theorem selectBestDirectionalCandidate_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (candidates : Finset (ι → ZMod 2)) (hcand : candidates.Nonempty)
    {E : ι → ZMod 2} (hE : E ∈ candidates) :
    directionalCost w (selectBestDirectionalCandidate w candidates hcand) ≤
      directionalCost w E := by
  have hspec := (Classical.choose_spec (Finset.exists_mem_eq_inf' hcand (directionalCost w))).2
  dsimp only [selectBestDirectionalCandidate]
  rw [← hspec]
  exact Finset.inf'_le (directionalCost w) hE

/-- When ranked by `mapWeight p` with `0 < p i < 1` over syndrome-consistent candidates,
`selectBestDirectionalCandidate` maximizes `syndromePosterior p H s` on `candidates`. -/
theorem selectBestDirectionalCandidate_max_posterior {m ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1)
    (H : Matrix m ι (ZMod 2)) (s : m → ZMod 2)
    (candidates : Finset (ι → ZMod 2)) (hcand : candidates.Nonempty)
    (hcand_synd : ∀ E ∈ candidates, E ∈ syndromeSolutionSet H s)
    {E : ι → ZMod 2} (hE : E ∈ candidates) :
    syndromePosterior p H s E ≤
      syndromePosterior p H s
        (selectBestDirectionalCandidate (mapWeight p) candidates hcand) := by
  have hbest_synd := selectBestDirectionalCandidate_mem_syndromeSolutionSet
    (mapWeight p) H s candidates hcand hcand_synd
  exact ((map_eq_weighted_min_sum hp H s (hcand_synd E hE) hbest_synd).2).mpr
    (selectBestDirectionalCandidate_le (mapWeight p) candidates hcand hE)

end CandidateRanking

/-! ### 5. Concrete tree-decoding witness -/

section ConcreteWitness

/-- A 3-qubit, 2-check chain parity-check matrix `[[1, 1, 0], [0, 1, 1]]` over `ZMod 2`. -/
def chainCheckMatrix : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of fun a i ↦
    if (a = 0 ∧ (i = 0 ∨ i = 1)) ∨ (a = 1 ∧ (i = 1 ∨ i = 2)) then 1 else 0

private def chainCheckEmbed : Fin 3 ⊕ Fin 2 → Fin 5
  | .inl 0 => 0
  | .inr 0 => 1
  | .inl 1 => 2
  | .inr 1 => 3
  | .inl 2 => 4

private lemma chainCheckEmbed_injective : Function.Injective chainCheckEmbed := by
  intro u v h
  rcases u with i | a <;> rcases v with j | b
  · fin_cases i <;> fin_cases j <;> simp [chainCheckEmbed] at h ⊢
  · fin_cases i <;> fin_cases b <;> simp [chainCheckEmbed] at h
  · fin_cases a <;> fin_cases j <;> simp [chainCheckEmbed] at h
  · fin_cases a <;> fin_cases b <;> simp [chainCheckEmbed] at h ⊢

private def chainCheckHom (s : Fin 2 → ZMod 2) (w : Fin 3 → ℝ) :
    (parityCheckFactorGraph chainCheckMatrix s w).bipartiteGraph →g SimpleGraph.pathGraph 5 where
  toFun := chainCheckEmbed
  map_rel' {u v} hadj := by
    rcases u with i | a <;> rcases v with j | b
    · simp at hadj
    · fin_cases i <;> fin_cases b <;>
        simp [chainCheckMatrix, chainCheckEmbed, SimpleGraph.pathGraph_adj] at hadj ⊢
    · fin_cases a <;> fin_cases j <;>
        simp [chainCheckMatrix, chainCheckEmbed, SimpleGraph.pathGraph_adj] at hadj ⊢
    · simp at hadj

/-- The parity-check factor graph of `chainCheckMatrix` is acyclic for every syndrome `s` and
weight vector `w`. -/
theorem isAcyclic_parityCheckFactorGraph_chainCheckMatrix
    (s : Fin 2 → ZMod 2) (w : Fin 3 → ℝ) :
    (parityCheckFactorGraph chainCheckMatrix s w).IsAcyclic :=
  (SimpleGraph.isAcyclic_pathGraph 5).comap (chainCheckHom s w) chainCheckEmbed_injective

/-- Concrete non-uniform site error probabilities `(1/10, 1/20, 1/30)` for the 3-qubit chain
witness. -/
noncomputable def chainSiteProbs : Fin 3 → ℝ
  | 0 => 1 / 10
  | 1 => 1 / 20
  | 2 => 1 / 30

/-- Target syndrome `(1, 0)` on `chainCheckMatrix`, whose affine solution set is
`{(1, 0, 0), (0, 1, 1)}`. -/
def chainTargetSyndrome : Fin 2 → ZMod 2
  | 0 => 1
  | 1 => 0

/-- Unique MAP error pattern `(1, 0, 0)` for `chainCheckMatrix` with syndrome `(1, 0)` and
site probabilities `(1/10, 1/20, 1/30)`. -/
def chainMapEstimate : Fin 3 → ZMod 2
  | 0 => 1
  | 1 => 0
  | 2 => 0

private lemma chainCheckMatrix_solution_cases {E : Fin 3 → ZMod 2}
    (hE : E ∈ syndromeSolutionSet chainCheckMatrix chainTargetSyndrome) :
    E = chainMapEstimate ∨ E = fun i : Fin 3 ↦ if i = 0 then 0 else 1 := by
  have h0 : (chainCheckMatrix *ᵥ E) 0 = 1 := congrFun hE 0
  have h1 : (chainCheckMatrix *ᵥ E) 1 = 0 := congrFun hE 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, chainCheckMatrix,
    Matrix.of_apply] at h0 h1
  rcases zmod2_cases (E 0) with e0 | e0 <;>
    rcases zmod2_cases (E 1) with e1 | e1 <;>
    rcases zmod2_cases (E 2) with e2 | e2 <;>
    simp [e0, e1, e2] at h0 h1
  · right
    ext i
    fin_cases i <;> simp [e0, e1, e2]
  · left
    ext i
    fin_cases i <;> simp [chainMapEstimate, e0, e1, e2]

/-- On `chainCheckMatrix` with `chainTargetSyndrome` and `chainSiteProbs`, min-sum belief
propagation strictly selects `chainMapEstimate = (1, 0, 0)` at every qubit `i : Fin 3`. -/
theorem minSumBelief_chainCheckMatrix_lt (i : Fin 3) {b : ZMod 2}
    (hb : b ≠ chainMapEstimate i) :
    (parityCheckFactorGraph chainCheckMatrix chainTargetSyndrome
      (mapWeight chainSiteProbs)).minSumBelief i (chainMapEstimate i) <
    (parityCheckFactorGraph chainCheckMatrix chainTargetSyndrome
      (mapWeight chainSiteProbs)).minSumBelief i b := by
  have hp : ∀ j : Fin 3, 0 < chainSiteProbs j ∧ chainSiteProbs j < 1 / 2 := by
    intro j
    fin_cases j <;> simp [chainSiteProbs] <;> norm_num
  have hmem : chainMapEstimate ∈ syndromeSolutionSet chainCheckMatrix chainTargetSyndrome := by
    ext a
    fin_cases a <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, chainCheckMatrix,
        chainTargetSyndrome, chainMapEstimate]
  have hlt_cost :
      directionalCost (mapWeight chainSiteProbs) chainMapEstimate <
        directionalCost (mapWeight chainSiteProbs) (fun j : Fin 3 ↦ if j = 0 then 0 else 1) := by
    suffices Real.log ((1 - 10⁻¹) * 10) <
        Real.log ((1 - 20⁻¹) * 20) + Real.log ((1 - 30⁻¹) * 30) by
      have hcast : (ZMod.cast (1 : ZMod 2) : ℝ) = 1 := by
        rw [ZMod.cast_eq_val, ZMod.val_one, Nat.cast_one]
      simpa [directionalCost_def, Fin.sum_univ_three, chainMapEstimate, mapWeight_def,
        chainSiteProbs, hcast] using this
    norm_num
    have hlog1 : Real.log 9 < Real.log 19 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have hlog2 : 0 < Real.log 29 :=
      Real.log_pos (by norm_num)
    linarith
  have hmin : ∀ E ∈ syndromeSolutionSet chainCheckMatrix chainTargetSyndrome,
      directionalCost (mapWeight chainSiteProbs) chainMapEstimate ≤
        directionalCost (mapWeight chainSiteProbs) E := by
    intro E hE
    rcases chainCheckMatrix_solution_cases hE with rfl | rfl
    · exact le_rfl
    · exact hlt_cost.le
  have huniq : ∀ E ∈ syndromeSolutionSet chainCheckMatrix chainTargetSyndrome,
      directionalCost (mapWeight chainSiteProbs) E =
        directionalCost (mapWeight chainSiteProbs) chainMapEstimate → E = chainMapEstimate := by
    intro E hE heq
    rcases chainCheckMatrix_solution_cases hE with rfl | rfl
    · rfl
    · exact absurd heq hlt_cost.ne'
  exact (min_sum_bp_exact_on_forest hp chainCheckMatrix chainTargetSyndrome
    (isAcyclic_parityCheckFactorGraph_chainCheckMatrix _ _) hmem hmin huniq).2.2 i hb

end ConcreteWitness

end Papers.arxiv_2601_07240
