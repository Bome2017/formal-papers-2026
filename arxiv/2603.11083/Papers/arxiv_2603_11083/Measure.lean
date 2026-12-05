module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kuznetsov, "Probabilistic
   Disjunctive Normal Forms in Temporal Logic and Automata Theory", arXiv:2603.11083 (v1),
   https://arxiv.org/abs/2603.11083v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2603_11083.Basic

import Mathlib.Data.Nat.Log

/-!
# Venjunctions, Discrete Probability Measure, Entropy, and Generated Languages

Formalizes the finite space $\mathcal{V}(m, n)$ of deterministic venjunctions of length $n$
over $m$ variables, the product probability mass function and probability measure $\mu_\Xi$
induced by a PDNF $Z(\Xi)$, the total Shannon entropy $H_{\mathrm{tot}}(\Xi)$, the generated
finite language $L(Z)$ as a Cartesian product of local literal alphabets, and the base-$3$
hidden-variable deterministic expansion.

## Main declarations

- `Papers.arxiv_2603_11083.Venjunction`: deterministic venjunctions in $\mathcal{V}(m, n)$
  of cardinality $3^{nm}$.
- `Papers.arxiv_2603_11083.pdnfPMF` and `Papers.arxiv_2603_11083.pdnfMeasure`: the discrete
  product probability mass function and probability measure $\mu_\Xi$ on $\mathcal{V}(m, n)$.
- `Papers.arxiv_2603_11083.pdnfTotalEntropy`: total Shannon entropy $H_{\mathrm{tot}}(\Xi)$,
  decomposing as the sum of positional entropies, vanishing iff deterministic, and bounded above
  by $nm \log 3$.
- `Papers.arxiv_2603_11083.pdnfLanguage`: the generated finite language $L(Z)$ factored as a
  Cartesian product of local literal sets with $1 \le |L(Z)| \le 3^{nm}$.
- `Papers.arxiv_2603_11083.hiddenVarEncoding`: injective base-$3$ assignment of
  $l = \lceil \log_3 |\mathcal{V}_+| \rceil$ auxiliary hidden variables representing any finite
  subset $\mathcal{V}_+ \subseteq \mathcal{V}(m, n)$.

## Source correspondence

In `author220226.tex` (`arXiv:2603.11083v1`):
- Section 3 and Appendix C, Proposition 1:
  `Venjunction`, `card_venjunction`, `pdnfPMF`, `pdnfMeasure`,
  `instIsProbabilityMeasure_pdnfMeasure`, `pdnfMeasure_apply_finset`, `pdnfMeasure_univ`.
- Section 3.1, Remark (lines 238–246):
  `pdnfTotalEntropy`, `pdnfTotalEntropy_eq_sum`, `pdnfTotalEntropy_nonneg`,
  `pdnfTotalEntropy_le_log_card`, `pdnfTotalEntropy_eq_zero_iff`,
  `pdnfTotalEntropy_eq_log_card_iff`.
- Section 4 (`\label{sec:regexp}`, lines 248–282) and Section 5 (lines 450–467):
  `pdnfLanguage`, `localLanguage`, `mem_pdnfLanguage_iff`, `pdnfLanguage_nonempty`,
  `card_pdnfLanguage_bounds`, `base3Literal`, `hiddenVarEncoding`,
  `hiddenVarEncoding_injective`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2603_11083

/-! ### 1. Deterministic Venjunctions -/

instance instMeasurableSpaceLiteral : MeasurableSpace Literal := ⊤

instance instMeasurableSingletonClassLiteral : MeasurableSingletonClass Literal :=
  ⟨fun _ ↦ trivial⟩

/-- A deterministic venjunction $\langle v \rangle = v_{n1} \wedge \dots \wedge v_{nm} \angle \dots
\angle v_{11} \wedge \dots \wedge v_{1m}$ in $\mathcal{V}(m, n)$, assigning one of the three
literals $\overline{x}_j, \varepsilon, x_j$ to each time step $i \in \{1, \dots, n\}$ and
variable $j \in \{1, \dots, m\}$. -/
abbrev Venjunction (m n : ℕ) : Type := Fin n → Fin m → Literal

/-- The space $\mathcal{V}(m, n)$ has exact cardinality $3^{nm}$. -/
theorem card_venjunction (m n : ℕ) :
    Fintype.card (Venjunction m n) = 3 ^ (n * m) := by
  simp [Venjunction, Literal.card_literal, ← pow_mul, mul_comm]

/-! ### 2. Discrete Product Probability Measure on Venjunctions -/

section DiscreteMeasure

variable {m n : ℕ}

/-- Single-position probability mass function on `Literal` determined by $F_\ell^j(\xi)$. -/
noncomputable def literalPMF (F : ParametricWeightFamily m) (j : Fin m) (ξ : ℝ) : PMF Literal :=
  PMF.ofFintype (fun ℓ ↦ ENNReal.ofReal (F.prob ℓ j ξ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ℓ _ ↦ F.nonneg ℓ j ξ),
      F.sum_fintype_eq_one, ENNReal.ofReal_one])

/-- Pointwise mass of `literalPMF` in `ℝ≥0∞`. -/
@[simp] theorem literalPMF_apply (F : ParametricWeightFamily m) (j : Fin m) (ξ : ℝ)
    (ℓ : Literal) :
    literalPMF F j ξ ℓ = ENNReal.ofReal (F.prob ℓ j ξ) := rfl

/-- Real-valued pointwise mass of `literalPMF`. -/
theorem literalPMF_apply_toReal (F : ParametricWeightFamily m) (j : Fin m) (ξ : ℝ)
    (ℓ : Literal) :
    (literalPMF F j ξ ℓ).toReal = F.prob ℓ j ξ := by
  rw [literalPMF_apply, ENNReal.toReal_ofReal (F.nonneg ℓ j ξ)]

/-- Product probability mass function $\mu_\Xi$ on $\mathcal{V}(m, n)$ induced by a PDNF $Z$
under weight family $\mathbf{F}$. -/
noncomputable def pdnfPMF (F : ParametricWeightFamily m) (Z : PDNF m n) :
    PMF (Venjunction m n) :=
  PMF.pi fun i : Fin n ↦ PMF.pi fun j : Fin m ↦ literalPMF F j (Z.weights i j)

/-- Pointwise probability mass $\mu_\Xi(\{\langle v \rangle\})$ in `ℝ≥0∞`. -/
@[simp] theorem pdnfPMF_apply (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v : Venjunction m n) :
    pdnfPMF F Z v =
      ∏ i : Fin n, ∏ j : Fin m, ENNReal.ofReal (F.prob (v i j) j (Z.weights i j)) := by
  simp [pdnfPMF, PMF.pi_apply]

/-- Real-valued probability mass $\mu_\Xi(\{\langle v \rangle\})$ of a single venjunction. -/
theorem pdnfPMF_apply_toReal (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v : Venjunction m n) :
    (pdnfPMF F Z v).toReal =
      ∏ i : Fin n, ∏ j : Fin m, F.prob (v i j) j (Z.weights i j) := by
  rw [pdnfPMF_apply, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ ↦ ENNReal.toReal_ofReal (F.nonneg _ _ _)

/-- The discrete probability measure $\mu_\Xi$ on $(\mathcal{V}(m, n), 2^{\mathcal{V}(m, n)})$
induced by a PDNF $Z$. -/
noncomputable def pdnfMeasure (F : ParametricWeightFamily m) (Z : PDNF m n) :
    Measure (Venjunction m n) :=
  (pdnfPMF F Z).toMeasure

/-- Proposition 1: $\mu_\Xi$ is a probability measure on $\mathcal{V}(m, n)$. -/
noncomputable instance instIsProbabilityMeasure_pdnfMeasure (F : ParametricWeightFamily m)
    (Z : PDNF m n) : IsProbabilityMeasure (pdnfMeasure F Z) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Measure of a singleton venjunction under $\mu_\Xi$. -/
@[simp] theorem pdnfMeasure_apply_singleton (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v : Venjunction m n) :
    pdnfMeasure F Z {v} = pdnfPMF F Z v := by
  rw [pdnfMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v)]

/-- Additive evaluation of $\mu_\Xi(A)$ on a finite subset $A \subseteq \mathcal{V}(m, n)$. -/
theorem pdnfMeasure_apply_finset (F : ParametricWeightFamily m) (Z : PDNF m n)
    (A : Finset (Venjunction m n)) :
    pdnfMeasure F Z (A : Set (Venjunction m n)) = ∑ v ∈ A, pdnfPMF F Z v := by
  rw [pdnfMeasure, PMF.toMeasure_apply_finset]

/-- Total normalization $\mu_\Xi(\mathcal{V}(m, n)) = 1$. -/
theorem pdnfMeasure_univ (F : ParametricWeightFamily m) (Z : PDNF m n) :
    pdnfMeasure F Z Set.univ = 1 :=
  measure_univ

end DiscreteMeasure

/-! ### 3. Shannon Entropy of a PDNF -/

section Entropy

variable {m n : ℕ}

/-- Total Shannon entropy $H_{\mathrm{tot}}(\Xi) = -\sum_{\langle v \rangle \in \mathcal{V}(m,n)}
\mu_\Xi(\{\langle v \rangle\}) \log \mu_\Xi(\{\langle v \rangle\})$ of a PDNF $Z(\Xi)$. -/
noncomputable def pdnfTotalEntropy (F : ParametricWeightFamily m) (Z : PDNF m n) : ℝ :=
  InformationTheory.pmfShannonEntropyReal (pdnfPMF F Z)

/-- Definitional unfolding of `pdnfTotalEntropy`. -/
lemma pdnfTotalEntropy_def (F : ParametricWeightFamily m) (Z : PDNF m n) :
    pdnfTotalEntropy F Z = InformationTheory.pmfShannonEntropyReal (pdnfPMF F Z) := rfl

/-- Additivity of Shannon entropy across independent time steps and variables:
$H_{\mathrm{tot}}(\Xi) = \sum_{i=1}^n \sum_{j=1}^m H_{ij}$. -/
theorem pdnfTotalEntropy_eq_sum (F : ParametricWeightFamily m) (Z : PDNF m n) :
    pdnfTotalEntropy F Z =
      ∑ i : Fin n, ∑ j : Fin m,
        InformationTheory.pmfShannonEntropyReal (literalPMF F j (Z.weights i j)) := by
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [pdnfTotalEntropy_def, InformationTheory.pmfShannonEntropyReal_def,
    ← div_mul_cancel₀ (∑ x : Venjunction m n, Real.negMulLog (pdnfPMF F Z x).toReal) hlog2,
    ← Nat.cast_ofNat (n := 2), ← InformationTheory.pmfEntropyBase_def,
    pdnfPMF, InformationTheory.pmfEntropyBase_pi, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [InformationTheory.pmfEntropyBase_pi, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [InformationTheory.pmfEntropyBase_def, InformationTheory.pmfShannonEntropyReal_def,
    Nat.cast_ofNat, div_mul_cancel₀ _ hlog2]

/-- Total entropy of a PDNF is nonnegative. -/
theorem pdnfTotalEntropy_nonneg (F : ParametricWeightFamily m) (Z : PDNF m n) :
    0 ≤ pdnfTotalEntropy F Z :=
  InformationTheory.pmfShannonEntropyReal_nonneg _

/-- Total entropy of a PDNF is at most $nm \log 3$. -/
theorem pdnfTotalEntropy_le_log_card (F : ParametricWeightFamily m) (Z : PDNF m n) :
    pdnfTotalEntropy F Z ≤ (n * m : ℝ) * Real.log 3 := by
  have h := InformationTheory.pmfShannonEntropyReal_le_log_card (pdnfPMF F Z)
  rw [card_venjunction, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul] at h
  exact h

/-- Total entropy vanishes if and only if $\mu_\Xi$ is concentrated on a single deterministic
venjunction. -/
theorem pdnfTotalEntropy_eq_zero_iff (F : ParametricWeightFamily m) (Z : PDNF m n) :
    pdnfTotalEntropy F Z = 0 ↔ ∃ v : Venjunction m n, pdnfPMF F Z = PMF.pure v :=
  InformationTheory.pmfShannonEntropyReal_eq_zero_iff _

/-- Total entropy attains the maximum $nm \log 3$ if and only if $\mu_\Xi$ is the uniform
distribution on $\mathcal{V}(m, n)$. -/
theorem pdnfTotalEntropy_eq_log_card_iff (F : ParametricWeightFamily m) (Z : PDNF m n) :
    pdnfTotalEntropy F Z = (n * m : ℝ) * Real.log 3 ↔
      pdnfPMF F Z = PMF.uniformFintype (Venjunction m n) := by
  have h := InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (pdnfPMF F Z)
  rw [card_venjunction, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul] at h
  exact h

end Entropy

/-! ### 4. Generated Finite Languages and Hidden-Variable Encoding -/

section LanguagesAndHiddenVars

variable {m n : ℕ}

/-- The finite language $L(Z) = \{ \langle v \rangle \in \mathcal{V}(m, n) \mid
\mu_\Xi(\{\langle v \rangle\}) > 0 \}$ generated by a PDNF $Z$. -/
noncomputable def pdnfLanguage (F : ParametricWeightFamily m) (Z : PDNF m n) :
    Set (Venjunction m n) :=
  (pdnfPMF F Z).support

/-- Local literal alphabet $L_{ij} = \{ \ell \mid F_\ell^j(\xi_{ij}) > 0 \}$ at position
$(i, j)$. -/
def localLanguage (F : ParametricWeightFamily m) (Z : PDNF m n) (i : Fin n) (j : Fin m) :
    Set Literal :=
  {ℓ : Literal | 0 < F.prob ℓ j (Z.weights i j)}

/-- Cartesian product factorization $L(Z) = \prod_{i=1}^n \prod_{j=1}^m L_{ij}$: a venjunction
belongs to $L(Z)$ iff every entry $v_{ij}$ has strictly positive realization probability. -/
theorem mem_pdnfLanguage_iff (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v : Venjunction m n) :
    v ∈ pdnfLanguage F Z ↔ ∀ i : Fin n, ∀ j : Fin m, v i j ∈ localLanguage F Z i j := by
  simp only [pdnfLanguage, localLanguage, Set.mem_ofPred_eq, PMF.mem_support_iff, pdnfPMF_apply,
    ne_eq, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, not_exists, ENNReal.ofReal_eq_zero,
    not_le]

/-- Every PDNF generates a nonempty set of possible venjunctions. -/
theorem pdnfLanguage_nonempty (F : ParametricWeightFamily m) (Z : PDNF m n) :
    (pdnfLanguage F Z).Nonempty :=
  PMF.support_nonempty _

/-- Finset representation of the generated language $L(Z)$. -/
noncomputable def pdnfLanguageFinset (F : ParametricWeightFamily m) (Z : PDNF m n) :
    Finset (Venjunction m n) :=
  Finset.univ.filter fun v ↦ ∀ i j, 0 < F.prob (v i j) j (Z.weights i j)

/-- Coercing `pdnfLanguageFinset F Z` to a set recovers `pdnfLanguage F Z`. -/
@[simp] theorem coe_pdnfLanguageFinset (F : ParametricWeightFamily m) (Z : PDNF m n) :
    (pdnfLanguageFinset F Z : Set (Venjunction m n)) = pdnfLanguage F Z := by
  ext v
  simp only [pdnfLanguageFinset, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    mem_pdnfLanguage_iff, localLanguage]

/-- Cardinality bounds $1 \le |L(Z)| \le 3^{nm}$ for the generated language of a PDNF. -/
theorem card_pdnfLanguage_bounds (F : ParametricWeightFamily m) (Z : PDNF m n) :
    1 ≤ (pdnfLanguageFinset F Z).card ∧ (pdnfLanguageFinset F Z).card ≤ 3 ^ (n * m) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv⟩ := pdnfLanguage_nonempty F Z
    rw [← coe_pdnfLanguageFinset, Finset.mem_coe] at hv
    exact Finset.card_pos.mpr ⟨v, hv⟩
  · calc (pdnfLanguageFinset F Z).card
        ≤ Fintype.card (Venjunction m n) := Finset.card_le_univ _
      _ = 3 ^ (n * m) := card_venjunction m n

/-- The $s$-th base-$3$ digit of a natural number $r$ encoded as a ternary literal. -/
def base3Literal (r s : ℕ) : Literal :=
  match (r / 3 ^ s) % 3 with
  | 0 => .neg
  | 1 => .absent
  | _ => .pos

private lemma base3Literal_eq_iff {r₁ r₂ s : ℕ} :
    base3Literal r₁ s = base3Literal r₂ s ↔ (r₁ / 3 ^ s) % 3 = (r₂ / 3 ^ s) % 3 := by
  unfold base3Literal
  have h1 : (r₁ / 3 ^ s) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h2 : (r₂ / 3 ^ s) % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases ((r₁ / 3 ^ s) % 3) <;> interval_cases ((r₂ / 3 ^ s) % 3) <;> simp

/-- Base-$3$ literal digits of length $l$ uniquely distinguish natural numbers below $3^l$. -/
theorem base3Literal_injective_of_lt :
    ∀ {l r₁ r₂ : ℕ}, r₁ < 3 ^ l → r₂ < 3 ^ l →
      (∀ s : Fin l, base3Literal r₁ s.1 = base3Literal r₂ s.1) → r₁ = r₂
  | 0, r₁, r₂, hr₁, hr₂, _ => by
      simp only [pow_zero, Nat.lt_one_iff] at hr₁ hr₂
      omega
  | l + 1, r₁, r₂, hr₁, hr₂, h => by
      have h0 : r₁ % 3 = r₂ % 3 := by
        have hs0 := base3Literal_eq_iff.mp (h ⟨0, Nat.succ_pos l⟩)
        simpa using hs0
      have hdiv₁ : r₁ / 3 < 3 ^ l := by
        rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
        exact hr₁
      have hdiv₂ : r₂ / 3 < 3 ^ l := by
        rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
        exact hr₂
      have htail : r₁ / 3 = r₂ / 3 := by
        refine base3Literal_injective_of_lt hdiv₁ hdiv₂ fun s ↦ ?_
        rw [base3Literal_eq_iff]
        have hs := base3Literal_eq_iff.mp (h s.succ)
        simpa [Nat.div_div_eq_div_mul, pow_succ'] using hs
      omega

/-- Deterministic base-$3$ assignment of $l = \lceil \log_3 |\mathcal{V}_+| \rceil$ auxiliary
hidden variables distinguishing every element of a finite set of observed venjunctions
$\mathcal{V}_+ \subseteq \mathcal{V}(m, n)$. -/
noncomputable def hiddenVarEncoding (V : Finset (Venjunction m n)) :
    ↥V → (Fin (Nat.clog 3 V.card) → Literal) :=
  fun v s ↦ base3Literal (V.equivFin v).1 s.1

/-- Distinct observed venjunctions in $\mathcal{V}_+$ receive distinct hidden-variable
configurations, yielding an unambiguous deterministic expansion with
$l = \lceil \log_3 |\mathcal{V}_+| \rceil$ auxiliary variables. -/
theorem hiddenVarEncoding_injective (V : Finset (Venjunction m n)) :
    Function.Injective (hiddenVarEncoding V) := by
  intro v₁ v₂ h
  have hpow : V.card ≤ 3 ^ Nat.clog 3 V.card := Nat.le_pow_clog (by decide) V.card
  have hr₁ : (V.equivFin v₁).1 < 3 ^ Nat.clog 3 V.card := lt_of_lt_of_le (V.equivFin v₁).2 hpow
  have hr₂ : (V.equivFin v₂).1 < 3 ^ Nat.clog 3 V.card := lt_of_lt_of_le (V.equivFin v₂).2 hpow
  have heq_val : (V.equivFin v₁).1 = (V.equivFin v₂).1 :=
    base3Literal_injective_of_lt hr₁ hr₂ fun s ↦ congr_fun h s
  exact V.equivFin.injective (Fin.ext heq_val)

end LanguagesAndHiddenVars

end Papers.arxiv_2603_11083
