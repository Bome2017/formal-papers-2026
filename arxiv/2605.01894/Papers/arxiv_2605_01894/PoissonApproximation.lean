module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "Poisson approximation
   by coupling", arXiv:2605.01894, https://arxiv.org/abs/2605.01894. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01894.BinomialPoissonCoupling

/-!
# Poisson Approximation to the Binomial Distribution

Formalizes Section 4 and Theorem 1 (Section 1) of Rinaldo B. Schinazi, *Poisson approximation
by coupling* (`arXiv:2605.01894`), proving that for any `Binomial(n, p)` random variable `B`,
any `Poisson(n p)` random variable `L`, and any subset `D` of natural numbers (or integers),
`|P(L ∈ D) - P(B ∈ D)| ≤ n p ^ 2` for all `n ≥ 1` and `p ∈ (0, 1)`.

## Main results

- `Papers.arxiv_2605_01894.abs_measureReal_sub_le_measureReal_ne`: coupling inequality
  `|P(X ∈ D) - P(Y ∈ D)| ≤ P(X ≠ Y)`.
- `Papers.arxiv_2605_01894.measureReal_ne_le_integral_abs_sub`: Markov `L¹` bound
  `P(L ≠ B) ≤ 𝔼 |L - B|` for natural-valued random variables.
- `Papers.arxiv_2605_01894.abs_poissonMeasure_real_sub_binomial_real_le`:
  measure-level bound `|Po(n p)(D) - Bin(n, p)(D)| ≤ n p ^ 2`.
- `Papers.arxiv_2605_01894.poisson_approximation_binomial`: Theorem 1 of `arXiv:2605.01894`
  for arbitrary `Binomial(n, p)` and `Poisson(n p)` random variables.
- `Papers.arxiv_2605_01894.poisson_approximation_binomial_int`: integer-valued version of
  Theorem 1 for `D : Set ℤ`.

## Source correspondence

- Section 1, Theorem 1 (`arXiv:2605.01894`, `main.tex`,
  lines 60–63).
- Section 4 (`arXiv:2605.01894`, `main.tex`, lines 123–134).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat unitInterval

namespace Papers.arxiv_2605_01894

/-! ### Coupling Inequality and Markov `L¹` Bound -/

/-- Fundamental coupling inequality (Section 4 of `arXiv:2605.01894`):
for any random variables `X, Y : Ω → α` on a probability space `(Ω, P)` and any set `D : Set α`,
`|P.real (X ⁻¹' D) - P.real (Y ⁻¹' D)| ≤ P.real {ω | X ω ≠ Y ω}`. -/
theorem abs_measureReal_sub_le_measureReal_ne {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X Y : Ω → α) (D : Set α) :
    |P.real (X ⁻¹' D) - P.real (Y ⁻¹' D)| ≤ P.real {ω | X ω ≠ Y ω} := by
  have h1 : P.real (X ⁻¹' D) - P.real (Y ⁻¹' D) ≤ P.real {ω | X ω ≠ Y ω} := by
    have hunion : X ⁻¹' D ⊆ Y ⁻¹' D ∪ (X ⁻¹' D \ Y ⁻¹' D) := fun ω h ↦ by
      by_cases hy : ω ∈ Y ⁻¹' D <;> simp [h, hy]
    have hdiff : X ⁻¹' D \ Y ⁻¹' D ⊆ {ω | X ω ≠ Y ω} := by
      intro ω hω heq
      exact hω.2 (by simpa [heq] using hω.1)
    have hle1 : P.real (X ⁻¹' D) ≤ P.real (Y ⁻¹' D) + P.real (X ⁻¹' D \ Y ⁻¹' D) :=
      (measureReal_mono hunion).trans (measureReal_union_le _ _)
    have hle2 : P.real (X ⁻¹' D \ Y ⁻¹' D) ≤ P.real {ω | X ω ≠ Y ω} :=
      measureReal_mono hdiff
    linarith
  have h2 : P.real (Y ⁻¹' D) - P.real (X ⁻¹' D) ≤ P.real {ω | X ω ≠ Y ω} := by
    have hunion : Y ⁻¹' D ⊆ X ⁻¹' D ∪ (Y ⁻¹' D \ X ⁻¹' D) := fun ω h ↦ by
      by_cases hx : ω ∈ X ⁻¹' D <;> simp [h, hx]
    have hdiff : Y ⁻¹' D \ X ⁻¹' D ⊆ {ω | X ω ≠ Y ω} := by
      intro ω hω heq
      exact hω.2 (by simpa [heq] using hω.1)
    have hle1 : P.real (Y ⁻¹' D) ≤ P.real (X ⁻¹' D) + P.real (Y ⁻¹' D \ X ⁻¹' D) :=
      (measureReal_mono hunion).trans (measureReal_union_le _ _)
    have hle2 : P.real (Y ⁻¹' D \ X ⁻¹' D) ≤ P.real {ω | X ω ≠ Y ω} :=
      measureReal_mono hdiff
    linarith
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- Markov's inequality on `|L - B|` for natural-valued random variables:
`P.real {ω | L ω ≠ B ω} ≤ ∫ ω, |(L ω : ℝ) - (B ω : ℝ)| ∂P`. -/
theorem measureReal_ne_le_integral_abs_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L B : Ω → ℕ}
    (hint : Integrable (fun ω ↦ |(L ω : ℝ) - (B ω : ℝ)|) P) :
    P.real {ω | L ω ≠ B ω} ≤ ∫ ω, |(L ω : ℝ) - (B ω : ℝ)| ∂P := by
  have hset : {ω | L ω ≠ B ω} = {ω | (1 : ℝ) ≤ |(L ω : ℝ) - (B ω : ℝ)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hne
      rcases Nat.lt_trichotomy (L ω) (B ω) with hlt | heq | hgt
      · have h1 : (L ω : ℝ) + 1 ≤ (B ω : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · exact False.elim (hne heq)
      · have h1 : (B ω : ℝ) + 1 ≤ (L ω : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]
        linarith
    · intro hge heq
      simp [heq] at hge
      linarith
  rw [hset]
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hint 1
  simpa using hm

/-! ### Coupled and General Binomial–Poisson Approximation Bounds -/

/-- Approximation bound on the coupled product space `(Fin n → ℝ, iidUniformMeasure n)`:
for all `n : ℕ`, `p ∈ (0, 1)`, and `D : Set ℕ`,
`|(iidUniformMeasure n).real (L ⁻¹' D) - (iidUniformMeasure n).real (B ⁻¹' D)| ≤ n p ^ 2`. -/
theorem abs_measureReal_coupledPoissonSum_sub_coupledBinomialSum_le
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (n : ℕ) (D : Set ℕ) :
    |(iidUniformMeasure n).real (coupledPoissonSum n (p : ℝ) ⁻¹' D) -
        (iidUniformMeasure n).real (coupledBinomialSum n (p : ℝ) ⁻¹' D)| ≤
      (n : ℝ) * (p : ℝ) ^ 2 := by
  calc
    |(iidUniformMeasure n).real (coupledPoissonSum n (p : ℝ) ⁻¹' D) -
        (iidUniformMeasure n).real (coupledBinomialSum n (p : ℝ) ⁻¹' D)|
      ≤ (iidUniformMeasure n).real
          {ω | coupledPoissonSum n (p : ℝ) ω ≠ coupledBinomialSum n (p : ℝ) ω} :=
        abs_measureReal_sub_le_measureReal_ne _ _ D
    _ ≤ ∫ ω, |(coupledPoissonSum n (p : ℝ) ω : ℝ) - (coupledBinomialSum n (p : ℝ) ω : ℝ)|
          ∂(iidUniformMeasure n) :=
        measureReal_ne_le_integral_abs_sub
          (integrable_abs_coupledPoissonSum_sub_coupledBinomialSum hp0 n)
    _ ≤ (n : ℝ) * (p : ℝ) ^ 2 :=
        integral_abs_coupledPoissonSum_sub_coupledBinomialSum_le hp0 hp1 n

/-- Measure-level Poisson approximation to the binomial distribution:
for all `n : ℕ`, `p ∈ (0, 1)`, and `D : Set ℕ`,
`|Po(n • p.toNNReal).real D - Bin(n, p).real D| ≤ n p ^ 2`. -/
theorem abs_poissonMeasure_real_sub_binomial_real_le
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (n : ℕ) (D : Set ℕ) :
    |(ProbabilityTheory.poissonMeasure (n • unitInterval.toNNReal p)).real D -
        (ProbabilityTheory.binomial n p).real D| ≤
      (n : ℝ) * (p : ℝ) ^ 2 := by
  let pNN : ℝ≥0 := unitInterval.toNNReal p
  have hpNN : 0 < pNN := hp0
  have hL : HasLaw (coupledPoissonSum n (p : ℝ))
      (ProbabilityTheory.poissonMeasure (n • pNN)) (iidUniformMeasure n) :=
    hasLaw_coupledPoissonSum hpNN n
  have hB : HasLaw (coupledBinomialSum n (p : ℝ))
      (ProbabilityTheory.binomial n p) (iidUniformMeasure n) :=
    hasLaw_coupledBinomialSum hp0 hp1 n
  have hLD : (ProbabilityTheory.poissonMeasure (n • pNN)).real D =
      (iidUniformMeasure n).real (coupledPoissonSum n (p : ℝ) ⁻¹' D) := by
    rw [← hL.map_eq, map_measureReal_apply (measurable_coupledPoissonSum n (p : ℝ)) .of_discrete]
  have hBD : (ProbabilityTheory.binomial n p).real D =
      (iidUniformMeasure n).real (coupledBinomialSum n (p : ℝ) ⁻¹' D) := by
    rw [← hB.map_eq, map_measureReal_apply (measurable_coupledBinomialSum n (p : ℝ)) .of_discrete]
  rw [hLD, hBD]
  exact abs_measureReal_coupledPoissonSum_sub_coupledBinomialSum_le hp0 hp1 n D

/-- Theorem 1 of Rinaldo B. Schinazi, *Poisson approximation by coupling* (`arXiv:2605.01894`):
let `B` be a binomial random variable with parameters `(n, p)` and `L` be a Poisson random
variable with parameter `n p`. Then for all `n ≥ 1`, `p ∈ (0, 1)`, and `D : Set ℕ`,
`|P(L ∈ D) - P(B ∈ D)| ≤ n p ^ 2`. -/
theorem poisson_approximation_binomial {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {n : ℕ} (hn : 1 ≤ n) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {B : Ω₁ → ℕ} (hB : HasLaw B (ProbabilityTheory.binomial n p) P₁)
    {L : Ω₂ → ℕ} (hL : HasLaw L (ProbabilityTheory.poissonMeasure (n • unitInterval.toNNReal p)) P₂)
    (D : Set ℕ) :
    |P₂.real (L ⁻¹' D) - P₁.real (B ⁻¹' D)| ≤ (n : ℝ) * (p : ℝ) ^ 2 := by
  have _ := hn
  have hLD : P₂.real (L ⁻¹' D) =
      (ProbabilityTheory.poissonMeasure (n • unitInterval.toNNReal p)).real D := by
    rw [← map_measureReal_apply_of_aemeasurable hL.aemeasurable .of_discrete, hL.map_eq]
  have hBD : P₁.real (B ⁻¹' D) = (ProbabilityTheory.binomial n p).real D := by
    rw [← map_measureReal_apply_of_aemeasurable hB.aemeasurable .of_discrete, hB.map_eq]
  rw [hLD, hBD]
  exact abs_poissonMeasure_real_sub_binomial_real_le hp0 hp1 n D

/-- Integer-valued specialization of Theorem 1 of `arXiv:2605.01894`:
for `B` with law `Bin(ℤ, n, p)`, `L` with law `Po(ℤ, n • p.toNNReal)`, `n ≥ 1`, `p ∈ (0, 1)`,
and any set of integers `D : Set ℤ`, `|P(L ∈ D) - P(B ∈ D)| ≤ n p ^ 2`. -/
theorem poisson_approximation_binomial_int {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {n : ℕ} (hn : 1 ≤ n) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {B : Ω₁ → ℤ} (hB : HasLaw B ((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℤ)) P₁)
    {L : Ω₂ → ℤ} (hL : HasLaw L
      ((ProbabilityTheory.poissonMeasure (n • unitInterval.toNNReal p)).map
        (Nat.cast : ℕ → ℤ)) P₂)
    (D : Set ℤ) :
    |P₂.real (L ⁻¹' D) - P₁.real (B ⁻¹' D)| ≤ (n : ℝ) * (p : ℝ) ^ 2 := by
  have _ := hn
  let DNat : Set ℕ := (Nat.cast : ℕ → ℤ) ⁻¹' D
  have hLD : P₂.real (L ⁻¹' D) =
      (ProbabilityTheory.poissonMeasure (n • unitInterval.toNNReal p)).real DNat := by
    rw [← map_measureReal_apply_of_aemeasurable hL.aemeasurable .of_discrete, hL.map_eq,
      map_measureReal_apply .of_discrete .of_discrete]
  have hBD : P₁.real (B ⁻¹' D) = (ProbabilityTheory.binomial n p).real DNat := by
    rw [← map_measureReal_apply_of_aemeasurable hB.aemeasurable .of_discrete, hB.map_eq,
      map_measureReal_apply .of_discrete .of_discrete]
  rw [hLD, hBD]
  exact abs_poissonMeasure_real_sub_binomial_real_le hp0 hp1 n DNat

end Papers.arxiv_2605_01894
