module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Magnot, "Noisy Nonreciprocal
   Pairwise Comparisons: Scale Variation, Noise Calibration, and Admissible Ranking Regions",
   arXiv:2604.04588 (v1), https://arxiv.org/abs/2604.04588. Original paper copyright (c) 2026
   Jean-Pierre Magnot, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2604_04588.ScaleDiagnostics

import Mathlib.Probability.Independence.Integration

/-!
# Gaussian Working Model and Indicator Expectations

Formalizes the stochastic perturbation model for `arXiv:2604.04588v1`
(`main_19_.tex`, Sections 4.3, 5.3, and 7.2):
* `WorkingNoiseSpace`: probability-space working model for off-diagonal noise `\varepsilon_{ij}`
  with common variance `\sigma^2` and opposite-pair correlation `\rho`, together with an explicit
  joint product-Gaussian witness `workingNoiseSpace_nonvacuous` for all `\sigma : ℝ` and
  `-1 ≤ \rho ≤ 1`;
* `integral_antisymmNoise_sq`, `integral_IR2_eq`, `integral_IC2_eq`,
  `integral_IR2_add_scaleMatrix`, `integral_IC2_add_scaleMatrix`: exact expectations of
  `IR_2` and `IC_2` (`\label{eq:IR2brutal_tau}`, `\label{eq:IC2brutal_tau}`).

## Main declarations

* `Papers.«arxiv-2604.04588».WorkingNoiseSpace`,
  `Papers.«arxiv-2604.04588».workingNoiseSpace_nonvacuous`: working noise model and joint Gaussian
  existence proof.
* `Papers.«arxiv-2604.04588».integral_antisymmNoise_sq`,
  `Papers.«arxiv-2604.04588».integral_IR2_add_scaleMatrix`,
  `Papers.«arxiv-2604.04588».integral_IR2_eq`,
  `Papers.«arxiv-2604.04588».integral_IC2_add_scaleMatrix`,
  `Papers.«arxiv-2604.04588».integral_IC2_eq`: exact raw and scale-shifted indicator expectations.

## Source correspondence

* `main_19_.tex` (`arXiv:2604.04588v1`), Sections 4.3, 5.3, 7.2.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators NNReal

namespace Papers.arxiv_2604_04588

section WorkingModel

/-- Probability-space working model for off-diagonal comparison noise `\varepsilon_{ij}` with
common variance `\sigma^2` and opposite-pair correlation `\rho` (`\mathrm{Cov}(\varepsilon_{ij},
\varepsilon_{ji}) = \rho \sigma^2`, uncorrelated across distinct unordered pairs). -/
structure WorkingNoiseSpace (ι : Type*) [Fintype ι] where
  /-- Underlying sample space. -/
  Ω : Type*
  /-- Measurable structure on `Ω`. -/
  [mΩ : MeasurableSpace Ω]
  /-- Probability measure on `Ω`. -/
  P : Measure Ω
  /-- Proof that `P` is a probability measure. -/
  [hP : IsProbabilityMeasure P]
  /-- Noise random variables `\varepsilon_{ij}`. -/
  ε : ι → ι → Ω → ℝ
  /-- Standard deviation parameter `\sigma`. -/
  σ : ℝ
  /-- Opposite-pair correlation parameter `\rho`. -/
  ρ : ℝ
  /-- Square-integrability of every off-diagonal noise variable. -/
  memLp_two : ∀ ⦃i j : ι⦄, i ≠ j → MemLp (ε i j) 2 P
  /-- Zero mean of every off-diagonal noise variable. -/
  integral_eq_zero : ∀ ⦃i j : ι⦄, i ≠ j → ∫ ω, ε i j ω ∂P = 0
  /-- Common variance `\sigma^2` on all off-diagonal pairs. -/
  integral_sq : ∀ ⦃i j : ι⦄, i ≠ j → ∫ ω, ε i j ω ^ 2 ∂P = σ ^ 2
  /-- Opposite-pair covariance `\rho \sigma^2`. -/
  integral_mul_symm : ∀ ⦃i j : ι⦄, i ≠ j → ∫ ω, ε i j ω * ε j i ω ∂P = ρ * σ ^ 2
  /-- Uncorrelatedness across distinct unordered pairs `{i, j} ≠ {k, l}`. -/
  integral_mul_disjoint :
    ∀ ⦃i j k l : ι⦄, i ≠ j → k ≠ l → (i ≠ k ∨ j ≠ l) → (i ≠ l ∨ j ≠ k) →
      ∫ ω, ε i j ω * ε k l ω ∂P = 0

attribute [local instance] WorkingNoiseSpace.mΩ WorkingNoiseSpace.hP

private lemma sum_offDiag_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∑ i : ι, ∑ j : ι, if i ≠ j then (1 : ℝ) else 0) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
  have hrow : ∀ i : ι, (∑ j : ι, if i ≠ j then (1 : ℝ) else 0) = (Fintype.card ι : ℝ) - 1 := by
    intro i
    have h1 : ∀ j : ι, (if i ≠ j then (1 : ℝ) else 0) = 1 - if j = i then 1 else 0 := by
      intro j
      by_cases hij : j = i
      · subst hij
        simp
      · simp [hij, Ne.symm hij]
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma sum_triple_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∑ i : ι, ∑ j : ι, ∑ k : ι, if i ≠ j ∧ j ≠ k ∧ i ≠ k then (1 : ℝ) else 0) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) := by
  let M : Matrix ι ι ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hM : M.IsSymm := by
    ext i j
    simp [M, eq_comm]
  have hM_row : ∀ i : ι, symmRowSum M i = (Fintype.card ι : ℝ) - 1 := by
    intro i
    rw [symmRowSum_def]
    have h1 : ∀ j : ι, (if j ≠ i then M i j else 0) = if i ≠ j then (1 : ℝ) else 0 := by
      intro j
      by_cases hij : j = i
      · subst hij
        simp
      · simp [M, hij, Ne.symm hij]
    simp_rw [h1]
    have hsub : ∀ j : ι, (if i ≠ j then (1 : ℝ) else 0) = 1 - if j = i then 1 else 0 := by
      intro j
      by_cases hij : j = i
      · subst hij
        simp
      · simp [hij, Ne.symm hij]
    simp only [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  have hM_sq : (∑ i : ι, ∑ j : ι, if i ≠ j then M i j ^ 2 else 0) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
    have h1 : ∀ i j : ι, (if i ≠ j then M i j ^ 2 else 0) = if i ≠ j then (1 : ℝ) else 0 := by
      intro i j
      by_cases hij : i = j <;> simp [M, hij]
    simp_rw [h1, sum_offDiag_one]
  have hcount := IC2_symmPart_eq hM
  rw [IC2_def] at hcount
  by_cases hcard : Fintype.card ι ≤ 2
  · have hzero : (∑ i : ι, ∑ j : ι, ∑ k : ι,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hdist
      · have hle : ({i, j, k} : Finset ι).card ≤ Fintype.card ι :=
          Finset.card_le_univ _
        have h3 : ({i, j, k} : Finset ι).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hdist.2.1]
          · simp [hdist.1, hdist.2.2]
        omega
      · rfl
    rw [hzero]
    have hcases : Fintype.card ι = 0 ∨ Fintype.card ι = 1 ∨ Fintype.card ι = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · simp [h0]
    · simp [h1]
    · simp [h2]
  · have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < Fintype.card ι := Nat.one_lt_cast.mpr (by omega)
      linarith
    have hn2 : (Fintype.card ι : ℝ) - 2 ≠ 0 := by
      have : (2 : ℝ) < Fintype.card ι := Nat.ofNat_lt_cast.mpr (by omega)
      linarith
    have hdenom : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) *
        ((Fintype.card ι : ℝ) - 2) ≠ 0 := mul_ne_zero (mul_ne_zero hn0 hn1) hn2
    have hnum := (div_eq_div_iff hdenom hdenom).mp hcount
    have hnum' : (∑ i : ι, ∑ j : ι, ∑ k : ι,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then (M i k - M i j - M j k) ^ 2 else 0) =
        (3 * (Fintype.card ι : ℝ) - 4) *
            (∑ i : ι, ∑ j : ι, if i ≠ j then M i j ^ 2 else 0) -
          2 * ∑ i : ι, symmRowSum M i ^ 2 :=
      mul_right_cancel₀ hdenom hnum
    have hM_val : ∀ i j k : ι,
        (if i ≠ j ∧ j ≠ k ∧ i ≠ k then (M i k - M i j - M j k) ^ 2 else 0) =
          if i ≠ j ∧ j ≠ k ∧ i ≠ k then (1 : ℝ) else 0 := by
      intro i j k
      split_ifs with hdist
      · simp [M, hdist.1, hdist.2.1, hdist.2.2]
      · rfl
    have hsum1 : (∑ i : ι, ∑ j : ι, ∑ k : ι,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then (M i k - M i j - M j k) ^ 2 else 0) =
        ∑ i : ι, ∑ j : ι, ∑ k : ι,
          if i ≠ j ∧ j ≠ k ∧ i ≠ k then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ hM_val i j k
    rw [hsum1, hM_sq] at hnum'
    simp_rw [hM_row, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hnum'
    rw [hnum']
    ring

/-- Variance identity for the antisymmetric residual perturbation
`\eta_{ij} = (\varepsilon_{ij} - \varepsilon_{ji}) / 2` in Section 5.3:
`\mathbb E[\eta_{ij}^2] = \frac{1 - \rho}{2} \sigma^2`. -/
theorem integral_antisymmNoise_sq {ι : Type*} [Fintype ι] (W : WorkingNoiseSpace ι)
    {i j : ι} (hij : i ≠ j) :
    ∫ ω, ((W.ε i j ω - W.ε j i ω) / 2) ^ 2 ∂W.P = ((1 - W.ρ) / 2) * W.σ ^ 2 := by
  have hi2 : Integrable (fun ω ↦ W.ε i j ω ^ 2) W.P := (W.memLp_two hij).integrable_sq
  have hj2 : Integrable (fun ω ↦ W.ε j i ω ^ 2) W.P := (W.memLp_two hij.symm).integrable_sq
  have hij_int : Integrable (fun ω ↦ W.ε i j ω * W.ε j i ω) W.P :=
    (W.memLp_two hij).integrable_mul (W.memLp_two hij.symm)
  have hij2 : Integrable (fun ω ↦ 2 * (W.ε i j ω * W.ε j i ω)) W.P := hij_int.const_mul 2
  have hsub : Integrable (fun ω ↦ W.ε i j ω ^ 2 - 2 * (W.ε i j ω * W.ε j i ω)) W.P :=
    hi2.sub hij2
  have hexp : (fun ω ↦ ((W.ε i j ω - W.ε j i ω) / 2) ^ 2) =
      fun ω ↦ (1 / 4 : ℝ) * (W.ε i j ω ^ 2 - 2 * (W.ε i j ω * W.ε j i ω) + W.ε j i ω ^ 2) := by
    funext ω
    ring
  rw [hexp, integral_const_mul, integral_add hsub hj2, integral_sub hi2 hij2,
    integral_const_mul, W.integral_sq hij, W.integral_sq hij.symm, W.integral_mul_symm hij]
  ring

private lemma pair_noise_integrable_and_integral {ι : Type*} [Fintype ι]
    (W : WorkingNoiseSpace ι) (s : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    Integrable (fun ω ↦ ((W.ε i j ω + s i + s j) + (W.ε j i ω + s j + s i)) ^ 2) W.P ∧
      ∫ ω, ((W.ε i j ω + s i + s j) + (W.ε j i ω + s j + s i)) ^ 2 ∂W.P =
        2 * (1 + W.ρ) * W.σ ^ 2 + 4 * (s i + s j) ^ 2 := by
  have hi : Integrable (W.ε i j) W.P := (W.memLp_two hij).integrable (by norm_num)
  have hj : Integrable (W.ε j i) W.P := (W.memLp_two hij.symm).integrable (by norm_num)
  have hi2 : Integrable (fun ω ↦ W.ε i j ω ^ 2) W.P := (W.memLp_two hij).integrable_sq
  have hj2 : Integrable (fun ω ↦ W.ε j i ω ^ 2) W.P := (W.memLp_two hij.symm).integrable_sq
  have hij_int : Integrable (fun ω ↦ W.ε i j ω * W.ε j i ω) W.P :=
    (W.memLp_two hij).integrable_mul (W.memLp_two hij.symm)
  have hij2 : Integrable (fun ω ↦ 2 * (W.ε i j ω * W.ε j i ω)) W.P := hij_int.const_mul 2
  have ha1 : Integrable (fun ω ↦ W.ε i j ω ^ 2 + 2 * (W.ε i j ω * W.ε j i ω)) W.P :=
    hi2.add hij2
  have ha2 : Integrable
      (fun ω ↦ W.ε i j ω ^ 2 + 2 * (W.ε i j ω * W.ε j i ω) + W.ε j i ω ^ 2) W.P :=
    ha1.add hj2
  have hlin : Integrable (fun ω ↦ 4 * (s i + s j) * (W.ε i j ω + W.ε j i ω)) W.P :=
    (hi.add hj).const_mul (4 * (s i + s j))
  have hcon : Integrable (fun _ : W.Ω ↦ 4 * (s i + s j) ^ 2) W.P := integrable_const _
  have hb : Integrable
      (fun ω ↦ 4 * (s i + s j) * (W.ε i j ω + W.ε j i ω) + 4 * (s i + s j) ^ 2) W.P :=
    hlin.add hcon
  have hexp : (fun ω ↦ ((W.ε i j ω + s i + s j) + (W.ε j i ω + s j + s i)) ^ 2) =
      fun ω ↦ (W.ε i j ω ^ 2 + 2 * (W.ε i j ω * W.ε j i ω) + W.ε j i ω ^ 2) +
        (4 * (s i + s j) * (W.ε i j ω + W.ε j i ω) + 4 * (s i + s j) ^ 2) := by
    funext ω
    ring
  refine ⟨?_, ?_⟩
  · rw [hexp]
    exact ha2.add hb
  · rw [hexp, integral_add ha2 hb, integral_add ha1 hj2, integral_add hi2 hij2,
      integral_const_mul, integral_add hlin hcon, integral_const_mul, integral_add hi hj,
      integral_const, W.integral_sq hij, W.integral_sq hij.symm, W.integral_mul_symm hij,
      W.integral_eq_zero hij, W.integral_eq_zero hij.symm]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    ring

private lemma tri_noise_integrable_and_integral {ι : Type*} [Fintype ι]
    (W : WorkingNoiseSpace ι) (s : ι → ℝ) {i j k : ι}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Integrable (fun ω ↦ ((W.ε i k ω + s i + s k) - (W.ε i j ω + s i + s j) -
        (W.ε j k ω + s j + s k)) ^ 2) W.P ∧
      ∫ ω, ((W.ε i k ω + s i + s k) - (W.ε i j ω + s i + s j) -
        (W.ε j k ω + s j + s k)) ^ 2 ∂W.P = 3 * W.σ ^ 2 + 4 * s j ^ 2 := by
  have hik1 : Integrable (W.ε i k) W.P := (W.memLp_two hik).integrable (by norm_num)
  have hij1 : Integrable (W.ε i j) W.P := (W.memLp_two hij).integrable (by norm_num)
  have hjk1 : Integrable (W.ε j k) W.P := (W.memLp_two hjk).integrable (by norm_num)
  have hikj1 : Integrable (fun ω ↦ W.ε i k ω - W.ε i j ω) W.P := hik1.sub hij1
  have hik2 : Integrable (fun ω ↦ W.ε i k ω ^ 2) W.P := (W.memLp_two hik).integrable_sq
  have hij2 : Integrable (fun ω ↦ W.ε i j ω ^ 2) W.P := (W.memLp_two hij).integrable_sq
  have hjk2 : Integrable (fun ω ↦ W.ε j k ω ^ 2) W.P := (W.memLp_two hjk).integrable_sq
  have p1 : Integrable (fun ω ↦ W.ε i k ω * W.ε i j ω) W.P :=
    (W.memLp_two hik).integrable_mul (W.memLp_two hij)
  have p2 : Integrable (fun ω ↦ W.ε i k ω * W.ε j k ω) W.P :=
    (W.memLp_two hik).integrable_mul (W.memLp_two hjk)
  have p3 : Integrable (fun ω ↦ W.ε i j ω * W.ε j k ω) W.P :=
    (W.memLp_two hij).integrable_mul (W.memLp_two hjk)
  have q1 : Integrable (fun ω ↦ 2 * (W.ε i k ω * W.ε i j ω)) W.P := p1.const_mul 2
  have q2 : Integrable (fun ω ↦ 2 * (W.ε i k ω * W.ε j k ω)) W.P := p2.const_mul 2
  have q3 : Integrable (fun ω ↦ 2 * (W.ε i j ω * W.ε j k ω)) W.P := p3.const_mul 2
  have s1 : Integrable (fun ω ↦ W.ε i k ω ^ 2 + W.ε i j ω ^ 2) W.P := hik2.add hij2
  have s2 : Integrable (fun ω ↦ W.ε i k ω ^ 2 + W.ε i j ω ^ 2 + W.ε j k ω ^ 2) W.P :=
    s1.add hjk2
  have s3 : Integrable (fun ω ↦
      W.ε i k ω ^ 2 + W.ε i j ω ^ 2 + W.ε j k ω ^ 2 - 2 * (W.ε i k ω * W.ε i j ω)) W.P :=
    s2.sub q1
  have s4 : Integrable (fun ω ↦
      W.ε i k ω ^ 2 + W.ε i j ω ^ 2 + W.ε j k ω ^ 2 - 2 * (W.ε i k ω * W.ε i j ω) -
        2 * (W.ε i k ω * W.ε j k ω)) W.P :=
    s3.sub q2
  have hlin : Integrable (fun ω ↦ (-4 * s j) * (W.ε i k ω - W.ε i j ω - W.ε j k ω)) W.P :=
    (hikj1.sub hjk1).const_mul (-4 * s j)
  have hcon : Integrable (fun _ : W.Ω ↦ 4 * s j ^ 2) W.P := integrable_const _
  have hexp : (fun ω ↦ ((W.ε i k ω + s i + s k) - (W.ε i j ω + s i + s j) -
        (W.ε j k ω + s j + s k)) ^ 2) =
      fun ω ↦ (W.ε i k ω ^ 2 + W.ε i j ω ^ 2 + W.ε j k ω ^ 2 -
        2 * (W.ε i k ω * W.ε i j ω) - 2 * (W.ε i k ω * W.ε j k ω) +
        2 * (W.ε i j ω * W.ε j k ω)) +
        ((-4 * s j) * (W.ε i k ω - W.ε i j ω - W.ε j k ω) + 4 * s j ^ 2) := by
    funext ω
    ring
  have hint1 : Integrable (fun ω ↦ W.ε i k ω ^ 2 + W.ε i j ω ^ 2 + W.ε j k ω ^ 2 -
      2 * (W.ε i k ω * W.ε i j ω) - 2 * (W.ε i k ω * W.ε j k ω) +
      2 * (W.ε i j ω * W.ε j k ω)) W.P :=
    s4.add q3
  have hint2 : Integrable (fun ω ↦
      (-4 * s j) * (W.ε i k ω - W.ε i j ω - W.ε j k ω) + 4 * s j ^ 2) W.P :=
    hlin.add hcon
  refine ⟨hexp ▸ hint1.add hint2, ?_⟩
  rw [hexp, integral_add hint1 hint2, integral_add s4 q3, integral_sub s3 q2, integral_sub s2 q1,
    integral_add s1 hjk2, integral_add hik2 hij2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add hlin hcon,
    integral_const_mul, integral_sub hikj1 hjk1, integral_sub hik1 hij1,
    integral_const, W.integral_sq hik, W.integral_sq hij, W.integral_sq hjk,
    W.integral_mul_disjoint hik hij (Or.inr hjk.symm) (Or.inl hij),
    W.integral_mul_disjoint hik hjk (Or.inl hij) (Or.inr hjk.symm),
    W.integral_mul_disjoint hij hjk (Or.inl hij) (Or.inl hik),
    W.integral_eq_zero hik, W.integral_eq_zero hij, W.integral_eq_zero hjk]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  ring

private lemma sum_triple_eq_middle_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) :
    (∑ i : ι, ∑ j : ι, ∑ k : ι,
      if i ≠ j ∧ j ≠ k ∧ i ≠ k then s j ^ 2 else 0) =
      ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) * ∑ j : ι, s j ^ 2 := by
  have hswap : (∑ i : ι, ∑ j : ι, ∑ k : ι,
      if i ≠ j ∧ j ≠ k ∧ i ≠ k then s j ^ 2 else 0) =
      ∑ j : ι, (∑ i : ι, ∑ k : ι,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then (1 : ℝ) else 0) * s j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  have hcount : ∀ j : ι,
      (∑ i : ι, ∑ k : ι, if i ≠ j ∧ j ≠ k ∧ i ≠ k then (1 : ℝ) else 0) =
        ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) := by
    intro j
    have hsplit : ∀ i k : ι,
        (if i ≠ j ∧ j ≠ k ∧ i ≠ k then (1 : ℝ) else 0) =
          (if j ≠ k then (if i ≠ j then (1 : ℝ) else 0) - (if i = k then 1 else 0) else 0) := by
      intro i k
      by_cases hjk : j = k
      · subst hjk; simp
      · by_cases hij : i = j
        · subst hij; simp [hjk]
        · by_cases hik : i = k
          · subst hik; simp [hjk, hij]
          · simp [hjk, hij, hik]
    simp_rw [hsplit]
    have hinner : ∀ k : ι, j ≠ k →
        (∑ i : ι, ((if i ≠ j then (1 : ℝ) else 0) - (if i = k then 1 else 0))) =
          (Fintype.card ι : ℝ) - 2 := by
      intro k _
      have h1 : ∀ i : ι, (if i ≠ j then (1 : ℝ) else 0) = 1 - if i = j then 1 else 0 := by
        intro i
        by_cases hij : i = j <;> simp [hij]
      simp only [Finset.sum_sub_distrib, h1, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, mul_one]
      ring
    have hrow : ∀ k : ι,
        (∑ i : ι, if j ≠ k then (if i ≠ j then (1 : ℝ) else 0) - (if i = k then 1 else 0) else 0) =
          if j ≠ k then (Fintype.card ι : ℝ) - 2 else 0 := by
      intro k
      by_cases hjk : j = k
      · subst hjk; simp
      · simp only [hjk, ne_eq, not_false_eq_true, ↓reduceIte]
        exact hinner k hjk
    rw [Finset.sum_comm]
    simp_rw [hrow]
    have hjk_sub : ∀ k : ι,
        (if j ≠ k then (Fintype.card ι : ℝ) - 2 else 0) =
          ((Fintype.card ι : ℝ) - 2) - if k = j then (Fintype.card ι : ℝ) - 2 else 0 := by
      intro k
      by_cases hjk : j = k
      · subst hjk
        simp
      · simp [hjk, Ne.symm hjk]
    simp only [hjk_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hswap]
  simp_rw [hcount, ← Finset.mul_sum]

/-- Section 7.2 expectation identity (`\label{eq:IR2brutal_tau}`): adding `scaleMatrix s` with
`IsCentered s` shifts `\mathbb E[IR_2]` by `\frac{8(n - 2)}{n(n - 1)} \sum_i s_i^2`. -/
theorem integral_IR2_add_scaleMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 1 < Fintype.card ι) (W : WorkingNoiseSpace ι) {s : ι → ℝ} (hs : IsCentered s) :
    ∫ ω, IR2 ((Matrix.of fun i j ↦ W.ε i j ω) + scaleMatrix s) ∂W.P =
      2 * (1 + W.ρ) * W.σ ^ 2 +
        (8 * ((Fintype.card ι : ℝ) - 2) /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) * ∑ i : ι, s i ^ 2 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have h1 : (1 : ℝ) < Fintype.card ι := Nat.one_lt_cast.mpr hcard
    linarith
  have hrew : (fun ω ↦ IR2 ((Matrix.of fun i j ↦ W.ε i j ω) + scaleMatrix s)) =
      fun ω ↦ ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))⁻¹ *
        ∑ i : ι, ∑ j : ι, (if i ≠ j then
          ((W.ε i j ω + s i + s j) + (W.ε j i ω + s j + s i)) ^ 2 else 0) := by
    funext ω
    rw [IR2_def, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · simp [scaleMatrix_apply]; ring
    · simp
  have hint_inner : ∀ i : ι, Integrable (fun ω ↦ ∑ j : ι, if i ≠ j then
      ((W.ε i j ω + s i + s j) + (W.ε j i ω + s j + s i)) ^ 2 else 0) W.P := by
    intro i
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
      exact (pair_noise_integrable_and_integral W s hij).1
  rw [hrew, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_inner i]
  have hsum : (∑ i : ι, ∫ ω, ∑ j : ι, (if i ≠ j then
      ((W.ε i j ω + s i + s j) + (W.ε j i ω + s j + s i)) ^ 2 else 0) ∂W.P) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * (2 * (1 + W.ρ) * W.σ ^ 2) +
        8 * ((Fintype.card ι : ℝ) - 2) * ∑ i : ι, s i ^ 2 := by
    have hpull : ∀ i : ι,
        (∫ ω, ∑ j : ι, (if i ≠ j then
          ((W.ε i j ω + s i + s j) + (W.ε j i ω + s j + s i)) ^ 2 else 0) ∂W.P) =
          ∑ j : ι, if i ≠ j then 2 * (1 + W.ρ) * W.σ ^ 2 + 4 * scaleMatrix s i j ^ 2 else 0 := by
      intro i
      rw [integral_finsetSum Finset.univ fun j _ ↦ by
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
          exact (pair_noise_integrable_and_integral W s hij).1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, scaleMatrix_apply]
        exact (pair_noise_integrable_and_integral W s hij).2
    simp_rw [hpull]
    have hsplit : ∀ i j : ι,
        (if i ≠ j then 2 * (1 + W.ρ) * W.σ ^ 2 + 4 * scaleMatrix s i j ^ 2 else 0) =
          (2 * (1 + W.ρ) * W.σ ^ 2) * (if i ≠ j then (1 : ℝ) else 0) +
            4 * (if i ≠ j then scaleMatrix s i j ^ 2 else 0) := by
      intro i j
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_offDiag_one, sum_offDiag_scaleMatrix_sq hs]
    ring
  rw [hsum]
  field_simp [hn, hn1]

/-- Section 4.3 identity: `\mathbb E[IR_2(E)] = 2(1 + \rho)\sigma^2` (`1 < Fintype.card ι`). -/
theorem integral_IR2_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 1 < Fintype.card ι)
    (W : WorkingNoiseSpace ι) :
    ∫ ω, IR2 (Matrix.of fun i j ↦ W.ε i j ω) ∂W.P = 2 * (1 + W.ρ) * W.σ ^ 2 := by
  have h := integral_IR2_add_scaleMatrix hcard W (s := 0) (by simp [isCentered_iff])
  have hs0 : scaleMatrix (0 : ι → ℝ) = 0 := by
    ext i j
    simp [scaleMatrix_apply]
  simp_rw [hs0, add_zero] at h
  simpa only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, add_zero] using h

/-- Section 7.2 expectation identity (`\label{eq:IC2brutal_tau}`): adding `scaleMatrix s` shifts
`\mathbb E[IC_2]` by `\frac{4}{n} \sum_i s_i^2`. -/
theorem integral_IC2_add_scaleMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 < Fintype.card ι) (W : WorkingNoiseSpace ι) (s : ι → ℝ) :
    ∫ ω, IC2 ((Matrix.of fun i j ↦ W.ε i j ω) + scaleMatrix s) ∂W.P =
      3 * W.σ ^ 2 + (4 / (Fintype.card ι : ℝ)) * ∑ i : ι, s i ^ 2 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have h1 : (1 : ℝ) < Fintype.card ι := Nat.one_lt_cast.mpr (by omega)
    linarith
  have hn2 : (Fintype.card ι : ℝ) - 2 ≠ 0 := by
    have h2 : (2 : ℝ) < Fintype.card ι := Nat.ofNat_lt_cast.mpr hcard
    linarith
  have hrew : (fun ω ↦ IC2 ((Matrix.of fun i j ↦ W.ε i j ω) + scaleMatrix s)) =
      fun ω ↦ ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) *
        ((Fintype.card ι : ℝ) - 2))⁻¹ *
        ∑ i : ι, ∑ j : ι, ∑ k : ι,
          if i ≠ j ∧ j ≠ k ∧ i ≠ k then
            ((W.ε i k ω + s i + s k) - (W.ε i j ω + s i + s j) -
              (W.ε j k ω + s j + s k)) ^ 2
          else 0 := by
    funext ω
    rw [IC2_def, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · simp [scaleMatrix_apply]; ring
    · simp
  have hint_ijk : ∀ i j k : ι, Integrable (fun ω ↦
      if i ≠ j ∧ j ≠ k ∧ i ≠ k then
        ((W.ε i k ω + s i + s k) - (W.ε i j ω + s i + s j) -
          (W.ε j k ω + s j + s k)) ^ 2
      else 0) W.P := by
    intro i j k
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hjk : j = k
      · subst hjk; simp
      · by_cases hik : i = k
        · subst hik; simp
        · simp only [hij, hjk, hik, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          exact (tri_noise_integrable_and_integral W s hij hjk hik).1
  rw [hrew, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hint_ijk i j k]
  have hpull : (∑ i : ι, ∫ ω, ∑ j : ι, ∑ k : ι,
      (if i ≠ j ∧ j ≠ k ∧ i ≠ k then
        ((W.ε i k ω + s i + s k) - (W.ε i j ω + s i + s j) -
          (W.ε j k ω + s j + s k)) ^ 2
      else 0) ∂W.P) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then 3 * W.σ ^ 2 + 4 * s j ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hint_ijk i j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint_ijk i j k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hjk : j = k
      · subst hjk; simp
      · by_cases hik : i = k
        · subst hik; simp
        · simp only [hij, hjk, hik, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          exact (tri_noise_integrable_and_integral W s hij hjk hik).2
  have hsplit : ∀ i j k : ι,
      (if i ≠ j ∧ j ≠ k ∧ i ≠ k then 3 * W.σ ^ 2 + 4 * s j ^ 2 else 0) =
        (3 * W.σ ^ 2) * (if i ≠ j ∧ j ≠ k ∧ i ≠ k then (1 : ℝ) else 0) +
          4 * (if i ≠ j ∧ j ≠ k ∧ i ≠ k then s j ^ 2 else 0) := by
    intro i j k
    split_ifs <;> ring
  rw [hpull]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_triple_one, sum_triple_eq_middle_sq]
  field_simp [hn, hn1, hn2]

/-- Section 4.3 identity: `\mathbb E[IC_2(E)] = 3 \sigma^2` whenever `2 < Fintype.card ι`. -/
theorem integral_IC2_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 2 < Fintype.card ι)
    (W : WorkingNoiseSpace ι) :
    ∫ ω, IC2 (Matrix.of fun i j ↦ W.ε i j ω) ∂W.P = 3 * W.σ ^ 2 := by
  have h := integral_IC2_add_scaleMatrix hcard W 0
  have hs0 : scaleMatrix (0 : ι → ℝ) = 0 := by
    ext i j
    simp [scaleMatrix_apply]
  simp_rw [hs0, add_zero] at h
  simpa only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, add_zero] using h

/-- Explicit joint Gaussian construction proving non-vacuity of `WorkingNoiseSpace ι` for any
finite index type `ι`, dispersion parameter `σ : ℝ`, and opposite-pair correlation `-1 ≤ ρ ≤ 1`. -/
theorem workingNoiseSpace_nonvacuous (ι : Type*) [Fintype ι]
    {σ ρ : ℝ} (hρ1 : -1 ≤ ρ) (hρ2 : ρ ≤ 1) :
    ∃ W : WorkingNoiseSpace ι, W.σ = σ ∧ W.ρ = ρ := by
  classical
  let a : ℝ := √((1 + ρ) / 2)
  let b : ℝ := √((1 - ρ) / 2)
  have ha2 : a ^ 2 = (1 + ρ) / 2 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = (1 - ρ) / 2 := Real.sq_sqrt (by linarith)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let κ := ULift (Fin (Fintype.card ι) × Fin (Fintype.card ι))
  let idx : ι → ι → κ := fun i j ↦ ULift.up (e i, e j)
  let Ω := κ → ℝ
  let P : Measure Ω := Measure.pi fun _ ↦ gaussianReal 0 1
  let c₁ : ι → ι → ℝ := fun i j ↦ if e i < e j then a else -b
  let c₂ : ι → ι → ℝ := fun i j ↦ if e i < e j then b else a
  let ε : ι → ι → Ω → ℝ := fun i j ω ↦
    if i = j then 0 else σ * (c₁ i j * ω (idx i j) + c₂ i j * ω (idx j i))
  have hc_sq : ∀ i j : ι, c₁ i j ^ 2 + c₂ i j ^ 2 = 1 := by
    intro i j
    by_cases hlt : e i < e j
    · simp only [c₁, c₂, hlt, ↓reduceIte]
      linarith
    · simp only [c₁, c₂, hlt, ↓reduceIte, neg_sq]
      linarith
  have hc_symm : ∀ {i j : ι}, i ≠ j → c₁ i j * c₂ j i + c₂ i j * c₁ j i = ρ := by
    intro i j hij
    rcases lt_trichotomy (e i) (e j) with hlt | heq | hgt
    · have hnot : ¬ (e j < e i) := not_lt.mpr hlt.le
      simp only [c₁, c₂, hlt, hnot, ↓reduceIte]
      linarith
    · exact (hij (e.injective heq)).elim
    · have hnot : ¬ (e i < e j) := not_lt.mpr hgt.le
      simp only [c₁, c₂, hnot, hgt, ↓reduceIte]
      linarith
  have hcoord_memLp : ∀ p : κ, MemLp (fun ω : Ω ↦ ω p) 2 P := fun p ↦
    (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : κ ↦ gaussianReal 0 1) p)
  have hcoord_int : ∀ p : κ, ∫ ω : Ω, ω p ∂P = 0 := by
    intro p
    have hmp := measurePreserving_eval (fun _ : κ ↦ gaussianReal 0 1) p
    have hmap : ∫ ω : Ω, ω p ∂P = ∫ y : ℝ, y ∂(P.map fun ω : Ω ↦ ω p) :=
      (integral_map (φ := fun ω : Ω ↦ ω p) (f := fun y : ℝ ↦ y)
        (measurable_pi_apply p).aemeasurable measurable_id.aestronglyMeasurable).symm
    rw [hmap, hmp.map_eq]
    simp
  have hcoord_sq : ∀ p : κ, ∫ ω : Ω, ω p ^ 2 ∂P = 1 := by
    intro p
    have hmp := measurePreserving_eval (fun _ : κ ↦ gaussianReal 0 1) p
    have hvar : Var[fun ω : Ω ↦ ω p; P] = 1 := by
      rw [← variance_id_map (measurable_pi_apply p).aemeasurable, hmp.map_eq,
        variance_id_gaussianReal]
      simp
    rw [variance_eq_sub (hcoord_memLp p), hcoord_int p] at hvar
    simpa using hvar
  have hind_family : iIndepFun (fun (p : κ) (ω : Ω) ↦ ω p) P :=
    iIndepFun_pi (fun _ : κ ↦ aemeasurable_id)
  have hcoord_mul : ∀ p q : κ, p ≠ q → ∫ ω : Ω, ω p * ω q ∂P = 0 := by
    intro p q hpq
    have hind : IndepFun (fun ω : Ω ↦ ω p) (fun ω : Ω ↦ ω q) P :=
      ProbabilityTheory.iIndepFun.indepFun hind_family hpq
    rw [hind.integral_fun_mul_eq_mul_integral
        (measurable_pi_apply p).aestronglyMeasurable (measurable_pi_apply q).aestronglyMeasurable,
      hcoord_int p, hcoord_int q, mul_zero]
  refine ⟨⟨Ω, P, ε, σ, ρ, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro i j hij
    have hfn : ε i j = fun ω ↦ σ * (c₁ i j * ω (idx i j) + c₂ i j * ω (idx j i)) := by
      funext ω; simp [ε, hij]
    rw [hfn]
    exact (((hcoord_memLp (idx i j)).const_mul (c₁ i j)).add
      ((hcoord_memLp (idx j i)).const_mul (c₂ i j))).const_mul σ
  · intro i j hij
    have hfn : ε i j = fun ω ↦ σ * (c₁ i j * ω (idx i j) + c₂ i j * ω (idx j i)) := by
      funext ω; simp [ε, hij]
    have h1 : Integrable (fun ω : Ω ↦ c₁ i j * ω (idx i j)) P :=
      ((hcoord_memLp (idx i j)).integrable (by norm_num)).const_mul (c₁ i j)
    have h2 : Integrable (fun ω : Ω ↦ c₂ i j * ω (idx j i)) P :=
      ((hcoord_memLp (idx j i)).integrable (by norm_num)).const_mul (c₂ i j)
    rw [hfn, integral_const_mul, integral_add h1 h2,
      integral_const_mul, integral_const_mul, hcoord_int, hcoord_int]
    ring
  · intro i j hij
    have hpq : idx i j ≠ idx j i := fun h ↦
      hij (e.injective (Prod.ext_iff.mp (ULift.up.inj h)).1)
    have hi2 : Integrable (fun ω : Ω ↦ ω (idx i j) ^ 2) P :=
      (hcoord_memLp (idx i j)).integrable_sq
    have hj2 : Integrable (fun ω : Ω ↦ ω (idx j i) ^ 2) P :=
      (hcoord_memLp (idx j i)).integrable_sq
    have hij_int : Integrable (fun ω : Ω ↦ ω (idx i j) * ω (idx j i)) P :=
      (hcoord_memLp (idx i j)).integrable_mul (hcoord_memLp (idx j i))
    have t1 : Integrable (fun ω : Ω ↦ c₁ i j ^ 2 * ω (idx i j) ^ 2) P := hi2.const_mul _
    have t2 : Integrable (fun ω : Ω ↦ 2 * c₁ i j * c₂ i j * (ω (idx i j) * ω (idx j i))) P :=
      hij_int.const_mul _
    have t3 : Integrable (fun ω : Ω ↦ c₂ i j ^ 2 * ω (idx j i) ^ 2) P := hj2.const_mul _
    have t12 : Integrable (fun ω : Ω ↦
        c₁ i j ^ 2 * ω (idx i j) ^ 2 + 2 * c₁ i j * c₂ i j * (ω (idx i j) * ω (idx j i))) P :=
      t1.add t2
    have hexp : (fun ω ↦ ε i j ω ^ 2) = fun ω ↦
        σ ^ 2 * (c₁ i j ^ 2 * ω (idx i j) ^ 2 +
          2 * c₁ i j * c₂ i j * (ω (idx i j) * ω (idx j i)) +
          c₂ i j ^ 2 * ω (idx j i) ^ 2) := by
      funext ω
      simp only [ε, hij, ↓reduceIte]
      ring
    rw [hexp, integral_const_mul, integral_add t12 t3, integral_add t1 t2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hcoord_sq, hcoord_sq, hcoord_mul _ _ hpq]
    calc
      σ ^ 2 * (c₁ i j ^ 2 * 1 + 2 * c₁ i j * c₂ i j * 0 + c₂ i j ^ 2 * 1) =
          σ ^ 2 * (c₁ i j ^ 2 + c₂ i j ^ 2) := by ring
      _ = σ ^ 2 := by rw [hc_sq i j, mul_one]
  · intro i j hij
    have hpq : idx i j ≠ idx j i := fun h ↦
      hij (e.injective (Prod.ext_iff.mp (ULift.up.inj h)).1)
    have hi2 : Integrable (fun ω : Ω ↦ ω (idx i j) ^ 2) P :=
      (hcoord_memLp (idx i j)).integrable_sq
    have hj2 : Integrable (fun ω : Ω ↦ ω (idx j i) ^ 2) P :=
      (hcoord_memLp (idx j i)).integrable_sq
    have hij_int : Integrable (fun ω : Ω ↦ ω (idx i j) * ω (idx j i)) P :=
      (hcoord_memLp (idx i j)).integrable_mul (hcoord_memLp (idx j i))
    have t1 : Integrable (fun ω : Ω ↦ c₁ i j * c₂ j i * ω (idx i j) ^ 2) P := hi2.const_mul _
    have t2 : Integrable (fun ω : Ω ↦
        (c₁ i j * c₁ j i + c₂ i j * c₂ j i) * (ω (idx i j) * ω (idx j i))) P :=
      hij_int.const_mul _
    have t3 : Integrable (fun ω : Ω ↦ c₂ i j * c₁ j i * ω (idx j i) ^ 2) P := hj2.const_mul _
    have t12 : Integrable (fun ω : Ω ↦ c₁ i j * c₂ j i * ω (idx i j) ^ 2 +
        (c₁ i j * c₁ j i + c₂ i j * c₂ j i) * (ω (idx i j) * ω (idx j i))) P :=
      t1.add t2
    have hexp : (fun ω ↦ ε i j ω * ε j i ω) = fun ω ↦
        σ ^ 2 * (c₁ i j * c₂ j i * ω (idx i j) ^ 2 +
          (c₁ i j * c₁ j i + c₂ i j * c₂ j i) * (ω (idx i j) * ω (idx j i)) +
          c₂ i j * c₁ j i * ω (idx j i) ^ 2) := by
      funext ω
      simp only [ε, hij, hij.symm, ↓reduceIte]
      ring
    rw [hexp, integral_const_mul, integral_add t12 t3, integral_add t1 t2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hcoord_sq, hcoord_sq, hcoord_mul _ _ hpq]
    calc
      σ ^ 2 * (c₁ i j * c₂ j i * 1 + (c₁ i j * c₁ j i + c₂ i j * c₂ j i) * 0 +
          c₂ i j * c₁ j i * 1) =
          (c₁ i j * c₂ j i + c₂ i j * c₁ j i) * σ ^ 2 := by ring
      _ = ρ * σ ^ 2 := by rw [hc_symm hij]
  · intro i j k l hij hkl h1 h2
    have hne : ∀ u v : κ, u ∈ ({idx i j, idx j i} : Finset κ) →
        v ∈ ({idx k l, idx l k} : Finset κ) → u ≠ v := by
      intro u v hu hv huv
      subst huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with h | h
      · exact h1.elim (fun h' ↦ h' (e.injective (Prod.ext_iff.mp (ULift.up.inj h)).1))
          (fun h' ↦ h' (e.injective (Prod.ext_iff.mp (ULift.up.inj h)).2))
      · exact h2.elim (fun h' ↦ h' (e.injective (Prod.ext_iff.mp (ULift.up.inj h)).1))
          (fun h' ↦ h' (e.injective (Prod.ext_iff.mp (ULift.up.inj h)).2))
      · exact h2.elim (fun h' ↦ h' (e.injective (Prod.ext_iff.mp (ULift.up.inj h)).2))
          (fun h' ↦ h' (e.injective (Prod.ext_iff.mp (ULift.up.inj h)).1))
      · exact h1.elim (fun h' ↦ h' (e.injective (Prod.ext_iff.mp (ULift.up.inj h)).2))
          (fun h' ↦ h' (e.injective (Prod.ext_iff.mp (ULift.up.inj h)).1))
    have hmul0 : ∀ u v : κ, u ∈ ({idx i j, idx j i} : Finset κ) →
        v ∈ ({idx k l, idx l k} : Finset κ) → ∫ ω : Ω, ω u * ω v ∂P = 0 :=
      fun u v hu hv ↦ hcoord_mul u v (hne u v hu hv)
    have m13 : Integrable (fun ω : Ω ↦ ω (idx i j) * ω (idx k l)) P :=
      (hcoord_memLp (idx i j)).integrable_mul (hcoord_memLp (idx k l))
    have m14 : Integrable (fun ω : Ω ↦ ω (idx i j) * ω (idx l k)) P :=
      (hcoord_memLp (idx i j)).integrable_mul (hcoord_memLp (idx l k))
    have m23 : Integrable (fun ω : Ω ↦ ω (idx j i) * ω (idx k l)) P :=
      (hcoord_memLp (idx j i)).integrable_mul (hcoord_memLp (idx k l))
    have m24 : Integrable (fun ω : Ω ↦ ω (idx j i) * ω (idx l k)) P :=
      (hcoord_memLp (idx j i)).integrable_mul (hcoord_memLp (idx l k))
    have t13 : Integrable (fun ω : Ω ↦ c₁ i j * c₁ k l * (ω (idx i j) * ω (idx k l))) P :=
      m13.const_mul _
    have t14 : Integrable (fun ω : Ω ↦ c₁ i j * c₂ k l * (ω (idx i j) * ω (idx l k))) P :=
      m14.const_mul _
    have t23 : Integrable (fun ω : Ω ↦ c₂ i j * c₁ k l * (ω (idx j i) * ω (idx k l))) P :=
      m23.const_mul _
    have t24 : Integrable (fun ω : Ω ↦ c₂ i j * c₂ k l * (ω (idx j i) * ω (idx l k))) P :=
      m24.const_mul _
    have s12 : Integrable (fun ω : Ω ↦
        c₁ i j * c₁ k l * (ω (idx i j) * ω (idx k l)) +
          c₁ i j * c₂ k l * (ω (idx i j) * ω (idx l k))) P :=
      t13.add t14
    have s123 : Integrable (fun ω : Ω ↦
        c₁ i j * c₁ k l * (ω (idx i j) * ω (idx k l)) +
          c₁ i j * c₂ k l * (ω (idx i j) * ω (idx l k)) +
          c₂ i j * c₁ k l * (ω (idx j i) * ω (idx k l))) P :=
      s12.add t23
    have hexp : (fun ω ↦ ε i j ω * ε k l ω) = fun ω ↦
        σ ^ 2 * (c₁ i j * c₁ k l * (ω (idx i j) * ω (idx k l)) +
          c₁ i j * c₂ k l * (ω (idx i j) * ω (idx l k)) +
          c₂ i j * c₁ k l * (ω (idx j i) * ω (idx k l)) +
          c₂ i j * c₂ k l * (ω (idx j i) * ω (idx l k))) := by
      funext ω
      simp only [ε, hij, hkl, ↓reduceIte]
      ring
    rw [hexp, integral_const_mul, integral_add s123 t24, integral_add s12 t23, integral_add t13 t14,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hmul0 _ _ (by simp) (by simp), hmul0 _ _ (by simp) (by simp),
      hmul0 _ _ (by simp) (by simp), hmul0 _ _ (by simp) (by simp)]
    ring

end WorkingModel

end Papers.arxiv_2604_04588
