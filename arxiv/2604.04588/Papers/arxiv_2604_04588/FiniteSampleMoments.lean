module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Magnot, "Noisy Nonreciprocal
   Pairwise Comparisons: Scale Variation, Noise Calibration, and Admissible Ranking Regions",
   arXiv:2604.04588 (v1), https://arxiv.org/abs/2604.04588. Original paper copyright (c) 2026
   Jean-Pierre Magnot, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2604_04588.NoiseCalibration

/-!
# Exact Finite-Sample Residual and Estimator Moments

Formalizes the exact finite-`n` expectations of the residual indicators `IR_2(\widehat E)` and
`IC_2(\widehat E)`, the covariance numerator `(1 - \widehat\rho)\widehat\sigma^2`, and the exact
unbiasedness and population covariance of `\widehat u - u` under `WorkingNoiseSpace` for
`arXiv:2604.04588v1` (`main_19_.tex`, Sections 4.3 and 5.3).

## Main declarations

* `Papers.«arxiv-2604.04588».integral_IR2_residualMatrix`: exact finite-`n` expectation
  `\mathbb E[IR_2(\widehat E)] = \frac{n - 2}{n} \cdot 2(1 + \rho)\sigma^2`.
* `Papers.«arxiv-2604.04588».integral_IC2_residualMatrix`: exact finite-`n` expectation
  `\mathbb E[IC_2(\widehat E)] = \left(3 - \frac{2(n - 1)(1 + \rho)}{n(n - 2)}\right)\sigma^2`.
* `Papers.«arxiv-2604.04588».integral_one_sub_rhoHat_mul_sigmaSqHat`: exact finite-`n` expectation
  `\mathbb E[(1 - \widehat\rho)\widehat\sigma^2] = (1 - \rho)\sigma^2 +
  \frac{2(n - 4)}{3n(n - 2)}(1 + \rho)\sigma^2`.
* `Papers.«arxiv-2604.04588».integral_IR2_brutalResidualMatrix`,
  `Papers.«arxiv-2604.04588».integral_IC2_brutalResidualMatrix`: exact expectations of
  `IR_2(\widehat E^\sharp)` and `IC_2(\widehat E^\sharp)` on the brutal residual matrix.
* `Papers.«arxiv-2604.04588».integral_uHat_sub`,
  `Papers.«arxiv-2604.04588».integral_mul_uHat_sub`: exact unbiasedness and population covariance
  `\mathrm{Cov}(\widehat u - u) = \frac{(1 - \rho)\sigma^2}{2n}\left(I - \frac{1}{n}J\right)`
  (`Section 5.3 Proposition`, `\label{eq:Sigmahatcorr}`).

## Source correspondence

* `main_19_.tex` (`arXiv:2604.04588v1`), Sections 4.3 and 5.3.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2604_04588

attribute [local instance] WorkingNoiseSpace.mΩ WorkingNoiseSpace.hP

section FiniteSampleMoments

private lemma symmNoise_memLp_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : WorkingNoiseSpace ι) (i j : ι) :
    MemLp (fun ω ↦ if i ≠ j then (W.ε i j ω + W.ε j i ω) / 2 else 0) 2 W.P := by
  by_cases hij : i = j
  · simp [hij]
  · have hfn : (fun ω ↦ if i ≠ j then (W.ε i j ω + W.ε j i ω) / 2 else 0) =
        fun ω ↦ (2⁻¹ : ℝ) * (W.ε i j ω + W.ε j i ω) := by
      funext ω
      rw [ite_eq_left hij]
      ring
    rw [hfn]
    exact ((W.memLp_two hij).add (W.memLp_two (Ne.symm hij))).const_mul (2⁻¹ : ℝ)

private lemma antisymmNoise_memLp_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : WorkingNoiseSpace ι) (i j : ι) :
    MemLp (fun ω ↦ if i ≠ j then (W.ε i j ω - W.ε j i ω) / 2 else 0) 2 W.P := by
  by_cases hij : i = j
  · simp [hij]
  · have hfn : (fun ω ↦ if i ≠ j then (W.ε i j ω - W.ε j i ω) / 2 else 0) =
        fun ω ↦ (2⁻¹ : ℝ) * (W.ε i j ω - W.ε j i ω) := by
      funext ω
      rw [ite_eq_left hij]
      ring
    rw [hfn]
    exact ((W.memLp_two hij).sub (W.memLp_two (Ne.symm hij))).const_mul (2⁻¹ : ℝ)

private lemma integral_antisymmNoise_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : WorkingNoiseSpace ι) {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) :
    ∫ ω, ((W.ε i j ω - W.ε j i ω) / 2) * ((W.ε k l ω - W.ε l k ω) / 2) ∂W.P =
      if i = k ∧ j = l then ((1 - W.ρ) / 2) * W.σ ^ 2
      else if i = l ∧ j = k then -(((1 - W.ρ) / 2) * W.σ ^ 2)
      else 0 := by
  by_cases h1 : i = k ∧ j = l
  · rcases h1 with ⟨rfl, rfl⟩
    have hc : i = i ∧ j = j := ⟨rfl, rfl⟩
    rw [ite_eq_left hc]
    simpa only [sq] using integral_antisymmNoise_sq W hij
  · rw [ite_eq_right h1]
    by_cases h2 : i = l ∧ j = k
    · rcases h2 with ⟨rfl, rfl⟩
      have hc : i = i ∧ j = j := ⟨rfl, rfl⟩
      rw [ite_eq_left hc]
      have hneg : (fun ω ↦ ((W.ε i j ω - W.ε j i ω) / 2) * ((W.ε j i ω - W.ε i j ω) / 2)) =
          fun ω ↦ -(((W.ε i j ω - W.ε j i ω) / 2) ^ 2) := by
        funext ω
        ring
      rw [hneg, integral_neg, integral_antisymmNoise_sq W hij]
    · rw [ite_eq_right h2]
      rw [not_and_or] at h1 h2
      have h1' : j ≠ l ∨ i ≠ k := h1.symm
      have h2' : j ≠ k ∨ i ≠ l := h2.symm
      have m13 : Integrable (fun ω ↦ W.ε i j ω * W.ε k l ω) W.P :=
        (W.memLp_two hij).integrable_mul (W.memLp_two hkl)
      have m14 : Integrable (fun ω ↦ W.ε i j ω * W.ε l k ω) W.P :=
        (W.memLp_two hij).integrable_mul (W.memLp_two hkl.symm)
      have m23 : Integrable (fun ω ↦ W.ε j i ω * W.ε k l ω) W.P :=
        (W.memLp_two hij.symm).integrable_mul (W.memLp_two hkl)
      have m24 : Integrable (fun ω ↦ W.ε j i ω * W.ε l k ω) W.P :=
        (W.memLp_two hij.symm).integrable_mul (W.memLp_two hkl.symm)
      have s1 : Integrable (fun ω ↦ W.ε i j ω * W.ε k l ω - W.ε i j ω * W.ε l k ω) W.P :=
        m13.sub m14
      have s2 : Integrable (fun ω ↦
          W.ε i j ω * W.ε k l ω - W.ε i j ω * W.ε l k ω - W.ε j i ω * W.ε k l ω) W.P :=
        s1.sub m23
      have hexp :
          (fun ω ↦ ((W.ε i j ω - W.ε j i ω) / 2) * ((W.ε k l ω - W.ε l k ω) / 2)) =
            fun ω ↦ (1 / 4 : ℝ) * (W.ε i j ω * W.ε k l ω - W.ε i j ω * W.ε l k ω -
              W.ε j i ω * W.ε k l ω + W.ε j i ω * W.ε l k ω) := by
        funext ω
        ring
      rw [hexp, integral_const_mul, integral_add s2 m24, integral_sub s1 m23, integral_sub m13 m14,
        W.integral_mul_disjoint hij hkl h1 h2,
        W.integral_mul_disjoint hij hkl.symm h2 h1,
        W.integral_mul_disjoint hij.symm hkl h2' h1',
        W.integral_mul_disjoint hij.symm hkl.symm h1' h2']
      ring

private lemma integral_symmNoise_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : WorkingNoiseSpace ι) {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) :
    ∫ ω, ((W.ε i j ω + W.ε j i ω) / 2) * ((W.ε k l ω + W.ε l k ω) / 2) ∂W.P =
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then ((1 + W.ρ) / 2) * W.σ ^ 2 else 0 := by
  have m13 : Integrable (fun ω ↦ W.ε i j ω * W.ε k l ω) W.P :=
    (W.memLp_two hij).integrable_mul (W.memLp_two hkl)
  have m14 : Integrable (fun ω ↦ W.ε i j ω * W.ε l k ω) W.P :=
    (W.memLp_two hij).integrable_mul (W.memLp_two hkl.symm)
  have m23 : Integrable (fun ω ↦ W.ε j i ω * W.ε k l ω) W.P :=
    (W.memLp_two hij.symm).integrable_mul (W.memLp_two hkl)
  have m24 : Integrable (fun ω ↦ W.ε j i ω * W.ε l k ω) W.P :=
    (W.memLp_two hij.symm).integrable_mul (W.memLp_two hkl.symm)
  have s1 : Integrable (fun ω ↦ W.ε i j ω * W.ε k l ω + W.ε i j ω * W.ε l k ω) W.P :=
    m13.add m14
  have s2 : Integrable (fun ω ↦
      W.ε i j ω * W.ε k l ω + W.ε i j ω * W.ε l k ω + W.ε j i ω * W.ε k l ω) W.P :=
    s1.add m23
  have hexp :
      (fun ω ↦ ((W.ε i j ω + W.ε j i ω) / 2) * ((W.ε k l ω + W.ε l k ω) / 2)) =
        fun ω ↦ (1 / 4 : ℝ) * (W.ε i j ω * W.ε k l ω + W.ε i j ω * W.ε l k ω +
          W.ε j i ω * W.ε k l ω + W.ε j i ω * W.ε l k ω) := by
    funext ω
    ring
  rw [hexp, integral_const_mul, integral_add s2 m24, integral_add s1 m23, integral_add m13 m14]
  split_ifs with hpair
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show (fun ω ↦ W.ε i j ω * W.ε i j ω) = fun ω ↦ W.ε i j ω ^ 2 from
          funext fun ω ↦ (sq _).symm,
        show (fun ω ↦ W.ε j i ω * W.ε j i ω) = fun ω ↦ W.ε j i ω ^ 2 from
          funext fun ω ↦ (sq _).symm,
        W.integral_sq hij, W.integral_sq hij.symm, W.integral_mul_symm hij,
        W.integral_mul_symm hij.symm]
      ring
    · rw [show (fun ω ↦ W.ε i j ω * W.ε i j ω) = fun ω ↦ W.ε i j ω ^ 2 from
          funext fun ω ↦ (sq _).symm,
        show (fun ω ↦ W.ε j i ω * W.ε j i ω) = fun ω ↦ W.ε j i ω ^ 2 from
          funext fun ω ↦ (sq _).symm,
        W.integral_sq hij, W.integral_sq hij.symm, W.integral_mul_symm hij,
        W.integral_mul_symm hij.symm]
      ring
  · rw [not_or, not_and_or, not_and_or] at hpair
    rcases hpair with ⟨h1, h2⟩
    have h1' : j ≠ l ∨ i ≠ k := h1.symm
    have h2' : j ≠ k ∨ i ≠ l := h2.symm
    rw [W.integral_mul_disjoint hij hkl h1 h2,
      W.integral_mul_disjoint hij hkl.symm h2 h1,
      W.integral_mul_disjoint hij.symm hkl h2' h1',
      W.integral_mul_disjoint hij.symm hkl.symm h1' h2']
    ring

private lemma symmRowSum_noiseMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : WorkingNoiseSpace ι) (ω : W.Ω) (i : ι) :
    symmRowSum (symmPart (Matrix.of fun a b ↦ W.ε a b ω)) i =
      ∑ j : ι, if j ≠ i then (W.ε i j ω + W.ε j i ω) / 2 else 0 := by
  rw [symmRowSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [symmPart_apply]

private lemma integral_symmRowSum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : WorkingNoiseSpace ι) (i : ι) :
    Integrable (fun ω ↦ symmRowSum (symmPart (Matrix.of fun a b ↦ W.ε a b ω)) i ^ 2) W.P ∧
      ∫ ω, symmRowSum (symmPart (Matrix.of fun a b ↦ W.ε a b ω)) i ^ 2 ∂W.P =
        ((Fintype.card ι : ℝ) - 1) * ((1 + W.ρ) / 2) * W.σ ^ 2 := by
  let ζ : ι → ι → W.Ω → ℝ := fun a b ω ↦ if a ≠ b then (W.ε a b ω + W.ε b a ω) / 2 else 0
  have hζ_mem : ∀ a b : ι, MemLp (ζ a b) 2 W.P := symmNoise_memLp_two W
  have hrew : (fun ω ↦ symmRowSum (symmPart (Matrix.of fun a b ↦ W.ε a b ω)) i ^ 2) =
      fun ω ↦ ∑ a : ι, ∑ b : ι, ζ i a ω * ζ i b ω := by
    funext ω
    rw [symmRowSum_noiseMatrix_eq W ω i, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [ζ, ne_comm]
  have hint : ∀ a b : ι, Integrable (fun ω ↦ ζ i a ω * ζ i b ω) W.P := fun a b ↦
    (hζ_mem i a).integrable_mul (hζ_mem i b)
  refine ⟨?_, ?_⟩
  · rw [hrew]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ hint a b
  · rw [hrew, integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ hint a b]
    have hterm : ∀ a : ι,
        (∫ ω, ∑ b : ι, ζ i a ω * ζ i b ω ∂W.P) =
          if i ≠ a then ((1 + W.ρ) / 2) * W.σ ^ 2 else 0 := by
      intro a
      rw [integral_finsetSum Finset.univ fun b _ ↦ hint a b]
      by_cases hia : i = a
      · subst hia
        rw [ite_eq_right (not_not.mpr rfl)]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [ζ]
      · rw [ite_eq_left hia]
        have hsingle : ∀ b : ι,
            (∫ ω, ζ i a ω * ζ i b ω ∂W.P) =
              if b = a then ((1 + W.ρ) / 2) * W.σ ^ 2 else 0 := by
          intro b
          by_cases hib : i = b
          · subst hib
            have hba : i ≠ a := hia
            rw [ite_eq_right hba]
            simp [ζ]
          · have hζa : ζ i a = fun ω ↦ (W.ε i a ω + W.ε a i ω) / 2 :=
              funext fun ω ↦ ite_eq_left hia
            have hζb : ζ i b = fun ω ↦ (W.ε i b ω + W.ε b i ω) / 2 :=
              funext fun ω ↦ ite_eq_left hib
            rw [hζa, hζb, integral_symmNoise_mul W hia hib]
            by_cases hba : b = a
            · subst hba
              have hc : (i = i ∧ b = b) ∨ (i = b ∧ b = i) := Or.inl ⟨rfl, rfl⟩
              rw [ite_eq_left hc, ite_eq_left rfl]
            · have hc : ¬ ((i = i ∧ a = b) ∨ (i = b ∧ a = i)) := by
                rintro (⟨_, hab⟩ | ⟨hib', _⟩)
                · exact hba hab.symm
                · exact hib hib'
              rw [ite_eq_right hc, ite_eq_right hba]
        simp_rw [hsingle]
        rw [Finset.sum_ite_eq' Finset.univ a, ite_eq_left (Finset.mem_univ a)]
    simp_rw [hterm]
    have hcount : (∑ a : ι, if i ≠ a then ((1 + W.ρ) / 2) * W.σ ^ 2 else 0) =
        ((Fintype.card ι : ℝ) - 1) * ((1 + W.ρ) / 2) * W.σ ^ 2 := by
      have h1 : ∀ a : ι,
          (if i ≠ a then ((1 + W.ρ) / 2) * W.σ ^ 2 else 0) =
            ((1 + W.ρ) / 2) * W.σ ^ 2 -
              if a = i then ((1 + W.ρ) / 2) * W.σ ^ 2 else 0 := by
        intro a
        by_cases hia : a = i
        · subst hia
          simp
        · simp [hia, Ne.symm hia]
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    exact hcount

private lemma sum_offDiag_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∑ i : ι, ∑ j : ι, if i ≠ j then (1 : ℝ) else 0) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
  have hrow : ∀ i : ι, (∑ j : ι, if i ≠ j then (1 : ℝ) else 0) = (Fintype.card ι : ℝ) - 1 := by
    intro i
    have h1 : ∀ j : ι, (if i ≠ j then (1 : ℝ) else 0) = 1 - if j = i then 1 else 0 := by
      intro j
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma integral_symmRowSumMean_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 0 < Fintype.card ι) (W : WorkingNoiseSpace ι) :
    Integrable (fun ω ↦ symmRowSumMean (symmPart (Matrix.of fun a b ↦ W.ε a b ω)) ^ 2) W.P ∧
      ∫ ω, symmRowSumMean (symmPart (Matrix.of fun a b ↦ W.ε a b ω)) ^ 2 ∂W.P =
        (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) * (1 + W.ρ) * W.σ ^ 2 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ι → ι → W.Ω → ℝ := fun a b ω ↦ if a ≠ b then (W.ε a b ω + W.ε b a ω) / 2 else 0
  have hζ_mem : ∀ a b : ι, MemLp (ζ a b) 2 W.P := symmNoise_memLp_two W
  have hrew : (fun ω ↦ symmRowSumMean (symmPart (Matrix.of fun a b ↦ W.ε a b ω)) ^ 2) =
      fun ω ↦ ((Fintype.card ι : ℝ) ^ 2)⁻¹ *
        ∑ i : ι, ∑ a : ι, ∑ j : ι, ∑ b : ι, ζ i a ω * ζ j b ω := by
    funext ω
    rw [symmRowSumMean_def, div_pow, div_eq_inv_mul]
    congr 1
    have hsum : (∑ i : ι, symmRowSum (symmPart (Matrix.of fun a b ↦ W.ε a b ω)) i) =
        ∑ i : ι, ∑ a : ι, ζ i a ω := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [symmRowSum_noiseMatrix_eq W ω i]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [ζ, ne_comm]
    rw [hsum, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  have hint : ∀ i a j b : ι, Integrable (fun ω ↦ ζ i a ω * ζ j b ω) W.P := fun i a j b ↦
    (hζ_mem i a).integrable_mul (hζ_mem j b)
  refine ⟨?_, ?_⟩
  · rw [hrew]
    refine (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun b _ ↦ hint i a j b).const_mul _
  · rw [hrew, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun b _ ↦ hint i a j b]
    have hinner : ∀ i a : ι,
        (∫ ω, ∑ j : ι, ∑ b : ι, ζ i a ω * ζ j b ω ∂W.P) =
          if i ≠ a then (1 + W.ρ) * W.σ ^ 2 else 0 := by
      intro i a
      rw [integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ hint i a j b]
      by_cases hia : i = a
      · subst hia
        rw [ite_eq_right (not_not.mpr rfl)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun b _ ↦ hint i i j b]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [ζ]
      · rw [ite_eq_left hia]
        have hpair : ∀ j b : ι,
            (∫ ω, ζ i a ω * ζ j b ω ∂W.P) =
              (if j = i ∧ b = a then ((1 + W.ρ) / 2) * W.σ ^ 2 else 0) +
                (if j = a ∧ b = i then ((1 + W.ρ) / 2) * W.σ ^ 2 else 0) := by
          intro j b
          by_cases hjb : j = b
          · subst hjb
            have hnot1 : ¬ (j = i ∧ j = a) := fun h ↦ hia (h.1.symm.trans h.2)
            have hnot2 : ¬ (j = a ∧ j = i) := fun h ↦ hia (h.2.symm.trans h.1)
            rw [ite_eq_right hnot1, ite_eq_right hnot2, add_zero]
            simp [ζ]
          · have hζ1 : ζ i a = fun ω ↦ (W.ε i a ω + W.ε a i ω) / 2 :=
              funext fun ω ↦ ite_eq_left hia
            have hζ2 : ζ j b = fun ω ↦ (W.ε j b ω + W.ε b j ω) / 2 :=
              funext fun ω ↦ ite_eq_left hjb
            rw [hζ1, hζ2, integral_symmNoise_mul W hia hjb]
            by_cases h1 : j = i ∧ b = a
            · rcases h1 with ⟨rfl, rfl⟩
              have hc : (j = j ∧ b = b) ∨ (j = b ∧ b = j) := Or.inl ⟨rfl, rfl⟩
              have h1' : j = j ∧ b = b := ⟨rfl, rfl⟩
              have h2 : ¬ (j = b ∧ b = j) := fun h ↦ hia h.1
              rw [ite_eq_left hc, ite_eq_left h1', ite_eq_right h2, add_zero]
            · by_cases h2 : j = a ∧ b = i
              · rcases h2 with ⟨rfl, rfl⟩
                have hc : (b = j ∧ j = b) ∨ (b = b ∧ j = j) := Or.inr ⟨rfl, rfl⟩
                have h1' : ¬ (j = b ∧ b = j) := fun h ↦ hia h.2
                have h2' : j = j ∧ b = b := ⟨rfl, rfl⟩
                rw [ite_eq_left hc, ite_eq_right h1', ite_eq_left h2', zero_add]
              · have hcond : ¬ ((i = j ∧ a = b) ∨ (i = b ∧ a = j)) := by
                  rintro (⟨hji, hba⟩ | ⟨hbi, haj⟩)
                  · exact h1 ⟨hji.symm, hba.symm⟩
                  · exact h2 ⟨haj.symm, hbi.symm⟩
                rw [ite_eq_right hcond, ite_eq_right h1, ite_eq_right h2, add_zero]
        have hsum_jb :
            (∑ j : ι, ∫ ω, ∑ b : ι, ζ i a ω * ζ j b ω ∂W.P) =
              ∑ j : ι, ∑ b : ι,
                ((if j = i ∧ b = a then ((1 + W.ρ) / 2) * W.σ ^ 2 else 0) +
                  (if j = a ∧ b = i then ((1 + W.ρ) / 2) * W.σ ^ 2 else 0)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun b _ ↦ hint i a j b]
          exact Finset.sum_congr rfl fun b _ ↦ hpair j b
        rw [hsum_jb]
        simp_rw [Finset.sum_add_distrib]
        have s1 : (∑ j : ι, ∑ b : ι,
            if j = i ∧ b = a then ((1 + W.ρ) / 2) * W.σ ^ 2 else 0) =
            ((1 + W.ρ) / 2) * W.σ ^ 2 := by
          have hrow : ∀ j : ι,
              (∑ b : ι, if j = i ∧ b = a then ((1 + W.ρ) / 2) * W.σ ^ 2 else 0) =
                if j = i then ((1 + W.ρ) / 2) * W.σ ^ 2 else 0 := by
            intro j
            by_cases hji : j = i
            · subst hji
              simp [Finset.sum_ite_eq', Finset.mem_univ]
            · simp [hji]
          simp_rw [hrow]
          rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]
        have s2 : (∑ j : ι, ∑ b : ι,
            if j = a ∧ b = i then ((1 + W.ρ) / 2) * W.σ ^ 2 else 0) =
            ((1 + W.ρ) / 2) * W.σ ^ 2 := by
          have hrow : ∀ j : ι,
              (∑ b : ι, if j = a ∧ b = i then ((1 + W.ρ) / 2) * W.σ ^ 2 else 0) =
                if j = a then ((1 + W.ρ) / 2) * W.σ ^ 2 else 0 := by
            intro j
            by_cases hja : j = a
            · subst hja
              simp [Finset.sum_ite_eq', Finset.mem_univ]
            · simp [hja]
          simp_rw [hrow]
          rw [Finset.sum_ite_eq' Finset.univ a, ite_eq_left (Finset.mem_univ a)]
        rw [s1, s2]
        ring
    have houter :
        (∑ i : ι, ∫ ω, ∑ a : ι, ∑ j : ι, ∑ b : ι, ζ i a ω * ζ j b ω ∂W.P) =
          ∑ i : ι, ∑ a : ι, if i ≠ a then (1 + W.ρ) * W.σ ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun b _ ↦ hint i a j b]
      exact Finset.sum_congr rfl fun a _ ↦ hinner i a
    rw [houter]
    have hsplit : ∀ i a : ι,
        (if i ≠ a then (1 + W.ρ) * W.σ ^ 2 else 0) =
          ((1 + W.ρ) * W.σ ^ 2) * (if i ≠ a then (1 : ℝ) else 0) := by
      intro i a
      by_cases hia : i = a <;> simp [hia]
    simp_rw [hsplit, ← Finset.mul_sum]
    rw [sum_offDiag_one]
    field_simp [hn]

private lemma sum_sHat_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 < Fintype.card ι) (H : Matrix ι ι ℝ) :
    (∑ i : ι, sHatOf H i ^ 2) =
      (((Fintype.card ι : ℝ) - 2) ^ 2)⁻¹ *
        ((∑ i : ι, symmRowSum H i ^ 2) - (Fintype.card ι : ℝ) * symmRowSumMean H ^ 2) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : (Fintype.card ι : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < Fintype.card ι := Nat.ofNat_lt_cast.mpr hcard
    linarith
  have hsum_r : ∑ i : ι, symmRowSum H i = (Fintype.card ι : ℝ) * symmRowSumMean H := by
    rw [symmRowSumMean_def, mul_div_cancel₀ _ hn]
  have hexp : ∀ i : ι,
      sHatOf H i ^ 2 = (((Fintype.card ι : ℝ) - 2) ^ 2)⁻¹ *
        (symmRowSum H i ^ 2 - 2 * symmRowSumMean H * symmRowSum H i + symmRowSumMean H ^ 2) := by
    intro i
    rw [sHatOf_apply]
    field_simp [hn2]
    ring
  simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hsum_r, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private lemma integral_sum_sHat_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 < Fintype.card ι) (W : WorkingNoiseSpace ι) :
    Integrable (fun ω ↦ ∑ i : ι, sHat (Matrix.of fun a b ↦ W.ε a b ω) i ^ 2) W.P ∧
      ∫ ω, ∑ i : ι, sHat (Matrix.of fun a b ↦ W.ε a b ω) i ^ 2 ∂W.P =
        (((Fintype.card ι : ℝ) - 1) / (2 * ((Fintype.card ι : ℝ) - 2))) *
          (1 + W.ρ) * W.σ ^ 2 := by
  have hpos : 0 < Fintype.card ι := by omega
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : (Fintype.card ι : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < Fintype.card ι := Nat.ofNat_lt_cast.mpr hcard
    linarith
  have hrew : (fun ω ↦ ∑ i : ι, sHat (Matrix.of fun a b ↦ W.ε a b ω) i ^ 2) =
      fun ω ↦ (((Fintype.card ι : ℝ) - 2) ^ 2)⁻¹ *
        ((∑ i : ι, symmRowSum (symmPart (Matrix.of fun a b ↦ W.ε a b ω)) i ^ 2) -
          (Fintype.card ι : ℝ) *
            symmRowSumMean (symmPart (Matrix.of fun a b ↦ W.ε a b ω)) ^ 2) := by
    funext ω
    simp only [sHat_def]
    exact sum_sHat_sq_eq hcard (symmPart (Matrix.of fun a b ↦ W.ε a b ω))
  have hint_sum :
      Integrable
        (fun ω ↦ ∑ i : ι, symmRowSum (symmPart (Matrix.of fun a b ↦ W.ε a b ω)) i ^ 2) W.P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (integral_symmRowSum_sq W i).1
  have hint_mean :
      Integrable
        (fun ω ↦ (Fintype.card ι : ℝ) *
          symmRowSumMean (symmPart (Matrix.of fun a b ↦ W.ε a b ω)) ^ 2) W.P :=
    (integral_symmRowSumMean_sq hpos W).1.const_mul _
  refine ⟨?_, ?_⟩
  · rw [hrew]
    exact (hint_sum.sub hint_mean).const_mul _
  · rw [hrew, integral_const_mul, integral_sub hint_sum hint_mean, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ (integral_symmRowSum_sq W i).1]
    have hsum_int :
        (∑ i : ι, ∫ ω, symmRowSum (symmPart (Matrix.of fun a b ↦ W.ε a b ω)) i ^ 2 ∂W.P) =
          (Fintype.card ι : ℝ) * (((Fintype.card ι : ℝ) - 1) * ((1 + W.ρ) / 2) * W.σ ^ 2) := by
      simp_rw [fun i ↦ (integral_symmRowSum_sq W i).2, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [hsum_int, (integral_symmRowSumMean_sq hpos W).2]
    field_simp [hn, hn2]

private lemma IR2_brutalResidualMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : Matrix ι ι ℝ) :
    IR2 (brutalResidualMatrix Y) = IR2 Y := by
  rw [IR2_eq_four_mul_symmPart, IR2_eq_four_mul_symmPart]
  have hsymm : symmPart (brutalResidualMatrix Y) = symmPart Y := by
    ext i j
    simp [symmPart_apply, brutalResidualMatrix_apply]
    ring
  rw [hsymm]

private lemma IC2_brutalResidualMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : Matrix ι ι ℝ) :
    IC2 (brutalResidualMatrix Y) = IC2 Y := by
  rw [IC2_def, IC2_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs
  · simp only [brutalResidualMatrix_apply]
    ring
  · rfl

private lemma integrable_raw_IR2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : WorkingNoiseSpace ι) :
    Integrable (fun ω ↦ IR2 (Matrix.of fun i j ↦ W.ε i j ω)) W.P := by
  have hrew : (fun ω ↦ IR2 (Matrix.of fun i j ↦ W.ε i j ω)) =
      fun ω ↦ ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))⁻¹ *
        ∑ i : ι, ∑ j : ι, if i ≠ j then (W.ε i j ω + W.ε j i ω) ^ 2 else 0 := by
    funext ω
    rw [IR2_def, div_eq_inv_mul]
    simp only [Matrix.of_apply]
  rw [hrew]
  refine (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ?_).const_mul _
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
    have hi2 := (W.memLp_two hij).integrable_sq
    have hj2 := (W.memLp_two (Ne.symm hij)).integrable_sq
    have hij_int := (W.memLp_two hij).integrable_mul (W.memLp_two (Ne.symm hij))
    have hexp : (fun ω ↦ (W.ε i j ω + W.ε j i ω) ^ 2) =
        fun ω ↦ W.ε i j ω ^ 2 + 2 * (W.ε i j ω * W.ε j i ω) + W.ε j i ω ^ 2 := by
      funext ω; ring
    rw [hexp]
    exact (hi2.add (hij_int.const_mul 2)).add hj2

private lemma integrable_raw_IC2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : WorkingNoiseSpace ι) :
    Integrable (fun ω ↦ IC2 (Matrix.of fun i j ↦ W.ε i j ω)) W.P := by
  have hrew : (fun ω ↦ IC2 (Matrix.of fun i j ↦ W.ε i j ω)) =
      fun ω ↦ ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) *
        ((Fintype.card ι : ℝ) - 2))⁻¹ *
        ∑ i : ι, ∑ j : ι, ∑ k : ι,
          if i ≠ j ∧ j ≠ k ∧ i ≠ k then (W.ε i k ω - W.ε i j ω - W.ε j k ω) ^ 2 else 0 := by
    funext ω
    rw [IC2_def, div_eq_inv_mul]
    simp only [Matrix.of_apply]
  rw [hrew]
  refine (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ ?_).const_mul _
  by_cases hdist : i ≠ j ∧ j ≠ k ∧ i ≠ k
  · simp_rw [ite_eq_left hdist]
    have hik2 := (W.memLp_two hdist.2.2).integrable_sq
    have hij2 := (W.memLp_two hdist.1).integrable_sq
    have hjk2 := (W.memLp_two hdist.2.1).integrable_sq
    have p1 := (W.memLp_two hdist.2.2).integrable_mul (W.memLp_two hdist.1)
    have p2 := (W.memLp_two hdist.2.2).integrable_mul (W.memLp_two hdist.2.1)
    have p3 := (W.memLp_two hdist.1).integrable_mul (W.memLp_two hdist.2.1)
    have hexp : (fun ω ↦ (W.ε i k ω - W.ε i j ω - W.ε j k ω) ^ 2) =
        fun ω ↦ W.ε i k ω ^ 2 + W.ε i j ω ^ 2 + W.ε j k ω ^ 2 -
          2 * (W.ε i k ω * W.ε i j ω) - 2 * (W.ε i k ω * W.ε j k ω) +
          2 * (W.ε i j ω * W.ε j k ω) := by
      funext ω; ring
    rw [hexp]
    exact (((((hik2.add hij2).add hjk2).sub (p1.const_mul 2)).sub (p2.const_mul 2)).add
      (p3.const_mul 2))
  · simp_rw [ite_eq_right hdist]
    exact integrable_zero _ _ _

private lemma card_sub_ne_zero_of_two_lt {ι : Type*} [Fintype ι] (hcard : 2 < Fintype.card ι) :
    (Fintype.card ι : ℝ) ≠ 0 ∧
      (Fintype.card ι : ℝ) - 1 ≠ 0 ∧
      (Fintype.card ι : ℝ) - 2 ≠ 0 := by
  refine ⟨Nat.cast_ne_zero.mpr (by omega), ?_, ?_⟩
  · have : (1 : ℝ) < Fintype.card ι := Nat.one_lt_cast.mpr (by omega)
    linarith
  · have : (2 : ℝ) < Fintype.card ι := Nat.ofNat_lt_cast.mpr hcard
    linarith

/-- Exact finite-`n` expectation of `IR_2(\widehat E(X))` under `WorkingNoiseSpace` (`2 < n`):
`\mathbb E[IR_2(\widehat E)] = \frac{n - 2}{n} \cdot 2(1 + \rho)\sigma^2`, quantifying the
`O(1/n)` finite-sample factor relative to the Section 4.3 approximation `2(1 + \rho)\sigma^2`. -/
theorem integral_IR2_residualMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 < Fintype.card ι) (W : WorkingNoiseSpace ι)
    {u s : ι → ℝ} (hu : IsCentered u) (hs : IsCentered s) :
    ∫ ω, IR2 (residualMatrix (scaleDeformedMatrix u s +
        Matrix.of fun i j ↦ W.ε i j ω)) ∂W.P =
      (((Fintype.card ι : ℝ) - 2) / (Fintype.card ι : ℝ)) * (2 * (1 + W.ρ) * W.σ ^ 2) := by
  have hcard1 : 1 < Fintype.card ι := by omega
  obtain ⟨hn, hn1, hn2⟩ := card_sub_ne_zero_of_two_lt hcard
  let E : W.Ω → Matrix ι ι ℝ := fun ω ↦ Matrix.of fun i j ↦ W.ε i j ω
  have hinv : (fun ω ↦ IR2 (residualMatrix (scaleDeformedMatrix u s + E ω))) =
      fun ω ↦ IR2 (residualMatrix (E ω)) := by
    funext ω
    rw [residualMatrix_scaleDeformedMatrix_add hcard hu hs (E ω)]
  have hbrut : (fun ω ↦ IR2 (residualMatrix (E ω))) =
      fun ω ↦ IR2 (E ω) - (8 * ((Fintype.card ι : ℝ) - 2) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) *
          ∑ i : ι, sHat (E ω) i ^ 2 := by
    funext ω
    have h := IR2_brutalResidualMatrix hcard (E ω)
    rw [IR2_brutalResidualMatrix_eq] at h
    linarith
  rw [hinv, hbrut, integral_sub (integrable_raw_IR2 W)
      ((integral_sum_sHat_sq hcard W).1.const_mul _),
    integral_const_mul, integral_IR2_eq hcard1 W, (integral_sum_sHat_sq hcard W).2]
  field_simp [hn, hn1, hn2]
  ring

/-- Exact finite-`n` expectation of `IC_2(\widehat E(X))` under `WorkingNoiseSpace` (`2 < n`):
`\mathbb E[IC_2(\widehat E)] = \left(3 - \frac{2(n - 1)(1 + \rho)}{n(n - 2)}\right)\sigma^2`,
quantifying the `O(1/n)` finite-sample correction relative to the Section 4.3 approximation
`3\sigma^2`. -/
theorem integral_IC2_residualMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 < Fintype.card ι) (W : WorkingNoiseSpace ι)
    {u s : ι → ℝ} (hu : IsCentered u) (hs : IsCentered s) :
    ∫ ω, IC2 (residualMatrix (scaleDeformedMatrix u s +
        Matrix.of fun i j ↦ W.ε i j ω)) ∂W.P =
      (3 - (2 * ((Fintype.card ι : ℝ) - 1) * (1 + W.ρ)) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 2))) * W.σ ^ 2 := by
  obtain ⟨hn, hn1, hn2⟩ := card_sub_ne_zero_of_two_lt hcard
  let E : W.Ω → Matrix ι ι ℝ := fun ω ↦ Matrix.of fun i j ↦ W.ε i j ω
  have hinv : (fun ω ↦ IC2 (residualMatrix (scaleDeformedMatrix u s + E ω))) =
      fun ω ↦ IC2 (residualMatrix (E ω)) := by
    funext ω
    rw [residualMatrix_scaleDeformedMatrix_add hcard hu hs (E ω)]
  have hbrut : (fun ω ↦ IC2 (residualMatrix (E ω))) =
      fun ω ↦ IC2 (E ω) - (4 / (Fintype.card ι : ℝ)) * ∑ i : ι, sHat (E ω) i ^ 2 := by
    funext ω
    have h := IC2_brutalResidualMatrix hcard (E ω)
    rw [IC2_brutalResidualMatrix_eq] at h
    linarith
  rw [hinv, hbrut, integral_sub (integrable_raw_IC2 W)
      ((integral_sum_sHat_sq hcard W).1.const_mul _),
    integral_const_mul, integral_IC2_eq hcard W, (integral_sum_sHat_sq hcard W).2]
  field_simp [hn, hn1, hn2]
  ring

/-- Exact finite-`n` expectation of the covariance numerator `(1 - \widehat\rho)\widehat\sigma^2`:
`\mathbb E[(1 - \widehat\rho)\widehat\sigma^2] = (1 - \rho)\sigma^2 +
\frac{2(n - 4)}{3n(n - 2)}(1 + \rho)\sigma^2`, which is exact at `n = 4` and has `O(1/n)` bias
in general. -/
theorem integral_one_sub_rhoHat_mul_sigmaSqHat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 < Fintype.card ι) (W : WorkingNoiseSpace ι)
    {u s : ι → ℝ} (hu : IsCentered u) (hs : IsCentered s) :
    ∫ ω, (1 - rhoHat (scaleDeformedMatrix u s + Matrix.of fun i j ↦ W.ε i j ω)) *
        sigmaSqHat (scaleDeformedMatrix u s + Matrix.of fun i j ↦ W.ε i j ω) ∂W.P =
      (1 - W.ρ) * W.σ ^ 2 +
        (2 * ((Fintype.card ι : ℝ) - 4) /
          (3 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 2))) *
          (1 + W.ρ) * W.σ ^ 2 := by
  obtain ⟨hn, hn1, hn2⟩ := card_sub_ne_zero_of_two_lt hcard
  let E : W.Ω → Matrix ι ι ℝ := fun ω ↦ Matrix.of fun i j ↦ W.ε i j ω
  have hrew :
      (fun ω ↦ (1 - rhoHat (scaleDeformedMatrix u s + E ω)) *
        sigmaSqHat (scaleDeformedMatrix u s + E ω)) =
        fun ω ↦ (2 / 3 : ℝ) * IC2 (residualMatrix (scaleDeformedMatrix u s + E ω)) -
          (1 / 2 : ℝ) * IR2 (residualMatrix (scaleDeformedMatrix u s + E ω)) := by
    funext ω
    exact one_sub_rhoHat_mul_sigmaSqHat hcard _
  have hIC_brut : (fun ω ↦ IC2 (residualMatrix (scaleDeformedMatrix u s + E ω))) =
      fun ω ↦ IC2 (E ω) - (4 / (Fintype.card ι : ℝ)) * ∑ i : ι, sHat (E ω) i ^ 2 := by
    funext ω
    rw [residualMatrix_scaleDeformedMatrix_add hcard hu hs (E ω)]
    have h := IC2_brutalResidualMatrix hcard (E ω)
    rw [IC2_brutalResidualMatrix_eq] at h
    linarith
  have hIR_brut : (fun ω ↦ IR2 (residualMatrix (scaleDeformedMatrix u s + E ω))) =
      fun ω ↦ IR2 (E ω) - (8 * ((Fintype.card ι : ℝ) - 2) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) *
          ∑ i : ι, sHat (E ω) i ^ 2 := by
    funext ω
    rw [residualMatrix_scaleDeformedMatrix_add hcard hu hs (E ω)]
    have h := IR2_brutalResidualMatrix hcard (E ω)
    rw [IR2_brutalResidualMatrix_eq] at h
    linarith
  have hint_IC_res : Integrable
      (fun ω ↦ IC2 (residualMatrix (scaleDeformedMatrix u s + E ω))) W.P := by
    rw [hIC_brut]
    exact (integrable_raw_IC2 W).sub ((integral_sum_sHat_sq hcard W).1.const_mul _)
  have hint_IR_res : Integrable
      (fun ω ↦ IR2 (residualMatrix (scaleDeformedMatrix u s + E ω))) W.P := by
    rw [hIR_brut]
    exact (integrable_raw_IR2 W).sub ((integral_sum_sHat_sq hcard W).1.const_mul _)
  rw [hrew, integral_sub (hint_IC_res.const_mul _) (hint_IR_res.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_IC2_residualMatrix hcard W hu hs,
    integral_IR2_residualMatrix hcard W hu hs]
  field_simp [hn, hn1, hn2]
  ring

/-- Exact expectation of `IR_2(\widehat E^\sharp(X))` on the brutal residual matrix (`1 < n`):
`\mathbb E[IR_2(\widehat E^\sharp)] = 2(1 + \rho)\sigma^2 + \frac{8(n - 2)}{n(n - 1)} \|s\|_2^2`. -/
theorem integral_IR2_brutalResidualMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 1 < Fintype.card ι) (W : WorkingNoiseSpace ι)
    (u : ι → ℝ) {s : ι → ℝ} (hs : IsCentered s) :
    ∫ ω, IR2 (brutalResidualMatrix (scaleDeformedMatrix u s +
        Matrix.of fun i j ↦ W.ε i j ω)) ∂W.P =
      2 * (1 + W.ρ) * W.σ ^ 2 +
        (8 * ((Fintype.card ι : ℝ) - 2) /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) * ∑ i : ι, s i ^ 2 := by
  have hrew : (fun ω ↦ IR2 (brutalResidualMatrix (scaleDeformedMatrix u s +
      Matrix.of fun i j ↦ W.ε i j ω))) =
      fun ω ↦ IR2 ((Matrix.of fun i j ↦ W.ε i j ω) + scaleMatrix s) := by
    funext ω
    rw [IR2_brutalResidualMatrix_eq, IR2_eq_four_mul_symmPart, IR2_eq_four_mul_symmPart]
    have hsymm : symmPart (scaleDeformedMatrix u s + Matrix.of fun i j ↦ W.ε i j ω) =
        symmPart ((Matrix.of fun i j ↦ W.ε i j ω) + scaleMatrix s) := by
      ext i j
      simp [symmPart_apply, scaleDeformedMatrix_apply, scaleMatrix_apply]
      ring
    rw [hsymm]
  rw [hrew]
  exact integral_IR2_add_scaleMatrix hcard W hs

/-- Exact expectation of `IC_2(\widehat E^\sharp(X))` on the brutal residual matrix (`2 < n`):
`\mathbb E[IC_2(\widehat E^\sharp)] = 3\sigma^2 + \frac{4}{n} \|s\|_2^2`. -/
theorem integral_IC2_brutalResidualMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 < Fintype.card ι) (W : WorkingNoiseSpace ι) (u s : ι → ℝ) :
    ∫ ω, IC2 (brutalResidualMatrix (scaleDeformedMatrix u s +
        Matrix.of fun i j ↦ W.ε i j ω)) ∂W.P =
      3 * W.σ ^ 2 + (4 / (Fintype.card ι : ℝ)) * ∑ i : ι, s i ^ 2 := by
  have hrew : (fun ω ↦ IC2 (brutalResidualMatrix (scaleDeformedMatrix u s +
      Matrix.of fun i j ↦ W.ε i j ω))) =
      fun ω ↦ IC2 ((Matrix.of fun i j ↦ W.ε i j ω) + scaleMatrix s) := by
    funext ω
    rw [IC2_brutalResidualMatrix_eq, IC2_def, IC2_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · simp only [Matrix.add_apply, scaleDeformedMatrix_apply, scaleMatrix_apply]
      ring
    · rfl
  rw [hrew]
  exact integral_IC2_add_scaleMatrix hcard W s

/-- Unbiasedness of `\widehat u` under `WorkingNoiseSpace`:
`\mathbb E[\widehat u_i(X) - u_i] = 0`. -/
theorem integral_uHat_sub {ι : Type*} [Fintype ι]
    (W : WorkingNoiseSpace ι) {u : ι → ℝ} (hu : IsCentered u) (s : ι → ℝ) (i : ι) :
    ∫ ω, (uHat (scaleDeformedMatrix u s + Matrix.of fun a b ↦ W.ε a b ω) i - u i) ∂W.P = 0 := by
  classical
  let E : W.Ω → Matrix ι ι ℝ := fun ω ↦ Matrix.of fun a b ↦ W.ε a b ω
  let η : ι → ι → W.Ω → ℝ := fun a b ω ↦ if a ≠ b then (W.ε a b ω - W.ε b a ω) / 2 else 0
  have hrew : (fun ω ↦ uHat (scaleDeformedMatrix u s + E ω) i - u i) =
      fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ a : ι, η i a ω := by
    funext ω
    rw [uHat_scaleDeformedMatrix_add hu s (E ω), Pi.add_apply, add_sub_cancel_left,
      uHat_apply, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hia : i = a
    · subst hia
      simp [η, antisymmPart_apply]
    · simp [η, hia, antisymmPart_apply, E]
  have hint : ∀ a : ι, Integrable (η i a) W.P := fun a ↦
    (antisymmNoise_memLp_two W i a).integrable (by norm_num)
  have hzero : ∀ a : ι, ∫ ω, η i a ω ∂W.P = 0 := by
    intro a
    by_cases hia : i = a
    · subst hia
      simp [η]
    · have h1 := (W.memLp_two hia).integrable (by norm_num)
      have h2 := (W.memLp_two (Ne.symm hia)).integrable (by norm_num)
      have hfn : η i a = fun ω ↦ (2⁻¹ : ℝ) * (W.ε i a ω - W.ε a i ω) := by
        funext ω
        simp only [η, hia, ne_eq, not_false_eq_true, ↓reduceIte]
        ring
      rw [hfn, integral_const_mul, integral_sub h1 h2,
        W.integral_eq_zero hia, W.integral_eq_zero (Ne.symm hia)]
      ring
  rw [hrew, integral_const_mul, integral_finsetSum Finset.univ fun a _ ↦ hint a]
  simp_rw [hzero, Finset.sum_const_zero, mul_zero]

/-- Section 5.3 Proposition (`\label{eq:Sigmahatcorr}`): under `WorkingNoiseSpace`, the exact
covariance of `\widehat u_i(X) - u_i` and `\widehat u_j(X) - u_j` equals
`\mathrm{popRankingCov}(\sigma, \rho)_{ij} = \frac{(1 - \rho)\sigma^2}{2n}\left(\delta_{ij} -
\frac{1}{n}\right)`. -/
theorem integral_mul_uHat_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 0 < Fintype.card ι) (W : WorkingNoiseSpace ι)
    {u : ι → ℝ} (hu : IsCentered u) (s : ι → ℝ) (i j : ι) :
    ∫ ω, (uHat (scaleDeformedMatrix u s + Matrix.of fun a b ↦ W.ε a b ω) i - u i) *
        (uHat (scaleDeformedMatrix u s + Matrix.of fun a b ↦ W.ε a b ω) j - u j) ∂W.P =
      popRankingCov ι W.σ W.ρ i j := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let E : W.Ω → Matrix ι ι ℝ := fun ω ↦ Matrix.of fun a b ↦ W.ε a b ω
  let η : ι → ι → W.Ω → ℝ := fun a b ω ↦ if a ≠ b then (W.ε a b ω - W.ε b a ω) / 2 else 0
  have hη_mem : ∀ a b : ι, MemLp (η a b) 2 W.P := antisymmNoise_memLp_two W
  have hrew_single : ∀ x : ι, (fun ω ↦ uHat (scaleDeformedMatrix u s + E ω) x - u x) =
      fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ a : ι, η x a ω := by
    intro x
    funext ω
    rw [uHat_scaleDeformedMatrix_add hu s (E ω), Pi.add_apply, add_sub_cancel_left,
      uHat_apply, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hxa : x = a
    · subst hxa
      simp [η, antisymmPart_apply]
    · simp [η, hxa, antisymmPart_apply, E]
  have hrew :
      (fun ω ↦ (uHat (scaleDeformedMatrix u s + E ω) i - u i) *
        (uHat (scaleDeformedMatrix u s + E ω) j - u j)) =
        fun ω ↦ ((Fintype.card ι : ℝ) ^ 2)⁻¹ *
          ∑ a : ι, ∑ b : ι, η i a ω * η j b ω := by
    funext ω
    have hi := congrFun (hrew_single i) ω
    have hj := congrFun (hrew_single j) ω
    rw [hi, hj]
    have hprod : (∑ a : ι, η i a ω) * (∑ b : ι, η j b ω) =
        ∑ a : ι, ∑ b : ι, η i a ω * η j b ω := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    rw [← hprod]
    ring
  have hint : ∀ a b : ι, Integrable (fun ω ↦ η i a ω * η j b ω) W.P := fun a b ↦
    (hη_mem i a).integrable_mul (hη_mem j b)
  rw [hrew, integral_const_mul,
    integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ hint a b]
  have hpair : ∀ a b : ι,
      (∫ ω, η i a ω * η j b ω ∂W.P) =
        (if i = j ∧ a = b ∧ i ≠ a then ((1 - W.ρ) / 2) * W.σ ^ 2 else 0) -
          (if i ≠ j ∧ a = j ∧ b = i then ((1 - W.ρ) / 2) * W.σ ^ 2 else 0) := by
    intro a b
    by_cases hia : i = a
    · subst hia
      have hf1 : ¬ (i = j ∧ i = b ∧ i ≠ i) := fun h ↦ h.2.2 rfl
      have hf2 : ¬ (i ≠ j ∧ i = j ∧ b = i) := fun h ↦ h.1 h.2.1
      rw [ite_eq_right hf1, ite_eq_right hf2, sub_zero]
      simp [η]
    · by_cases hjb : j = b
      · subst hjb
        have hf1 : ¬ (i = j ∧ a = j ∧ i ≠ a) := fun h ↦ hia (h.1.trans h.2.1.symm)
        have hf2 : ¬ (i ≠ j ∧ a = j ∧ j = i) := fun h ↦ h.1 h.2.2.symm
        rw [ite_eq_right hf1, ite_eq_right hf2, sub_zero]
        simp [η]
      · have hia' : i ≠ a := hia
        have hjb' : j ≠ b := hjb
        have hη1 : η i a = fun ω ↦ (W.ε i a ω - W.ε a i ω) / 2 :=
          funext fun ω ↦ ite_eq_left hia'
        have hη2 : η j b = fun ω ↦ (W.ε j b ω - W.ε b j ω) / 2 :=
          funext fun ω ↦ ite_eq_left hjb'
        rw [hη1, hη2, integral_antisymmNoise_mul W hia' hjb']
        by_cases h1 : i = j ∧ a = b
        · rcases h1 with ⟨rfl, rfl⟩
          have hc0 : i = i ∧ a = a := ⟨rfl, rfl⟩
          have hp1 : i = i ∧ a = a ∧ i ≠ a := ⟨rfl, rfl, hia'⟩
          have hf2 : ¬ (i ≠ i ∧ a = i ∧ a = i) := fun h ↦ h.1 rfl
          rw [ite_eq_left hc0, ite_eq_left hp1, ite_eq_right hf2, sub_zero]
        · rw [ite_eq_right h1]
          have hf1 : ¬ (i = j ∧ a = b ∧ i ≠ a) := fun h ↦ h1 ⟨h.1, h.2.1⟩
          rw [ite_eq_right hf1, zero_sub]
          by_cases h2 : i = b ∧ a = j
          · rcases h2 with ⟨rfl, rfl⟩
            have hc2 : i = i ∧ a = a := ⟨rfl, rfl⟩
            have hp2 : i ≠ a ∧ a = a ∧ i = i := ⟨hia', rfl, rfl⟩
            rw [ite_eq_left hc2, ite_eq_left hp2]
          · have hf2 : ¬ (i ≠ j ∧ a = j ∧ b = i) := fun h ↦ h2 ⟨h.2.2.symm, h.2.1⟩
            rw [ite_eq_right h2, ite_eq_right hf2, neg_zero]
  have hsum_ab :
      (∑ a : ι, ∫ ω, ∑ b : ι, η i a ω * η j b ω ∂W.P) =
        (∑ a : ι, ∑ b : ι,
          if i = j ∧ a = b ∧ i ≠ a then ((1 - W.ρ) / 2) * W.σ ^ 2 else 0) -
          (∑ a : ι, ∑ b : ι,
            if i ≠ j ∧ a = j ∧ b = i then ((1 - W.ρ) / 2) * W.σ ^ 2 else 0) := by
    have hcon :
        (∑ a : ι, ∫ ω, ∑ b : ι, η i a ω * η j b ω ∂W.P) =
          ∑ a : ι, ∑ b : ι,
            ((if i = j ∧ a = b ∧ i ≠ a then ((1 - W.ρ) / 2) * W.σ ^ 2 else 0) -
              (if i ≠ j ∧ a = j ∧ b = i then ((1 - W.ρ) / 2) * W.σ ^ 2 else 0)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun b _ ↦ hint a b]
      exact Finset.sum_congr rfl fun b _ ↦ hpair a b
    rw [hcon]
    simp_rw [Finset.sum_sub_distrib]
  have s1 : (∑ a : ι, ∑ b : ι,
      if i = j ∧ a = b ∧ i ≠ a then ((1 - W.ρ) / 2) * W.σ ^ 2 else 0) =
      if i = j then ((Fintype.card ι : ℝ) - 1) * (((1 - W.ρ) / 2) * W.σ ^ 2) else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have hrow : ∀ a : ι,
          (∑ b : ι, if i = i ∧ a = b ∧ i ≠ a then ((1 - W.ρ) / 2) * W.σ ^ 2 else 0) =
            if i ≠ a then ((1 - W.ρ) / 2) * W.σ ^ 2 else 0 := by
        intro a
        by_cases hia : i = a
        · subst hia
          simp
        · have hrew' : ∀ b : ι,
              (if i = i ∧ a = b ∧ i ≠ a then ((1 - W.ρ) / 2) * W.σ ^ 2 else 0) =
                if b = a then ((1 - W.ρ) / 2) * W.σ ^ 2 else 0 := by
            intro b
            by_cases hba : b = a
            · subst hba
              have hp : i = i ∧ b = b ∧ i ≠ b := ⟨rfl, rfl, hia⟩
              rw [ite_eq_left hp, ite_eq_left rfl]
            · have hf : ¬ (i = i ∧ a = b ∧ i ≠ a) := fun h ↦ hba h.2.1.symm
              rw [ite_eq_right hf, ite_eq_right hba]
          refine (Finset.sum_congr rfl fun b _ ↦ hrew' b).trans ?_
          rw [Finset.sum_ite_eq' Finset.univ a, ite_eq_left (Finset.mem_univ a), ite_eq_left hia]
      refine (Finset.sum_congr rfl fun a _ ↦ hrow a).trans ?_
      have h1 : ∀ a : ι,
          (if i ≠ a then ((1 - W.ρ) / 2) * W.σ ^ 2 else 0) =
            ((1 - W.ρ) / 2) * W.σ ^ 2 -
              if a = i then ((1 - W.ρ) / 2) * W.σ ^ 2 else 0 := by
        intro a
        by_cases hia : a = i
        · subst hia
          simp
        · simp [hia, Ne.symm hia]
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · simp [hij]
  have s2 : (∑ a : ι, ∑ b : ι,
      if i ≠ j ∧ a = j ∧ b = i then ((1 - W.ρ) / 2) * W.σ ^ 2 else 0) =
      if i ≠ j then ((1 - W.ρ) / 2) * W.σ ^ 2 else 0 := by
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_left hij]
      have hrow : ∀ a : ι,
          (∑ b : ι, if i ≠ j ∧ a = j ∧ b = i then ((1 - W.ρ) / 2) * W.σ ^ 2 else 0) =
            if a = j then ((1 - W.ρ) / 2) * W.σ ^ 2 else 0 := by
        intro a
        by_cases haj : a = j
        · subst haj
          have hrew' : ∀ b : ι,
              (if i ≠ a ∧ a = a ∧ b = i then ((1 - W.ρ) / 2) * W.σ ^ 2 else 0) =
                if b = i then ((1 - W.ρ) / 2) * W.σ ^ 2 else 0 := by
            intro b
            by_cases hbi : b = i
            · subst hbi
              have hp : b ≠ a ∧ a = a ∧ b = b := ⟨hij, rfl, rfl⟩
              rw [ite_eq_left hp, ite_eq_left rfl]
            · have hf : ¬ (i ≠ a ∧ a = a ∧ b = i) := fun h ↦ hbi h.2.2
              rw [ite_eq_right hf, ite_eq_right hbi]
          refine (Finset.sum_congr rfl fun b _ ↦ hrew' b).trans ?_
          rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i), ite_eq_left rfl]
        · rw [ite_eq_right haj]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          exact ite_eq_right fun h ↦ haj h.2.1
      refine (Finset.sum_congr rfl fun a _ ↦ hrow a).trans ?_
      rw [Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)]
  rw [hsum_ab, s1, s2, popRankingCov_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_right (not_not.mpr rfl), ite_eq_left rfl, sub_zero]
    field_simp [hn]
  · rw [ite_eq_right hij, ite_eq_left hij, ite_eq_right hij, zero_sub]
    field_simp [hn]
    ring

end FiniteSampleMoments

end Papers.arxiv_2604_04588
