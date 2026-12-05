module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishakh Bhattacharya, Arijit Chakrabarty,
   Rajat Subhra Hazra, "The Generalized Friendship Paradox for Eigenvectors", arXiv:2607.19549,
   https://arxiv.org/abs/2607.19549. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_19549/README.md.
-/

public import Papers.arxiv_2607_19549.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Illustrative Examples of the Eigen-Friendship Paradox

This module formalizes Section 4 of *The Generalized Friendship Paradox
for Eigenvectors* (`arXiv:2607.19549v1`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **`d`-regular finite graphs (Section 4.1)**:
   adjacency eigenvalue `d`, constant principal eigenvector `principalEigenvector G = 1`, zero
   vertex and average eigen-friendship bias, Dirac empirical measure
   `\mu_n^E = (Measure.dirac 0).toProbabilityMeasure`, and trivial EFP significance
   `\mu_n^E([0, \infty)) = 1 > 1 / 2`.
2. **Rank-1 graphons `W(x, y) = r(x) r(y)` (Section 4.2, Eqs. (4.3)–(4.4))**:
   degree profile `K(x) = r(x) ∫ r`, positive eigenpair `\rho = ∫ r^2` and `\phi(x) = r(x) / ‖r‖_2`,
   nonnegativity of expected limiting eigen-friendship bias via Cauchy–Schwarz, the EFP
   significance condition `∫ r^2 > 2 (∫ r)^2`, and a concrete continuous non-constant quadratic
   witness `r(x) = (1 + x^2) / 2` satisfying all spectral-gap and positivity conditions with
   `\rho = 7 / 15` and orthogonal complement in `\ker T_W`.
3. **Two-block graphons (Section 4.3, Figure 1 `\label{fig:twoblockgraphon}`, Eqs. (4.5)–(4.13))**:
   two-block symmetric kernel and graphon, two-valued degree functional `(K_1, K_2)`, leading
   eigenvalue `\rho` and positive `L^2`-normalized step eigenfunction `\phi`, exact expected bias
   formula in terms of `(v - u)(K_2 - K_1)`, and nonnegativity of expected eigen-friendship bias.

## Source correspondence

- `EFP_Arxiv1.tex` (`arXiv:2607.19549v1`), Section 4:
  - Section 4.1 (`d`-regular graph): `dRegular_adjMatrix_mulVec_const`,
    `dRegular_adjSpectralRadius`, `dRegular_principalEigenvector`, `dRegular_efpBias_eq_zero`,
    `dRegular_avgEfpBias_eq_zero`, `dRegular_efpEmpiricalMeasure`, `dRegular_efpSignificance`.
  - Section 4.2 (Rank-1 graphon, Eqs. (4.3)–(4.4)): `rankOneGraphon`, `degreeFun_rankOneGraphon`,
    `rankOneGraphon_eigen_formula`, `rankOneGraphon_limitBiasFn`,
    `rankOneGraphon_expected_bias_nonneg`, `rankOneGraphon_efpSignificance_cond`,
    `concreteQuadraticRankOneGraphon`, `concreteQuadraticRankOneGraphon_spec`,
    `concreteCubicRankOne_efpSignificance`.
  - Section 4.3 (Two-block graphon, Eqs. (4.5)–(4.13)): `twoBlockKernel`, `twoBlockGraphon`,
    `twoBlockDeg₁`, `twoBlockDeg₁_def`, `twoBlockDeg₂`, `twoBlockDeg₂_def`,
    `integral_twoBlockKernel`, `twoBlockRho`, `twoBlockRho_charEq`, `twoBlockPhi`,
    `twoBlockPhi_pos`, `twoBlockPhi_l2_norm`, `twoBlock_eigensystem`, `kernelOp_twoBlockPhi`,
    `twoBlock_expected_bias_eq`, `twoBlock_sign_and_expected_bias_nonneg`,
    `twoBlockPhi_expected_bias_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal unitInterval

namespace Papers.arxiv_2607_19549

/-! ### 1. Section 4.1: `d`-Regular Finite Graphs -/

section DRegularExample

variable {V : Type*} [Fintype V]

/-- For a `d`-regular simple graph `G`, the all-ones vector `ζ = (1, …, 1)` satisfies
`A ζ = d ζ`. -/
theorem dRegular_adjMatrix_mulVec_const {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) :
    G.adjMatrix ℝ *ᵥ Function.const V (1 : ℝ) = (d : ℝ) • Function.const V (1 : ℝ) := by
  ext i
  rw [SimpleGraph.adjMatrix_mulVec_const_apply_of_regular hd, mul_one, Pi.smul_apply,
    Function.const_apply, smul_eq_mul, mul_one]

/-- The adjacency spectral radius of a connected `d`-regular finite simple graph equals `d`. -/
theorem dRegular_adjSpectralRadius {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {d : ℕ} (hd : G.IsRegularOfDegree d) :
    G.adjSpectralRadius = (d : ℝ) := by
  have : Nonempty V := hG.nonempty
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hconst_ne : Function.const V (1 : ℝ) ≠ 0 :=
    Function.ne_iff.mpr ⟨i₀, by simp⟩
  exact (hG.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
    (fun _ ↦ zero_le_one) hconst_ne (dRegular_adjMatrix_mulVec_const hd)).symm

private lemma laplacian_quadratic_form_eq_half_sum {G : SimpleGraph V} [DecidableRel G.Adj]
    (r : V → ℝ) :
    ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (r i - r j) ^ 2 =
      2 * (∑ i : V, (G.degree i : ℝ) * (r i) ^ 2 - r ⬝ᵥ (G.adjMatrix ℝ *ᵥ r)) := by
  have hexp : ∀ i j : V, G.adjMatrix ℝ i j * (r i - r j) ^ 2 =
      G.adjMatrix ℝ i j * (r i) ^ 2 - 2 * (r i * (G.adjMatrix ℝ i j * r j)) +
        G.adjMatrix ℝ j i * (r j) ^ 2 := by
    intro i j
    by_cases hij : G.Adj i j
    · simp [SimpleGraph.adjMatrix_apply, hij, hij.symm]
      ring
    · have hji : ¬ G.Adj j i := fun h ↦ hij h.symm
      simp [SimpleGraph.adjMatrix_apply, hij, hji]
  have hrow_deg : ∀ i : V, ∑ j : V, G.adjMatrix ℝ i j = (G.degree i : ℝ) := by
    intro i
    have h1 := G.adjMatrix_mulVec_const_apply (α := ℝ) (a := (1 : ℝ)) (v := i)
    simpa [Matrix.mulVec, dotProduct] using h1
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (r i) ^ 2 =
      ∑ i : V, (G.degree i : ℝ) * (r i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, hrow_deg i, mul_comm]
  have h2 : ∑ i : V, ∑ j : V, 2 * (r i * (G.adjMatrix ℝ i j * r j)) =
      2 * (r ⬝ᵥ (G.adjMatrix ℝ *ᵥ r)) := by
    simp only [dotProduct, Matrix.mulVec, ← Finset.mul_sum]
  have h3 : ∑ i : V, ∑ j : V, G.adjMatrix ℝ j i * (r j) ^ 2 =
      ∑ j : V, (G.degree j : ℝ) * (r j) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, hrow_deg j, mul_comm]
  rw [h1, h2, h3]
  ring

/-- For a connected `d`-regular finite simple graph, the normalized principal eigenvector
`principalEigenvector G` is identically `1` on every vertex. -/
theorem dRegular_principalEigenvector {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {d : ℕ} (hd : G.IsRegularOfDegree d) :
    @principalEigenvector V _ hG.nonempty G _ = Function.const V (1 : ℝ) := by
  have : Nonempty V := hG.nonempty
  let r : V → ℝ := principalEigenvector G
  have heig : G.adjMatrix ℝ *ᵥ r = (d : ℝ) • r := by
    rw [principalEigenvector_mulVec, dRegular_adjSpectralRadius hG hd]
  have hquad0 : ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (r i - r j) ^ 2 = 0 := by
    rw [laplacian_quadratic_form_eq_half_sum]
    have hdeg : ∀ i : V, (G.degree i : ℝ) * (r i) ^ 2 = (d : ℝ) * (r i) ^ 2 := fun i ↦ by
      rw [hd i]
    have hdot : r ⬝ᵥ (G.adjMatrix ℝ *ᵥ r) = (d : ℝ) * ∑ i : V, (r i) ^ 2 := by
      rw [heig, dotProduct_smul, smul_eq_mul, dotProduct]
      simp_rw [sq]
    simp_rw [hdeg, ← Finset.mul_sum, hdot, sub_self, mul_zero]
  have hadj_eq : ∀ {i j : V}, G.Adj i j → r i = r j := by
    intro i j hadj
    have hnn : ∀ a ∈ (Finset.univ : Finset V),
        0 ≤ ∑ b : V, G.adjMatrix ℝ a b * (r a - r b) ^ 2 := fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ mul_nonneg (by
        simp only [SimpleGraph.adjMatrix_apply]
        split_ifs <;> norm_num) (sq_nonneg _)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hquad0 i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ mul_nonneg (by
      simp only [SimpleGraph.adjMatrix_apply]
      split_ifs <;> norm_num) (sq_nonneg _)).mp hi j (Finset.mem_univ j)
    simp only [SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte, one_mul, sq_eq_zero_iff,
      sub_eq_zero] at hij
    exact hij
  have hconst : ∀ i j : V, r i = r j := by
    intro i j
    obtain ⟨w⟩ := hG i j
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hadj_eq hadj).trans ih
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hl2 := principalEigenvector_l2_norm G
  have hsum_sq : ∑ i : V, (r i) ^ 2 = (Fintype.card V : ℝ) * (r i₀) ^ 2 := by
    simp_rw [hconst _ i₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (Fintype.card V : ℝ)⁻¹ * ∑ i : V, (r i) ^ 2 = 1 at hl2
  rw [hsum_sq, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    one_mul] at hl2
  have hr0_pos : 0 < r i₀ := principalEigenvector_pos_of_connected hG i₀
  have hr0_one : r i₀ = 1 := by
    nlinarith [sq_nonneg (r i₀ - 1)]
  ext i
  exact (hconst i i₀).trans hr0_one

/-- In any nonempty `d`-regular finite simple graph, every vertex has zero eigen-friendship
bias with respect to `principalEigenvector G`. -/
theorem dRegular_efpBias_eq_zero [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (i : V) :
    efpBias G (principalEigenvector G) i = 0 := by
  by_cases hd0 : d = 0
  · subst hd0
    exact efpBias_of_degree_eq_zero (hd i)
  · have hnn : ∀ a b : V, 0 ≤ G.adjMatrix ℝ a b := fun a b ↦ by
      simp only [SimpleGraph.adjMatrix_apply]
      split_ifs <;> norm_num
    have hρ : G.adjSpectralRadius = (d : ℝ) :=
      Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one)
        (dRegular_adjMatrix_mulVec_const hd)
    have hdeg_ne : G.degree i ≠ 0 := by
      rw [hd i]
      exact hd0
    rw [efpBias_eq_lambda_div_degree_sub (principalEigenvector_mulVec G) hdeg_ne, hρ, hd i,
      div_self (Nat.cast_ne_zero.mpr hd0), sub_self, zero_mul]

/-- The average eigen-friendship bias of any nonempty `d`-regular finite simple graph vanishes. -/
theorem dRegular_avgEfpBias_eq_zero [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) :
    avgEfpBias G (principalEigenvector G) = 0 := by
  rw [avgEfpBias_def]
  simp_rw [dRegular_efpBias_eq_zero hd, Finset.sum_const_zero, mul_zero]

/-- The empirical eigen-friendship bias distribution of any nonempty `d`-regular finite simple
graph is the Dirac mass `(Measure.dirac 0).toProbabilityMeasure`. -/
theorem dRegular_efpEmpiricalMeasure [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) :
    efpEmpiricalMeasure G (principalEigenvector G) = (Measure.dirac 0).toProbabilityMeasure := by
  ext s
  rw [Measure.coe_toProbabilityMeasure]
  change (((Fintype.card V : ℝ≥0∞)⁻¹) •
    ∑ i : V, Measure.dirac (efpBias G (principalEigenvector G) i)) s = Measure.dirac 0 s
  simp only [smul_apply, dRegular_efpBias_eq_zero hd, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top (Fintype.card V)), one_mul]

/-- EFP significance holds trivially for any nonempty `d`-regular finite simple graph:
`\mu_n^E([0, \infty)) = 1 > 1 / 2`. -/
theorem dRegular_efpSignificance [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) :
    (efpEmpiricalMeasure G (principalEigenvector G) : Measure ℝ) (Set.Ici 0) = 1 ∧
      (1 : ℝ) / 2 <
        ((efpEmpiricalMeasure G (principalEigenvector G) : Measure ℝ) (Set.Ici 0)).toReal := by
  rw [dRegular_efpEmpiricalMeasure hd, Measure.coe_toProbabilityMeasure,
    Measure.dirac_apply' _ measurableSet_Ici]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  simp only [Set.indicator_of_mem h0, Pi.one_apply, ENNReal.toReal_one]
  norm_num

end DRegularExample

/-! ### 2. Section 4.2: Rank-1 Graphons `W(x, y) = r(x) r(y)` -/

section RankOneExample

open TauCeti.DenseGraphLimits

/-- The rank-1 graphon `W(x, y) = r(x) * r(y)` on `I = [0, 1]` generated by a measurable
`[0, 1]`-valued profile `r : I → ℝ`. -/
def rankOneGraphon (r : I → ℝ) (hr_meas : Measurable r) (hr_nonneg : ∀ x, 0 ≤ r x)
    (hr_le : ∀ x, r x ≤ 1) : Graphon I (volume : Measure I) where
  toFun x y := r x * r y
  symm' x y := mul_comm (r x) (r y)
  meas' := (hr_meas.comp measurable_fst).mul (hr_meas.comp measurable_snd)
  bdd' := ⟨1, fun x y ↦ by
    rw [abs_of_nonneg (mul_nonneg (hr_nonneg x) (hr_nonneg y))]
    nlinarith [hr_nonneg x, hr_nonneg y, hr_le x, hr_le y]⟩
  mem01' x y := ⟨mul_nonneg (hr_nonneg x) (hr_nonneg y),
    by nlinarith [hr_nonneg x, hr_nonneg y, hr_le x, hr_le y]⟩

@[simp]
theorem rankOneGraphon_apply (r : I → ℝ) (hr_meas : Measurable r) (hr_nonneg : ∀ x, 0 ≤ r x)
    (hr_le : ∀ x, r x ≤ 1) (x y : I) :
    rankOneGraphon r hr_meas hr_nonneg hr_le x y = r x * r y :=
  rfl

/-- Degree functional of a rank-1 graphon: `K(x) = r(x) * ∫_0^1 r(y) dy`. -/
theorem degreeFun_rankOneGraphon (r : I → ℝ) (hr_meas : Measurable r) (hr_nonneg : ∀ x, 0 ≤ r x)
    (hr_le : ∀ x, r x ≤ 1) (x : I) :
    degreeFun (rankOneGraphon r hr_meas hr_nonneg hr_le) x = r x * ∫ y : I, r y := by
  simp only [degreeFun_def, rankOneGraphon_apply, integral_const_mul]

/-- Characterization of any positive `L^2`-normalized eigenpair `(\rho, \phi)` of a rank-1
graphon `W(x, y) = r(x) r(y)`: `\rho = ∫_0^1 r(y)^2 dy` and `\phi(x) = r(x) / ‖r‖_2`. -/
theorem rankOneGraphon_eigen_formula {r : I → ℝ} (hr_meas : Measurable r)
    (hr_nonneg : ∀ x, 0 ≤ r x) (hr_le : ∀ x, r x ≤ 1) {ρ : ℝ} (hρ : 0 < ρ)
    {φ : I → ℝ} (hφ_pos : ∀ x, 0 < φ x) (hφ_norm : ∫ x : I, (φ x) ^ 2 = 1)
    (heig : ∀ x : I,
      ∫ y : I, rankOneGraphon r hr_meas hr_nonneg hr_le x y * φ y = ρ * φ x) :
    ρ = ∫ y : I, (r y) ^ 2 ∧
      ∀ x : I, φ x = r x / Real.sqrt (∫ y : I, (r y) ^ 2) := by
  let C : ℝ := ρ⁻¹ * ∫ y : I, r y * φ y
  have hφ_eq : ∀ x : I, φ x = C * r x := by
    intro x
    have hx := heig x
    simp only [rankOneGraphon_apply, mul_assoc, integral_const_mul] at hx
    calc φ x = ρ⁻¹ * (ρ * φ x) := by rw [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
      _ = ρ⁻¹ * (r x * ∫ y : I, r y * φ y) := by rw [hx]
      _ = C * r x := by dsimp only [C]; ring
  have hC_pos : 0 < C := by
    have h0 : 0 < φ 0 := hφ_pos 0
    rw [hφ_eq 0] at h0
    exact pos_of_mul_pos_left h0 (hr_nonneg 0)
  have hnorm_r : C ^ 2 * ∫ x : I, (r x) ^ 2 = 1 := by
    have hsq : ∀ x : I, (φ x) ^ 2 = C ^ 2 * (r x) ^ 2 := fun x ↦ by
      rw [hφ_eq x]
      ring
    calc C ^ 2 * ∫ x : I, (r x) ^ 2
        = ∫ x : I, C ^ 2 * (r x) ^ 2 := (integral_const_mul _ _).symm
      _ = ∫ x : I, (φ x) ^ 2 := by simp_rw [← hsq]
      _ = 1 := hφ_norm
  have hr2_pos : 0 < ∫ x : I, (r x) ^ 2 := by
    have hC2_pos : 0 < C ^ 2 := sq_pos_of_pos hC_pos
    nlinarith
  have hsqrt : Real.sqrt (∫ x : I, (r x) ^ 2) = C⁻¹ := by
    have hsq_eq : (Real.sqrt (∫ x : I, (r x) ^ 2)) ^ 2 = (C⁻¹) ^ 2 := by
      rw [Real.sq_sqrt hr2_pos.le, inv_pow]
      exact eq_inv_of_mul_eq_one_right hnorm_r
    nlinarith [Real.sqrt_nonneg (∫ x : I, (r x) ^ 2), inv_pos.mpr hC_pos]
  have hφ_formula : ∀ x : I, φ x = r x / Real.sqrt (∫ y : I, (r y) ^ 2) := by
    intro x
    rw [hφ_eq x, hsqrt, div_inv_eq_mul, mul_comm]
  have hρ_eq : ρ = ∫ y : I, (r y) ^ 2 := by
    have hx0 := heig 0
    simp only [rankOneGraphon_apply, mul_assoc, integral_const_mul] at hx0
    have hint0 : ∫ y : I, r y * φ y = C * ∫ y : I, (r y) ^ 2 := by
      have hpt : ∀ y : I, r y * φ y = C * (r y) ^ 2 := fun y ↦ by
        rw [hφ_eq y]
        ring
      simp_rw [hpt, integral_const_mul]
    rw [hint0, hφ_eq 0] at hx0
    have hCr0 : C * r 0 ≠ 0 := by
      rw [← hφ_eq 0]
      exact (hφ_pos 0).ne'
    have hcancel : (C * r 0) * (∫ y : I, (r y) ^ 2) = (C * r 0) * ρ := by
      linarith [show r 0 * (C * ∫ y : I, (r y) ^ 2) = (C * r 0) * (∫ y : I, (r y) ^ 2) by ring,
        show ρ * (C * r 0) = (C * r 0) * ρ by ring]
    exact (mul_left_cancel₀ hCr0 hcancel).symm
  exact ⟨hρ_eq, hφ_formula⟩

/-- Pointwise formula for the limiting eigen-friendship bias function of a rank-1 graphon. -/
theorem rankOneGraphon_limitBiasFn (r : I → ℝ) (hr_meas : Measurable r)
    (hr_nonneg : ∀ x, 0 ≤ r x) (hr_le : ∀ x, r x ≤ 1) (x : I) :
    limitBiasFn (rankOneGraphon r hr_meas hr_nonneg hr_le)
      (∫ y : I, (r y) ^ 2) (fun y ↦ r y / Real.sqrt (∫ z : I, (r z) ^ 2)) x =
      ((∫ y : I, (r y) ^ 2) / (r x * ∫ y : I, r y) - 1) *
        (r x / Real.sqrt (∫ y : I, (r y) ^ 2)) := by
  rw [limitBiasFn_def, degreeFun_rankOneGraphon]

private lemma integrable_of_measurable_bounded {f : I → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x : I, ‖f x‖ ≤ C) : Integrable f (volume : Measure I) :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

private lemma integral_pos_of_pos_on_I {f : I → ℝ} (hf : Integrable f (volume : Measure I))
    (hpos : ∀ x : I, 0 < f x) : 0 < ∫ x : I, f x := by
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ (hpos x).le) hf]
  have hsupp : Function.support f = Set.univ := Set.ext fun x ↦ by
    simp [(hpos x).ne']
  rw [hsupp]
  simp

/-- **Equation (4.3)**: For any strictly positive measurable rank-1 profile `r : I → [0, 1]`, the
expected limiting eigen-friendship bias `\mathbb{E}[\Delta_\infty]` is nonnegative by
Cauchy–Schwarz (`(∫ r)^2 ≤ ∫ r^2`). -/
theorem rankOneGraphon_expected_bias_nonneg {r : I → ℝ} (hr_meas : Measurable r)
    (hr_pos : ∀ x, 0 < r x) (hr_le : ∀ x, r x ≤ 1) :
    0 ≤ ∫ x : I, limitBiasFn (rankOneGraphon r hr_meas (fun x ↦ (hr_pos x).le) hr_le)
      (∫ y : I, (r y) ^ 2) (fun y ↦ r y / Real.sqrt (∫ z : I, (r z) ^ 2)) x := by
  let S₁ : ℝ := ∫ x : I, r x
  let S₂ : ℝ := ∫ x : I, (r x) ^ 2
  have hr_int : Integrable r (volume : Measure I) :=
    integrable_of_measurable_bounded hr_meas (C := 1) fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hr_pos x)]
      exact hr_le x
  have hr2_int : Integrable (fun x : I ↦ (r x) ^ 2) (volume : Measure I) :=
    integrable_of_measurable_bounded (hr_meas.pow_const 2) (C := 1) fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (r x), hr_pos x, hr_le x]
  have hS₁_pos : 0 < S₁ := integral_pos_of_pos_on_I hr_int hr_pos
  have hS₂_pos : 0 < S₂ := integral_pos_of_pos_on_I hr2_int fun x ↦ sq_pos_of_pos (hr_pos x)
  have hsqrt_pos : 0 < Real.sqrt S₂ := Real.sqrt_pos.mpr hS₂_pos
  have hcs : S₁ ^ 2 ≤ S₂ := by
    have hvar_nn : 0 ≤ ∫ x : I, (r x - S₁) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ x : I, (r x - S₁) ^ 2 = (r x) ^ 2 - 2 * S₁ * r x + S₁ ^ 2 := fun _ ↦ by ring
    simp_rw [hexp] at hvar_nn
    have hi1 : Integrable (fun x : I ↦ (r x) ^ 2 - 2 * S₁ * r x) (volume : Measure I) :=
      hr2_int.sub (hr_int.const_mul (2 * S₁))
    rw [integral_add hi1 (integrable_const (S₁ ^ 2)),
      integral_sub hr2_int (hr_int.const_mul (2 * S₁)), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hvar_nn
    change 0 ≤ S₂ - 2 * S₁ * S₁ + S₁ ^ 2 at hvar_nn
    linarith
  have hpt : ∀ x : I,
      limitBiasFn (rankOneGraphon r hr_meas (fun x ↦ (hr_pos x).le) hr_le)
        S₂ (fun y ↦ r y / Real.sqrt S₂) x =
      S₂ / (Real.sqrt S₂ * S₁) - (Real.sqrt S₂)⁻¹ * r x := by
    intro x
    rw [rankOneGraphon_limitBiasFn]
    change (S₂ / (r x * S₁) - 1) * (r x / Real.sqrt S₂) =
      S₂ / (Real.sqrt S₂ * S₁) - (Real.sqrt S₂)⁻¹ * r x
    have hrx : r x ≠ 0 := (hr_pos x).ne'
    have hS₁ : S₁ ≠ 0 := hS₁_pos.ne'
    have hsq : Real.sqrt S₂ ≠ 0 := hsqrt_pos.ne'
    field_simp
  have hbias_eq : (∫ x : I, limitBiasFn (rankOneGraphon r hr_meas (fun x ↦ (hr_pos x).le) hr_le)
      S₂ (fun y ↦ r y / Real.sqrt S₂) x) =
      ∫ x : I, (S₂ / (Real.sqrt S₂ * S₁) - (Real.sqrt S₂)⁻¹ * r x) :=
    integral_congr_ae (ae_of_all _ hpt)
  rw [hbias_eq, integral_sub (integrable_const _) (hr_int.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul]
  change 0 ≤ S₂ / (Real.sqrt S₂ * S₁) - (Real.sqrt S₂)⁻¹ * S₁
  have hid : S₂ / (Real.sqrt S₂ * S₁) - (Real.sqrt S₂)⁻¹ * S₁ =
      (S₂ - S₁ ^ 2) / (Real.sqrt S₂ * S₁) := by
    have hS₁ : S₁ ≠ 0 := hS₁_pos.ne'
    have hsq : Real.sqrt S₂ ≠ 0 := hsqrt_pos.ne'
    field_simp
  rw [hid]
  exact div_nonneg (sub_nonneg.mpr hcs) (mul_pos hsqrt_pos hS₁_pos).le

/-- **Equation (4.4)**: For a rank-1 graphon `W(x, y) = r(x) r(y)`, the EFP significance criterion
`∫_0^1 ∫_0^1 W(x, y) dx dy < \rho / 2` holds whenever `∫_0^1 r(x)^2 dx > 2 (∫_0^1 r(x) dx)^2`. -/
theorem rankOneGraphon_efpSignificance_cond {r : I → ℝ} (hr_meas : Measurable r)
    (hr_nonneg : ∀ x, 0 ≤ r x) (hr_le : ∀ x, r x ≤ 1)
    (hsig : 2 * (∫ x : I, r x) ^ 2 < ∫ x : I, (r x) ^ 2) :
    ∫ x : I, ∫ y : I, rankOneGraphon r hr_meas hr_nonneg hr_le x y <
      (∫ y : I, (r y) ^ 2) / 2 := by
  have hdbl : ∫ x : I, ∫ y : I, rankOneGraphon r hr_meas hr_nonneg hr_le x y =
      (∫ x : I, r x) ^ 2 := by
    simp only [rankOneGraphon_apply, integral_const_mul, integral_mul_const, sq]
  rw [hdbl]
  linarith

private lemma integral_I_coe_eq_interval (f : ℝ → ℝ) :
    ∫ x : I, f (x : ℝ) = ∫ t in (0 : ℝ)..(1 : ℝ), f t := by
  rw [unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe f,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- Concrete non-constant continuous rank-1 graphon `W(x, y) = ((1 + x^2) / 2) ((1 + y^2) / 2)`
on `I = [0, 1]`. -/
def concreteQuadraticRankOneGraphon : Graphon I (volume : Measure I) :=
  rankOneGraphon (fun x : I ↦ (1 + (x : ℝ) ^ 2) / 2)
    ((measurable_const.add (measurable_subtype_coe.pow_const 2)).div_const 2)
    (fun x ↦ by nlinarith [sq_nonneg (x : ℝ)])
    (fun x ↦ by nlinarith [x.2.1, x.2.2])

/-- **Intended-domain non-vacuity witness**: The continuous non-constant rank-1 graphon
`W(x, y) = ((1 + x^2) / 2) ((1 + y^2) / 2)` satisfies:
- joint continuity on `I × I` and non-constancy (`W 0 0 = 1 / 4 ≠ 1 = W 1 1`);
- positive degree profile `K(x) = (1 + x^2) / 3 ≥ 1 / 3 > 0`;
- simple leading eigenvalue `\rho = 7 / 15 > 0` with strictly positive normalized eigenfunction
  `\phi(x) = ((1 + x^2) / 2) / √(7 / 15)` (`‖\phi‖_2 = 1`, `T_W \phi = \rho \phi`);
- spectral gap `\gamma = 7 / 15 > 0` since every vector `w ∈ (ℝ ∙ \phi)ᗮ` satisfies `T_W w = 0`. -/
theorem concreteQuadraticRankOneGraphon_spec :
    Continuous (Function.uncurry (concreteQuadraticRankOneGraphon : I → I → ℝ)) ∧
      concreteQuadraticRankOneGraphon 0 0 ≠ concreteQuadraticRankOneGraphon 1 1 ∧
      (∀ x : I, (1 : ℝ) / 3 ≤ degreeFun concreteQuadraticRankOneGraphon x) ∧
      (∀ x : I, 0 < degreeFun concreteQuadraticRankOneGraphon x) ∧
      (∃ (φ : I → ℝ) (hφ_mem : MemLp φ 2 (volume : Measure I)),
        (∀ x : I, 0 < φ x) ∧
        (∫ x : I, (φ x) ^ 2 = 1) ∧
        graphonOp concreteQuadraticRankOneGraphon (hφ_mem.toLp φ) =
          ((7 : ℝ) / 15) • (hφ_mem.toLp φ) ∧
        ∀ w ∈ (ℝ ∙ hφ_mem.toLp φ)ᗮ, graphonOp concreteQuadraticRankOneGraphon w = 0) := by
  let r : I → ℝ := fun x ↦ (1 + (x : ℝ) ^ 2) / 2
  have hr_cont : Continuous r :=
    (continuous_const.add (continuous_subtype_val.pow 2)).div_const 2
  have hr_pos : ∀ x : I, 0 < r x := fun x ↦ by
    dsimp only [r]
    nlinarith [sq_nonneg (x : ℝ)]
  have hr_le : ∀ x : I, r x ≤ 1 := fun x ↦ by
    dsimp only [r]
    nlinarith [x.2.1, x.2.2]
  have hint_r : ∫ x : I, r x = 2 / 3 := by
    have heq : (∫ x : I, r x) = ∫ t in (0 : ℝ)..(1 : ℝ), ((1 / 2 : ℝ) + (1 / 2 : ℝ) * t ^ 2) := by
      rw [← integral_I_coe_eq_interval]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [r]
      ring
    have hi0 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [heq, intervalIntegral.integral_add hi0 hi2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hint_r2 : ∫ x : I, (r x) ^ 2 = 7 / 15 := by
    have heq : (∫ x : I, (r x) ^ 2) =
        ∫ t in (0 : ℝ)..(1 : ℝ), ((1 / 4 : ℝ) + (1 / 2 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * t ^ 4) := by
      rw [← integral_I_coe_eq_interval]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [r]
      ring
    have hi12 : IntervalIntegrable (fun t : ℝ ↦ (1 / 4 : ℝ) + (1 / 2 : ℝ) * t ^ 2) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hi0 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 4 : ℝ)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hi4 : IntervalIntegrable (fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ 4) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [heq, intervalIntegral.integral_add hi12 hi4, intervalIntegral.integral_add hi0 hi2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    norm_num
  have hdeg : ∀ x : I, degreeFun concreteQuadraticRankOneGraphon x = (1 + (x : ℝ) ^ 2) / 3 := by
    intro x
    rw [concreteQuadraticRankOneGraphon, degreeFun_rankOneGraphon, hint_r]
    change ((1 + (x : ℝ) ^ 2) / 2) * (2 / 3) = (1 + (x : ℝ) ^ 2) / 3
    ring
  refine ⟨(hr_cont.comp continuous_fst).mul (hr_cont.comp continuous_snd), ?_, ?_, ?_, ?_⟩
  · simp [concreteQuadraticRankOneGraphon, rankOneGraphon_apply]
    norm_num
  · intro x
    rw [hdeg x]
    nlinarith [sq_nonneg (x : ℝ)]
  · intro x
    rw [hdeg x]
    nlinarith [sq_nonneg (x : ℝ)]
  · let c : ℝ := Real.sqrt ((7 : ℝ) / 15)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
    let φ : I → ℝ := fun x ↦ r x / c
    have hφ_mem : MemLp φ 2 (volume : Measure I) :=
      MemLp.of_bound ((hr_cont.div_const c).measurable.aestronglyMeasurable) (1 / c)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (div_pos (hr_pos x) hc_pos)]
          exact div_le_div_of_nonneg_right (hr_le x) hc_pos.le)
    refine ⟨φ, hφ_mem, fun x ↦ div_pos (hr_pos x) hc_pos, ?_, ?_, ?_⟩
    · have hsq : ∀ x : I, (φ x) ^ 2 = ((7 : ℝ) / 15)⁻¹ * (r x) ^ 2 := fun x ↦ by
        dsimp only [φ, c]
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        ring
      simp_rw [hsq, integral_const_mul, hint_r2]
      norm_num
    · refine Lp.ext ?_
      filter_upwards [coeFn_graphonOp concreteQuadraticRankOneGraphon (hφ_mem.toLp φ),
        Lp.coeFn_smul ((7 : ℝ) / 15) (hφ_mem.toLp φ), hφ_mem.coeFn_toLp] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
      have hint_eq : ∫ y : I, concreteQuadraticRankOneGraphon x y * (hφ_mem.toLp φ) y =
          ∫ y : I, (r x / c) * (r y) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hφ_mem.coeFn_toLp] with y hy
        rw [hy]
        simp only [concreteQuadraticRankOneGraphon, rankOneGraphon_apply]
        dsimp only [φ]
        ring
      rw [hint_eq, integral_const_mul, hint_r2]
      dsimp only [φ]
      ring
    · intro w hw
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
      rw [L2.inner_def] at hw
      have hinner_eq : ∫ y : I, inner ℝ ((hφ_mem.toLp φ) y) (w y) =
          c⁻¹ * ∫ y : I, r y * w y := by
        have hcongr : ∫ y : I, inner ℝ ((hφ_mem.toLp φ) y) (w y) =
            ∫ y : I, c⁻¹ * (r y * w y) := by
          refine integral_congr_ae ?_
          filter_upwards [hφ_mem.coeFn_toLp] with y hy
          rw [RCLike.inner_apply, conj_trivial, hy]
          dsimp only [φ]
          ring
        rw [hcongr, integral_const_mul]
      rw [hinner_eq, mul_eq_zero, inv_eq_zero] at hw
      have hrw0 : ∫ y : I, r y * w y = 0 := hw.resolve_left hc_pos.ne'
      refine Lp.ext ?_
      filter_upwards [coeFn_graphonOp concreteQuadraticRankOneGraphon w,
        Lp.coeFn_zero ℝ 2 (volume : Measure I)] with x h1 h2
      rw [h1, h2, Pi.zero_apply]
      have hprod : (fun y : I ↦ concreteQuadraticRankOneGraphon x y * w y) =
          fun y : I ↦ r x * (r y * w y) := by
        ext y
        simp only [concreteQuadraticRankOneGraphon, rankOneGraphon_apply]
        dsimp only [r]
        ring
      rw [hprod, integral_const_mul, hrw0, mul_zero]

/-- Concrete rank-1 example `r(x) = x ^ 3` satisfying the EFP significance inequality (4.4):
`∫_0^1 r(x)^2 dx = 1 / 7 > 1 / 8 = 2 (∫_0^1 r(x) dx)^2`. -/
theorem concreteCubicRankOne_efpSignificance :
    let r : I → ℝ := fun x ↦ (x : ℝ) ^ 3
    have hr_meas : Measurable r := measurable_subtype_coe.pow_const 3
    have hr_nn : ∀ x, 0 ≤ r x := fun x ↦ pow_nonneg x.2.1 3
    have hr_le : ∀ x, r x ≤ 1 := fun x ↦ pow_le_one₀ x.2.1 x.2.2
    ∫ x : I, ∫ y : I, rankOneGraphon r hr_meas hr_nn hr_le x y <
      (∫ y : I, (r y) ^ 2) / 2 := by
  intro r hr_meas hr_nn hr_le
  refine rankOneGraphon_efpSignificance_cond hr_meas hr_nn hr_le ?_
  have hr1 : ∫ x : I, r x = 1 / 4 := by
    rw [integral_I_coe_eq_interval (fun t : ℝ ↦ t ^ 3), integral_pow]
    norm_num
  have hr2 : ∫ x : I, (r x) ^ 2 = 1 / 7 := by
    have heq : (∫ x : I, (r x) ^ 2) = ∫ t in (0 : ℝ)..(1 : ℝ), t ^ 6 := by
      rw [← integral_I_coe_eq_interval (fun t : ℝ ↦ t ^ 6)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [r]
      ring
    rw [heq, integral_pow]
    norm_num
  rw [hr1, hr2]
  norm_num

end RankOneExample

/-! ### 3. Section 4.3: Two-Block Graphons -/

section TwoBlockExample

open TauCeti.DenseGraphLimits

/-- The two-block symmetric kernel `W` (Eq. (4.5), Figure 1 `\label{fig:twoblockgraphon}`):
`P₁₁` on `[0, α] × [0, α]`, `P₂₂` on `(α, 1] × (α, 1]`, and `P₁₂` on the off-diagonal
blocks. -/
def twoBlockKernel (α P₁₁ P₁₂ P₂₂ : ℝ) (hP₁₁ : 0 ≤ P₁₁) (hP₁₂ : 0 ≤ P₁₂)
    (hP₂₂ : 0 ≤ P₂₂) : SymmKernel I (volume : Measure I) where
  toFun x y :=
    if (x : ℝ) ≤ α then
      if (y : ℝ) ≤ α then P₁₁ else P₁₂
    else
      if (y : ℝ) ≤ α then P₁₂ else P₂₂
  symm' x y := by
    by_cases hx : (x : ℝ) ≤ α <;> by_cases hy : (y : ℝ) ≤ α <;> simp [hx, hy]
  meas' := by
    have h1 : MeasurableSet {p : I × I | (p.1 : ℝ) ≤ α} :=
      measurableSet_Iic.preimage (measurable_subtype_coe.comp measurable_fst)
    have h2 : MeasurableSet {p : I × I | (p.2 : ℝ) ≤ α} :=
      measurableSet_Iic.preimage (measurable_subtype_coe.comp measurable_snd)
    exact Measurable.ite h1
      (Measurable.ite h2 measurable_const measurable_const)
      (Measurable.ite h2 measurable_const measurable_const)
  bdd' := ⟨max P₁₁ (max P₁₂ P₂₂), fun x y ↦ by
    by_cases hx : (x : ℝ) ≤ α <;> by_cases hy : (y : ℝ) ≤ α <;>
      simp only [hx, hy, ↓reduceIte]
    · rw [abs_of_nonneg hP₁₁]
      exact le_max_left _ _
    · rw [abs_of_nonneg hP₁₂]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [abs_of_nonneg hP₁₂]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [abs_of_nonneg hP₂₂]
      exact (le_max_right _ _).trans (le_max_right _ _)⟩

@[simp]
theorem twoBlockKernel_apply (α P₁₁ P₁₂ P₂₂ : ℝ) (hP₁₁ : 0 ≤ P₁₁) (hP₁₂ : 0 ≤ P₁₂)
    (hP₂₂ : 0 ≤ P₂₂) (x y : I) :
    twoBlockKernel α P₁₁ P₁₂ P₂₂ hP₁₁ hP₁₂ hP₂₂ x y =
      if (x : ℝ) ≤ α then
        if (y : ℝ) ≤ α then P₁₁ else P₁₂
      else
        if (y : ℝ) ≤ α then P₁₂ else P₂₂ :=
  rfl

/-- The two-block graphon `Graphon I volume` when `P₁₁, P₁₂, P₂₂ ∈ [0, 1]`. -/
def twoBlockGraphon (α P₁₁ P₁₂ P₂₂ : ℝ) (hP₁₁ : 0 ≤ P₁₁) (hP₁₁_le : P₁₁ ≤ 1)
    (hP₁₂ : 0 ≤ P₁₂) (hP₁₂_le : P₁₂ ≤ 1) (hP₂₂ : 0 ≤ P₂₂) (hP₂₂_le : P₂₂ ≤ 1) :
    Graphon I (volume : Measure I) where
  toSymmKernel := twoBlockKernel α P₁₁ P₁₂ P₂₂ hP₁₁ hP₁₂ hP₂₂
  mem01' x y := by
    by_cases hx : (x : ℝ) ≤ α <;> by_cases hy : (y : ℝ) ≤ α <;>
      simp [twoBlockKernel, hx, hy, hP₁₁, hP₁₁_le, hP₁₂, hP₁₂_le, hP₂₂, hP₂₂_le]

@[simp]
theorem twoBlockGraphon_apply (α P₁₁ P₁₂ P₂₂ : ℝ) (hP₁₁ : 0 ≤ P₁₁) (hP₁₁_le : P₁₁ ≤ 1)
    (hP₁₂ : 0 ≤ P₁₂) (hP₁₂_le : P₁₂ ≤ 1) (hP₂₂ : 0 ≤ P₂₂) (hP₂₂_le : P₂₂ ≤ 1) (x y : I) :
    twoBlockGraphon α P₁₁ P₁₂ P₂₂ hP₁₁ hP₁₁_le hP₁₂ hP₁₂_le hP₂₂ hP₂₂_le x y =
      twoBlockKernel α P₁₁ P₁₂ P₂₂ hP₁₁ hP₁₂ hP₂₂ x y :=
  rfl

/-- Block-1 degree `K₁ = P₁₁ α + P₁₂ (1 - α)` (Eq. (4.6)). -/
def twoBlockDeg₁ (α P₁₁ P₁₂ : ℝ) : ℝ :=
  P₁₁ * α + P₁₂ * (1 - α)

theorem twoBlockDeg₁_def (α P₁₁ P₁₂ : ℝ) :
    twoBlockDeg₁ α P₁₁ P₁₂ = P₁₁ * α + P₁₂ * (1 - α) :=
  rfl

/-- Block-2 degree `K₂ = P₁₂ α + P₂₂ (1 - α)` (Eq. (4.6)). -/
def twoBlockDeg₂ (α P₁₂ P₂₂ : ℝ) : ℝ :=
  P₁₂ * α + P₂₂ * (1 - α)

theorem twoBlockDeg₂_def (α P₁₂ P₂₂ : ℝ) :
    twoBlockDeg₂ α P₁₂ P₂₂ = P₁₂ * α + P₂₂ * (1 - α) :=
  rfl

private lemma integral_twoBlock_step {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (c₁ c₂ : ℝ) :
    ∫ y : I, (if (y : ℝ) ≤ α then c₁ else c₂) = c₁ * α + c₂ * (1 - α) := by
  let a : I := ⟨α, hα0.le, hα1.le⟩
  have hsplit : ∀ y : I,
      (if (y : ℝ) ≤ α then c₁ else c₂) =
        (Set.Iic a).indicator (fun _ ↦ c₁) y + (Set.Ioi a).indicator (fun _ ↦ c₂) y := by
    intro y
    by_cases hy : (y : ℝ) ≤ α
    · have hy1 : y ∈ Set.Iic a := hy
      have hy2 : y ∉ Set.Ioi a := not_lt.mpr hy
      simp [hy, hy1, hy2]
    · have hy1 : y ∉ Set.Iic a := hy
      have hy2 : y ∈ Set.Ioi a := lt_of_not_ge hy
      simp [hy, hy1, hy2]
  simp_rw [hsplit]
  have hi1 : Integrable ((Set.Iic a).indicator (fun _ ↦ c₁)) (volume : Measure I) :=
    (integrable_const c₁).indicator measurableSet_Iic
  have hi2 : Integrable ((Set.Ioi a).indicator (fun _ ↦ c₂)) (volume : Measure I) :=
    (integrable_const c₂).indicator measurableSet_Ioi
  rw [integral_add hi1 hi2, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi, setIntegral_const, setIntegral_const, smul_eq_mul,
    smul_eq_mul, measureReal_def, measureReal_def, unitInterval.volume_Iic a,
    unitInterval.volume_Ioi a, ENNReal.toReal_ofReal hα0.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hα1.le)]
  ring

/-- **Equation (4.6)**: The degree functional `K(x) = ∫_0^1 W(x, y) dy` of the two-block kernel
takes value `K₁` on `[0, α]` and `K₂` on `(α, 1]`. -/
theorem integral_twoBlockKernel {α P₁₁ P₁₂ P₂₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hP₁₁ : 0 ≤ P₁₁) (hP₁₂ : 0 ≤ P₁₂) (hP₂₂ : 0 ≤ P₂₂) (x : I) :
    ∫ y : I, twoBlockKernel α P₁₁ P₁₂ P₂₂ hP₁₁ hP₁₂ hP₂₂ x y =
      if (x : ℝ) ≤ α then twoBlockDeg₁ α P₁₁ P₁₂ else twoBlockDeg₂ α P₁₂ P₂₂ := by
  by_cases hx : (x : ℝ) ≤ α
  · simp only [twoBlockKernel_apply, hx, ↓reduceIte, integral_twoBlock_step hα0 hα1,
      twoBlockDeg₁_def]
  · simp only [twoBlockKernel_apply, hx, ↓reduceIte, integral_twoBlock_step hα0 hα1,
      twoBlockDeg₂_def]

/-- Leading eigenvalue `\rho` of the two-block integral operator (Eq. (4.9)). -/
def twoBlockRho (α P₁₁ P₁₂ P₂₂ : ℝ) : ℝ :=
  (α * P₁₁ + (1 - α) * P₂₂ +
    Real.sqrt ((α * P₁₁ - (1 - α) * P₂₂) ^ 2 + 4 * α * (1 - α) * P₁₂ ^ 2)) / 2

theorem twoBlockRho_def (α P₁₁ P₁₂ P₂₂ : ℝ) :
    twoBlockRho α P₁₁ P₁₂ P₂₂ =
      (α * P₁₁ + (1 - α) * P₂₂ +
        Real.sqrt ((α * P₁₁ - (1 - α) * P₂₂) ^ 2 + 4 * α * (1 - α) * P₁₂ ^ 2)) / 2 :=
  rfl

private lemma abs_sub_lt_sqrt_discriminant {α P₁₁ P₁₂ P₂₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hP₁₂ : 0 < P₁₂) :
    |α * P₁₁ - (1 - α) * P₂₂| <
      Real.sqrt ((α * P₁₁ - (1 - α) * P₂₂) ^ 2 + 4 * α * (1 - α) * P₁₂ ^ 2) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hdisc_gt : (α * P₁₁ - (1 - α) * P₂₂) ^ 2 <
      (α * P₁₁ - (1 - α) * P₂₂) ^ 2 + 4 * α * (1 - α) * P₁₂ ^ 2 := by
    have hpos : 0 < 4 * α * (1 - α) * P₁₂ ^ 2 := by positivity
    linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc_gt

/-- `twoBlockRho` strictly dominates the diagonal block weights `α * P₁₁` and `(1 - α) * P₂₂`,
and is strictly positive. -/
theorem twoBlockRho_bounds {α P₁₁ P₁₂ P₂₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hP₁₁ : 0 ≤ P₁₁) (hP₁₂ : 0 < P₁₂) :
    α * P₁₁ < twoBlockRho α P₁₁ P₁₂ P₂₂ ∧
      (1 - α) * P₂₂ < twoBlockRho α P₁₁ P₁₂ P₂₂ ∧
      0 < twoBlockRho α P₁₁ P₁₂ P₂₂ := by
  have habs := abs_sub_lt_sqrt_discriminant (P₁₁ := P₁₁) (P₂₂ := P₂₂) hα0 hα1 hP₁₂
  have h1 : α * P₁₁ - (1 - α) * P₂₂ <
      Real.sqrt ((α * P₁₁ - (1 - α) * P₂₂) ^ 2 + 4 * α * (1 - α) * P₁₂ ^ 2) :=
    (le_abs_self _).trans_lt habs
  have h2 : (1 - α) * P₂₂ - α * P₁₁ <
      Real.sqrt ((α * P₁₁ - (1 - α) * P₂₂) ^ 2 + 4 * α * (1 - α) * P₁₂ ^ 2) := by
    have := neg_le_abs (α * P₁₁ - (1 - α) * P₂₂)
    linarith
  have hleft : α * P₁₁ < twoBlockRho α P₁₁ P₁₂ P₂₂ := by
    rw [twoBlockRho_def]
    linarith
  have hright : (1 - α) * P₂₂ < twoBlockRho α P₁₁ P₁₂ P₂₂ := by
    rw [twoBlockRho_def]
    linarith
  have hpos : 0 < twoBlockRho α P₁₁ P₁₂ P₂₂ := by
    have hnn : 0 ≤ α * P₁₁ := mul_nonneg hα0.le hP₁₁
    linarith
  exact ⟨hleft, hright, hpos⟩

/-- **Characteristic equation**: `twoBlockRho` solves
`(\rho - \alpha P_{11})(\rho - (1 - \alpha) P_{22}) = \alpha (1 - \alpha) P_{12}^2`. -/
theorem twoBlockRho_charEq {α P₁₁ P₁₂ P₂₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (twoBlockRho α P₁₁ P₁₂ P₂₂ - α * P₁₁) *
      (twoBlockRho α P₁₁ P₁₂ P₂₂ - (1 - α) * P₂₂) =
      α * (1 - α) * P₁₂ ^ 2 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hdisc_nn : 0 ≤ (α * P₁₁ - (1 - α) * P₂₂) ^ 2 + 4 * α * (1 - α) * P₁₂ ^ 2 := by
    positivity
  rw [twoBlockRho_def]
  have hprod : ((α * P₁₁ + (1 - α) * P₂₂ +
      Real.sqrt ((α * P₁₁ - (1 - α) * P₂₂) ^ 2 + 4 * α * (1 - α) * P₁₂ ^ 2)) / 2 - α * P₁₁) *
      ((α * P₁₁ + (1 - α) * P₂₂ +
      Real.sqrt ((α * P₁₁ - (1 - α) * P₂₂) ^ 2 + 4 * α * (1 - α) * P₁₂ ^ 2)) / 2 -
      (1 - α) * P₂₂) =
      ((Real.sqrt ((α * P₁₁ - (1 - α) * P₂₂) ^ 2 + 4 * α * (1 - α) * P₁₂ ^ 2)) ^ 2 -
        (α * P₁₁ - (1 - α) * P₂₂) ^ 2) / 4 := by
    ring
  rw [hprod, Real.sq_sqrt hdisc_nn]
  ring

/-- Ratio `v / u = (\rho - \alpha P_{11}) / ((1 - \alpha) P_{12})` in Eq. (4.10). -/
def twoBlockRatio (α P₁₁ P₁₂ P₂₂ : ℝ) : ℝ :=
  (twoBlockRho α P₁₁ P₁₂ P₂₂ - α * P₁₁) / ((1 - α) * P₁₂)

theorem twoBlockRatio_def (α P₁₁ P₁₂ P₂₂ : ℝ) :
    twoBlockRatio α P₁₁ P₁₂ P₂₂ =
      (twoBlockRho α P₁₁ P₁₂ P₂₂ - α * P₁₁) / ((1 - α) * P₁₂) :=
  rfl

/-- `L^2`-normalization constant `u` on `[0, α]` in Eq. (4.10). -/
def twoBlockNormConst (α P₁₁ P₁₂ P₂₂ : ℝ) : ℝ :=
  (Real.sqrt (α + (1 - α) * (twoBlockRatio α P₁₁ P₁₂ P₂₂) ^ 2))⁻¹

theorem twoBlockNormConst_def (α P₁₁ P₁₂ P₂₂ : ℝ) :
    twoBlockNormConst α P₁₁ P₁₂ P₂₂ =
      (Real.sqrt (α + (1 - α) * (twoBlockRatio α P₁₁ P₁₂ P₂₂) ^ 2))⁻¹ :=
  rfl

/-- Leading normalized step eigenfunction `\phi(x)` of the two-block kernel (Eq. (4.10)). -/
def twoBlockPhi (α P₁₁ P₁₂ P₂₂ : ℝ) (x : I) : ℝ :=
  twoBlockNormConst α P₁₁ P₁₂ P₂₂ *
    if (x : ℝ) ≤ α then 1 else twoBlockRatio α P₁₁ P₁₂ P₂₂

theorem twoBlockPhi_def (α P₁₁ P₁₂ P₂₂ : ℝ) (x : I) :
    twoBlockPhi α P₁₁ P₁₂ P₂₂ x =
      twoBlockNormConst α P₁₁ P₁₂ P₂₂ *
        if (x : ℝ) ≤ α then 1 else twoBlockRatio α P₁₁ P₁₂ P₂₂ :=
  rfl

/-- Strict positivity of `twoBlockRatio`, `twoBlockNormConst`, and `twoBlockPhi`. -/
theorem twoBlockPhi_pos {α P₁₁ P₁₂ P₂₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hP₁₁ : 0 ≤ P₁₁) (hP₁₂ : 0 < P₁₂) :
    0 < twoBlockRatio α P₁₁ P₁₂ P₂₂ ∧
      0 < twoBlockNormConst α P₁₁ P₁₂ P₂₂ ∧
      ∀ x : I, 0 < twoBlockPhi α P₁₁ P₁₂ P₂₂ x := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hρ_gt := (twoBlockRho_bounds (P₂₂ := P₂₂) hα0 hα1 hP₁₁ hP₁₂).1
  have hratio : 0 < twoBlockRatio α P₁₁ P₁₂ P₂₂ :=
    div_pos (sub_pos.mpr hρ_gt) (mul_pos h1α hP₁₂)
  have hrad : 0 < α + (1 - α) * (twoBlockRatio α P₁₁ P₁₂ P₂₂) ^ 2 := by positivity
  have hnorm : 0 < twoBlockNormConst α P₁₁ P₁₂ P₂₂ :=
    inv_pos.mpr (Real.sqrt_pos.mpr hrad)
  refine ⟨hratio, hnorm, fun x ↦ ?_⟩
  rw [twoBlockPhi_def]
  by_cases hx : (x : ℝ) ≤ α <;> simp only [hx, ↓reduceIte]
  · linarith
  · exact mul_pos hnorm hratio

/-- Unit `L^2` norm `∫_0^1 \phi(x)^2 dx = 1` of `twoBlockPhi` (Eq. (4.10)). -/
theorem twoBlockPhi_l2_norm {α P₁₁ P₁₂ P₂₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ x : I, (twoBlockPhi α P₁₁ P₁₂ P₂₂ x) ^ 2 = 1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hrad : 0 < α + (1 - α) * (twoBlockRatio α P₁₁ P₁₂ P₂₂) ^ 2 := by positivity
  have hpt : ∀ x : I, (twoBlockPhi α P₁₁ P₁₂ P₂₂ x) ^ 2 =
      (twoBlockNormConst α P₁₁ P₁₂ P₂₂) ^ 2 *
        if (x : ℝ) ≤ α then 1 else (twoBlockRatio α P₁₁ P₁₂ P₂₂) ^ 2 := by
    intro x
    rw [twoBlockPhi_def]
    by_cases hx : (x : ℝ) ≤ α <;> simp [hx, mul_pow]
  simp_rw [hpt, integral_const_mul, integral_twoBlock_step hα0 hα1]
  rw [twoBlockNormConst_def, inv_pow, Real.sq_sqrt hrad.le]
  have hid : 1 * α + (twoBlockRatio α P₁₁ P₁₂ P₂₂) ^ 2 * (1 - α) =
      α + (1 - α) * (twoBlockRatio α P₁₁ P₁₂ P₂₂) ^ 2 := by ring
  rw [hid, inv_mul_cancel₀ hrad.ne']

/-- **Equations (4.7)–(4.8)**: The block heights `u = twoBlockNormConst` and
`v = twoBlockNormConst * twoBlockRatio` satisfy the two-block eigenvalue system. -/
theorem twoBlock_eigensystem {α P₁₁ P₁₂ P₂₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hP₁₂ : 0 < P₁₂) :
    let u := twoBlockNormConst α P₁₁ P₁₂ P₂₂
    let v := twoBlockNormConst α P₁₁ P₁₂ P₂₂ * twoBlockRatio α P₁₁ P₁₂ P₂₂
    let ρ := twoBlockRho α P₁₁ P₁₂ P₂₂
    α * P₁₁ * u + P₁₂ * (1 - α) * v = ρ * u ∧
      α * P₁₂ * u + P₂₂ * (1 - α) * v = ρ * v := by
  intro u v ρ
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hden : (1 - α) * P₁₂ ≠ 0 := (mul_pos h1α hP₁₂).ne'
  have hv_rel : P₁₂ * (1 - α) * v = u * (ρ - α * P₁₁) := by
    dsimp only [v, u, ρ]
    rw [twoBlockRatio_def]
    field_simp
  refine ⟨by linear_combination hv_rel, ?_⟩
  have hchar := twoBlockRho_charEq (P₁₁ := P₁₁) (P₁₂ := P₁₂) (P₂₂ := P₂₂) hα0 hα1
  change (ρ - α * P₁₁) * (ρ - (1 - α) * P₂₂) = α * (1 - α) * P₁₂ ^ 2 at hchar
  have hv_char : P₁₂ * (1 - α) * ((ρ - (1 - α) * P₂₂) * v) =
      P₁₂ * (1 - α) * (α * P₁₂ * u) := by
    calc P₁₂ * (1 - α) * ((ρ - (1 - α) * P₂₂) * v)
        = (ρ - (1 - α) * P₂₂) * (P₁₂ * (1 - α) * v) := by ring
      _ = (ρ - (1 - α) * P₂₂) * (u * (ρ - α * P₁₁)) := by rw [hv_rel]
      _ = u * ((ρ - α * P₁₁) * (ρ - (1 - α) * P₂₂)) := by ring
      _ = u * (α * (1 - α) * P₁₂ ^ 2) := by rw [hchar]
      _ = P₁₂ * (1 - α) * (α * P₁₂ * u) := by ring
  have hcancel : (ρ - (1 - α) * P₂₂) * v = α * P₁₂ * u :=
    mul_left_cancel₀ (mul_pos hP₁₂ h1α).ne' hv_char
  linear_combination -hcancel

/-- `twoBlockPhi` is an exact eigenfunction of `twoBlockKernel` and `kernelOp` with eigenvalue
`twoBlockRho`. -/
theorem kernelOp_twoBlockPhi {α P₁₁ P₁₂ P₂₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hP₁₁ : 0 ≤ P₁₁) (hP₁₂ : 0 < P₁₂) (hP₂₂ : 0 ≤ P₂₂) :
    (∀ x : I,
      ∫ y : I, twoBlockKernel α P₁₁ P₁₂ P₂₂ hP₁₁ hP₁₂.le hP₂₂ x y *
        twoBlockPhi α P₁₁ P₁₂ P₂₂ y =
        twoBlockRho α P₁₁ P₁₂ P₂₂ * twoBlockPhi α P₁₁ P₁₂ P₂₂ x) ∧
      ∃ hφ_mem : MemLp (twoBlockPhi α P₁₁ P₁₂ P₂₂) 2 (volume : Measure I),
        kernelOp (twoBlockKernel α P₁₁ P₁₂ P₂₂ hP₁₁ hP₁₂.le hP₂₂)
          (hφ_mem.toLp (twoBlockPhi α P₁₁ P₁₂ P₂₂)) =
          (twoBlockRho α P₁₁ P₁₂ P₂₂) • (hφ_mem.toLp (twoBlockPhi α P₁₁ P₁₂ P₂₂)) := by
  obtain ⟨heq1, heq2⟩ := twoBlock_eigensystem (P₁₁ := P₁₁) (P₂₂ := P₂₂) hα0 hα1 hP₁₂
  have hpt : ∀ x : I,
      ∫ y : I, twoBlockKernel α P₁₁ P₁₂ P₂₂ hP₁₁ hP₁₂.le hP₂₂ x y *
        twoBlockPhi α P₁₁ P₁₂ P₂₂ y =
        twoBlockRho α P₁₁ P₁₂ P₂₂ * twoBlockPhi α P₁₁ P₁₂ P₂₂ x := by
    intro x
    by_cases hx : (x : ℝ) ≤ α
    · have hint : (fun y : I ↦ twoBlockKernel α P₁₁ P₁₂ P₂₂ hP₁₁ hP₁₂.le hP₂₂ x y *
          twoBlockPhi α P₁₁ P₁₂ P₂₂ y) =
          fun y : I ↦ if (y : ℝ) ≤ α then P₁₁ * twoBlockNormConst α P₁₁ P₁₂ P₂₂
            else P₁₂ * (twoBlockNormConst α P₁₁ P₁₂ P₂₂ * twoBlockRatio α P₁₁ P₁₂ P₂₂) := by
        ext y
        by_cases hy : (y : ℝ) ≤ α <;> simp [twoBlockKernel_apply, twoBlockPhi_def, hx, hy]
      rw [hint, integral_twoBlock_step hα0 hα1, twoBlockPhi_def]
      simp only [hx, ↓reduceIte]
      linear_combination heq1
    · have hint : (fun y : I ↦ twoBlockKernel α P₁₁ P₁₂ P₂₂ hP₁₁ hP₁₂.le hP₂₂ x y *
          twoBlockPhi α P₁₁ P₁₂ P₂₂ y) =
          fun y : I ↦ if (y : ℝ) ≤ α then P₁₂ * twoBlockNormConst α P₁₁ P₁₂ P₂₂
            else P₂₂ * (twoBlockNormConst α P₁₁ P₁₂ P₂₂ * twoBlockRatio α P₁₁ P₁₂ P₂₂) := by
        ext y
        by_cases hy : (y : ℝ) ≤ α <;> simp [twoBlockKernel_apply, twoBlockPhi_def, hx, hy]
      rw [hint, integral_twoBlock_step hα0 hα1, twoBlockPhi_def]
      simp only [hx, ↓reduceIte]
      linear_combination heq2
  refine ⟨hpt, ?_⟩
  let B : ℝ := twoBlockNormConst α P₁₁ P₁₂ P₂₂ * max 1 (twoBlockRatio α P₁₁ P₁₂ P₂₂)
  obtain ⟨hratio, hnorm, hpos⟩ := twoBlockPhi_pos (P₂₂ := P₂₂) hα0 hα1 hP₁₁ hP₁₂
  have hmeas_step : Measurable (fun x : I ↦ if (x : ℝ) ≤ α then (1 : ℝ)
      else twoBlockRatio α P₁₁ P₁₂ P₂₂) :=
    Measurable.ite (measurableSet_Iic.preimage measurable_subtype_coe)
      measurable_const measurable_const
  have hφ_mem : MemLp (twoBlockPhi α P₁₁ P₁₂ P₂₂) 2 (volume : Measure I) :=
    MemLp.of_bound (measurable_const.mul hmeas_step).aestronglyMeasurable B
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hpos x), twoBlockPhi_def]
        by_cases hx : (x : ℝ) ≤ α <;> simp only [hx, ↓reduceIte]
        · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hnorm.le
        · exact mul_le_mul_of_nonneg_left (le_max_right _ _) hnorm.le)
  refine ⟨hφ_mem, Lp.ext ?_⟩
  filter_upwards [coeFn_kernelOp (twoBlockKernel α P₁₁ P₁₂ P₂₂ hP₁₁ hP₁₂.le hP₂₂)
    (hφ_mem.toLp (twoBlockPhi α P₁₁ P₁₂ P₂₂)),
    Lp.coeFn_smul (twoBlockRho α P₁₁ P₁₂ P₂₂) (hφ_mem.toLp (twoBlockPhi α P₁₁ P₁₂ P₂₂)),
    hφ_mem.coeFn_toLp] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
  have hint_eq : ∫ y : I, twoBlockKernel α P₁₁ P₁₂ P₂₂ hP₁₁ hP₁₂.le hP₂₂ x y *
      (hφ_mem.toLp (twoBlockPhi α P₁₁ P₁₂ P₂₂)) y =
      ∫ y : I, twoBlockKernel α P₁₁ P₁₂ P₂₂ hP₁₁ hP₁₂.le hP₂₂ x y *
        twoBlockPhi α P₁₁ P₁₂ P₂₂ y := by
    refine integral_congr_ae ?_
    filter_upwards [hφ_mem.coeFn_toLp] with y hy
    rw [hy]
  rw [hint_eq, hpt x]

/-- **Equations (4.11)–(4.12)**: For any two-block step eigenfunction `\phi(x) = u` on `[0, α]`
and `v` on `(α, 1]` satisfying Eqs. (4.7)–(4.8), the expected limiting eigen-friendship bias
equals `\alpha (1 - \alpha) P_{12} (v - u) (K_2 - K_1) / (K_1 K_2)`. -/
theorem twoBlock_expected_bias_eq {α P₁₁ P₁₂ P₂₂ u v ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hP₁₁ : 0 ≤ P₁₁) (hP₁₂ : 0 < P₁₂) (hP₂₂ : 0 ≤ P₂₂)
    (heq1 : α * P₁₁ * u + P₁₂ * (1 - α) * v = ρ * u)
    (heq2 : α * P₁₂ * u + P₂₂ * (1 - α) * v = ρ * v) :
    ∫ x : I,
        ((ρ / (if (x : ℝ) ≤ α then twoBlockDeg₁ α P₁₁ P₁₂ else twoBlockDeg₂ α P₁₂ P₂₂) - 1) *
          (if (x : ℝ) ≤ α then u else v)) =
      α * (1 - α) * P₁₂ * (v - u) *
        ((twoBlockDeg₂ α P₁₂ P₂₂ - twoBlockDeg₁ α P₁₁ P₁₂) /
          (twoBlockDeg₁ α P₁₁ P₁₂ * twoBlockDeg₂ α P₁₂ P₂₂)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hK₁ : 0 < twoBlockDeg₁ α P₁₁ P₁₂ := by
    rw [twoBlockDeg₁_def]
    positivity
  have hK₂ : 0 < twoBlockDeg₂ α P₁₂ P₂₂ := by
    rw [twoBlockDeg₂_def]
    positivity
  have hstep : (fun x : I ↦
      (ρ / (if (x : ℝ) ≤ α then twoBlockDeg₁ α P₁₁ P₁₂ else twoBlockDeg₂ α P₁₂ P₂₂) - 1) *
        (if (x : ℝ) ≤ α then u else v)) =
      fun x : I ↦ if (x : ℝ) ≤ α then (ρ / twoBlockDeg₁ α P₁₁ P₁₂ - 1) * u
        else (ρ / twoBlockDeg₂ α P₁₂ P₂₂ - 1) * v := by
    ext x
    by_cases hx : (x : ℝ) ≤ α <;> simp [hx]
  rw [hstep, integral_twoBlock_step hα0 hα1]
  have hnum1 : ρ * u - twoBlockDeg₁ α P₁₁ P₁₂ * u = (1 - α) * P₁₂ * (v - u) := by
    rw [twoBlockDeg₁_def]
    linear_combination -heq1
  have hnum2 : ρ * v - twoBlockDeg₂ α P₁₂ P₂₂ * v = α * P₁₂ * (u - v) := by
    rw [twoBlockDeg₂_def]
    linear_combination -heq2
  have hK₁_ne : twoBlockDeg₁ α P₁₁ P₁₂ ≠ 0 := hK₁.ne'
  have hK₂_ne : twoBlockDeg₂ α P₁₂ P₂₂ ≠ 0 := hK₂.ne'
  calc ((ρ / twoBlockDeg₁ α P₁₁ P₁₂ - 1) * u) * α +
        ((ρ / twoBlockDeg₂ α P₁₂ P₂₂ - 1) * v) * (1 - α)
      = ((ρ * u - twoBlockDeg₁ α P₁₁ P₁₂ * u) * α * twoBlockDeg₂ α P₁₂ P₂₂ +
          (ρ * v - twoBlockDeg₂ α P₁₂ P₂₂ * v) * (1 - α) * twoBlockDeg₁ α P₁₁ P₁₂) /
          (twoBlockDeg₁ α P₁₁ P₁₂ * twoBlockDeg₂ α P₁₂ P₂₂) := by
        field_simp
    _ = (((1 - α) * P₁₂ * (v - u)) * α * twoBlockDeg₂ α P₁₂ P₂₂ +
          (α * P₁₂ * (u - v)) * (1 - α) * twoBlockDeg₁ α P₁₁ P₁₂) /
          (twoBlockDeg₁ α P₁₁ P₁₂ * twoBlockDeg₂ α P₁₂ P₂₂) := by
        rw [hnum1, hnum2]
    _ = α * (1 - α) * P₁₂ * (v - u) *
          ((twoBlockDeg₂ α P₁₂ P₂₂ - twoBlockDeg₁ α P₁₁ P₁₂) /
            (twoBlockDeg₁ α P₁₁ P₁₂ * twoBlockDeg₂ α P₁₂ P₂₂)) := by
        ring

/-- **Equation (4.13) and nonnegativity of expected bias**: For any positive two-block step
eigenpair `(u, v, \rho)` (`u, v > 0`, `\alpha \in (0, 1)`, `P_{12} > 0`):
1. `(\rho + P_{12} - K_2)(v - u) = u (K_2 - K_1)`;
2. `\rho + P_{12} - K_2 = \alpha P_{12} (u / v) + P_{12} (1 - \alpha) > 0`;
3. `0 \le (v - u)(K_2 - K_1)` and the expected eigen-friendship bias is always `≥ 0`. -/
theorem twoBlock_sign_and_expected_bias_nonneg {α P₁₁ P₁₂ P₂₂ u v ρ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hP₁₁ : 0 ≤ P₁₁) (hP₁₂ : 0 < P₁₂) (hP₂₂ : 0 ≤ P₂₂)
    (hu : 0 < u) (hv : 0 < v)
    (heq1 : α * P₁₁ * u + P₁₂ * (1 - α) * v = ρ * u)
    (heq2 : α * P₁₂ * u + P₂₂ * (1 - α) * v = ρ * v) :
    (ρ + P₁₂ - twoBlockDeg₂ α P₁₂ P₂₂) * (v - u) =
      u * (twoBlockDeg₂ α P₁₂ P₂₂ - twoBlockDeg₁ α P₁₁ P₁₂) ∧
    ρ + P₁₂ - twoBlockDeg₂ α P₁₂ P₂₂ = α * P₁₂ * (u / v) + P₁₂ * (1 - α) ∧
    0 < ρ + P₁₂ - twoBlockDeg₂ α P₁₂ P₂₂ ∧
    0 ≤ (v - u) * (twoBlockDeg₂ α P₁₂ P₂₂ - twoBlockDeg₁ α P₁₁ P₁₂) ∧
    0 ≤ ∫ x : I,
      ((ρ / (if (x : ℝ) ≤ α then twoBlockDeg₁ α P₁₁ P₁₂ else twoBlockDeg₂ α P₁₂ P₂₂) - 1) *
        (if (x : ℝ) ≤ α then u else v)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hsign_eq : (ρ + P₁₂ - twoBlockDeg₂ α P₁₂ P₂₂) * (v - u) =
      u * (twoBlockDeg₂ α P₁₂ P₂₂ - twoBlockDeg₁ α P₁₁ P₁₂) := by
    rw [twoBlockDeg₁_def, twoBlockDeg₂_def]
    linear_combination heq1 - heq2
  have hpos_expr : ρ + P₁₂ - twoBlockDeg₂ α P₁₂ P₂₂ = α * P₁₂ * (u / v) + P₁₂ * (1 - α) := by
    have hv_ne : v ≠ 0 := hv.ne'
    have hρ_eq : ρ = α * P₁₂ * (u / v) + P₂₂ * (1 - α) := by
      apply mul_right_cancel₀ hv_ne
      calc ρ * v = α * P₁₂ * u + P₂₂ * (1 - α) * v := heq2.symm
        _ = (α * P₁₂ * (u / v) + P₂₂ * (1 - α)) * v := by field_simp
    rw [hρ_eq, twoBlockDeg₂_def]
    ring
  have hpos : 0 < ρ + P₁₂ - twoBlockDeg₂ α P₁₂ P₂₂ := by
    rw [hpos_expr]
    positivity
  have hprod_nn : 0 ≤ (v - u) * (twoBlockDeg₂ α P₁₂ P₂₂ - twoBlockDeg₁ α P₁₁ P₁₂) := by
    have hmul : 0 ≤ (ρ + P₁₂ - twoBlockDeg₂ α P₁₂ P₂₂) *
        ((v - u) * (twoBlockDeg₂ α P₁₂ P₂₂ - twoBlockDeg₁ α P₁₁ P₁₂)) := by
      have hid : (ρ + P₁₂ - twoBlockDeg₂ α P₁₂ P₂₂) *
          ((v - u) * (twoBlockDeg₂ α P₁₂ P₂₂ - twoBlockDeg₁ α P₁₁ P₁₂)) =
          u * (twoBlockDeg₂ α P₁₂ P₂₂ - twoBlockDeg₁ α P₁₁ P₁₂) ^ 2 := by
        calc (ρ + P₁₂ - twoBlockDeg₂ α P₁₂ P₂₂) *
              ((v - u) * (twoBlockDeg₂ α P₁₂ P₂₂ - twoBlockDeg₁ α P₁₁ P₁₂))
            = ((ρ + P₁₂ - twoBlockDeg₂ α P₁₂ P₂₂) * (v - u)) *
                (twoBlockDeg₂ α P₁₂ P₂₂ - twoBlockDeg₁ α P₁₁ P₁₂) := by ring
          _ = (u * (twoBlockDeg₂ α P₁₂ P₂₂ - twoBlockDeg₁ α P₁₁ P₁₂)) *
                (twoBlockDeg₂ α P₁₂ P₂₂ - twoBlockDeg₁ α P₁₁ P₁₂) := by rw [hsign_eq]
          _ = u * (twoBlockDeg₂ α P₁₂ P₂₂ - twoBlockDeg₁ α P₁₁ P₁₂) ^ 2 := by ring
      rw [hid]
      positivity
    exact nonneg_of_mul_nonneg_right hmul hpos
  have hK₁ : 0 < twoBlockDeg₁ α P₁₁ P₁₂ := by
    rw [twoBlockDeg₁_def]
    positivity
  have hK₂ : 0 < twoBlockDeg₂ α P₁₂ P₂₂ := by
    rw [twoBlockDeg₂_def]
    positivity
  have hbias_nn : 0 ≤ ∫ x : I,
      ((ρ / (if (x : ℝ) ≤ α then twoBlockDeg₁ α P₁₁ P₁₂ else twoBlockDeg₂ α P₁₂ P₂₂) - 1) *
        (if (x : ℝ) ≤ α then u else v)) := by
    rw [twoBlock_expected_bias_eq hα0 hα1 hP₁₁ hP₁₂ hP₂₂ heq1 heq2]
    have hrearr : α * (1 - α) * P₁₂ * (v - u) *
        ((twoBlockDeg₂ α P₁₂ P₂₂ - twoBlockDeg₁ α P₁₁ P₁₂) /
          (twoBlockDeg₁ α P₁₁ P₁₂ * twoBlockDeg₂ α P₁₂ P₂₂)) =
        (α * (1 - α) * P₁₂ * ((v - u) * (twoBlockDeg₂ α P₁₂ P₂₂ - twoBlockDeg₁ α P₁₁ P₁₂))) /
          (twoBlockDeg₁ α P₁₁ P₁₂ * twoBlockDeg₂ α P₁₂ P₂₂) := by ring
    rw [hrearr]
    positivity
  exact ⟨hsign_eq, hpos_expr, hpos, hprod_nn, hbias_nn⟩

/-- Specialization of `twoBlock_sign_and_expected_bias_nonneg` to the canonical leading
eigenpair `(twoBlockRho, twoBlockPhi)` of the two-block graphon. -/
theorem twoBlockPhi_expected_bias_nonneg {α P₁₁ P₁₂ P₂₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hP₁₁ : 0 ≤ P₁₁) (hP₁₁_le : P₁₁ ≤ 1) (hP₁₂ : 0 < P₁₂) (hP₁₂_le : P₁₂ ≤ 1)
    (hP₂₂ : 0 ≤ P₂₂) (hP₂₂_le : P₂₂ ≤ 1) :
    0 ≤ ∫ x : I,
      limitBiasFn (twoBlockGraphon α P₁₁ P₁₂ P₂₂ hP₁₁ hP₁₁_le hP₁₂.le hP₁₂_le hP₂₂ hP₂₂_le)
        (twoBlockRho α P₁₁ P₁₂ P₂₂) (twoBlockPhi α P₁₁ P₁₂ P₂₂) x := by
  obtain ⟨hratio, hnorm, _⟩ := twoBlockPhi_pos (P₂₂ := P₂₂) hα0 hα1 hP₁₁ hP₁₂
  obtain ⟨heq1, heq2⟩ := twoBlock_eigensystem (P₁₁ := P₁₁) (P₂₂ := P₂₂) hα0 hα1 hP₁₂
  have hmain := (twoBlock_sign_and_expected_bias_nonneg hα0 hα1 hP₁₁ hP₁₂ hP₂₂ hnorm
    (mul_pos hnorm hratio) heq1 heq2).2.2.2.2
  have hcongr : (fun x : I ↦
      limitBiasFn (twoBlockGraphon α P₁₁ P₁₂ P₂₂ hP₁₁ hP₁₁_le hP₁₂.le hP₁₂_le hP₂₂ hP₂₂_le)
        (twoBlockRho α P₁₁ P₁₂ P₂₂) (twoBlockPhi α P₁₁ P₁₂ P₂₂) x) =
      fun x : I ↦
        (twoBlockRho α P₁₁ P₁₂ P₂₂ /
          (if (x : ℝ) ≤ α then twoBlockDeg₁ α P₁₁ P₁₂ else twoBlockDeg₂ α P₁₂ P₂₂) - 1) *
          (if (x : ℝ) ≤ α then twoBlockNormConst α P₁₁ P₁₂ P₂₂
            else twoBlockNormConst α P₁₁ P₁₂ P₂₂ * twoBlockRatio α P₁₁ P₁₂ P₂₂) := by
    ext x
    rw [limitBiasFn_def, degreeFun_def]
    have hdeg_eq : (∫ y : I,
        twoBlockGraphon α P₁₁ P₁₂ P₂₂ hP₁₁ hP₁₁_le hP₁₂.le hP₁₂_le hP₂₂ hP₂₂_le x y) =
        if (x : ℝ) ≤ α then twoBlockDeg₁ α P₁₁ P₁₂ else twoBlockDeg₂ α P₁₂ P₂₂ :=
      integral_twoBlockKernel hα0 hα1 hP₁₁ hP₁₂.le hP₂₂ x
    rw [hdeg_eq, twoBlockPhi_def]
    by_cases hx : (x : ℝ) ≤ α <;> simp [hx]
  rw [hcongr]
  exact hmain

end TwoBlockExample

end Papers.arxiv_2607_19549
