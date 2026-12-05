module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Peralta, "Equivalence and Separation
   for Multivariate Matrix-Exponential and Phase-Type Distribution Classes", arXiv:2605.15395v1,
   https://arxiv.org/abs/2605.15395v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2605_15395.MultivariateClasses

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Papers.arxiv_2605_15395.LeadingFactorization
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Exponential Moments and Simplex Baire-Category Hankel Minor Vanishing

This module formalizes the moment-polynomial and Baire-category Hankel-minor vanishing machinery for
Bladt--Nielsen's multivariate matrix-exponential class $\mathrm{MVME}_n$ (`IsMVME`) in Section 2
(`\label{def-bn}`, lines 131–133) of Oscar Peralta, *Equivalence and Separation for Multivariate
Matrix-Exponential and Phase-Type Distribution Classes* (`arXiv:2605.15395`), in Lean with standard
axioms:

1. **Exponential moments and homogeneous moment polynomials**:
   Every $\mathrm{MVME}_n$ distribution (`1 ≤ n`) admits a positive exponential moment in
   `∑ j, x j` (`exists_pos_integrable_exp_sum`), so its directional moments
   `a ↦ ∫ x, (a ⬝ᵥ x) ^ k ∂μ` are represented by homogeneous multivariate polynomials
   `momentPoly μ k` and Taylor-coefficient polynomials `sPoly μ k` of degree `k`
   (`isHomogeneous_sPoly`, `eval_sPoly_zero`, `laplaceStieltjes_dotProduct_eq_tsum_sPoly`).
2. **Baire category on the probability simplex and global Hankel minor vanishing**:
   Univariate rationality of every nonnegative linear projection yields a uniform Hankel rank
   bound `D` on the standard simplex via `BaireSpace`, hence identical vanishing of all
   `(D + 1) × (D + 1)` Hankel determinant polynomials `hankelDetPoly μ (D + 1) r` with
   row offsets `∀ i, D ≤ r i` (`hankelDetPoly_eq_zero_of_isMVME`).

## Main declarations

* `Papers.«arxiv-2605.15395».exists_pos_integrable_exp_sum`,
  `Papers.«arxiv-2605.15395».sPoly`,
  `Papers.«arxiv-2605.15395».isHomogeneous_sPoly`,
  `Papers.«arxiv-2605.15395».eval_sPoly_zero`,
  `Papers.«arxiv-2605.15395».laplaceStieltjes_dotProduct_eq_tsum_sPoly`,
  `Papers.«arxiv-2605.15395».hankelDetPoly`,
  `Papers.«arxiv-2605.15395».isHomogeneous_hankelDetPoly`,
  `Papers.«arxiv-2605.15395».eval_hankelDetPoly`,
  `Papers.«arxiv-2605.15395».hankelDetPoly_eq_zero_of_isMVME`.

## Source correspondence

* `MVME_MVPH_Final.tex`, Section 2 (`\label{sec-defs}`),
  Definition 2.4 (`\label{def-bn}`, lines 131–133):
  exponential integrability, homogeneous moment and Taylor polynomials, and simplex Baire
  category Hankel minor vanishing used in `Papers.«arxiv-2605.15395».MVMEEquivalence`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Polynomial Set
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2605_15395

/-! ### 1. Exponential Integrability and Homogeneous Moment Polynomials -/

/-- For `1 ≤ n`, every `IsMVME` measure `μ` admits `θ > 0` such that `exp (θ * ∑ j, x j)` is
`μ`-integrable. -/
theorem exists_pos_integrable_exp_sum {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (Fin n → ℝ)} (hμ : IsMVME μ) :
    ∃ θ : ℝ, 0 < θ ∧ Integrable (fun x : Fin n → ℝ ↦ Real.exp (θ * ∑ j, x j)) μ := by
  let oneVec : Fin n → ℝ := fun _ ↦ 1
  have hone_orth : oneVec ∈ nonnegOrthant n := fun _ ↦ zero_le_one
  have hone_ne : oneVec ≠ 0 := by
    intro h0
    have h := congrFun h0 ⟨0, hn⟩
    simp [oneVec] at h
  obtain ⟨θ, hθ, hint⟩ := (hμ.2 oneVec hone_orth hone_ne).exists_pos_integrable_exp
  have hmeas : Measurable (fun x : Fin n → ℝ ↦ oneVec ⬝ᵥ x) :=
    (continuous_const.dotProduct continuous_id).measurable
  have hint' := (integrable_map_measure
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    hmeas.aemeasurable).mp hint
  refine ⟨θ, hθ, hint'.congr (Eventually.of_forall fun x ↦ ?_)⟩
  simp [oneVec, dotProduct]

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert b s hb ih =>
    simp only [Finset.prod_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    rw [integral_add (hf b (Finset.mem_insert_self b s))
      (integrable_sum_finset s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_pow_sum_of_integrable_exp_sum {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hsupp : IsSupportedOnNonnegOrthant μ) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun x : Fin n → ℝ ↦ Real.exp (θ * ∑ j, x j)) μ) (k : ℕ) :
    Integrable (fun x : Fin n → ℝ ↦ (∑ j, x j) ^ k) μ := by
  let _ := hsupp.isProbabilityMeasure
  let C : ℝ := (k.factorial : ℝ) / θ ^ k
  refine Integrable.mono' (hint.const_mul C)
    ((continuous_sum_finset Finset.univ (fun j (x : Fin n → ℝ) ↦ x j)
      (fun j _ ↦ continuous_apply j)).pow k).aestronglyMeasurable ?_
  filter_upwards [hsupp.ae_mem_nonnegOrthant] with x hx
  have hsum_nn : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ ↦ hx j
  rw [Real.norm_of_nonneg (pow_nonneg hsum_nn k)]
  have hterm := Real.sum_le_exp_of_nonneg (mul_nonneg hθ.le hsum_nn) (k + 1)
  have hle_sum : (θ * ∑ j, x j) ^ k / (k.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), (θ * ∑ j, x j) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg (mul_nonneg hθ.le hsum_nn) i)
      (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have h1 : (θ * ∑ j, x j) ^ k / (k.factorial : ℝ) ≤ Real.exp (θ * ∑ j, x j) := hle_sum.trans hterm
  have h2 : (θ * ∑ j, x j) ^ k ≤ (k.factorial : ℝ) * Real.exp (θ * ∑ j, x j) :=
    (div_le_iff₀' (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp h1
  rw [mul_pow] at h2
  dsimp only [C]
  rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hθ k)]
  linarith

private lemma integrable_monomial_of_integrable_exp_sum {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hsupp : IsSupportedOnNonnegOrthant μ) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun x : Fin n → ℝ ↦ Real.exp (θ * ∑ j, x j)) μ)
    (α : Fin n →₀ ℕ) :
    Integrable (fun x : Fin n → ℝ ↦ α.prod fun j e ↦ (x j) ^ e) μ := by
  let _ := hsupp.isProbabilityMeasure
  refine Integrable.mono' (integrable_pow_sum_of_integrable_exp_sum hsupp hθ hint α.degree)
    (continuous_prod_finset α.support (fun j (x : Fin n → ℝ) ↦ (x j) ^ (α j))
      (fun j _ ↦ (continuous_apply j).pow (α j))).aestronglyMeasurable ?_
  filter_upwards [hsupp.ae_mem_nonnegOrthant] with x hx
  have hprod_nn : 0 ≤ α.prod fun j e ↦ (x j) ^ e :=
    Finset.prod_nonneg fun j _ ↦ pow_nonneg (hx j) _
  rw [Real.norm_of_nonneg hprod_nn]
  calc (α.prod fun j e ↦ (x j) ^ e)
      ≤ ∏ j ∈ α.support, (∑ i, x i) ^ (α j) :=
        Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (hx j) _) fun j _ ↦
          pow_le_pow_left₀ (hx j)
            (Finset.single_le_sum (fun i _ ↦ hx i) (Finset.mem_univ j)) _
    _ = (∑ i, x i) ^ (∑ j ∈ α.support, α j) :=
        Finset.prod_pow_eq_pow_sum α.support (fun j ↦ α j) (∑ i, x i)
    _ = (∑ i, x i) ^ α.degree := rfl

private def momentPoly {n : ℕ} (μ : Measure (Fin n → ℝ)) (k : ℕ) : MvPolynomial (Fin n) ℝ :=
  let F : MvPolynomial (Fin n) ℝ := (∑ j : Fin n, MvPolynomial.X j) ^ k
  ∑ α ∈ F.support,
    MvPolynomial.monomial α (F.coeff α * ∫ x, α.prod (fun j e ↦ (x j) ^ e) ∂μ)

private lemma isHomogeneous_momentPoly {n : ℕ} (μ : Measure (Fin n → ℝ)) (k : ℕ) :
    (momentPoly μ k).IsHomogeneous k := by
  let F : MvPolynomial (Fin n) ℝ := (∑ j : Fin n, MvPolynomial.X j) ^ k
  have hF_hom : F.IsHomogeneous k := by
    have h1 : (∑ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ)).IsHomogeneous 1 :=
      MvPolynomial.IsHomogeneous.sum _ _ 1 fun j _ ↦ MvPolynomial.isHomogeneous_X ℝ j
    simpa [F] using h1.pow k
  refine MvPolynomial.IsHomogeneous.sum F.support _ k fun α hα ↦ ?_
  have hdeg : α.degree = k := by
    rw [Finsupp.degree_eq_weight_one]
    exact hF_hom (MvPolynomial.mem_support_iff.mp hα)
  exact MvPolynomial.isHomogeneous_monomial
    (F.coeff α * ∫ x, α.prod (fun j e ↦ (x j) ^ e) ∂μ) hdeg

private lemma eval_momentPoly {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hsupp : IsSupportedOnNonnegOrthant μ) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun x : Fin n → ℝ ↦ Real.exp (θ * ∑ j, x j)) μ)
    (k : ℕ) (a : Fin n → ℝ) :
    MvPolynomial.eval a (momentPoly μ k) = ∫ x, (a ⬝ᵥ x) ^ k ∂μ := by
  let F : MvPolynomial (Fin n) ℝ := (∑ j : Fin n, MvPolynomial.X j) ^ k
  have hdot_expand : ∀ x : Fin n → ℝ,
      (a ⬝ᵥ x) ^ k =
        ∑ α ∈ F.support,
          (F.coeff α * (α.prod fun j e ↦ (a j) ^ e)) * (α.prod fun j e ↦ (x j) ^ e) := by
    intro x
    let φ : MvPolynomial (Fin n) ℝ →+* MvPolynomial (Fin n) ℝ :=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun j ↦ MvPolynomial.C (x j) * MvPolynomial.X j)
    have h1 : (a ⬝ᵥ x) ^ k = MvPolynomial.eval a (φ F) := by
      simp only [F, map_pow, map_sum, φ, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X, dotProduct]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [h1]
    conv_lhs => rw [F.as_sum, map_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hmon : φ (MvPolynomial.monomial α (F.coeff α)) =
        MvPolynomial.monomial α (F.coeff α * (α.prod fun j e ↦ (x j) ^ e)) := by
      simp only [φ, MvPolynomial.eval₂Hom_monomial]
      conv_rhs => rw [MvPolynomial.monomial_eq, map_mul]
      rw [mul_assoc, Finsupp.prod, Finsupp.prod, Finsupp.prod,
        map_prod (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n) ℝ)
          (fun j ↦ x j ^ α j) α.support,
        ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [mul_pow, ← map_pow]
    rw [hmon, MvPolynomial.eval_monomial]
    ring
  have hint_sum :
      ∫ x, (∑ α ∈ F.support,
        (F.coeff α * (α.prod fun j e ↦ (a j) ^ e)) * (α.prod fun j e ↦ (x j) ^ e)) ∂μ =
      ∑ α ∈ F.support,
        ∫ x, (F.coeff α * (α.prod fun j e ↦ (a j) ^ e)) * (α.prod fun j e ↦ (x j) ^ e) ∂μ :=
    integral_sum_finset F.support _ fun α _ ↦
      (integrable_monomial_of_integrable_exp_sum hsupp hθ hint α).const_mul _
  simp only [momentPoly, map_sum, MvPolynomial.eval_monomial]
  have hterm_eq :
      (∑ α ∈ F.support,
        (F.coeff α * ∫ x, α.prod (fun j e ↦ (x j) ^ e) ∂μ) * α.prod fun j e ↦ (a j) ^ e) =
      ∑ α ∈ F.support,
        ∫ x, (F.coeff α * (α.prod fun j e ↦ (a j) ^ e)) * (α.prod fun j e ↦ (x j) ^ e) ∂μ := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← integral_const_mul, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [hterm_eq, ← hint_sum]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (hdot_expand x).symm)

/-- The `k`-th directional Taylor-coefficient polynomial
`((-1)^k / k!) * momentPoly μ k` in `MvPolynomial (Fin n) ℝ`. -/
def sPoly {n : ℕ} (μ : Measure (Fin n → ℝ)) (k : ℕ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * momentPoly μ k

/-- `sPoly μ k` is homogeneous of degree `k`. -/
theorem isHomogeneous_sPoly {n : ℕ} (μ : Measure (Fin n → ℝ)) (k : ℕ) :
    MvPolynomial.IsHomogeneous (sPoly μ k) k := by
  simpa [sPoly] using (MvPolynomial.isHomogeneous_C (Fin n) _).mul (isHomogeneous_momentPoly μ k)

/-- For any probability measure `μ` supported on `nonnegOrthant n`, `sPoly μ 0` evaluates to `1`
everywhere. -/
theorem eval_sPoly_zero {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hsupp : IsSupportedOnNonnegOrthant μ) (a : Fin n → ℝ) :
    MvPolynomial.eval a (sPoly μ 0) = 1 := by
  let _ := hsupp.isProbabilityMeasure
  simp [sPoly, momentPoly, MvPolynomial.support_one]

/-- Power-series expansion of `laplaceStieltjes (μ.map (fun x ↦ a ⬝ᵥ x)) u` in terms of
`MvPolynomial.eval a (sPoly μ k) * u ^ k` for `|u| * ∑ j, |a j| ≤ θ`. -/
theorem laplaceStieltjes_dotProduct_eq_tsum_sPoly {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hsupp : IsSupportedOnNonnegOrthant μ) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun x : Fin n → ℝ ↦ Real.exp (θ * ∑ j, x j)) μ)
    (a : Fin n → ℝ) {u : ℝ} (hu : |u| * (∑ j, |a j|) ≤ θ) :
    laplaceStieltjes (μ.map (fun x ↦ a ⬝ᵥ x)) u =
      ∑' k : ℕ, MvPolynomial.eval a (sPoly μ k) * u ^ k := by
  let _ := hsupp.isProbabilityMeasure
  rw [laplaceStieltjes_map_dotProduct, jointLaplace_def]
  let F : ℕ → (Fin n → ℝ) → ℝ := fun k x ↦
    ((-1 : ℝ) ^ k / (k.factorial : ℝ) * (a ⬝ᵥ x) ^ k) * u ^ k
  have hpoint : ∀ x : Fin n → ℝ, Real.exp (-((u • a) ⬝ᵥ x)) = ∑' k : ℕ, F k x := by
    intro x
    rw [smul_dotProduct, smul_eq_mul, ← neg_mul, Real.exp_eq_exp_ℝ,
      NormedSpace.exp_eq_tsum_div]
    refine tsum_congr fun k ↦ ?_
    dsimp only [F]
    rw [show -u * (a ⬝ᵥ x) = (-1 : ℝ) * (u * (a ⬝ᵥ x)) by ring, mul_pow, mul_pow]
    ring
  have habs_dot : ∀ x : Fin n → ℝ, x ∈ nonnegOrthant n →
      |u| * |a ⬝ᵥ x| ≤ θ * ∑ j, x j := by
    intro x hx
    have hdot_le : |a ⬝ᵥ x| ≤ (∑ j, |a j|) * (∑ j, x j) := by
      rw [dotProduct]
      calc |∑ j, a j * x j| ≤ ∑ j, |a j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |a j| * x j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hx j)]
        _ ≤ ∑ j, |a j| * (∑ i, x i) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun i _ ↦ hx i) (Finset.mem_univ j)) (abs_nonneg _)
        _ = (∑ j, |a j|) * (∑ i, x i) := (Finset.sum_mul _ _ _).symm
    calc |u| * |a ⬝ᵥ x| ≤ |u| * ((∑ j, |a j|) * (∑ j, x j)) :=
          mul_le_mul_of_nonneg_left hdot_le (abs_nonneg u)
      _ = (|u| * (∑ j, |a j|)) * (∑ j, x j) := by ring
      _ ≤ θ * ∑ j, x j :=
          mul_le_mul_of_nonneg_right hu (Finset.sum_nonneg fun j _ ↦ hx j)
  have hnorm_F : ∀ (k : ℕ) (x : Fin n → ℝ),
      ‖F k x‖ = (|u| * |a ⬝ᵥ x|) ^ k / (k.factorial : ℝ) := by
    intro k x
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      Nat.abs_cast, abs_pow, abs_pow, mul_pow]
    ring
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) μ := fun k ↦
    ((((continuous_const.dotProduct continuous_id).pow k).const_mul _).mul
      continuous_const).aestronglyMeasurable
  have hF_tsum : ∑' k : ℕ, ∫⁻ x, ‖F k x‖ₑ ∂μ ≠ ∞ := by
    rw [← lintegral_tsum fun k ↦ (hF_meas k).eNorm]
    have hle_lint :
        (∫⁻ x, ∑' k : ℕ, ‖F k x‖ₑ ∂μ) ≤ ∫⁻ x, ‖Real.exp (θ * ∑ j, x j)‖ₑ ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hsupp.ae_mem_nonnegOrthant] with x hx
      have hnn : 0 ≤ |u| * |a ⬝ᵥ x| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hsumm : Summable fun k : ℕ ↦ (|u| * |a ⬝ᵥ x|) ^ k / (k.factorial : ℝ) := by
        simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, Real.norm_eq_abs] using
          (NormedSpace.expSeries_div_summable (|u| * |a ⬝ᵥ x|))
      have htsum_enorm :
          (∑' k : ℕ, ‖F k x‖ₑ) = ENNReal.ofReal (Real.exp (|u| * |a ⬝ᵥ x|)) := by
        simp_rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs, hnorm_F]
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun k ↦ div_nonneg (pow_nonneg hnn k) (Nat.cast_nonneg _)) hsumm]
        congr 1
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        simp [Real.norm_eq_abs]
      rw [htsum_enorm, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (habs_dot x hx))
    exact ne_top_of_le_ne_top hint.hasFiniteIntegral.ne hle_lint
  have htsum_eq : ∫ x, ∑' k : ℕ, F k x ∂μ = ∑' k : ℕ, ∫ x, F k x ∂μ :=
    MeasureTheory.integral_tsum hF_meas hF_tsum
  rw [integral_congr_ae (Eventually.of_forall hpoint), htsum_eq]
  refine tsum_congr fun k ↦ ?_
  dsimp only [F]
  rw [integral_mul_const, integral_const_mul, ← eval_momentPoly hsupp hθ hint k a]
  simp [sPoly, mul_assoc]

/-! ### 3. Simplex Baire Category and Global Hankel Minor Vanishing -/

private lemma exists_nat_hankel_recurrence_of_rational {f : ℕ → ℝ} {P Q : Polynomial ℝ}
    (hprod : ∀ k : ℕ,
      (∑ x ∈ Finset.antidiagonal k, Q.coeff x.1 * f x.2) = P.coeff k) :
    let d : ℕ := max (P.natDegree + 1) Q.natDegree
    ∀ n : ℕ, d ≤ n →
      (∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * f (n - i)) = 0 := by
  intro d n hn
  have hP0 : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have h1 := hprod n
  rw [hP0] at h1
  have hanti :
      (∑ x ∈ Finset.antidiagonal n, Q.coeff x.1 * f x.2) =
        ∑ i ∈ Finset.range (n + 1), Q.coeff i * f (n - i) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ Q.coeff i * f j)]
  rw [hanti] at h1
  have hsplit :
      (∑ i ∈ Finset.range (n + 1), Q.coeff i * f (n - i)) =
        ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * f (n - i) := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
    intro i hi hni
    rw [Finset.mem_range] at hi hni
    have hcoeff : Q.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hcoeff, zero_mul]
  rw [← hsplit]
  exact h1

private lemma analyticAt_complex_laplace_ray {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hsupp : IsSupportedOnNonnegOrthant μ) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun x : Fin n → ℝ ↦ Real.exp (θ * ∑ j, x j)) μ)
    (a : Fin n → ℝ) (ha : a ∈ nonnegOrthant n) :
    let R : ℝ := θ / (∑ j, a j + 1)
    AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ∫ x : Fin n → ℝ, Complex.exp (-w * ((a ⬝ᵥ x : ℝ) : ℂ)) ∂μ)
      (Metric.ball (0 : ℂ) R) := by
  intro R
  let _ := hsupp.isProbabilityMeasure
  have hR_pos : 0 < R := div_pos hθ (by
    have hsum_nn : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ ↦ ha j
    linarith)
  let r₀ : ℝ := θ / (∑ j, a j + 1)
  have hdiff :
      DifferentiableOn ℂ
        (fun w : ℂ ↦ ∫ x : Fin n → ℝ, Complex.exp (-w * ((a ⬝ᵥ x : ℝ) : ℂ)) ∂μ)
        (Metric.ball (0 : ℂ) r₀) := by
    intro w₀ hw₀
    have hw₀_lt : ‖w₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hw₀
    let δ : ℝ := (r₀ - ‖w₀‖) / 2
    have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hw₀_lt)
    let r₁ : ℝ := (r₀ + ‖w₀‖) / 2
    have hr₁_lt : r₁ < r₀ := by dsimp [r₁]; linarith
    have hball_sub : ∀ w ∈ Metric.ball w₀ δ, ‖w‖ ≤ r₁ := by
      intro w hw
      have hw1 : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      calc ‖w‖ = ‖(w - w₀) + w₀‖ := by ring_nf
        _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
        _ ≤ δ + ‖w₀‖ := by linarith
        _ = r₁ := by dsimp [δ, r₁]; ring
    have hpos_den : 0 < ∑ j, a j + 1 := by
      have hsum_nn : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ ↦ ha j
      linarith
    have hmargin : 0 < θ - r₁ * (∑ j, a j + 1) := by
      have hlt : r₁ * (∑ j, a j + 1) < θ := by
        calc r₁ * (∑ j, a j + 1) < r₀ * (∑ j, a j + 1) := mul_lt_mul_of_pos_right hr₁_lt hpos_den
          _ = θ := div_mul_cancel₀ θ hpos_den.ne'
      linarith
    let η : ℝ := θ - r₁ * (∑ j, a j + 1)
    let η₁ : ℝ := η / (∑ j, a j + 1)
    have hη₁_pos : 0 < η₁ := div_pos hmargin hpos_den
    let bound : (Fin n → ℝ) → ℝ := fun x ↦ η₁⁻¹ * Real.exp (θ * ∑ j, x j)
    have hdot_le : ∀ x ∈ nonnegOrthant n, a ⬝ᵥ x ≤ (∑ j, a j + 1) * ∑ j, x j := by
      intro x hx
      have hdot1 : a ⬝ᵥ x ≤ (∑ j, a j) * ∑ j, x j := by
        rw [dotProduct]
        calc ∑ j, a j * x j
            ≤ ∑ j, a j * (∑ i, x i) := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun i _ ↦ hx i) (Finset.mem_univ j)) (ha j)
          _ = (∑ j, a j) * ∑ i, x i := (Finset.sum_mul _ _ _).symm
      have hsum_nn : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ ↦ hx j
      nlinarith
    have hF_meas : ∀ w : ℂ, AEStronglyMeasurable
        (fun x : Fin n → ℝ ↦ Complex.exp (-w * ((a ⬝ᵥ x : ℝ) : ℂ))) μ := fun w ↦
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.dotProduct continuous_id)))).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable
        (fun x : Fin n → ℝ ↦ -((a ⬝ᵥ x : ℝ) : ℂ) * Complex.exp (-w₀ * ((a ⬝ᵥ x : ℝ) : ℂ))) μ :=
      ((Complex.continuous_ofReal.comp (continuous_const.dotProduct continuous_id)).neg.mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.dotProduct continuous_id))))).aestronglyMeasurable
    have hint_w₀ : Integrable
        (fun x : Fin n → ℝ ↦ Complex.exp (-w₀ * ((a ⬝ᵥ x : ℝ) : ℂ))) μ := by
      refine Integrable.mono' hint (hF_meas w₀) ?_
      filter_upwards [hsupp.ae_mem_nonnegOrthant] with x hx
      rw [Complex.norm_exp, show (-w₀ * ((a ⬝ᵥ x : ℝ) : ℂ)).re = -w₀.re * (a ⬝ᵥ x) by simp]
      refine Real.exp_le_exp.mpr ?_
      have hdot_nn : 0 ≤ a ⬝ᵥ x := dotProduct_nonneg_of_mem_nonnegOrthant ha hx
      have hre_le : -w₀.re ≤ ‖w₀‖ := by
        have h := Complex.abs_re_le_norm w₀
        linarith [(abs_le.mp h).1]
      calc -w₀.re * (a ⬝ᵥ x) ≤ ‖w₀‖ * (a ⬝ᵥ x) := mul_le_mul_of_nonneg_right hre_le hdot_nn
        _ ≤ r₀ * ((∑ j, a j + 1) * ∑ j, x j) :=
            mul_le_mul hw₀_lt.le (hdot_le x hx) hdot_nn hR_pos.le
        _ = θ * ∑ j, x j := by
            dsimp only [r₀]
            rw [← mul_assoc, div_mul_cancel₀ θ hpos_den.ne']
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun w x ↦ Complex.exp (-w * ((a ⬝ᵥ x : ℝ) : ℂ)))
      (F' := fun w x ↦ -((a ⬝ᵥ x : ℝ) : ℂ) * Complex.exp (-w * ((a ⬝ᵥ x : ℝ) : ℂ)))
      (bound := bound) (Metric.ball_mem_nhds w₀ hδ_pos)
      (Eventually.of_forall hF_meas) hint_w₀ hF'_meas ?_ (hint.const_mul η₁⁻¹)
      (Eventually.of_forall fun x w _ ↦ ?_)).2.differentiableAt.differentiableWithinAt
    · filter_upwards [hsupp.ae_mem_nonnegOrthant] with x hx
      intro w hw
      have hw_le : ‖w‖ ≤ r₁ := hball_sub w hw
      have hdot_nn : 0 ≤ a ⬝ᵥ x := dotProduct_nonneg_of_mem_nonnegOrthant ha hx
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hdot_nn, Complex.norm_exp,
        show (-w * ((a ⬝ᵥ x : ℝ) : ℂ)).re = -w.re * (a ⬝ᵥ x) by simp]
      have hre_le : -w.re ≤ r₁ := by
        have h := Complex.abs_re_le_norm w
        have h2 := (abs_le.mp h).1
        linarith
      have hlin : η₁ * (a ⬝ᵥ x) ≤ Real.exp (η₁ * (a ⬝ᵥ x)) := by
        linarith [Real.add_one_le_exp (η₁ * (a ⬝ᵥ x))]
      have hsum_exp : (η₁ + r₁) * (a ⬝ᵥ x) ≤ θ * ∑ j, x j := by
        have h1 : (η₁ + r₁) * (∑ j, a j + 1) = θ := by
          dsimp only [η₁, η]
          rw [add_mul, div_mul_cancel₀ _ hpos_den.ne']
          ring
        calc (η₁ + r₁) * (a ⬝ᵥ x)
            ≤ (η₁ + r₁) * ((∑ j, a j + 1) * ∑ j, x j) :=
              mul_le_mul_of_nonneg_left (hdot_le x hx) (by positivity)
          _ = ((η₁ + r₁) * (∑ j, a j + 1)) * ∑ j, x j := by ring
          _ = θ * ∑ j, x j := by rw [h1]
      calc (a ⬝ᵥ x) * Real.exp (-w.re * (a ⬝ᵥ x))
          ≤ (a ⬝ᵥ x) * Real.exp (r₁ * (a ⬝ᵥ x)) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hre_le hdot_nn)) hdot_nn
        _ = η₁⁻¹ * ((η₁ * (a ⬝ᵥ x)) * Real.exp (r₁ * (a ⬝ᵥ x))) := by
            field_simp [hη₁_pos.ne']
        _ ≤ η₁⁻¹ * (Real.exp (η₁ * (a ⬝ᵥ x)) * Real.exp (r₁ * (a ⬝ᵥ x))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le) (inv_nonneg.mpr hη₁_pos.le)
        _ = η₁⁻¹ * Real.exp ((η₁ + r₁) * (a ⬝ᵥ x)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ bound x :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_exp) (inv_nonneg.mpr hη₁_pos.le)
    · simpa [mul_comm] using (((hasDerivAt_id w).neg.mul_const ((a ⬝ᵥ x : ℝ) : ℂ)).cexp)
  exact hdiff.analyticOnNhd Metric.isOpen_ball

private lemma dot_abs_le_sum_abs_mul {n : ℕ} (a x : Fin n → ℝ) (hx : x ∈ nonnegOrthant n) :
    |a ⬝ᵥ x| ≤ (∑ j, |a j|) * ∑ j, x j := by
  rw [dotProduct]
  calc |∑ j, a j * x j| ≤ ∑ j, |a j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |a j| * x j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hx j)]
    _ ≤ ∑ j, |a j| * ∑ i, x i := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i _ ↦ hx i) (Finset.mem_univ j)) (abs_nonneg _)
    _ = (∑ j, |a j|) * ∑ i, x i := (Finset.sum_mul _ _ _).symm

private lemma cauchy_prod_hasSum {Q : Polynomial ℝ} {f : ℕ → ℝ} {u : ℝ}
    (hf : Summable fun k : ℕ ↦ f k * u ^ k) :
    HasSum (fun k : ℕ ↦ (∑ x ∈ Finset.antidiagonal k, Q.coeff x.1 * f x.2) * u ^ k)
      (Q.eval u * ∑' k : ℕ, f k * u ^ k) := by
  have hterm_hasSum : ∀ i ∈ Finset.range (Q.natDegree + 1),
      HasSum (fun k : ℕ ↦ if i ≤ k then (Q.coeff i * f (k - i)) * u ^ k else 0)
        ((Q.coeff i * u ^ i) * ∑' k : ℕ, f k * u ^ k) := by
    intro i _
    have hs := hf.hasSum.mul_left (Q.coeff i * u ^ i)
    have hshift :
        (fun k : ℕ ↦ if (k + i) < i then (0 : ℝ) else
          (Q.coeff i * u ^ i) * (f ((k + i) - i) * u ^ ((k + i) - i))) =
          fun k : ℕ ↦ (Q.coeff i * u ^ i) * (f k * u ^ k) := by
      funext k
      simp only [show ¬(k + i < i) by omega, ↓reduceIte, Nat.add_sub_cancel]
    let g : ℕ → ℝ := fun k ↦ if k < i then (0 : ℝ) else
      (Q.coeff i * u ^ i) * (f (k - i) * u ^ (k - i))
    have hsum_pre : ∑ j ∈ Finset.range i, g j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [g, Finset.mem_range.mp hj]
    have heq_shift : HasSum g ((Q.coeff i * u ^ i) * ∑' k : ℕ, f k * u ^ k) := by
      have hg_shift : HasSum (fun k ↦ g (k + i)) ((Q.coeff i * u ^ i) * ∑' k : ℕ, f k * u ^ k) :=
        hs.congr_fun fun k ↦ (congrFun hshift k)
      rw [hasSum_nat_add_iff i] at hg_shift
      simpa [hsum_pre] using hg_shift
    refine heq_shift.congr_fun fun k ↦ ?_
    by_cases hik : i ≤ k
    · have hnotlt : ¬ k < i := not_lt.mpr hik
      dsimp only [g]
      simp only [hik, hnotlt, ↓reduceIte]
      have hk_split : u ^ i * u ^ (k - i) = u ^ k := by
        rw [← pow_add, Nat.add_sub_of_le hik]
      calc Q.coeff i * f (k - i) * u ^ k
          = Q.coeff i * f (k - i) * (u ^ i * u ^ (k - i)) := by rw [hk_split]
        _ = Q.coeff i * u ^ i * (f (k - i) * u ^ (k - i)) := by ring
    · have hlt : k < i := not_le.mp hik
      dsimp only [g]
      simp only [hik, hlt, ↓reduceIte]
  have hsum_all := _root_.hasSum_sum hterm_hasSum
  have hlhs_val : (∑ i ∈ Finset.range (Q.natDegree + 1),
      (Q.coeff i * u ^ i) * ∑' k : ℕ, f k * u ^ k) =
      Q.eval u * ∑' k : ℕ, f k * u ^ k := by
    rw [← Finset.sum_mul, ← _root_.Polynomial.eval_eq_sum_range]
  have hrhs_fn : (fun k : ℕ ↦ ∑ i ∈ Finset.range (Q.natDegree + 1),
      if i ≤ k then Q.coeff i * f (k - i) * u ^ k else 0) =
      fun k : ℕ ↦ (∑ x ∈ Finset.antidiagonal k, Q.coeff x.1 * f x.2) * u ^ k := by
    funext k
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ Q.coeff i * f j), Finset.sum_mul]
    have h1 : (∑ i ∈ Finset.range (Q.natDegree + 1),
        if i ≤ k then Q.coeff i * f (k - i) * u ^ k else 0) =
        ∑ i ∈ Finset.range (min (Q.natDegree + 1) (k + 1)),
          Q.coeff i * f (k - i) * u ^ k := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (Q.natDegree + 1)).filter (· ≤ k) =
          Finset.range (min (Q.natDegree + 1) (k + 1)) := by
        ext i; simp [Finset.mem_filter, Finset.mem_range]
      rw [hfilt]
    have h2 : (∑ i ∈ Finset.range (k + 1), Q.coeff i * f (k - i) * u ^ k) =
        ∑ i ∈ Finset.range (min (Q.natDegree + 1) (k + 1)),
          Q.coeff i * f (k - i) * u ^ k := by
      refine (Finset.sum_subset (Finset.range_mono (min_le_right _ _)) ?_).symm
      intro i hi hni
      rw [Finset.mem_range] at hi hni
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, zero_mul]
    rw [h1, h2]
  rwa [hlhs_val, hrhs_fn] at hsum_all

private lemma series_prod_of_rational_laplace {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hsupp : IsSupportedOnNonnegOrthant μ) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun x : Fin n → ℝ ↦ Real.exp (θ * ∑ j, x j)) μ)
    {a : Fin n → ℝ} (ha : a ∈ nonnegOrthant n) {P Q : Polynomial ℝ}
    (hPQ : ∀ u : ℝ, 0 ≤ u → Q.eval u ≠ 0 ∧
      laplaceStieltjes (μ.map (fun x ↦ a ⬝ᵥ x)) u = P.eval u / Q.eval u) :
    ∀ k : ℕ,
      (∑ x ∈ Finset.antidiagonal k, Q.coeff x.1 * MvPolynomial.eval a (sPoly μ x.2)) =
        P.coeff k := by
  let _ := hsupp.isProbabilityMeasure
  let F : ℂ → ℂ := fun w ↦ ∫ x : Fin n → ℝ, Complex.exp (-w * ((a ⬝ᵥ x : ℝ) : ℂ)) ∂μ
  let R : ℝ := θ / (∑ j, a j + 1)
  have hR_pos : 0 < R := div_pos hθ (by
    have hsum_nn : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ ↦ ha j
    linarith)
  let G : ℂ → ℂ := fun w ↦ F w * Polynomial.aeval w Q - Polynomial.aeval w P
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) R) :=
    analyticAt_complex_laplace_ray hsupp hθ hint a ha
  have hpoly_diff : ∀ S : Polynomial ℝ, Differentiable ℂ (fun w : ℂ ↦ Polynomial.aeval w S) := by
    intro S
    induction S using Polynomial.induction_on' with
    | add p q ihp ihq => simp only [map_add]; exact ihp.add ihq
    | monomial m r =>
      simp only [Polynomial.aeval_monomial]
      exact (differentiable_const _).mul (differentiable_id.pow m)
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) R) :=
    ((hF_an.mul ((hpoly_diff Q).differentiableOn.analyticOnNhd Metric.isOpen_ball)).sub
      ((hpoly_diff P).differentiableOn.analyticOnNhd Metric.isOpen_ball))
  have hF_real_of_int : ∀ u : ℝ,
      Integrable (fun x : Fin n → ℝ ↦ Real.exp (-((u • a) ⬝ᵥ x))) μ →
      F (u : ℂ) = ((laplaceStieltjes (μ.map (fun x ↦ a ⬝ᵥ x)) u : ℝ) : ℂ) := by
    intro u hint_u
    rw [laplaceStieltjes_map_dotProduct, jointLaplace_def]
    have hfun :
        (fun x : Fin n → ℝ ↦ Complex.exp (-(u : ℂ) * ((a ⬝ᵥ x : ℝ) : ℂ))) =
          fun x : Fin n → ℝ ↦ Complex.ofRealCLM (Real.exp (-((u • a) ⬝ᵥ x))) := by
      funext x
      rw [smul_dotProduct, smul_eq_mul]
      change Complex.exp (-(u : ℂ) * ((a ⬝ᵥ x : ℝ) : ℂ)) = (Real.exp (-(u * (a ⬝ᵥ x))) : ℂ)
      rw [neg_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    dsimp only [F]
    rw [hfun, Complex.ofRealCLM.integral_comp_comm hint_u]
    rfl
  have haeval_real : ∀ (S : Polynomial ℝ) (u : ℝ),
      Polynomial.aeval (u : ℂ) S = ((S.eval u : ℝ) : ℂ) := by
    intro S u
    induction S using Polynomial.induction_on' with
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | monomial m r => simp [Polynomial.aeval_monomial]
  have hG_real : ∀ u : ℝ, 0 ≤ u → G (u : ℂ) = 0 := by
    intro u hu
    obtain ⟨hQu, hrat⟩ := hPQ u hu
    dsimp only [G]
    rw [hF_real_of_int u (hsupp.integrable_exp_neg_dotProduct (smul_mem_nonnegOrthant hu ha)),
      haeval_real Q u, haeval_real P u, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.ofReal_eq_zero, hrat, div_mul_cancel₀ _ hQu, sub_self]
  let c₀ : ℂ := ((R / 2 : ℝ) : ℂ)
  have hc₀_mem : c₀ ∈ Metric.ball (0 : ℂ) R := by
    simp only [c₀, Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ R / 2)]
    linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] c₀, G z = 0 := by
    let seq : ℕ → ℂ := fun m ↦ ((R / 2 + R / (4 * ((m : ℝ) + 1)) : ℝ) : ℂ)
    have htend : Tendsto seq atTop (𝓝[≠] c₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun m hEq ↦ ?_⟩
      · have h0 : Tendsto (fun m : ℕ ↦ R / 2 + R / (4 * ((m : ℝ) + 1))) atTop (𝓝 (R / 2)) := by
          have hinv : Tendsto (fun m : ℕ ↦ R / (4 * ((m : ℝ) + 1))) atTop (𝓝 0) := by
            have h1 : Tendsto (fun m : ℕ ↦ (4 * ((m : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by norm_num)
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            simpa [div_eq_mul_inv] using h1.const_mul R
          simpa using tendsto_const_nhds.add hinv
        have hc : Tendsto (fun m : ℕ ↦ ((R / 2 + R / (4 * ((m : ℝ) + 1)) : ℝ) : ℂ))
            atTop (𝓝 ((R / 2 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto (R / 2)).comp h0
        simpa [seq, c₀] using hc
      · have hre := congrArg Complex.re hEq
        simp only [seq, c₀, Complex.ofReal_re] at hre
        have hpos : 0 < R / (4 * ((m : ℝ) + 1)) := by positivity
        linarith
    exact htend.frequently (Eventually.of_forall fun m ↦ hG_real _ (by positivity)).frequently
  have hG_ball : EqOn G 0 (Metric.ball (0 : ℂ) R) :=
    hG_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_ball (0 : ℂ) R).isPreconnected hc₀_mem hfreq
  have hreal_zero : ∀ u : ℝ, |u| * (∑ j, |a j|) ≤ θ / 2 → |u| < R →
      (laplaceStieltjes (μ.map (fun x ↦ a ⬝ᵥ x)) u) * Q.eval u - P.eval u = 0 := by
    intro u huθ huR
    have hu_mem : (u : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using huR
    have hGu := hG_ball hu_mem
    dsimp only [G] at hGu
    have hint_u : Integrable (fun x : Fin n → ℝ ↦ Real.exp (-((u • a) ⬝ᵥ x))) μ := by
      have hmeas : AEStronglyMeasurable (fun x : Fin n → ℝ ↦ Real.exp (-((u • a) ⬝ᵥ x))) μ :=
        (Real.continuous_exp.comp
          (continuous_const.dotProduct continuous_id).neg).aestronglyMeasurable
      refine Integrable.mono' hint hmeas ?_
      filter_upwards [hsupp.ae_mem_nonnegOrthant] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ?_
      rw [smul_dotProduct, smul_eq_mul]
      have h1 : -(u * (a ⬝ᵥ x)) ≤ |u * (a ⬝ᵥ x)| := neg_le_abs _
      rw [abs_mul] at h1
      calc -(u * (a ⬝ᵥ x)) ≤ |u| * ((∑ j, |a j|) * ∑ j, x j) :=
            h1.trans (mul_le_mul_of_nonneg_left (dot_abs_le_sum_abs_mul a x hx) (abs_nonneg _))
        _ = (|u| * ∑ j, |a j|) * ∑ j, x j := by ring
        _ ≤ θ * ∑ j, x j :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg u])
              (Finset.sum_nonneg fun j _ ↦ hx j)
    rw [hF_real_of_int u hint_u, haeval_real Q u, haeval_real P u,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub] at hGu
    exact Complex.ofReal_eq_zero.mp hGu
  let f : ℕ → ℝ := fun k ↦ MvPolynomial.eval a (sPoly μ k)
  let r₀ : ℝ := min (R / 2) (θ / (2 * (∑ j, |a j| + 1)))
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hR_pos) (by positivity)
  have hf_bound : ∀ k : ℕ, |f k| ≤ (∫ x, Real.exp (θ * ∑ j, x j) ∂μ) * ((∑ j, |a j|) / θ) ^ k := by
    intro k
    have h1 : |f k| = |∫ x, (a ⬝ᵥ x) ^ k ∂μ| / (k.factorial : ℝ) := by
      dsimp only [f, sPoly]
      rw [map_mul, MvPolynomial.eval_C, eval_momentPoly hsupp hθ hint k a,
        abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast, one_div_mul_eq_div]
    have hint_pow := integrable_pow_sum_of_integrable_exp_sum hsupp hθ hint k
    have hdom_abs : ∀ᵐ x ∂μ, ‖|(a ⬝ᵥ x) ^ k|‖ ≤ (∑ j, |a j|) ^ k * (∑ j, x j) ^ k := by
      filter_upwards [hsupp.ae_mem_nonnegOrthant] with x hx
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      calc |(a ⬝ᵥ x) ^ k| = |a ⬝ᵥ x| ^ k := abs_pow _ _
        _ ≤ ((∑ j, |a j|) * ∑ j, x j) ^ k :=
            pow_le_pow_left₀ (abs_nonneg _) (dot_abs_le_sum_abs_mul a x hx) k
        _ = (∑ j, |a j|) ^ k * (∑ j, x j) ^ k := mul_pow _ _ _
    have hint_abs : Integrable (fun x : Fin n → ℝ ↦ |(a ⬝ᵥ x) ^ k|) μ :=
      (hint_pow.const_mul ((∑ j, |a j|) ^ k)).mono'
        (((continuous_const.dotProduct continuous_id).pow k).abs).aestronglyMeasurable hdom_abs
    have h2 : |∫ x, (a ⬝ᵥ x) ^ k ∂μ| ≤ (∑ j, |a j|) ^ k * ∫ x, (∑ j, x j) ^ k ∂μ := by
      calc |∫ x, (a ⬝ᵥ x) ^ k ∂μ| ≤ ∫ x, |(a ⬝ᵥ x) ^ k| ∂μ :=
            MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ x, (∑ j, |a j|) ^ k * (∑ j, x j) ^ k ∂μ := by
            refine integral_mono_ae hint_abs (hint_pow.const_mul _) ?_
            filter_upwards [hdom_abs] with x hx
            simpa [Real.norm_of_nonneg (abs_nonneg _)] using hx
        _ = (∑ j, |a j|) ^ k * ∫ x, (∑ j, x j) ^ k ∂μ := integral_const_mul _ _
    have h3 : (∫ x, (∑ j, x j) ^ k ∂μ) / (k.factorial : ℝ) ≤
        (∫ x, Real.exp (θ * ∑ j, x j) ∂μ) / θ ^ k := by
      have hle_exp : ∫ x, (∑ j, x j) ^ k / (k.factorial : ℝ) ∂μ ≤
          ∫ x, Real.exp (θ * ∑ j, x j) / θ ^ k ∂μ := by
        refine integral_mono_ae (hint_pow.div_const _) (hint.div_const _) ?_
        filter_upwards [hsupp.ae_mem_nonnegOrthant] with x hx
        have hsum_nn : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ ↦ hx j
        have hterm := Real.sum_le_exp_of_nonneg (mul_nonneg hθ.le hsum_nn) (k + 1)
        have hle_sum : (θ * ∑ j, x j) ^ k / (k.factorial : ℝ) ≤
            ∑ i ∈ Finset.range (k + 1), (θ * ∑ j, x j) ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg (mul_nonneg hθ.le hsum_nn) i)
            (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self k))
        have h1' : (θ * ∑ j, x j) ^ k / (k.factorial : ℝ) ≤ Real.exp (θ * ∑ j, x j) :=
          hle_sum.trans hterm
        rw [mul_pow] at h1'
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos hθ k)]
        calc (∑ j, x j) ^ k * θ ^ k
            = θ ^ k * (∑ j, x j) ^ k := mul_comm _ _
          _ ≤ Real.exp (θ * ∑ j, x j) * (k.factorial : ℝ) :=
              (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp h1'
      simpa [MeasureTheory.integral_div] using hle_exp
    rw [h1]
    calc |∫ x, (a ⬝ᵥ x) ^ k ∂μ| / (k.factorial : ℝ)
        ≤ ((∑ j, |a j|) ^ k * ∫ x, (∑ j, x j) ^ k ∂μ) / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ = (∑ j, |a j|) ^ k * ((∫ x, (∑ j, x j) ^ k ∂μ) / (k.factorial : ℝ)) := by ring
      _ ≤ (∑ j, |a j|) ^ k * ((∫ x, Real.exp (θ * ∑ j, x j) ∂μ) / θ ^ k) :=
          mul_le_mul_of_nonneg_left h3 (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) k)
      _ = (∫ x, Real.exp (θ * ∑ j, x j) ∂μ) * ((∑ j, |a j|) / θ) ^ k := by rw [div_pow]; ring
  have hf_abs_summ : ∀ u : ℝ, |u| ≤ r₀ → Summable fun k : ℕ ↦ |f k| * |u| ^ k := by
    intro u hu
    let M : ℝ := ∫ x, Real.exp (θ * ∑ j, x j) ∂μ
    have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    have hratio : ((∑ j, |a j|) / θ) * |u| ≤ 1 / 2 := by
      have h1 : |u| ≤ θ / (2 * (∑ j, |a j| + 1)) := hu.trans (min_le_right _ _)
      have hpos : 0 < 2 * (∑ j, |a j| + 1) := by positivity
      have h2 := (le_div_iff₀ hpos).mp h1
      have hsum_nn : 0 ≤ ∑ j, |a j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      rw [div_mul_eq_mul_div, div_le_iff₀ hθ]
      nlinarith
    have hgeom : Summable fun k : ℕ ↦ M * (1 / 2 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) k)) (fun k ↦ ?_) hgeom
    calc |f k| * |u| ^ k ≤ (M * ((∑ j, |a j|) / θ) ^ k) * |u| ^ k :=
          mul_le_mul_of_nonneg_right (hf_bound k) (pow_nonneg (abs_nonneg _) k)
      _ = M * (((∑ j, |a j|) / θ) * |u|) ^ k := by rw [mul_pow]; ring
      _ ≤ M * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio k) hM_nn
  have hf_summ : ∀ u : ℝ, |u| ≤ r₀ → Summable fun k : ℕ ↦ f k * u ^ k := fun u hu ↦
    (hf_abs_summ u hu).of_norm_bounded_eventually (Eventually.of_forall fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow])
  have hseries_eq : ∀ u : ℝ, |u| ≤ r₀ →
      Q.eval u * (∑' k : ℕ, f k * u ^ k) = P.eval u := by
    intro u hu
    have hu_R : |u| < R := lt_of_le_of_lt (hu.trans (min_le_left _ _)) (by linarith)
    have hu_θ : |u| * (∑ j, |a j|) ≤ θ / 2 := by
      have h1 : |u| ≤ θ / (2 * (∑ j, |a j| + 1)) := hu.trans (min_le_right _ _)
      have hpos : 0 < 2 * (∑ j, |a j| + 1) := by positivity
      have h2 := (le_div_iff₀ hpos).mp h1
      have hsum_nn : 0 ≤ ∑ j, |a j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      nlinarith
    have h1 := hreal_zero u hu_θ hu_R
    rw [laplaceStieltjes_dotProduct_eq_tsum_sPoly hsupp hθ hint a (by linarith)] at h1
    linarith
  let b_seq : ℕ → ℝ := fun k ↦
    (∑ x ∈ Finset.antidiagonal k, Q.coeff x.1 * f x.2) - P.coeff k
  have hQ_hasSum : ∀ u : ℝ, |u| ≤ r₀ →
      HasSum (fun k : ℕ ↦ (∑ x ∈ Finset.antidiagonal k, Q.coeff x.1 * f x.2) * u ^ k)
        (Q.eval u * ∑' k : ℕ, f k * u ^ k) :=
    fun u hu ↦ cauchy_prod_hasSum (hf_summ u hu)
  have hsumm_P : ∀ u : ℝ, Summable fun k : ℕ ↦ P.coeff k * u ^ k := fun u ↦
    summable_of_ne_finset_zero (s := Finset.range (P.natDegree + 1)) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hb_sum : ∀ u : ℝ, |u| ≤ r₀ → (∑' k : ℕ, b_seq k * u ^ k) = 0 := by
    intro u hu
    have hP_tsum : (∑' k : ℕ, P.coeff k * u ^ k) = P.eval u := by
      rw [_root_.Polynomial.eval_eq_sum_range, tsum_eq_sum]
      intro k hk
      rw [Finset.mem_range, not_lt] at hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    simp_rw [b_seq, sub_mul]
    rw [((hQ_hasSum u hu).summable.tsum_sub (hsumm_P u)), (hQ_hasSum u hu).tsum_eq,
      hseries_eq u hu, hP_tsum, sub_self]
  have hB_summ_r0 : Summable fun k : ℕ ↦ |b_seq k| * r₀ ^ k := by
    have h_abs_f := hf_abs_summ r₀ (by simp [abs_of_pos hr₀_pos])
    simp_rw [abs_of_pos hr₀_pos] at h_abs_f
    let Qabs : Polynomial ℝ := ∑ i ∈ Finset.range (Q.natDegree + 1),
      Polynomial.monomial i |Q.coeff i|
    have hQabs_coeff : ∀ i : ℕ, Qabs.coeff i = |Q.coeff i| := fun i ↦ by
      dsimp only [Qabs]
      have hcoeff_fin : ∀ s : Finset ℕ, (∑ j ∈ s, Polynomial.monomial j |Q.coeff j|).coeff i =
          ∑ j ∈ s, (Polynomial.monomial j |Q.coeff j|).coeff i := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert b s hb ih => simp [Finset.sum_insert hb]
      rw [hcoeff_fin]
      simp_rw [Polynomial.coeff_monomial]
      by_cases hi : i < Q.natDegree + 1
      · rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
          (fun h ↦ absurd (Finset.mem_range.mpr hi) h)]
        simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), abs_zero,
          Finset.sum_eq_zero (fun j hj ↦ by
            have hj' := Finset.mem_range.mp hj
            simp [show j ≠ i by omega])]
    have hQabs_has := cauchy_prod_hasSum (Q := Qabs) h_abs_f
    have h_abs_lhs : Summable fun k : ℕ ↦
        |(∑ x ∈ Finset.antidiagonal k, Q.coeff x.1 * f x.2)| * r₀ ^ k := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr₀_pos.le k))
        (fun k ↦ ?_) hQabs_has.summable
      calc |∑ x ∈ Finset.antidiagonal k, Q.coeff x.1 * f x.2| * r₀ ^ k
          ≤ (∑ x ∈ Finset.antidiagonal k, |Q.coeff x.1 * f x.2|) * r₀ ^ k :=
            mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
              (pow_nonneg hr₀_pos.le k)
        _ = (∑ x ∈ Finset.antidiagonal k, Qabs.coeff x.1 * |f x.2|) * r₀ ^ k := by
            congr 1
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [abs_mul, hQabs_coeff x.1]
    have h_abs_P : Summable fun k : ℕ ↦ |P.coeff k| * r₀ ^ k :=
      summable_of_ne_finset_zero (s := Finset.range (P.natDegree + 1)) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), abs_zero, zero_mul]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr₀_pos.le k))
      (fun k ↦ ?_) (h_abs_lhs.add h_abs_P)
    dsimp only [b_seq]
    calc |∑ x ∈ Finset.antidiagonal k, Q.coeff x.1 * f x.2 - P.coeff k| * r₀ ^ k
        ≤ (|∑ x ∈ Finset.antidiagonal k, Q.coeff x.1 * f x.2| + |P.coeff k|) * r₀ ^ k :=
          mul_le_mul_of_nonneg_right (_root_.abs_sub _ _) (pow_nonneg hr₀_pos.le k)
      _ = |∑ x ∈ Finset.antidiagonal k, Q.coeff x.1 * f x.2| * r₀ ^ k + |P.coeff k| * r₀ ^ k := by
          ring
  have hb_zero : ∀ k : ℕ, b_seq k = 0 := by
    have hb_summ : ∀ u : ℝ, 0 < u → u ≤ r₀ → Summable fun k : ℕ ↦ b_seq k * u ^ k :=
      fun u hu_pos hu_le ↦
        (hB_summ_r0.of_norm_bounded_eventually (Eventually.of_forall fun k ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hu_pos]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_pos.le hu_le k) (abs_nonneg _)))
    have hstrong : ∀ m : ℕ, ∀ k < m, b_seq k = 0 := by
      intro m
      induction m with
      | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
      | succ m ih =>
        intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hEq
        · exact ih k hlt
        · rw [hEq]
          have htail_shift : ∀ (c : ℕ → ℝ) (r : ℝ), 0 < r → Summable (fun j ↦ c j * r ^ j) →
              Summable (fun j ↦ c (j + m + 1) * r ^ j) ∧
                (∑' j, c (j + (m + 1)) * r ^ (j + (m + 1))) =
                  r ^ (m + 1) * ∑' j, c (j + m + 1) * r ^ j := by
            intro c r hr hsc
            have hst : Summable fun j : ℕ ↦ c (j + (m + 1)) * r ^ (j + (m + 1)) :=
              (summable_nat_add_iff (m + 1)).mpr hsc
            have hs_div : Summable fun j : ℕ ↦ c (j + m + 1) * r ^ j := by
              refine (hst.mul_left (r ^ (m + 1))⁻¹).congr fun j ↦ ?_
              rw [show j + m + 1 = j + (m + 1) by omega,
                show r ^ (j + (m + 1)) = r ^ j * r ^ (m + 1) from pow_add r j (m + 1)]
              calc (r ^ (m + 1))⁻¹ * (c (j + (m + 1)) * (r ^ j * r ^ (m + 1)))
                  = ((r ^ (m + 1))⁻¹ * r ^ (m + 1)) * (c (j + (m + 1)) * r ^ j) := by ring
                _ = c (j + (m + 1)) * r ^ j := by
                    rw [inv_mul_cancel₀ (pow_ne_zero (m + 1) hr.ne'), one_mul]
            refine ⟨hs_div, ?_⟩
            rw [← hs_div.tsum_mul_left]
            refine tsum_congr fun j ↦ ?_
            rw [show j + m + 1 = j + (m + 1) by omega, pow_add]; ring
          obtain ⟨hsumm_r0_div, hC₀_mul⟩ := htail_shift (fun j ↦ |b_seq j|) r₀ hr₀_pos hB_summ_r0
          let C₀ : ℝ := ∑' j : ℕ, |b_seq (j + m + 1)| * r₀ ^ j
          by_contra hb_ne
          have hpos_b : 0 < |b_seq m| := abs_pos.mpr hb_ne
          let u : ℝ := min r₀ (|b_seq m| / (2 * (|C₀| + 1)))
          have hu_pos : 0 < u := lt_min hr₀_pos (by positivity)
          have hu_le : u ≤ r₀ := min_le_left _ _
          have hsu := hb_summ u hu_pos hu_le
          have h0 := hb_sum u (by simpa [abs_of_pos hu_pos] using hu_le)
          have hsplit := hsu.sum_add_tsum_nat_add (m + 1)
          rw [h0] at hsplit
          have hsum_pre : ∑ i ∈ Finset.range (m + 1), b_seq i * u ^ i = b_seq m * u ^ m := by
            rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi ↦ by
              rw [ih i (Finset.mem_range.mp hi), zero_mul]), zero_add]
          rw [hsum_pre] at hsplit
          obtain ⟨_, htail_eq⟩ := htail_shift b_seq u hu_pos hsu
          rw [htail_eq] at hsplit
          have hfac : u ^ m * (b_seq m + u * ∑' j : ℕ, b_seq (j + m + 1) * u ^ j) = 0 := by
            calc u ^ m * (b_seq m + u * ∑' j : ℕ, b_seq (j + m + 1) * u ^ j)
                = b_seq m * u ^ m + u ^ (m + 1) * ∑' j : ℕ, b_seq (j + m + 1) * u ^ j := by
                  rw [pow_succ]; ring
              _ = 0 := hsplit
          have hshift := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero m hu_pos.ne')
          have hnorm_summ : Summable fun j : ℕ ↦ ‖b_seq (j + m + 1) * u ^ j‖ :=
            Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hu_pos]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_pos.le hu_le j) (abs_nonneg _))
              hsumm_r0_div
          have htail_abs : |∑' j : ℕ, b_seq (j + m + 1) * u ^ j| ≤ C₀ :=
            (norm_tsum_le_tsum_norm hnorm_summ).trans
              (hnorm_summ.tsum_le_tsum (fun j ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hu_pos]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_pos.le hu_le j) (abs_nonneg _))
                hsumm_r0_div)
          have h2 : |b_seq m| = u * |∑' j : ℕ, b_seq (j + m + 1) * u ^ j| := by
            have heq : b_seq m = -(u * ∑' j : ℕ, b_seq (j + m + 1) * u ^ j) := by linarith
            rw [heq, abs_neg, abs_mul, abs_of_pos hu_pos]
          have h3 : u * |∑' j : ℕ, b_seq (j + m + 1) * u ^ j| ≤ |C₀| * u :=
            (mul_le_mul_of_nonneg_left htail_abs hu_pos.le).trans
              (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self C₀) hu_pos.le)
          have h4 : |C₀| * u ≤ |b_seq m| / 2 := by
            have hu2 : u ≤ |b_seq m| / (2 * (|C₀| + 1)) := min_le_right _ _
            have hpos2 : 0 < 2 * (|C₀| + 1) := by positivity
            have hmul := (le_div_iff₀ hpos2).mp hu2
            nlinarith [abs_nonneg C₀]
          linarith
    exact fun k ↦ hstrong (k + 1) k (Nat.lt_succ_self k)
  intro k
  have hk := hb_zero k
  dsimp only [b_seq] at hk
  linarith

/-! ### 2. Hankel Determinant Polynomials and Simplex Baire Category Vanishing -/

/-- The `m × m` Hankel determinant polynomial `det (sPoly μ (r i + j))` with row offsets
`r : Fin m → ℕ`. -/
@[expose] def hankelDetPoly {n : ℕ} (μ : Measure (Fin n → ℝ)) (m : ℕ) (r : Fin m → ℕ) :
    MvPolynomial (Fin n) ℝ :=
  Matrix.det (Matrix.of fun i j : Fin m ↦ sPoly μ (r i + j.1))

/-- The `0 × 0` Hankel determinant polynomial is `1`. -/
@[simp] theorem hankelDetPoly_zero {n : ℕ} (μ : Measure (Fin n → ℝ)) (r : Fin 0 → ℕ) :
    hankelDetPoly μ 0 r = 1 := by
  rw [hankelDetPoly, Matrix.det_fin_zero]

/-- `hankelDetPoly μ m r` is homogeneous of degree `(∑ i, r i) + ∑ j : Fin m, j.1`. -/
theorem isHomogeneous_hankelDetPoly {n : ℕ} (μ : Measure (Fin n → ℝ)) (m : ℕ) (r : Fin m → ℕ) :
    MvPolynomial.IsHomogeneous (hankelDetPoly μ m r) ((∑ i : Fin m, r i) + ∑ j : Fin m, j.1) := by
  dsimp only [hankelDetPoly]
  rw [Matrix.det_apply']
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  simp only [Matrix.of_apply]
  have hsign : (↑↑(Equiv.Perm.sign σ) : MvPolynomial (Fin n) ℝ) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) := by simp
  rw [hsign]
  have hprod := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin m))
    (fun i ↦ sPoly μ (r (σ i) + i.1)) (fun i ↦ r (σ i) + i.1)
    (fun i _ ↦ isHomogeneous_sPoly μ (r (σ i) + i.1))
  have hdeg : (∑ i : Fin m, (r (σ i) + i.1)) = (∑ i : Fin m, r i) + ∑ j : Fin m, j.1 := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ r]
  rw [hdeg] at hprod
  simpa using (MvPolynomial.isHomogeneous_C (Fin n) ((Equiv.Perm.sign σ : ℤ) : ℝ)).mul hprod

/-- Evaluating `hankelDetPoly μ m r` at `a : Fin n → ℝ` computes the scalar Hankel determinant. -/
theorem eval_hankelDetPoly {n : ℕ} (μ : Measure (Fin n → ℝ)) (m : ℕ) (r : Fin m → ℕ)
    (a : Fin n → ℝ) :
    MvPolynomial.eval a (hankelDetPoly μ m r) =
      Matrix.det (Matrix.of fun i j : Fin m ↦ MvPolynomial.eval a (sPoly μ (r i + j.1))) := by
  dsimp only [hankelDetPoly]
  rw [RingHom.map_det]
  rfl

/-- **Baire-category uniform Hankel rank bound on `MVME_n`**:
For `1 ≤ n` and any `IsMVME` measure `μ`, there exists `D : ℕ` such that every `(D + 1) × (D + 1)`
Hankel determinant polynomial `hankelDetPoly μ (D + 1) r` with `∀ i, D ≤ r i` vanishes identically.
-/
theorem hankelDetPoly_eq_zero_of_isMVME {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (Fin n → ℝ)} (hμ : IsMVME μ) :
    ∃ D : ℕ, ∀ r : Fin (D + 1) → ℕ, (∀ i, D ≤ r i) → hankelDetPoly μ (D + 1) r = 0 := by
  obtain ⟨θ, hθ, hint⟩ := exists_pos_integrable_exp_sum hn hμ
  let Δ : Set (Fin n → ℝ) := {a | a ∈ nonnegOrthant n ∧ ∑ j, a j = 1}
  have hΔ_closed : IsClosed Δ :=
    (isClosed_nonnegOrthant n).inter
      (isClosed_eq (continuous_sum_finset Finset.univ (fun j (x : Fin n → ℝ) ↦ x j)
        fun j _ ↦ continuous_apply j) continuous_const)
  have hΔ_sub : Δ ⊆ Set.Icc (0 : Fin n → ℝ) 1 := by
    intro a ha
    refine ⟨ha.1, fun j ↦ ?_⟩
    calc a j ≤ ∑ i, a i := Finset.single_le_sum (fun i _ ↦ ha.1 i) (Finset.mem_univ j)
      _ = 1 := ha.2
  have hΔ_compact : IsCompact Δ := isCompact_Icc.of_isClosed_subset hΔ_closed hΔ_sub
  have : CompactSpace Δ := isCompact_iff_compactSpace.mp hΔ_compact
  let E : ℕ → Set Δ := fun d ↦
    ⋂ r : {r : Fin (d + 1) → ℕ // ∀ i, d ≤ r i},
      {a : Δ | MvPolynomial.eval a.1 (hankelDetPoly μ (d + 1) r.1) = 0}
  have hE_closed : ∀ d : ℕ, IsClosed (E d) := fun d ↦
    isClosed_iInter fun r ↦
      isClosed_eq ((MvPolynomial.continuous_eval _).comp continuous_subtype_val) continuous_const
  have hE_union : (⋃ d : ℕ, E d) = Set.univ := by
    ext a
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have ha_ne0 : a.1 ≠ 0 := by
      intro h0
      have hsum := a.2.2
      simp [h0] at hsum
    obtain ⟨P, Q, hQ_monic, _, _, _, hPQ⟩ :=
      (hμ.2 a.1 a.2.1 ha_ne0).exists_coprime_rational_laplaceStieltjes
    have hser := series_prod_of_rational_laplace hμ.1 hθ hint a.2.1 hPQ
    have hrec := exists_nat_hankel_recurrence_of_rational
      (f := fun k ↦ MvPolynomial.eval a.1 (sPoly μ k)) hser
    let d : ℕ := max (P.natDegree + 1) Q.natDegree
    refine ⟨d, ?_⟩
    simp only [E, Set.mem_iInter, Set.mem_ofPred_eq]
    intro r
    rw [eval_hankelDetPoly]
    let v : Fin (d + 1) → ℝ := fun j ↦
      if j.1 ≤ Q.natDegree then Q.coeff (Q.natDegree - j.1) else 0
    have hv0 : v ⟨0, Nat.succ_pos d⟩ ≠ 0 := by
      simp [v, hQ_monic.leadingCoeff]
    refine Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
      (i := ⟨0, Nat.succ_pos d⟩) ?_ (mem_nonZeroDivisors_iff_ne_zero.mpr hv0)
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range
      (fun j ↦ MvPolynomial.eval a.1 (sPoly μ (r.1 i + j)) *
        if j ≤ Q.natDegree then Q.coeff (Q.natDegree - j) else 0)]
    have hsub_sum :
        (∑ j ∈ Finset.range (d + 1),
          MvPolynomial.eval a.1 (sPoly μ (r.1 i + j)) *
            if j ≤ Q.natDegree then Q.coeff (Q.natDegree - j) else 0) =
        ∑ j ∈ Finset.range (Q.natDegree + 1),
          MvPolynomial.eval a.1 (sPoly μ (r.1 i + j)) * Q.coeff (Q.natDegree - j) := by
      have hQd : Q.natDegree + 1 ≤ d + 1 := Nat.succ_le_succ (le_max_right _ _)
      refine (Finset.sum_subset (Finset.range_mono hQd) ?_).symm.trans ?_
      · intro j hj hnj
        rw [Finset.mem_range] at hj hnj
        have hnotle : ¬ j ≤ Q.natDegree := by omega
        simp [hnotle]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjle : j ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp [hjle]
    rw [hsub_sum, ← Finset.sum_range_reflect]
    simp only [Nat.add_sub_cancel]
    have hrefl :
        (∑ j ∈ Finset.range (Q.natDegree + 1),
          MvPolynomial.eval a.1 (sPoly μ (r.1 i + (Q.natDegree - j))) *
            Q.coeff (Q.natDegree - (Q.natDegree - j))) =
        ∑ k ∈ Finset.range (Q.natDegree + 1),
          Q.coeff k * MvPolynomial.eval a.1 (sPoly μ ((r.1 i + Q.natDegree) - k)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : Q.natDegree - (Q.natDegree - k) = k := Nat.sub_sub_self hkle
      have h2 : r.1 i + (Q.natDegree - k) = (r.1 i + Q.natDegree) - k := by omega
      rw [h1, h2, mul_comm]
    rw [hrefl]
    exact hrec (r.1 i + Q.natDegree) (by have := r.2 i; dsimp [d]; omega)
  let c : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_orth : c ∈ nonnegOrthant n := fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n)
  have hc_sum : ∑ j : Fin n, c j = 1 := by simp [c, mul_inv_cancel₀ hn_ne]
  have : Nonempty Δ := ⟨⟨c, ⟨hc_orth, hc_sum⟩⟩⟩
  obtain ⟨D, a₀, ha₀_int⟩ := nonempty_interior_of_iUnion_of_closed hE_closed hE_union
  refine ⟨D, fun r hr ↦ ?_⟩
  rw [mem_interior_iff_mem_nhds, nhds_induced] at ha₀_int
  obtain ⟨V, hV_nhds, hV_sub⟩ := ha₀_int
  obtain ⟨W₀, hW₀_sub, hW₀_open, ha₀_W₀⟩ := mem_nhds_iff.mp hV_nhds
  let γ : ℝ → Fin n → ℝ := fun t ↦ (1 - t) • a₀.1 + t • c
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ0 : γ 0 ∈ W₀ := by simpa [γ] using ha₀_W₀
  obtain ⟨ε, hε_pos, hε_ball⟩ :=
    Metric.mem_nhds_iff.mp ((hW₀_open.preimage hγ_cont).mem_nhds hγ0)
  let t : ℝ := min (1 / 2) (ε / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hε_pos)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_ball : t ∈ Metric.ball (0 : ℝ) ε := by
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_pos)
  have hγt_W₀ : γ t ∈ W₀ := hε_ball ht_ball
  let U_pos : Set (Fin n → ℝ) := {x | ∀ j, 0 < x j}
  have hU_pos_open : IsOpen U_pos := by
    have hEq : U_pos = ⋂ j : Fin n, (fun x : Fin n → ℝ ↦ x j) ⁻¹' Set.Ioi 0 := by
      ext x; simp [U_pos]
    rw [hEq]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (continuous_apply j)
  have hγt_pos : γ t ∈ U_pos := by
    intro j
    have h1 : 0 ≤ (1 - t) * a₀.1 j := mul_nonneg (by linarith) (a₀.2.1 j)
    have h2 : 0 < t * (n : ℝ)⁻¹ := mul_pos ht_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
    simp only [γ, c, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  let normMap : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ (∑ j, x j)⁻¹ • x
  have hnorm_cont : ContinuousOn normMap U_pos :=
    ((continuous_sum_finset Finset.univ (fun j (x : Fin n → ℝ) ↦ x j)
      fun j _ ↦ continuous_apply j).continuousOn.inv₀
      (fun x (hx : x ∈ U_pos) ↦
        (Finset.sum_pos (fun j _ ↦ hx j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩).ne')).smul
      continuousOn_id
  let W : Set (Fin n → ℝ) := U_pos ∩ normMap ⁻¹' W₀
  have hW_open : IsOpen W := hnorm_cont.isOpen_inter_preimage hU_pos_open hW₀_open
  have hγt_sum : ∑ j, γ t j = 1 := by
    simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, a₀.2.2, hc_sum]
    ring
  have hγt_W : γ t ∈ W := by
    refine ⟨hγt_pos, ?_⟩
    simp only [Set.mem_preimage, normMap, hγt_sum, inv_one, one_smul]
    exact hγt_W₀
  by_contra hH_ne0
  obtain ⟨x, hxW, hx_ne0⟩ := exists_eval_ne_zero_of_isOpen_nonempty hH_ne0 hW_open ⟨γ t, hγt_W⟩
  let S : ℝ := ∑ j, x j
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ hxW.1 j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let y : Fin n → ℝ := normMap x
  have hy_orth : y ∈ nonnegOrthant n :=
    smul_mem_nonnegOrthant (inv_nonneg.mpr hS_pos.le) fun j ↦ (hxW.1 j).le
  have hy_sum : ∑ j, y j = 1 := by
    simp only [y, normMap, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hS_pos.ne'
  have hy_ED : ⟨y, ⟨hy_orth, hy_sum⟩⟩ ∈ E D := hV_sub (hW₀_sub hxW.2)
  have hy_zero : MvPolynomial.eval y (hankelDetPoly μ (D + 1) r) = 0 := by
    simp only [E, Set.mem_iInter, Set.mem_ofPred_eq] at hy_ED
    exact hy_ED ⟨r, hr⟩
  have hx_eq : x = S • y := by
    dsimp only [y, normMap]
    rw [smul_smul, mul_inv_cancel₀ hS_pos.ne', one_smul]
  rw [hx_eq, (isHomogeneous_hankelDetPoly μ (D + 1) r).eval_smul, hy_zero, mul_zero] at hx_ne0
  exact hx_ne0 rfl

end Papers.arxiv_2605_15395
