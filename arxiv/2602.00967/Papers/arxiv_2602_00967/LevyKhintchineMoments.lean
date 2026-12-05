module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp J. di Dio, "Linear Operators T : R[x_1,...,x_n] -> R[x_1,...,x_n] and K-Positivity
Preserver: A Short Review", arXiv:2602.00967 (v1), https://arxiv.org/abs/2602.00967. Original
paper copyright (c) 2026 Philipp J. di Dio, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2602_00967.LevyMomentBasics

import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.MeasureTheory.Measure.LevyConvergence

/-!
# Lévy–Khintchine Moment Representations and Converse Moment Finiteness

This module completes the moment-sequence bridge between
`ProbabilityTheory.LevyTriplet` / `ProbabilityTheory.levyKhintchineSemigroup` and the
constant-coefficient differential operator exponential `constDiffOp` / `expConstSeq` for
Section 6 (Theorem 6.6 / `thm:mainPosGenerators`, lines 774–799) of Philipp J. di Dio,
*"Linear Operators $T : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ and
$K$-Positivity Preserver: A Short Review"* (`arXiv:2602.00967v1`), building on
`Papers.arxiv_2602_00967.LevyMomentBasics` under standard Lean axioms:

1. **Finite-activity compound Poisson moment representation**:
   `isKMomentRepresentingMeasure_compoundPoissonSemigroup` and
   `isConstDiffRepresentingMeasure_compoundPoissonSemigroup`.
2. **General Lévy–Khintchine forward moment representation**:
   `isKMomentRepresentingMeasure_levyKhintchineSemigroup_of_cutoff`,
   `isConstDiffRepresentingMeasure_levyKhintchineSemigroup_of_cutoff`,
   `isKMomentRepresentingMeasure_levyKhintchineSemigroup`, and
   `isConstDiffRepresentingMeasure_levyKhintchineSemigroup`.
3. **Converse Lévy-measure moment finiteness**:
   `isMomentLevyMeasure_of_integrable_levyKhintchineSemigroup`,
   `integrable_abs_euclidMonomialEval_levyMeasure_of_integrable_levyKhintchineSemigroup`, and
   `eq_levyGeneratorOpSeq_of_representing_levyKhintchineSemigroup`.

## Source correspondence

Anchored to `2026-01-13-DDG-ConfProc.tex` (`arXiv:2602.00967v1`),
Section 6 (, lines 771–799).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00967

open MvPolynomial ProbabilityTheory Filter MeasureTheory Set Topology TopologicalSpace
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Pointwise RealInnerProductSpace

/-! ### 1. Compound Poisson and Lévy–Khintchine moment representations -/

section MomentRepresentations

variable {n : ℕ}

private lemma finsupp_degree_single_one (i : Fin n) :
    ((Finsupp.single i (1 : ℕ)).sum fun _ m ↦ m) = 1 := by simp

private lemma multiConvPow_one_add_eq_sum {d : (Fin n →₀ ℕ) → ℝ} (hd0 : d 0 = 0)
    (m : ℕ) (γ : Fin n →₀ ℕ) :
    multiConvPow (Pi.single 0 1 + d) m γ =
      ∑ j ∈ Finset.range ((γ.sum fun _ k ↦ k) + 1), (m.choose j : ℝ) * multiConvPow d j γ := by
  have hsum_op : ∀ (M : ℕ) (f : ℕ → (Fin n →₀ ℕ) → ℝ),
      constDiffOp (∑ j ∈ Finset.range M, f j) = ∑ j ∈ Finset.range M, constDiffOp (f j) := by
    intro M f; induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, constDiffOp_add, ih]
  have hadd : multiConvPow (Pi.single 0 1 + d) m γ =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * multiConvPow d j γ := by
    have hop : constDiffOp (multiConvPow (Pi.single 0 1 + d) m) =
        constDiffOp (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) • multiConvPow d j) := by
      rw [← constDiffOp_pow, constDiffOp_add, constDiffOp_single_zero_one, add_comm 1 _,
        (Commute.one_right (constDiffOp d)).add_pow m, hsum_op]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [constDiffOp_smul, ← constDiffOp_pow, one_pow, mul_one,
          Algebra.smul_def, Algebra.commutes, map_natCast]
    simpa [Finset.sum_apply] using congrFun (constDiffOp_injective hop) γ
  rw [hadd]; let M := min m (γ.sum fun _ k ↦ k)
  have h1 : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * multiConvPow d j γ =
      ∑ j ∈ Finset.range (M + 1), (m.choose j : ℝ) * multiConvPow d j γ := by
    symm; refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (min_le_left _ _) 1))
      fun j hj hnot ↦ ?_
    simp only [Finset.mem_range, not_lt] at hj hnot
    rw [multiConvPow_eq_zero_of_lt hd0 (by omega), mul_zero]
  have h2 : ∑ j ∈ Finset.range ((γ.sum fun _ k ↦ k) + 1), (m.choose j : ℝ) * multiConvPow d j γ =
      ∑ j ∈ Finset.range (M + 1), (m.choose j : ℝ) * multiConvPow d j γ := by
    symm; refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (min_le_right _ _) 1))
      fun j hj hnot ↦ ?_
    simp only [Finset.mem_range, not_lt] at hj hnot
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  rw [h1, h2]

private lemma euclidMonomialEval_add_div_factorial (γ : Fin n →₀ ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    euclidMonomialEval γ (x + y) / (multiFactorial γ : ℝ) = ∑ α ∈ Finset.Iic γ,
      (euclidMonomialEval (γ - α) x / (multiFactorial (γ - α) : ℝ)) *
        (euclidMonomialEval α y / (multiFactorial α : ℝ)) := by
  have hfac : (multiFactorial γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero γ)
  have htaylor := eval_add_euclideanSpace_eq_sum_multiPDeriv (monomial γ (1 : ℝ)) x y
  have hsupp : (monomial γ (1 : ℝ)).support.biUnion Finset.Iic = Finset.Iic γ := by
    rw [support_monomial, ite_eq_right_iff.mpr fun h ↦ (one_ne_zero h).elim,
      Finset.singleton_biUnion]
  rw [eval_monomial_eq_mul_euclidMonomialEval, one_mul, hsupp] at htaylor
  rw [htaylor, Finset.sum_div]; refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [multiPDeriv_monomial_div_of_le (Finset.mem_Iic.mp hα) 1, mul_one,
    eval_monomial_eq_mul_euclidMonomialEval, ← euclidMonomialEval_apply α y]
  have hfac_sub : (multiFactorial (γ - α) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiFactorial_ne_zero (γ - α))
  have hfac_α : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
  field_simp [hfac, hfac_sub, hfac_α]

private lemma integrable_abs_convolutionPower_le {ρ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ρ] (hρ : ∀ α : Fin n →₀ ℕ, Integrable (euclidMonomialEval α) ρ)
    (c_abs : (Fin n →₀ ℕ) → ℝ)
    (hc_abs : ∀ α : Fin n →₀ ℕ,
      c_abs α = (∫ x, |euclidMonomialEval α x| ∂ρ) / (multiFactorial α : ℝ)) :
    ∀ (m : ℕ) (γ : Fin n →₀ ℕ),
      Integrable (euclidMonomialEval γ) (ρ.convolutionPower m) ∧
        ∫ x, |euclidMonomialEval γ x| ∂(ρ.convolutionPower m) ≤
          (multiFactorial γ : ℝ) * multiConvPow c_abs m γ
  | 0, γ => by
      rw [Measure.convolutionPower_zero, multiConvPow_zero]
      refine ⟨integrable_dirac (by simp), ?_⟩; rw [integral_dirac]
      by_cases hγ : γ = 0
      · subst hγ; simp
      · obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by
          by_contra hall; push Not at hall; exact hγ (Finsupp.ext hall)
        rw [Pi.single_eq_of_ne hγ, mul_zero, euclidMonomialEval_apply,
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi]), abs_zero]
  | m + 1, γ => by
      have ih := fun α ↦ integrable_abs_convolutionPower_le hρ c_abs hc_abs m α
      have hfacγ : (multiFactorial γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero γ)
      have hfacγ_pos : 0 < (multiFactorial γ : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (multiFactorial_ne_zero γ))
      let F : (Fin n →₀ ℕ) → EuclideanSpace ℝ (Fin n) → ℝ :=
        fun α x ↦ |euclidMonomialEval α x| / (multiFactorial α : ℝ)
      have hint_Fm : ∀ α, Integrable (F α) (ρ.convolutionPower m) :=
        fun α ↦ (ih α).1.norm.div_const _
      have hint_Fρ : ∀ α, Integrable (F α) ρ := fun α ↦ (hρ α).norm.div_const _
      have hbound : ∀ x y : EuclideanSpace ℝ (Fin n),
          |euclidMonomialEval γ (x + y)| ≤
            (multiFactorial γ : ℝ) * ∑ α ∈ Finset.Iic γ, F (γ - α) x * F α y := fun x y ↦ by
        have hid := euclidMonomialEval_add_div_factorial γ x y
        rw [div_eq_iff hfacγ, mul_comm] at hid; rw [hid, abs_mul, abs_of_pos hfacγ_pos]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun α _ ↦ ?_)) hfacγ_pos.le
        simp only [F, abs_mul, abs_div, Nat.abs_cast]
      have hint_rhs : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (multiFactorial γ : ℝ) * ∑ α ∈ Finset.Iic γ, F (γ - α) p.1 * F α p.2)
          ((ρ.convolutionPower m).prod ρ) :=
        (integrable_finsetSum _ fun α _ ↦ (hint_Fm (γ - α)).mul_prod (hint_Fρ α)).const_mul _
      have hadd_meas : AEMeasurable
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1 + p.2)
          ((ρ.convolutionPower m).prod ρ) :=
        (continuous_fst.add continuous_snd).measurable.aemeasurable
      have hint_lhs : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          euclidMonomialEval γ (p.1 + p.2)) ((ρ.convolutionPower m).prod ρ) :=
        hint_rhs.mono' ((continuous_euclidMonomialEval γ).comp
          (continuous_fst.add continuous_snd)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hbound p.1 p.2)
      rw [Measure.convolutionPower_succ]
      refine ⟨(integrable_map_measure (continuous_euclidMonomialEval γ).aestronglyMeasurable
        hadd_meas).mpr hint_lhs, ?_⟩
      change ∫ z, |euclidMonomialEval γ z|
        ∂(((ρ.convolutionPower m).prod ρ).map fun p ↦ p.1 + p.2) ≤ _
      rw [integral_map hadd_meas (continuous_euclidMonomialEval γ).abs.aestronglyMeasurable]
      calc ∫ p, |euclidMonomialEval γ (p.1 + p.2)| ∂((ρ.convolutionPower m).prod ρ)
        _ ≤ ∫ p, (multiFactorial γ : ℝ) * ∑ α ∈ Finset.Iic γ, F (γ - α) p.1 * F α p.2
              ∂((ρ.convolutionPower m).prod ρ) :=
            integral_mono hint_lhs.norm hint_rhs fun p ↦ hbound p.1 p.2
        _ = (multiFactorial γ : ℝ) * ∑ α ∈ Finset.Iic γ,
              (∫ x, F (γ - α) x ∂(ρ.convolutionPower m)) * ∫ y, F α y ∂ρ := by
            rw [integral_const_mul,
              integral_finsetSum _ fun α _ ↦ (hint_Fm (γ - α)).mul_prod (hint_Fρ α)]
            exact congrArg _ (Finset.sum_congr rfl fun α _ ↦ integral_prod_mul (F (γ - α)) (F α))
        _ ≤ (multiFactorial γ : ℝ) * ∑ α ∈ Finset.Iic γ,
              multiConvPow c_abs m (γ - α) * c_abs α := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ ?_) hfacγ_pos.le
            have hfac_sub : (0 : ℝ) < multiFactorial (γ - α) :=
              Nat.cast_pos.mpr (Nat.pos_of_ne_zero (multiFactorial_ne_zero _))
            have hc_nn : 0 ≤ c_abs α := by
              rw [hc_abs α]
              exact div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (Nat.cast_nonneg _)
            simp only [F, integral_div]; rw [← hc_abs α]
            exact mul_le_mul_of_nonneg_right
              ((div_le_iff₀ hfac_sub).mpr ((ih (γ - α)).2.trans_eq (mul_comm _ _))) hc_nn
        _ = (multiFactorial γ : ℝ) * multiConvPow c_abs (m + 1) γ := by
            rw [multiConvPow_succ, multiConv_comm, multiConv_apply]
            exact congrArg _ (Finset.sum_congr rfl fun α _ ↦ mul_comm _ _)

private lemma hasSum_poisson_mul_choose (r : ℝ) (j : ℕ) :
    HasSum (fun m : ℕ ↦ (Real.exp (-r) * r ^ m / (m.factorial : ℝ)) * (m.choose j : ℝ))
      (r ^ j / (j.factorial : ℝ)) := by
  have hexp : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * r ^ k) (Real.exp r) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) r
  have hshift : HasSum (fun k : ℕ ↦
      (Real.exp (-r) * r ^ (k + j) / ((k + j).factorial : ℝ)) * ((k + j).choose j : ℝ))
      (r ^ j / (j.factorial : ℝ)) := by
    have hmul := hexp.mul_left (Real.exp (-r) * (r ^ j / (j.factorial : ℝ)))
    rw [show Real.exp (-r) * (r ^ j / (j.factorial : ℝ)) * Real.exp r =
      r ^ j / (j.factorial : ℝ) by
        rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    have hch : ((k + j).choose j : ℝ) * (j.factorial : ℝ) * (k.factorial : ℝ) =
        ((k + j).factorial : ℝ) := by
      simpa [Nat.add_sub_cancel] using
        congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j k))
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfkj : ((k + j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch_ne : ((k + j).choose j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left j k)).ne'
    rw [pow_add, ← hch]; field_simp [hfk, hfj, hfkj, hch_ne]
  refine (hasSum_nat_add_iff' j).mp ?_
  have hzero : ∑ i ∈ Finset.range j,
      (Real.exp (-r) * r ^ i / (i.factorial : ℝ)) * (i.choose j : ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero]
  rwa [hzero, sub_zero]

/-- Moment representation of the finite-activity compound Poisson distribution
`compoundPoissonSemigroup ν₀ 1`: it represents $\exp(\sum_{\alpha \ne 0} \frac{1}{\alpha!}
(\int x^\alpha\,d\nu_0) \partial^\alpha)$. -/
theorem isKMomentRepresentingMeasure_compoundPoissonSemigroup
    {ν₀ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure ν₀]
    (hν₀_mom : ∀ α : Fin n →₀ ℕ, α ≠ 0 → Integrable (euclidMonomialEval α) ν₀) :
    IsKMomentRepresentingMeasure Set.univ
      (fun α ↦ (multiFactorial α : ℝ) * expConstSeq
        (fun β ↦ if β = 0 then 0 else (∫ x, euclidMonomialEval β x ∂ν₀) / (multiFactorial β : ℝ))
        α)
      (compoundPoissonSemigroup ν₀ 1) := by
  let d_cp : (Fin n →₀ ℕ) → ℝ :=
    fun β ↦ if β = 0 then 0 else (∫ x, euclidMonomialEval β x ∂ν₀) / (multiFactorial β : ℝ)
  change IsKMomentRepresentingMeasure Set.univ
    (fun α ↦ (multiFactorial α : ℝ) * expConstSeq d_cp α) (compoundPoissonSemigroup ν₀ 1)
  by_cases h0 : ν₀ Set.univ = 0
  · have hν₀0 : ν₀ = 0 := Measure.measure_univ_eq_zero.mp h0
    have hd0 : d_cp = 0 := by ext β; dsimp [d_cp]; split_ifs <;> simp [hν₀0]
    rw [hν₀0, compoundPoissonSemigroup_zero_measure, hd0, expConstSeq_zero_seq]
    exact isKMomentRepresentingMeasure_dirac_zero
  · have hprob : IsProbabilityMeasure (ProbabilityTheory.cond ν₀ Set.univ) :=
      cond_isProbabilityMeasure h0
    let ρ : Measure (EuclideanSpace ℝ (Fin n)) := ProbabilityTheory.cond ν₀ Set.univ
    let r : ℝ := ν₀.real Set.univ
    have hr_pos : 0 < r := ENNReal.toReal_pos h0 (measure_ne_top ν₀ Set.univ)
    have hρ_eq : ρ = (ν₀ Set.univ)⁻¹ • ν₀ := by
      ext s hs; rw [ProbabilityTheory.cond_apply MeasurableSet.univ, Set.univ_inter,
        smul_apply, smul_eq_mul]
    have hρ_int : ∀ α : Fin n →₀ ℕ, Integrable (euclidMonomialEval α) ρ := fun α ↦ by
      by_cases hα : α = 0
      · subst hα; simp [euclidMonomialEval_def]
      · rw [hρ_eq]; exact (hν₀_mom α hα).smul_measure (ENNReal.inv_ne_top.mpr h0)
    have hρ_mul : ∀ α : Fin n →₀ ℕ, r * ∫ x, euclidMonomialEval α x ∂ρ =
        ∫ x, euclidMonomialEval α x ∂ν₀ := fun α ↦ by
      rw [hρ_eq, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
      exact mul_inv_cancel_left₀ hr_pos.ne' _
    let q_ρ : (Fin n →₀ ℕ) → ℝ :=
      fun α ↦ (∫ x, euclidMonomialEval α x ∂ρ) / (multiFactorial α : ℝ)
    let q_ρ' : (Fin n →₀ ℕ) → ℝ := fun α ↦ if α = 0 then 0 else q_ρ α
    let c_abs : (Fin n →₀ ℕ) → ℝ :=
      fun α ↦ (∫ x, |euclidMonomialEval α x| ∂ρ) / (multiFactorial α : ℝ)
    let c_abs' : (Fin n →₀ ℕ) → ℝ := fun α ↦ if α = 0 then 0 else c_abs α
    have hq_split : q_ρ = Pi.single 0 1 + q_ρ' := by
      ext α; by_cases hα : α = 0 <;> simp [q_ρ', q_ρ, hα]
    have hc_split : c_abs = Pi.single 0 1 + c_abs' := by
      ext α; by_cases hα : α = 0 <;> simp [c_abs', c_abs, hα]
    have hd_cp_eq : d_cp = r • q_ρ' := by
      ext α; by_cases hα : α = 0
      · simp [d_cp, q_ρ', hα]
      · simp only [d_cp, q_ρ', q_ρ, ite_eq_right_iff.mpr fun hc ↦ (hα hc).elim,
          Pi.smul_apply, smul_eq_mul]
        rw [mul_div_assoc', hρ_mul α]
    have hρ_rep : IsKMomentRepresentingMeasure Set.univ
        (fun α ↦ (multiFactorial α : ℝ) * q_ρ α) ρ := by
      rw [isKMomentRepresentingMeasure_iff]; refine ⟨subset_univ _, fun α ↦ ?_⟩
      rw [IntegrableOn, setIntegral_univ, Measure.restrict_univ]
      have hfac : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
      exact ⟨hρ_int α, by simp [q_ρ, mul_div_cancel₀ _ hfac]⟩
    have hcp_sum : compoundPoissonSemigroup ν₀ 1 =
        Measure.sum fun m : ℕ ↦
          ENNReal.ofReal (Real.exp (-r) * r ^ m / (m.factorial : ℝ)) • ρ.convolutionPower m := by
      simpa [r, ρ] using compoundPoissonSemigroup_eq_sum ν₀ 1
    let w : ℕ → ℝ := fun m ↦ Real.exp (-r) * r ^ m / (m.factorial : ℝ)
    have hw_nn : ∀ m, 0 ≤ w m := fun m ↦ by positivity
    let μ_term : ℕ → Measure (EuclideanSpace ℝ (Fin n)) :=
      fun m ↦ ENNReal.ofReal (w m) • ρ.convolutionPower m
    rw [isKMomentRepresentingMeasure_iff]; refine ⟨subset_univ _, fun γ ↦ ?_⟩
    rw [IntegrableOn, setIntegral_univ, Measure.restrict_univ, hcp_sum]
    have hpow_rep := constDiffOp_representingMeasure_convolutionPower hρ_rep
    have hpow_abs := fun m ↦ integrable_abs_convolutionPower_le hρ_int c_abs (fun _ ↦ rfl) m γ
    have hint_term : ∀ m, Integrable (euclidMonomialEval γ) (μ_term m) := fun m ↦
      ((hpow_rep m).integrable γ).smul_measure ENNReal.ofReal_lt_top.ne
    have hsumm : Summable fun m : ℕ ↦ ∫ x, ‖euclidMonomialEval γ x‖ ∂(μ_term m) := by
      have hle : ∀ m : ℕ, ∫ x, ‖euclidMonomialEval γ x‖ ∂(μ_term m) ≤
          ∑ j ∈ Finset.range ((γ.sum fun _ k ↦ k) + 1),
            ((multiFactorial γ : ℝ) * multiConvPow c_abs' j γ) * (w m * (m.choose j : ℝ)) := by
        intro m
        change ∫ x, |euclidMonomialEval γ x| ∂(ENNReal.ofReal (w m) • ρ.convolutionPower m) ≤ _
        rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hw_nn m)]
        refine (mul_le_mul_of_nonneg_left (hpow_abs m).2 (hw_nn m)).trans_eq ?_
        rw [hc_split, multiConvPow_one_add_eq_sum (by simp [c_abs']) m γ, Finset.mul_sum,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hle
        (summable_sum fun j _ ↦ (hasSum_poisson_mul_choose r j).summable.mul_left _)
    have hint_sum := integrable_sum_measure hint_term hsumm
    refine ⟨hint_sum, ?_⟩; rw [integral_sum_measure hint_sum]
    have hterm_eq : ∀ m : ℕ, ∫ x, euclidMonomialEval γ x ∂(μ_term m) =
        ∑ j ∈ Finset.range ((γ.sum fun _ k ↦ k) + 1),
          (w m * (m.choose j : ℝ)) * ((multiFactorial γ : ℝ) * multiConvPow q_ρ' j γ) := fun m ↦ by
      change ∫ x, euclidMonomialEval γ x ∂(ENNReal.ofReal (w m) • ρ.convolutionPower m) = _
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hw_nn m),
        ← (hpow_rep m).eq_integral γ, hq_split, multiConvPow_one_add_eq_sum (by simp [q_ρ']) m γ,
        Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm_eq]
    have htsum := hasSum_sum (s := Finset.range ((γ.sum fun _ k ↦ k) + 1)) fun j _ ↦
      (hasSum_poisson_mul_choose r j).mul_right ((multiFactorial γ : ℝ) * multiConvPow q_ρ' j γ)
    rw [htsum.tsum_eq, hd_cp_eq, expConstSeq_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [multiConvPow_smul r q_ρ' j, Pi.smul_apply, smul_eq_mul]; ring

theorem isConstDiffRepresentingMeasure_compoundPoissonSemigroup
    {ν₀ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure ν₀]
    (hν₀_mom : ∀ α : Fin n →₀ ℕ, α ≠ 0 → Integrable (euclidMonomialEval α) ν₀) :
    IsConstDiffRepresentingMeasure
      (polyExp (constDiffOp fun β ↦
        if β = 0 then 0 else (∫ x, euclidMonomialEval β x ∂ν₀) / (multiFactorial β : ℝ))
        (constDiffOp_mem_polyExpGenSet _))
      (compoundPoissonSemigroup ν₀ 1) := by
  rw [polyExp_constDiffOp_of_zero (by simp), isConstDiffRepresentingMeasure_constDiffOp_iff]
  exact isKMomentRepresentingMeasure_compoundPoissonSemigroup hν₀_mom

private lemma integrable_one_div_one_add_norm_sq_smul
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν] :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / (1 + ‖z‖ ^ 2)) • z) ν := by
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / (1 + ‖z‖ ^ 2)) • z :=
    (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
      fun z ↦ (by positivity : 1 + ‖z‖ ^ 2 ≠ 0)).smul continuous_id
  refine Integrable.of_bound hcont.aestronglyMeasurable (1 / 2) (ae_of_all _ fun z ↦ ?_)
  have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div,
    div_le_div_iff₀ hpos zero_lt_two]
  nlinarith [sq_nonneg (‖z‖ - 1)]

private lemma integral_levyKhintchineKernel_of_isFiniteMeasure
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν]
    (u : EuclideanSpace ℝ (Fin n)) :
    (⟪∫ z, (1 / (1 + ‖z‖ ^ 2)) • z ∂ν, u⟫ : ℂ) * Complex.I +
        ∫ z, levyKhintchineKernel u z ∂ν =
      ∫ z, (Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1) ∂ν := by
  have hint_tr := integrable_one_div_one_add_norm_sq_smul ν
  let f1 : EuclideanSpace ℝ (Fin n) → ℂ := fun z ↦ Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1
  let f2 : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun z ↦ (((⟪z, u⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I)
  have h1 : Integrable f1 ν := by
    refine Integrable.of_bound (by fun_prop : Continuous f1).aestronglyMeasurable 2
      (ae_of_all _ fun z ↦ ?_)
    calc ‖Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1‖
      _ ≤ ‖Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  have hreal : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, u⟫ / (1 + ‖z‖ ^ 2)) ν := by
    simpa [innerSL_apply_apply, real_inner_smul_right, real_inner_comm, one_div, inv_mul_eq_div]
      using (innerSL ℝ (E := EuclideanSpace ℝ (Fin n)) u).integrable_comp hint_tr
  have h2 : Integrable f2 ν := hreal.ofReal.mul_const Complex.I
  have hinner : ⟪∫ z, (1 / (1 + ‖z‖ ^ 2)) • z ∂ν, u⟫ = ∫ z, ⟪z, u⟫ / (1 + ‖z‖ ^ 2) ∂ν := by
    simpa [innerSL_apply_apply, real_inner_smul_right, real_inner_comm, one_div, inv_mul_eq_div]
      using ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n)) u).integral_comp_comm hint_tr).symm
  have hI : ((∫ z, ⟪z, u⟫ / (1 + ‖z‖ ^ 2) ∂ν : ℝ) : ℂ) * Complex.I = ∫ z, f2 z ∂ν := by
    rw [← integral_complex_ofReal, ← integral_mul_const]
  have hker_eq : levyKhintchineKernel u = f1 - f2 := funext fun z ↦ levyKhintchineKernel_def u z
  rw [hinner, hI, hker_eq]; exact (integral_add h2 (h1.sub h2)).symm.trans (by simp [f1, f2])

private lemma tendsto_expConstSeq_of_tendsto {d_seq : ℕ → (Fin n →₀ ℕ) → ℝ} {d : (Fin n →₀ ℕ) → ℝ}
    (hlim : ∀ β : Fin n →₀ ℕ, Tendsto (fun k ↦ d_seq k β) atTop (𝓝 (d β)))
    (γ : Fin n →₀ ℕ) :
    Tendsto (fun k ↦ expConstSeq (d_seq k) γ) atTop (𝓝 (expConstSeq d γ)) := by
  have hpow : ∀ m : ℕ, ∀ α : Fin n →₀ ℕ,
      Tendsto (fun k ↦ multiConvPow (d_seq k) m α) atTop (𝓝 (multiConvPow d m α)) := fun m ↦ by
    induction m with
    | zero => intro α; simp
    | succ m ih =>
        intro α; simp_rw [multiConvPow_succ, multiConv_apply]
        exact tendsto_finsetSum _ fun β _ ↦ (ih β).mul (hlim (α - β))
  simp_rw [expConstSeq_def]
  exact tendsto_finsetSum _ fun m _ ↦ tendsto_const_nhds.mul (hpow m γ)

private lemma indicator_one_smul_apply {E F : Type*} [AddCommMonoid F] [Module ℝ F]
    (s : Set E) (f : E → F) (x : E) :
    s.indicator (fun _ ↦ (1 : ℝ)) x • f x = s.indicator f x := by
  by_cases hx : x ∈ s <;> simp [hx]

private lemma indicator_one_smul {E F : Type*} [AddCommMonoid F] [Module ℝ F]
    (s : Set E) (f : E → F) :
    (fun x ↦ s.indicator (fun _ ↦ (1 : ℝ)) x • f x) = s.indicator f :=
  funext (indicator_one_smul_apply s f)

private lemma tendsto_integral_restrict_one_div_succ {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E]
    [BorelSpace E] {ν : Measure E} (hν0 : ν {0} = 0) {f : E → F} (hf : Integrable f ν) :
    Tendsto (fun k : ℕ ↦ ∫ z in {z : E | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖z‖}, f z ∂ν)
      atTop (𝓝 (∫ z, f z ∂ν)) := by
  let S : ℕ → Set E := fun k ↦ {z : E | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖z‖}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hae_ne0 : ∀ᵐ z ∂ν, z ≠ 0 := by rw [ae_iff]; simpa [not_not] using hν0
  have hS_ind : ∀ᵐ z ∂ν, Tendsto (fun k ↦ (S k).indicator (fun _ ↦ (1 : ℝ)) z) atTop (𝓝 1) := by
    filter_upwards [hae_ne0] with z hz
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hz)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖z‖ :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN.le
    exact (Set.indicator_of_mem (show z ∈ S k from hle) (fun _ ↦ (1 : ℝ))).symm
  have hind_eq : ∀ k : ℕ, (∫ z in {z : E | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖z‖}, f z ∂ν) =
      ∫ z, (S k).indicator f z ∂ν := fun k ↦ (integral_indicator (hS_meas k)).symm
  simp_rw [hind_eq]
  refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖f z‖)
    (fun k ↦ hf.aestronglyMeasurable.indicator (hS_meas k)) hf.norm
    (fun k ↦ ae_of_all _ fun z ↦ norm_indicator_le_norm_self _ _) ?_
  filter_upwards [hS_ind] with z hz
  simpa only [indicator_one_smul_apply, one_smul] using hz.smul_const (f z)

/-- Forward Lévy–Khintchine moment theorem (from `{‖x‖ < 1}` cutoff triplet):
if `Q.PosSemidef` and `ν` satisfies `IsMomentLevyMeasure ν`, then
`levyKhintchineSemigroup (levyTripletOfCutoff b Q hQ ν hν.isLevyMeasure) 1` represents
$\exp(\mathrm{constDiffOp}(\mathrm{levyGeneratorOpSeq}\;b\;Q\;\nu))$. -/
theorem isKMomentRepresentingMeasure_levyKhintchineSemigroup_of_cutoff
    (b : EuclideanSpace ℝ (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : IsMomentLevyMeasure ν) :
    IsKMomentRepresentingMeasure Set.univ
      (fun α ↦ (multiFactorial α : ℝ) * expConstSeq (levyGeneratorOpSeq b Q ν) α)
      (levyKhintchineSemigroup (levyTripletOfCutoff b Q hQ ν hν.isLevyMeasure) 1) := by
  let τ := levyTripletOfCutoff b Q hQ ν hν.isLevyMeasure
  let S : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ {z : EuclideanSpace ℝ (Fin n) | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖z‖}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    (isClosed_le continuous_const continuous_norm).measurableSet
  let νk : ℕ → Measure (EuclideanSpace ℝ (Fin n)) := fun k ↦ ν.restrict (S k)
  have hνk_fin : ∀ k, IsFiniteMeasure (νk k) := fun k ↦
    hν.isLevyMeasure.isFiniteMeasure_restrict_norm_ge (ε := (1 : ℝ) / ((k : ℝ) + 1)) (by positivity)
  let bk : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ τ.drift - ∫ z, (1 / (1 + ‖z‖ ^ 2)) • z ∂(νk k)
  let μk : ℕ → Measure (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ multivariateGaussian (bk k) Q ∗ compoundPoissonSemigroup (νk k) 1
  have hμk_prob : ∀ k, IsProbabilityMeasure (μk k) := fun k ↦ by
    let := hνk_fin k; exact inferInstance
  have hint_id_νk : ∀ k, Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ z) (νk k) := fun k ↦ by
    let := hνk_fin k
    have hsq : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 + ‖z‖ ^ 2) (νk k) :=
      (integrable_const (1 : ℝ)).add
        (integrable_norm_sq_of_quad_moments fun j ↦ hν.integrable (by simp)).integrableOn
    refine hsq.mono' continuous_id.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    nlinarith [sq_nonneg (‖z‖ - 1)]
  have hνk_mom : ∀ k, ∀ α : Fin n →₀ ℕ, α ≠ 0 → Integrable (euclidMonomialEval α) (νk k) :=
    fun k α hα ↦ by
      have hpos := finsupp_degree_pos_of_ne_zero hα
      by_cases hdeg : (α.sum fun _ m ↦ m) = 1
      · obtain ⟨i, rfl⟩ := exists_single_one_of_degree_one hdeg
        simp_rw [show euclidMonomialEval (Finsupp.single i 1) = fun x ↦ x i from
          funext (euclidMonomialEval_single_one i)]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hint_id_νk k)
      · exact (hν.integrable (by omega)).integrableOn
  let d_cp : ℕ → (Fin n →₀ ℕ) → ℝ := fun k β ↦
    if β = 0 then 0 else (∫ x, euclidMonomialEval β x ∂(νk k)) / (multiFactorial β : ℝ)
  let dk : ℕ → (Fin n →₀ ℕ) → ℝ := fun k ↦ gaussianDiffSeq (bk k) Q + d_cp k
  have hμk_rep : ∀ k, IsKMomentRepresentingMeasure Set.univ
      (fun α ↦ (multiFactorial α : ℝ) * expConstSeq (dk k) α) (μk k) := fun k ↦ by
    let := hνk_fin k
    rw [show dk k = gaussianDiffSeq (bk k) Q + d_cp k from rfl,
      expConstSeq_add (gaussianDiffSeq_zero_index (bk k) Q) (by simp [d_cp])]
    exact constDiffOp_representingMeasure_conv
      (isKMomentRepresentingMeasure_multivariateGaussian (bk k) hQ)
      (isKMomentRepresentingMeasure_compoundPoissonSemigroup (hνk_mom k))
  have hdrift_lim : Tendsto (fun k ↦ bk k + ∫ z, z ∂(νk k)) atTop
      (𝓝 (b + ∫ z in {z : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖z‖}, z ∂ν)) := by
    have hshift_int := integrable_cutoff_shift hν.isLevyMeasure
    have hge1_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
        ({z : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖z‖}.indicator (fun _ ↦ (1 : ℝ)) z) • z) ν := by
      rw [indicator_one_smul]
      exact (integrableOn_vec_norm_ge_one (fun j ↦ hν.integrable (by simp))).integrable_indicator
        (isClosed_le continuous_const continuous_norm).measurableSet
    have hvec_eq : ∀ k : ℕ, bk k + ∫ z, z ∂(νk k) =
        (b + ∫ z in {z : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖z‖}, z ∂ν) +
          (∫ z, (1 / (1 + ‖z‖ ^ 2) - ({z | ‖z‖ < 1}).indicator (fun _ ↦ (1 : ℝ)) z) • z ∂ν -
            ∫ z in S k, (1 / (1 + ‖z‖ ^ 2) -
              ({z | ‖z‖ < 1}).indicator (fun _ ↦ (1 : ℝ)) z) • z ∂ν) := fun k ↦ by
      let := hνk_fin k
      have hint_tr := integrable_one_div_one_add_norm_sq_smul (νk k)
      have hge1_k : ∫ z in S k,
          ({z : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖z‖}.indicator (fun _ ↦ (1 : ℝ)) z) • z ∂ν =
          ∫ z in {z : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖z‖}, z ∂ν := by
        have hsub : {z : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖z‖} ⊆ S k := fun z (hz : 1 ≤ ‖z‖) ↦
          (div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
            (by positivity)).trans hz
        rw [← integral_indicator (hS_meas k)]
        simp_rw [indicator_one_smul, Set.indicator_indicator, Set.inter_eq_right.mpr hsub]
        exact integral_indicator (isClosed_le continuous_const continuous_norm).measurableSet
      dsimp only [bk, τ]; rw [levyTripletOfCutoff_drift, sub_add_eq_add_sub, add_sub_assoc]
      have hid_k : (∫ z, z ∂(νk k)) - ∫ z, (1 / (1 + ‖z‖ ^ 2)) • z ∂(νk k) =
          ∫ z in {z : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖z‖}, z ∂ν -
            ∫ z in S k, (1 / (1 + ‖z‖ ^ 2) -
              ({z | ‖z‖ < 1}).indicator (fun _ ↦ (1 : ℝ)) z) • z ∂ν := by
        rw [← integral_sub (hint_id_νk k) hint_tr, ← hge1_k,
          ← integral_sub hge1_int.integrableOn hshift_int.integrableOn]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
        by_cases hz : ‖z‖ < 1
        · rw [Set.indicator_of_mem (show z ∈ {z : EuclideanSpace ℝ (Fin n) | ‖z‖ < 1} from hz),
            Set.indicator_of_notMem (show z ∉ {z : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖z‖} from
              not_le.mpr hz),
            zero_smul, zero_sub, sub_smul, one_smul]; abel
        · rw [Set.indicator_of_notMem (show z ∉ {z : EuclideanSpace ℝ (Fin n) | ‖z‖ < 1} from hz),
            Set.indicator_of_mem (show z ∈ {z : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖z‖} from
              not_lt.mp hz), sub_zero, one_smul]
      rw [hid_k]; abel
    simp_rw [hvec_eq]
    let c0 := ∫ z, (1 / (1 + ‖z‖ ^ 2) -
      ({z : EuclideanSpace ℝ (Fin n) | ‖z‖ < 1}).indicator (fun _ ↦ (1 : ℝ)) z) • z ∂ν
    have hdiff0 : Tendsto (fun k ↦ c0 - ∫ z in S k, (1 / (1 + ‖z‖ ^ 2) -
        ({z | ‖z‖ < 1}).indicator (fun _ ↦ (1 : ℝ)) z) • z ∂ν) atTop (𝓝 (c0 - c0)) :=
      tendsto_const_nhds.sub
        (tendsto_integral_restrict_one_div_succ hν.measure_singleton_zero hshift_int)
    rw [sub_self] at hdiff0
    simpa only [add_zero] using tendsto_const_nhds.add hdiff0
  have hdk_lim : ∀ β : Fin n →₀ ℕ,
      Tendsto (fun k ↦ dk k β) atTop (𝓝 (levyGeneratorOpSeq b Q ν β)) := fun β ↦ by
    by_cases hβ0 : β = 0
    · subst hβ0; simp [dk, d_cp]
    · by_cases hdeg1 : (β.sum fun _ m ↦ m) = 1
      · obtain ⟨i, rfl⟩ := exists_single_one_of_degree_one hdeg1
        have hcoord : ∀ k, dk k (Finsupp.single i 1) = (bk k + ∫ z, z ∂(νk k)) i := fun k ↦ by
          have hproj : (∫ z, z ∂(νk k)) i = ∫ z, z i ∂(νk k) :=
            ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hint_id_νk k)).symm
          dsimp only [dk, d_cp, Pi.add_apply]
          rw [gaussianDiffSeq_single_one,
            ite_eq_right_iff.mpr fun h ↦ (Finsupp.single_ne_zero.mpr one_ne_zero h).elim]
          simp_rw [euclidMonomialEval_single_one]
          rw [multiFactorial_single, Nat.factorial_one, Nat.cast_one, div_one, ← hproj]; rfl
        simp_rw [hcoord]
        have hvec_eq_i : (b + ∫ z in {z : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖z‖}, z ∂ν) i =
            levyGeneratorOpSeq b Q ν (Finsupp.single i 1) := by
          have hproj : (∫ z in {z : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖z‖}, z ∂ν) i =
              ∫ z in {z : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖z‖}, z i ∂ν :=
            ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
              (integrableOn_vec_norm_ge_one fun j ↦ hν.integrable (by simp))).symm
          simp only [PiLp.add_apply, levyGeneratorOpSeq_single_one, hproj]
        rw [← hvec_eq_i]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto _).comp hdrift_lim
      · have hpos := finsupp_degree_pos_of_ne_zero hβ0
        have h2 : 2 ≤ (β.sum fun _ m ↦ m) := by omega
        have hgb : ∀ k, gaussianDiffSeq (bk k) Q β = gaussianDiffSeq b Q β := fun k ↦ by
          rw [gaussianDiffSeq_def, gaussianDiffSeq_def]; dsimp only
          have hz : ∀ v : EuclideanSpace ℝ (Fin n),
              (∑ i : Fin n, if β = Finsupp.single i 1 then v i else 0) = 0 := fun v ↦
            Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ by
              rw [h, finsupp_degree_single_one] at h2; omega
          rw [hz (bk k), hz b]
        have hlim_dcp : Tendsto (fun k ↦ d_cp k β) atTop (𝓝 (jumpDiffSeq ν β)) := by
          simp_rw [d_cp, ite_eq_right_iff.mpr fun hc ↦ (hβ0 hc).elim,
            jumpDiffSeq_of_two_le ν h2]
          exact (tendsto_integral_restrict_one_div_succ hν.measure_singleton_zero
            (hν.integrable h2)).div_const _
        simp_rw [dk, Pi.add_apply, hgb]
        rw [levyGeneratorOpSeq_def, Pi.add_apply]
        exact tendsto_const_nhds.add hlim_dcp
  have hchar : ∀ u : EuclideanSpace ℝ (Fin n),
      Tendsto (fun k ↦ charFun (μk k) u) atTop (𝓝 (charFun (levyKhintchineSemigroup τ 1) u)) :=
    fun u ↦ by
      have hchar_k : ∀ k : ℕ, charFun (μk k) u =
          Complex.exp ((⟪τ.drift, u⟫ : ℂ) * Complex.I -
            (((1 / 2 : ℝ) * (u.ofLp ⬝ᵥ Q.mulVec u.ofLp) : ℝ) : ℂ) +
            ∫ z in S k, levyKhintchineKernel u z ∂ν) := fun k ↦ by
        let := hνk_fin k
        rw [charFun_conv, charFun_multivariateGaussian hQ,
          charFun_compoundPoissonSemigroup (νk k) 1 u, ← Complex.exp_add]
        congr 1
        have hinner : ⟪u, bk k⟫ = ⟪τ.drift, u⟫ - ⟪∫ z, (1 / (1 + ‖z‖ ^ 2)) • z ∂(νk k), u⟫ := by
          change ⟪u, τ.drift - ∫ z, (1 / (1 + ‖z‖ ^ 2)) • z ∂(νk k)⟫ = _
          rw [inner_sub_right, real_inner_comm u τ.drift, real_inner_comm u]
        rw [hinner]; push_cast; simp only [one_mul]
        rw [← integral_levyKhintchineKernel_of_isFiniteMeasure (νk k) u]; ring
      simp_rw [hchar_k]
      have hlim_ker := tendsto_integral_restrict_one_div_succ hν.measure_singleton_zero
        (integrable_levyKhintchineKernel hν.isLevyMeasure u)
      rw [charFun_levyKhintchineSemigroup, NNReal.coe_one, Complex.ofReal_one, one_mul,
        levyKhintchineExponent_def]
      dsimp only [τ]
      rw [levyTripletOfCutoff_cov, levyTripletOfCutoff_levyMeasure]
      exact ((Complex.continuous_exp.comp
        (continuous_const.add continuous_id)).tendsto _).comp hlim_ker
  let μseq : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := fun k ↦ ⟨μk k, hμk_prob k⟩
  have hcont0 : ContinuousAt (fun u ↦ charFun (levyKhintchineSemigroup τ 1) u) 0 := by
    simp_rw [charFun_levyKhintchineSemigroup, NNReal.coe_one, Complex.ofReal_one, one_mul]
    exact (Complex.continuous_exp.comp (continuous_levyKhintchineExponent τ)).continuousAt
  obtain ⟨μ₀, ⟨hchar₀, hweak₀⟩, _⟩ :=
    TauCeti.exists_probabilityMeasure_of_tendsto_charFun (μ := μseq) hcont0 hchar
  have hμ₀_eq : (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) = levyKhintchineSemigroup τ 1 :=
    Measure.ext_of_charFun hchar₀
  have hweak : ∀ g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ,
      Tendsto (fun k ↦ ∫ x, g x ∂(μk k)) atTop
        (𝓝 (∫ x, g x ∂(levyKhintchineSemigroup τ 1))) := fun g ↦ by
    rw [← hμ₀_eq]; exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak₀) g
  exact isKMomentRepresentingMeasure_of_weak_limit hμk_rep hweak fun α ↦
    tendsto_const_nhds.mul (tendsto_expConstSeq_of_tendsto hdk_lim α)

theorem isConstDiffRepresentingMeasure_levyKhintchineSemigroup_of_cutoff
    (b : EuclideanSpace ℝ (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : IsMomentLevyMeasure ν) :
    IsConstDiffRepresentingMeasure
      (polyExp (constDiffOp (levyGeneratorOpSeq b Q ν)) (constDiffOp_mem_polyExpGenSet _))
      (levyKhintchineSemigroup (levyTripletOfCutoff b Q hQ ν hν.isLevyMeasure) 1) := by
  rw [polyExp_constDiffOp_of_zero (levyGeneratorOpSeq_zero_index b Q ν),
    isConstDiffRepresentingMeasure_constDiffOp_iff]
  exact isKMomentRepresentingMeasure_levyKhintchineSemigroup_of_cutoff b hQ hν

/-- Forward Lévy–Khintchine moment theorem for an arbitrary `LevyTriplet` whose Lévy measure
admits finite absolute moments of every order $|\alpha| \ge 2$. -/
theorem isKMomentRepresentingMeasure_levyKhintchineSemigroup (τ : LevyTriplet n)
    (hν : IsMomentLevyMeasure τ.levyMeasure) :
    IsKMomentRepresentingMeasure Set.univ
      (fun α ↦ (multiFactorial α : ℝ) *
        expConstSeq (levyGeneratorOpSeq (cutoffDriftOfLevyTriplet τ) τ.cov τ.levyMeasure) α)
      (levyKhintchineSemigroup τ 1) := by
  have h := isKMomentRepresentingMeasure_levyKhintchineSemigroup_of_cutoff
    (cutoffDriftOfLevyTriplet τ) τ.cov_posSemidef hν
  rwa [levyTripletOfCutoff_cutoffDriftOfLevyTriplet] at h

theorem isConstDiffRepresentingMeasure_levyKhintchineSemigroup (τ : LevyTriplet n)
    (hν : IsMomentLevyMeasure τ.levyMeasure) :
    IsConstDiffRepresentingMeasure
      (polyExp (constDiffOp (levyGeneratorOpSeq (cutoffDriftOfLevyTriplet τ) τ.cov τ.levyMeasure))
        (constDiffOp_mem_polyExpGenSet _))
      (levyKhintchineSemigroup τ 1) := by
  rw [polyExp_constDiffOp_of_zero (levyGeneratorOpSeq_zero_index _ _ _),
    isConstDiffRepresentingMeasure_constDiffOp_iff]
  exact isKMomentRepresentingMeasure_levyKhintchineSemigroup τ hν

end MomentRepresentations

/-! ### 4. Converse Lévy-measure moment finiteness -/

section ConverseLevyMoments

variable {n : ℕ}

private lemma lintegral_norm_two_mul_compoundPoisson_lt_top
    {ν_big : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure ν_big]
    (hP : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 * k))
      ∂(compoundPoissonSemigroup ν_big 1) < ∞)
    (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 * k)) ∂ν_big < ∞ := by
  by_cases h0 : ν_big Set.univ = 0
  · simp [Measure.measure_univ_eq_zero.mp h0]
  · let ρ : Measure (EuclideanSpace ℝ (Fin n)) := ProbabilityTheory.cond ν_big Set.univ
    let r : ℝ := ν_big.real Set.univ
    have hρ_eq : ρ = (ν_big Set.univ)⁻¹ • ν_big := by
      ext s hs; rw [ProbabilityTheory.cond_apply MeasurableSet.univ, Set.univ_inter,
        smul_apply, smul_eq_mul]
    have hν_eq : ν_big = ENNReal.ofReal r • ρ := by
      rw [hρ_eq, smul_smul, show ENNReal.ofReal r = ν_big Set.univ from by
          rw [show r = (ν_big Set.univ).toReal from rfl,
            ENNReal.ofReal_toReal (measure_ne_top ν_big Set.univ)],
        ENNReal.mul_inv_cancel h0 (measure_ne_top ν_big Set.univ), one_smul]
    have hP_sum : compoundPoissonSemigroup ν_big 1 =
        Measure.sum fun m : ℕ ↦
          ENNReal.ofReal (Real.exp (-r) * r ^ m / (m.factorial : ℝ)) • ρ.convolutionPower m := by
      simpa [r, ρ] using compoundPoissonSemigroup_eq_sum ν_big 1
    have hle1 : ENNReal.ofReal (Real.exp (-r)) • ν_big ≤ compoundPoissonSemigroup ν_big 1 := by
      rw [hP_sum]
      refine le_trans ?_ (Measure.le_sum (fun m : ℕ ↦
        ENNReal.ofReal (Real.exp (-r) * r ^ m / (m.factorial : ℝ)) • ρ.convolutionPower m) 1)
      rw [Measure.convolutionPower_one, Nat.factorial_one, Nat.cast_one, div_one, pow_one,
        ENNReal.ofReal_mul (Real.exp_pos (-r)).le, mul_smul, hν_eq]
    have hlint_le : ENNReal.ofReal (Real.exp (-r)) *
        ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 * k)) ∂ν_big ≤
        ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 * k)) ∂(compoundPoissonSemigroup ν_big 1) :=
      (lintegral_smul_measure _ _).symm.trans_le (lintegral_mono' hle1 le_rfl)
    have hexp_ne0 : ENNReal.ofReal (Real.exp (-r)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos (-r))).ne'
    exact lt_top_iff_ne_top.mpr fun htop ↦ by
      have hbot := lt_of_le_of_lt hlint_le (hP k)
      rw [htop, ENNReal.mul_top hexp_ne0] at hbot; exact lt_irrefl ∞ hbot

private lemma lintegral_norm_two_mul_conv_left_lt_top
    (P Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (k : ℕ) (hPQ : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ (2 * k)) ∂(P ∗ Q) < ∞) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 * k)) ∂P < ∞ := by
  have huniv : (⋃ N : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) N) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, Set.mem_univ,
      iff_true]
    exact exists_nat_ge ‖x‖
  have hlim : Tendsto (fun N : ℕ ↦ Q (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) N))
      atTop (𝓝 1) := by
    rw [← measure_univ (μ := Q), ← huniv]
    exact tendsto_measure_iUnion_atTop fun _ _ hij ↦
      Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hij)
  obtain ⟨N, hN⟩ := (hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))).exists
  let R : ℝ := (N : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  have hQR : (1 / 2 : ℝ≥0∞) ≤ Q (Metric.closedBall 0 R) :=
    hN.le.trans (measure_mono (Metric.closedBall_subset_closedBall (by linarith)))
  have hmeas_f : Measurable fun z : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (‖z‖ ^ (2 * k)) :=
    ENNReal.measurable_ofReal.comp (continuous_norm.pow (2 * k)).measurable
  have hadd_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1 + p.2) :=
    continuous_fst.add continuous_snd |>.measurable
  have hconv_eq : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ (2 * k)) ∂(P ∗ Q) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x + y‖ ^ (2 * k)) ∂Q ∂P := by
    change ∫⁻ z, ENNReal.ofReal (‖z‖ ^ (2 * k)) ∂((P.prod Q).map fun p ↦ p.1 + p.2) = _
    rw [lintegral_map hmeas_f hadd_meas]
    exact lintegral_prod (fun p ↦ ENNReal.ofReal (‖p.1 + p.2‖ ^ (2 * k)))
      (hmeas_f.comp hadd_meas).aemeasurable
  let c : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * k))
  have hc_ne0 : c ≠ 0 := mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let bigSet : Set (EuclideanSpace ℝ (Fin n)) := {x | 2 * R ≤ ‖x‖}
  have hbig_meas : MeasurableSet bigSet :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hbig_le : c * ∫⁻ x in bigSet, ENNReal.ofReal (‖x‖ ^ (2 * k)) ∂P ≤
      ∫⁻ z, ENNReal.ofReal (‖z‖ ^ (2 * k)) ∂(P ∗ Q) := by
    rw [hconv_eq, ← lintegral_const_mul c hmeas_f]
    refine (setLIntegral_mono' hbig_meas fun x hx ↦ ?_).trans (setLIntegral_le_lintegral _ _)
    have h2R : 2 * R ≤ ‖x‖ := hx
    have hy_le : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * k)) * ENNReal.ofReal (‖x‖ ^ (2 * k)) ≤
          ENNReal.ofReal (‖x + y‖ ^ (2 * k)) := fun y hy ↦ by
      have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have hnorm : (1 / 2 : ℝ) * ‖x‖ ≤ ‖x + y‖ := by
        have htri : ‖x‖ ≤ ‖x + y‖ + ‖-y‖ := by
          simpa [add_neg_cancel_right] using norm_add_le (x + y) (-y)
        rw [norm_neg] at htri; linarith
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hnorm (2 * k))
    calc c * ENNReal.ofReal (‖x‖ ^ (2 * k))
      _ = (1 / 2 : ℝ≥0∞) *
          (ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * k)) * ENNReal.ofReal (‖x‖ ^ (2 * k))) := by ring
      _ ≤ Q (Metric.closedBall 0 R) *
          (ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * k)) * ENNReal.ofReal (‖x‖ ^ (2 * k))) := by gcongr
      _ = ∫⁻ _ in Metric.closedBall 0 R,
            ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * k)) * ENNReal.ofReal (‖x‖ ^ (2 * k)) ∂Q := by
          rw [setLIntegral_const]; ring
      _ ≤ ∫⁻ y in Metric.closedBall 0 R, ENNReal.ofReal (‖x + y‖ ^ (2 * k)) ∂Q :=
          setLIntegral_mono' Metric.isClosed_closedBall.measurableSet hy_le
      _ ≤ ∫⁻ y, ENNReal.ofReal (‖x + y‖ ^ (2 * k)) ∂Q := setLIntegral_le_lintegral _ _
  have hbig_lt : ∫⁻ x in bigSet, ENNReal.ofReal (‖x‖ ^ (2 * k)) ∂P < ∞ :=
    lt_top_iff_ne_top.mpr fun htop ↦ by
      have hbot := lt_of_le_of_lt hbig_le hPQ
      rw [htop, ENNReal.mul_top hc_ne0] at hbot; exact lt_irrefl ∞ hbot
  have hsmall_lt : ∫⁻ x in bigSetᶜ, ENNReal.ofReal (‖x‖ ^ (2 * k)) ∂P < ∞ := by
    have hle : ∫⁻ x in bigSetᶜ, ENNReal.ofReal (‖x‖ ^ (2 * k)) ∂P ≤
        ENNReal.ofReal ((2 * R) ^ (2 * k)) := by
      calc ∫⁻ x in bigSetᶜ, ENNReal.ofReal (‖x‖ ^ (2 * k)) ∂P
        _ ≤ ∫⁻ _ in bigSetᶜ, ENNReal.ofReal ((2 * R) ^ (2 * k)) ∂P :=
            setLIntegral_mono' hbig_meas.compl fun x hx ↦
              ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
                (show ‖x‖ < 2 * R by simpa [bigSet] using hx).le _)
        _ = ENNReal.ofReal ((2 * R) ^ (2 * k)) * P bigSetᶜ :=
            setLIntegral_const bigSetᶜ (ENNReal.ofReal ((2 * R) ^ (2 * k)))
        _ ≤ ENNReal.ofReal ((2 * R) ^ (2 * k)) * 1 := by
            gcongr; exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
        _ = ENNReal.ofReal ((2 * R) ^ (2 * k)) := mul_one _
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  rw [← lintegral_add_compl _ hbig_meas]
  exact ENNReal.add_lt_top.mpr ⟨hbig_lt, hsmall_lt⟩

/-- Converse Lévy-measure moment finiteness: if `levyKhintchineSemigroup τ 1` integrates every
monomial `euclidMonomialEval α`, then `τ.levyMeasure` integrates `|euclidMonomialEval α x|` for
every multi-index `α` with $|\alpha| \ge 2$, and hence satisfies `IsMomentLevyMeasure`. -/
theorem isMomentLevyMeasure_of_integrable_levyKhintchineSemigroup (τ : LevyTriplet n)
    (hμ : ∀ α : Fin n →₀ ℕ, Integrable (euclidMonomialEval α) (levyKhintchineSemigroup τ 1)) :
    IsMomentLevyMeasure τ.levyMeasure := by
  let μ := levyKhintchineSemigroup τ 1
  have hint_poly : ∀ p : MvPolynomial (Fin n) ℝ,
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x p) μ := fun p ↦ by
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x p) =
        fun x ↦ ∑ α ∈ p.support, p.coeff α * euclidMonomialEval α x := by
      ext x; conv_lhs => rw [MvPolynomial.as_sum p]
      simp only [map_sum, eval_monomial_eq_mul_euclidMonomialEval]
    rw [hfun]; exact integrable_finsetSum _ fun α _ ↦ (hμ α).const_mul _
  have hint_norm_even : ∀ k : ℕ, ∫⁻ z, ENNReal.ofReal (‖z‖ ^ (2 * k)) ∂μ < ∞ := fun k ↦ by
    let p : MvPolynomial (Fin n) ℝ := (∑ i : Fin n, (MvPolynomial.X i) ^ 2) ^ k
    have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (2 * k)) =
        fun z : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval z p := by
      ext z; rw [pow_mul, EuclideanSpace.norm_sq_eq]
      simp only [p, map_pow, map_sum, MvPolynomial.eval_X]
      exact congrArg (· ^ k) (Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs])
    have hfin := (heq ▸ hint_poly p).hasFiniteIntegral
    rwa [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z ↦
      pow_nonneg (norm_nonneg z) _)] at hfin
  let ν_big := bigJumpMeasure τ.levyMeasure 1
  have hν_big_fin := isFiniteMeasure_bigJumpMeasure τ.isLevyMeasure zero_lt_one
  have hfac_eq := levyKhintchineSemigroup_eq_conv_bigJump τ zero_lt_one 1
  have hν_big_finpow := lintegral_norm_two_mul_compoundPoisson_lt_top fun k ↦
    lintegral_norm_two_mul_conv_left_lt_top (compoundPoissonSemigroup ν_big 1)
      (levyKhintchineSemigroup (τ.smallJump 1) 1) k (hfac_eq ▸ hint_norm_even k)
  refine isMomentLevyMeasure_mk τ.isLevyMeasure.measure_singleton_zero fun α hα ↦ ?_
  rw [integrable_abs_euclidMonomialEval_iff]
  have hsmall : IntegrableOn (euclidMonomialEval α) {x | ‖x‖ < 1} τ.levyMeasure := by
    refine τ.isLevyMeasure.integrable_min_one_norm_sq.integrableOn.mono'
      (continuous_euclidMonomialEval α).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (isOpen_lt continuous_norm continuous_const).measurableSet]
      with x hx
    have hx1 : ‖x‖ < 1 := hx
    rw [Real.norm_eq_abs, min_eq_right (by nlinarith [norm_nonneg x])]
    exact (euclidMonomialEval_abs_le_norm_pow α x).trans
      (pow_le_pow_of_le_one (norm_nonneg x) hx1.le hα)
  have hbig : IntegrableOn (euclidMonomialEval α) {x | 1 ≤ ‖x‖} τ.levyMeasure := by
    let k := α.sum fun _ m ↦ m
    have hle_big : τ.levyMeasure.restrict {x | 1 ≤ ‖x‖} ≤ ν_big := by
      dsimp only [ν_big]; rw [bigJumpMeasure_def]
      split_ifs <;> [exact Measure.restrict_le_self; exact le_rfl]
    have hfin_k : ∫⁻ x, ENNReal.ofReal |euclidMonomialEval α x|
        ∂(τ.levyMeasure.restrict {x | 1 ≤ ‖x‖}) < ∞ := by
      calc ∫⁻ x, ENNReal.ofReal |euclidMonomialEval α x| ∂(τ.levyMeasure.restrict {x | 1 ≤ ‖x‖})
        _ ≤ ∫⁻ x, ENNReal.ofReal |euclidMonomialEval α x| ∂ν_big := lintegral_mono' hle_big le_rfl
        _ ≤ ∫⁻ x, (1 + ENNReal.ofReal (‖x‖ ^ (2 * k))) ∂ν_big := by
            refine lintegral_mono fun x ↦ ?_
            have hk_le : ‖x‖ ^ k ≤ 1 + ‖x‖ ^ (2 * k) := by
              rcases le_total ‖x‖ 1 with hx | hx
              · linarith [pow_le_one₀ (norm_nonneg x) hx (n := k),
                  pow_nonneg (norm_nonneg x) (2 * k)]
              · linarith [pow_le_pow_right₀ hx (show k ≤ 2 * k by omega)]
            calc ENNReal.ofReal |euclidMonomialEval α x|
              _ ≤ ENNReal.ofReal (‖x‖ ^ k) :=
                  ENNReal.ofReal_le_ofReal (euclidMonomialEval_abs_le_norm_pow α x)
              _ ≤ ENNReal.ofReal (1 + ‖x‖ ^ (2 * k)) := ENNReal.ofReal_le_ofReal hk_le
              _ = 1 + ENNReal.ofReal (‖x‖ ^ (2 * k)) := by
                  rw [ENNReal.ofReal_add zero_le_one (pow_nonneg (norm_nonneg _) _),
                    ENNReal.ofReal_one]
        _ = ∫⁻ _, (1 : ℝ≥0∞) ∂ν_big + ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 * k)) ∂ν_big :=
            lintegral_add_left measurable_const _
        _ < ∞ := ENNReal.add_lt_top.mpr ⟨by simp [measure_lt_top], hν_big_finpow k⟩
    exact (integrable_euclidMonomialEval_iff_lintegral α).mpr hfin_k
  have huniv : ({x : EuclideanSpace ℝ (Fin n) | ‖x‖ < 1} ∪ {x | 1 ≤ ‖x‖}) = Set.univ := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ lt_or_ge ‖x‖ 1⟩
  rw [← integrableOn_univ, ← huniv]; exact hsmall.union hbig

theorem integrable_abs_euclidMonomialEval_levyMeasure_of_integrable_levyKhintchineSemigroup
    (τ : LevyTriplet n)
    (hμ : ∀ α : Fin n →₀ ℕ, Integrable (euclidMonomialEval α) (levyKhintchineSemigroup τ 1))
    {α : Fin n →₀ ℕ} (hα : 2 ≤ (α.sum fun _ m ↦ m)) :
    Integrable (fun x ↦ |euclidMonomialEval α x|) τ.levyMeasure :=
  (isMomentLevyMeasure_of_integrable_levyKhintchineSemigroup τ hμ).integrable_abs hα

/-- Recovery of the Lévy generator operator sequence from a `levyKhintchineSemigroup τ 1`
representing `expConstSeq d`. -/
theorem eq_levyGeneratorOpSeq_of_representing_levyKhintchineSemigroup
    (τ : LevyTriplet n) {d : (Fin n →₀ ℕ) → ℝ} (hd0 : d 0 = 0)
    (hrep : IsKMomentRepresentingMeasure Set.univ
      (fun α ↦ (multiFactorial α : ℝ) * expConstSeq d α) (levyKhintchineSemigroup τ 1)) :
    IsMomentLevyMeasure τ.levyMeasure ∧
      d = levyGeneratorOpSeq (cutoffDriftOfLevyTriplet τ) τ.cov τ.levyMeasure := by
  have hmom := isMomentLevyMeasure_of_integrable_levyKhintchineSemigroup τ fun α ↦ hrep.integrable α
  refine ⟨hmom, ?_⟩
  have hrep2 := isKMomentRepresentingMeasure_levyKhintchineSemigroup τ hmom
  have hexp_eq : expConstSeq d =
      expConstSeq (levyGeneratorOpSeq (cutoffDriftOfLevyTriplet τ) τ.cov τ.levyMeasure) := by
    ext α
    have hfac : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
    exact mul_left_cancel₀ hfac ((hrep.eq_integral α).trans (hrep2.eq_integral α).symm)
  exact expConstSeq_injective_of_zero hd0 (levyGeneratorOpSeq_zero_index _ _ _) hexp_eq

end ConverseLevyMoments

end Papers.arxiv_2602_00967

end
