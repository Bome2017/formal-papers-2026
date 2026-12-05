module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Cai, Cole Jeznach, Xavier Tolsa,
   "Failure of dimension drop for harmonic measure on Ahlfors regular flat boundaries",
   arXiv:2610.15805, https://arxiv.org/abs/2610.15805. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15805.CorrectedGeometry

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Polynomial Profile Expansions for Sibling and Parent-Displacement Increments

Formalization of polynomial deformations $Q_p(t) = t + \sum_{\nu=1}^{M-1} P_{\nu+1,p}(t)$,
order-graded power expansions via weak and positive compositions, bivariate divided differences,
and the explicit triangular polynomial profile expansions for $\Delta_1$ and $\Delta_2$ in
Section 5.3 of Cai--Jeznach--Tolsa. Both `delta1ProfilePoly` ($A_{m,p}$) and `delta2ProfilePoly`
($B_{m,p}$) are explicit polynomials in `ℝ[X]` with triangular congruence theorems and per-order
coefficient-norm bounds depending only on `P 1, ..., P (m - 1)`. All results use standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2610_15805

open Polynomial Real Set

/-! ### Logarithm Taylor Remainder and Polynomial Norm Helpers -/

section LogAndPolyNorms

private lemma abs_neg_one_pow_div_nat_le (k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    |(-1 : ℝ) ^ k / (j : ℝ)| ≤ 1 := by
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (Nat.cast_pos.mpr hj)]
  exact div_le_one_of_le₀ (Nat.one_le_cast.mpr hj) (by positivity)

private lemma mul_sum_Icc_neg_pow (t : ℝ) :
    ∀ K : ℕ, (1 + t) * ∑ j ∈ Finset.Icc 1 K, (-t) ^ (j - 1) = 1 - (-t) ^ K
  | 0 => by simp
  | n + 1 => by
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), mul_add, mul_sum_Icc_neg_pow t n, Nat.add_sub_cancel, pow_succ]
    ring

/-- Quantitative Taylor remainder for `log |1 + u|` on `|u| ≤ 1 / 2`. -/
theorem abs_log_abs_one_add_sub_sum_le {K : ℕ} {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log |1 + u| - ∑ j ∈ Finset.Icc 1 K, ((-1 : ℝ) ^ (j + 1) / (j : ℝ)) * u ^ j| ≤
      2 * |u| ^ (K + 1) := by
  rw [abs_of_pos (by linarith [neg_abs_le u] : 0 < 1 + u)]
  let g : ℝ → ℝ := fun t ↦
    Real.log (1 + t) - ∑ j ∈ Finset.Icc 1 K, ((-1 : ℝ) ^ (j + 1) / (j : ℝ)) * t ^ j
  change |g u| ≤ 2 * |u| ^ (K + 1)
  have hg0 : g 0 = 0 := by
    dsimp only [g]; rw [add_zero, Real.log_one, Finset.sum_eq_zero fun j hj ↦ by
      rw [zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega), mul_zero], sub_zero]
  have hderiv : ∀ t : ℝ, 1 / 2 ≤ 1 + t → HasDerivAt g ((-t) ^ K / (1 + t)) t := fun t ht ↦ by
    have htpos : 0 < 1 + t := by linarith
    have hlog : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log htpos.ne'
    have hsum : HasDerivAt
        (fun x ↦ ∑ j ∈ Finset.Icc 1 K, ((-1 : ℝ) ^ (j + 1) / (j : ℝ)) * x ^ j)
        (∑ j ∈ Finset.Icc 1 K, (-t) ^ (j - 1)) t := by
      convert HasDerivAt.fun_sum fun j _ ↦
        ((hasDerivAt_pow j t).const_mul ((-1 : ℝ) ^ (j + 1) / (j : ℝ))) using 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show (-1 : ℝ) ^ (j + 1) = (-1 : ℝ) ^ (j - 1) by
        rw [show j + 1 = (j - 1) + 2 by omega, pow_add]; norm_num, neg_eq_neg_one_mul, mul_pow]
      field_simp [hjne]
    convert hlog.sub hsum using 1; field_simp [htpos.ne']; linarith [mul_sum_Icc_neg_pow t K]
  have hbound : ∀ {a b : ℝ}, |a| ≤ |u| → |b| ≤ |u| → a < b →
      |g b - g a| ≤ 2 * |u| ^ K * (b - a) := fun {a b} ha hb hab ↦ by
    have hmem : ∀ t ∈ Set.Icc a b, |t| ≤ |u| := fun t ht ↦
      abs_le.mpr ⟨by linarith [(abs_le.mp ha).1, ht.1], by linarith [(abs_le.mp hb).2, ht.2]⟩
    have hhalf : ∀ t ∈ Set.Icc a b, 1 / 2 ≤ 1 + t := fun t ht ↦ by
      linarith [neg_abs_le t, hmem t ht]
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hab
      (fun t ht ↦ (hderiv t (hhalf t ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (hhalf t
        (Set.Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt)
    have hba : 0 < b - a := sub_pos.mpr hab
    have hc_half : 1 / 2 ≤ 1 + c := hhalf c (Set.Ioo_subset_Icc_self hc)
    rw [← (eq_div_iff hba.ne').mp hslope, abs_mul, abs_of_pos hba, (hderiv c hc_half).deriv,
      abs_div, abs_pow, abs_neg, abs_of_pos (by linarith : 0 < 1 + c)]
    refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith : 0 < 1 + c)).mpr ?_) hba.le
    have := pow_le_pow_left₀ (abs_nonneg c) (hmem c (Set.Ioo_subset_Icc_self hc)) K
    nlinarith [pow_nonneg (abs_nonneg u) K]
  rcases lt_trichotomy 0 u with hu_pos | rfl | hu_neg
  · have h := hbound (by simp) le_rfl hu_pos
    rw [hg0, sub_zero, sub_zero, abs_of_pos hu_pos] at h
    rw [abs_of_pos hu_pos]; exact h.trans_eq (by rw [pow_succ]; ring)
  · simp [hg0]
  · have h := hbound le_rfl (by simp) hu_neg
    rw [hg0, zero_sub, abs_neg, zero_sub, abs_of_neg hu_neg] at h
    rw [abs_of_neg hu_neg]; exact h.trans_eq (by rw [pow_succ]; ring)

/-- Multiplicative `ℓ^∞` coefficient-norm bound for polynomial products. -/
theorem polyCoeffNorm_mul_le (P Q : ℝ[X]) :
    polyCoeffNorm (P * Q) ≤ ((P.natDegree : ℝ) + 1) * polyCoeffNorm P * polyCoeffNorm Q := by
  refine polyCoeffNorm_le_of_forall fun i _ ↦ ?_
  rw [show P * Q = ∑ j ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff j) * (Polynomial.X ^ j * Q) by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _,
    Polynomial.finsetSum_coeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ ↦ polyCoeffNorm P * polyCoeffNorm Q) fun j _ ↦ ?_).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]))
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', abs_mul]
  refine mul_le_mul (abs_coeff_le_polyCoeffNorm P j) ?_ (abs_nonneg _) (polyCoeffNorm_nonneg P)
  split_ifs; · exact abs_coeff_le_polyCoeffNorm Q (i - j)
  · rw [abs_zero]; exact polyCoeffNorm_nonneg Q

/-- Finite-sum triangle inequality for `polyCoeffNorm`. -/
theorem polyCoeffNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    polyCoeffNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyCoeffNorm (f i) :=
  polyCoeffNorm_le_of_forall fun k _ ↦ by
    rw [Polynomial.finsetSum_coeff]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ abs_coeff_le_polyCoeffNorm (f i) k)

private lemma polyC1IccNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    polyC1IccNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyC1IccNorm (f i) :=
  polyC1IccNorm_le_of_forall
    (fun _ ht ↦ by
      rw [Polynomial.eval_finsetSum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ abs_eval_le_polyC1IccNorm ht))
    (fun _ ht ↦ by
      rw [map_sum, Polynomial.eval_finsetSum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ abs_deriv_eval_le_polyC1IccNorm ht))

/-- On bounded-degree polynomials, `polyCoeffNorm` is controlled by `polyC1IccNorm`. -/
theorem exists_polyCoeffNorm_le_polyC1IccNorm (d : ℕ) :
    ∃ C > 0, ∀ P : ℝ[X], P.natDegree ≤ d → polyCoeffNorm P ≤ C * polyC1IccNorm P := by
  obtain ⟨C, hC, h⟩ := exists_coeff_bound_of_eval_Icc d
  exact ⟨C, hC, fun P hP ↦
    h P hP (polyC1IccNorm P) (polyC1IccNorm_nonneg P) fun _ ht ↦ abs_eval_le_polyC1IccNorm ht⟩

end LogAndPolyNorms

/-! ### Polynomial Deformations and Order-Graded Powers -/

section PolynomialDeformations

/-- Polynomial deformation `Q_p(t) = t + ∑_{ν=1}^{M-1} P_ν(t)`. -/
noncomputable def polyDeform (M : ℕ) (P : ℕ → ℝ[X]) : ℝ[X] :=
  Polynomial.X + ∑ ν ∈ Finset.Icc 1 (M - 1), P ν
/-- Definitional formula for `polyDeform`. -/
theorem polyDeform_def (M : ℕ) (P : ℕ → ℝ[X]) :
    polyDeform M P = Polynomial.X + ∑ ν ∈ Finset.Icc 1 (M - 1), P ν := by rfl
/-- Zero Chebyshev-node mean is preserved by `polyDeform`. -/
theorem sum_eval_polyDeform_eq_zero {N : ℕ} (hN : 1 ≤ N) (M : ℕ) {P : ℕ → ℝ[X]}
    (hP : ∀ ν ∈ Finset.Icc 1 (M - 1), ∑ k : Fin N, (P ν).eval (chebNode N k) = 0) :
    ∑ k : Fin N, (polyDeform M P).eval (chebNode N k) = 0 := by
  simp only [polyDeform_def, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Finset.sum_add_distrib, sum_chebNode_eq_zero hN, zero_add]
  rw [Finset.sum_comm]; exact Finset.sum_eq_zero hP
/-- `C^1([-1, 1])` norm bound on `polyDeform M P - X`. -/
theorem polyC1IccNorm_polyDeform_sub_X_le (M : ℕ) (P : ℕ → ℝ[X]) :
    polyC1IccNorm (polyDeform M P - Polynomial.X) ≤
      ∑ ν ∈ Finset.Icc 1 (M - 1), polyC1IccNorm (P ν) := by
  rw [polyDeform_def, add_sub_cancel_left]; exact polyC1IccNorm_sum_le _ _
/-- Uniform pointwise bound on `polyDeform M P` over `[-1, 1]`. -/
theorem abs_eval_polyDeform_le (M : ℕ) (P : ℕ → ℝ[X]) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(polyDeform M P).eval t| ≤ 1 + ∑ ν ∈ Finset.Icc 1 (M - 1), polyC1IccNorm (P ν) := by
  rw [show (polyDeform M P).eval t = t + (polyDeform M P - Polynomial.X).eval t by
    rw [Polynomial.eval_sub, Polynomial.eval_X]; ring]
  exact (abs_add_le _ _).trans (add_le_add (abs_le.mpr ht)
    ((abs_eval_le_polyC1IccNorm ht).trans (polyC1IccNorm_polyDeform_sub_X_le M P)))
/-- Order-`ν` summand of `polyDeform`: `X` at `ν = 0` and `P (ν + 1)` at `ν + 1`. -/
noncomputable def deformTerm (P : ℕ → ℝ[X]) : ℕ → ℝ[X]
  | 0 => Polynomial.X
  | ν + 1 => P (ν + 1)
/-- Order-`0` term of `deformTerm` is `Polynomial.X`. -/
@[simp] theorem deformTerm_zero (P : ℕ → ℝ[X]) : deformTerm P 0 = Polynomial.X := by rfl
/-- Positive-order term of `deformTerm` at `ν + 1` is `P (ν + 1)`. -/
@[simp] theorem deformTerm_succ (P : ℕ → ℝ[X]) (ν : ℕ) :
    deformTerm P (ν + 1) = P (ν + 1) := by rfl
/-- Rewriting `polyDeform M P` as `∑ ν ∈ Finset.range M, deformTerm P ν` for `1 ≤ M`. -/
theorem polyDeform_eq_sum_deformTerm {M : ℕ} (hM : 1 ≤ M) (P : ℕ → ℝ[X]) :
    polyDeform M P = ∑ ν ∈ Finset.range M, deformTerm P ν := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hM, deformTerm_zero, polyDeform_def,
    show Finset.Icc 1 (M - 1) = Finset.Ico 1 M by
      ext ν; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
  refine congrArg _ (Finset.sum_congr rfl fun ν hν ↦ ?_)
  obtain ⟨k, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by have := (Finset.mem_Ico.mp hν).1; omega⟩
  rw [deformTerm_succ]
/-- Degree bound `(deformTerm P ν).natDegree ≤ ν + 1`. -/
theorem natDegree_deformTerm_le {P : ℕ → ℝ[X]} {ν : ℕ}
    (h : ν = 0 ∨ (P ν).natDegree ≤ ν + 1) : (deformTerm P ν).natDegree ≤ ν + 1 := by
  cases ν with
  | zero => simp
  | succ k => rw [deformTerm_succ]; exact h.resolve_left (Nat.succ_ne_zero k)

/-- Positive `j`-part compositions of `m`: tuples `ν : Fin j → ℕ` with `ν i ≥ 1` and `∑ ν = m`. -/
def posCompositions (j m : ℕ) : Finset (Fin j → ℕ) :=
  (Fintype.piFinset fun _ : Fin j ↦ Finset.Icc 1 m).filter fun ν ↦ (∑ i : Fin j, ν i) = m
/-- Definitional formula for `posCompositions`. -/
theorem posCompositions_def (j m : ℕ) :
    posCompositions j m = (Fintype.piFinset fun _ : Fin j ↦ Finset.Icc 1 m).filter
      fun ν ↦ (∑ i : Fin j, ν i) = m := by rfl
/-- Membership characterization for `posCompositions`. -/
theorem mem_posCompositions_iff {j m : ℕ} {ν : Fin j → ℕ} :
    ν ∈ posCompositions j m ↔ (∀ i : Fin j, 1 ≤ ν i) ∧ (∑ i : Fin j, ν i) = m := by
  simp only [posCompositions_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ (h1 i).1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ⟨h1 i, ?_⟩, h2⟩⟩
  rw [← h2]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
/-- Every part of a positive composition with `j ≥ 2` parts satisfies `1 ≤ ν i < m`. -/
theorem posCompositions_val_lt_of_two_le {j m : ℕ} (hj : 2 ≤ j) {ν : Fin j → ℕ}
    (hν : ν ∈ posCompositions j m) (i : Fin j) : 1 ≤ ν i ∧ ν i < m := by
  obtain ⟨hpos, hsum⟩ := mem_posCompositions_iff.mp hν
  refine ⟨hpos i, ?_⟩
  obtain ⟨i', hi'⟩ : ∃ i' : Fin j, i' ≠ i := by
    by_cases h0 : i.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ h0 (congrArg Fin.val h).symm⟩
  have := Finset.add_sum_erase Finset.univ ν (Finset.mem_univ i)
  have : ν i' ≤ ∑ k ∈ Finset.univ.erase i, ν k :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hi', Finset.mem_univ i'⟩)
  have := hpos i'; omega
/-- Weak `d`-part compositions of `k`: tuples `α : Fin d → ℕ` with `∑ α = k`. -/
def weakCompositions (d k : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter fun α ↦ (∑ i : Fin d, α i) = k
/-- Definitional formula for `weakCompositions`. -/
theorem weakCompositions_def (d k : ℕ) :
    weakCompositions d k = (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
      fun α ↦ (∑ i : Fin d, α i) = k := by rfl
/-- Membership characterization for `weakCompositions`. -/
theorem mem_weakCompositions_iff {d k : ℕ} {α : Fin d → ℕ} :
    α ∈ weakCompositions d k ↔ (∑ i : Fin d, α i) = k := by
  simp only [weakCompositions_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
/-- Every part of a weak composition of `k` is at most `k`. -/
theorem weakCompositions_val_le {d k : ℕ} {α : Fin d → ℕ}
    (hα : α ∈ weakCompositions d k) (i : Fin d) : α i ≤ k :=
  (mem_weakCompositions_iff.mp hα) ▸
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
/-- Order-`k` homogeneous piece of `(polyDeform M P) ^ d` indexed by `weakCompositions d k`. -/
noncomputable def polyDeformPowOrder (P : ℕ → ℝ[X]) (d k : ℕ) : ℝ[X] :=
  ∑ α ∈ weakCompositions d k, ∏ i : Fin d, deformTerm P (α i)
/-- Definitional formula for `polyDeformPowOrder`. -/
theorem polyDeformPowOrder_def (P : ℕ → ℝ[X]) (d k : ℕ) :
    polyDeformPowOrder P d k =
      ∑ α ∈ weakCompositions d k, ∏ i : Fin d, deformTerm P (α i) := by rfl
/-- Order-`0` piece of `(polyDeform M P) ^ d` is `Polynomial.X ^ d`. -/
@[simp] theorem polyDeformPowOrder_zero (P : ℕ → ℝ[X]) (d : ℕ) :
    polyDeformPowOrder P d 0 = Polynomial.X ^ d := by
  rw [polyDeformPowOrder_def, show weakCompositions d 0 = {fun _ : Fin d ↦ 0} by
    ext α; simp only [mem_weakCompositions_iff, Finset.mem_singleton, Finset.sum_eq_zero_iff,
      Finset.mem_univ, true_implies, funext_iff], Finset.sum_singleton]; simp
/-- Triangular congruence: `polyDeformPowOrder P d k` depends only on `P 1, ..., P k`. -/
theorem polyDeformPowOrder_congr {P P' : ℕ → ℝ[X]} {d k : ℕ}
    (h : ∀ ν, 1 ≤ ν → ν ≤ k → P ν = P' ν) :
    polyDeformPowOrder P d k = polyDeformPowOrder P' d k := by
  rw [polyDeformPowOrder_def, polyDeformPowOrder_def]
  refine Finset.sum_congr rfl fun α hα ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  have hi := weakCompositions_val_le hα i
  cases hαi : α i with
  | zero => rfl
  | succ ν => rw [deformTerm_succ, deformTerm_succ]; exact h (ν + 1) (Nat.succ_pos ν) (by omega)
/-- Degree bound `(polyDeformPowOrder P d k).natDegree ≤ d + k`. -/
theorem natDegree_polyDeformPowOrder_le {P : ℕ → ℝ[X]} {d k : ℕ}
    (hdeg : ∀ ν, 1 ≤ ν → ν ≤ k → (P ν).natDegree ≤ ν + 1) :
    (polyDeformPowOrder P d k).natDegree ≤ d + k := by
  rw [polyDeformPowOrder_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα ↦
    (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
      natDegree_deformTerm_le (by
        rcases Nat.eq_zero_or_pos (α i) with h0 | hpos
        · exact Or.inl h0
        · exact Or.inr (hdeg (α i) hpos (weakCompositions_val_le hα i)))).trans_eq
      (by simp [Finset.sum_add_distrib, mem_weakCompositions_iff.mp hα, add_comm]))
/-- Order-graded decomposition of `(polyDeform M P) ^ d` into orders `0, ..., K` plus tail. -/
theorem polyDeform_pow_eq_sum_orders {M : ℕ} (hM : 1 ≤ M) (P : ℕ → ℝ[X]) (d K : ℕ) (hK : K < M) :
    (polyDeform M P) ^ d =
      (∑ k ∈ Finset.range (K + 1), polyDeformPowOrder P d k) +
        ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range M).filter
          (fun α ↦ K < ∑ i : Fin d, α i), ∏ i : Fin d, deformTerm P (α i) := by
  set Pi := Fintype.piFinset fun _ : Fin d ↦ Finset.range M
  rw [polyDeform_eq_sum_deformTerm hM P, Finset.sum_pow',
    ← Finset.sum_filter_add_sum_filter_not Pi (fun α ↦ ∑ i : Fin d, α i ≤ K)]
  congr 1
  · rw [← Finset.sum_fiberwise_of_maps_to (s := Pi.filter (fun α ↦ ∑ i : Fin d, α i ≤ K))
      (t := Finset.range (K + 1)) (g := fun α : Fin d → ℕ ↦ ∑ i, α i)
      (fun α hα ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hα).2))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [polyDeformPowOrder_def]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext α; simp only [Finset.mem_filter, Pi, Fintype.mem_piFinset, Finset.mem_range,
      mem_weakCompositions_iff]
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine ⟨fun ⟨_, hsum⟩ ↦ hsum, fun hsum ↦ ⟨⟨fun i ↦ ?_, by omega⟩, hsum⟩⟩
    have := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext α; simp [not_le]
/-- Per-order coefficient-norm bound for `polyDeformPowOrder P d k` using `B : ℕ → ℝ`. -/
theorem polyCoeffNorm_polyDeformPowOrder_le (d k : ℕ) (B : ℕ → ℝ) (hB : ∀ ν, 0 ≤ B ν) :
    ∃ C > 0, ∀ {τ : ℝ}, 0 ≤ τ → ∀ P : ℕ → ℝ[X],
      (∀ ν, 1 ≤ ν → ν ≤ k → (P ν).natDegree ≤ ν + 1 ∧ polyC1IccNorm (P ν) ≤ B ν * τ ^ ν) →
        polyCoeffNorm (polyDeformPowOrder P d k) ≤ C * τ ^ k := by
  obtain ⟨C₀, hC₀, hEval⟩ := exists_coeff_bound_of_eval_Icc (d + k)
  let B' : ℕ → ℝ := fun ν ↦ if ν = 0 then 1 else B ν
  have hB' : ∀ ν, 0 ≤ B' ν := fun ν ↦ by dsimp only [B']; split_ifs; exacts [zero_le_one, hB ν]
  let M_B : ℝ := ∑ α ∈ weakCompositions d k, ∏ i : Fin d, B' (α i)
  have hMB : 0 ≤ M_B := Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hB' _
  refine ⟨C₀ * M_B + 1, by positivity, fun {τ} hτ P hP ↦ ?_⟩
  have hdeg := natDegree_polyDeformPowOrder_le (d := d) fun ν h1 h2 ↦ (hP ν h1 h2).1
  have hpt : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |(polyDeformPowOrder P d k).eval t| ≤ M_B * τ ^ k :=
    fun t ht ↦ by
      rw [polyDeformPowOrder_def, Polynomial.eval_finsetSum, show M_B * τ ^ k =
        ∑ α ∈ weakCompositions d k, (∏ i : Fin d, B' (α i)) * τ ^ k by rw [Finset.sum_mul]]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα ↦ ?_)
      rw [Polynomial.eval_prod, Finset.abs_prod]
      have hprod : ∏ i : Fin d, |(deformTerm P (α i)).eval t| ≤
          ∏ i : Fin d, (B' (α i) * τ ^ α i) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
          cases hαi : α i with
          | zero => simpa [B'] using abs_le.mpr ht
          | succ ν =>
            have hle := weakCompositions_val_le hα i
            rw [deformTerm_succ, show B' (ν + 1) = B (ν + 1) by simp [B']]
            exact (abs_eval_le_polyC1IccNorm ht).trans (hP (ν + 1) (Nat.succ_pos ν) (by omega)).2
      exact hprod.trans_eq (by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mem_weakCompositions_iff.mp hα])
  nlinarith [hEval _ hdeg (M_B * τ ^ k) (by positivity) hpt, pow_nonneg hτ k]
/-- Pointwise bound on the order-`> K` tail of `(polyDeform M P) ^ d` on `[-1, 1]`. -/
theorem abs_eval_polyDeform_pow_tail_le {M : ℕ} (hM : 1 ≤ M) (d K : ℕ) (hK : K < M)
    {C_P : ℝ} (hCP : 0 ≤ C_P) :
    ∃ C > 0, ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ 1 → ∀ P : ℕ → ℝ[X],
      (∀ ν ∈ Finset.Icc 1 (M - 1), polyC1IccNorm (P ν) ≤ C_P * τ ^ ν) →
      ∀ {t : ℝ}, t ∈ Set.Icc (-1 : ℝ) 1 →
        |((polyDeform M P) ^ d - ∑ k ∈ Finset.range (K + 1), polyDeformPowOrder P d k).eval t| ≤
          C * τ ^ (K + 1) := by
  let L : ℝ := C_P + 1
  have hL : 1 ≤ L := by linarith
  refine ⟨(M : ℝ) ^ d * L ^ d + 1, by positivity, fun {τ} hτ0 hτ1 P hP {t} ht ↦ ?_⟩
  rw [polyDeform_pow_eq_sum_orders hM P d K hK, add_sub_cancel_left, Polynomial.eval_finsetSum]
  set tail := (Fintype.piFinset fun _ : Fin d ↦ Finset.range M).filter
    (fun α ↦ K < ∑ i : Fin d, α i)
  have hterm : ∀ α ∈ tail, |(∏ i : Fin d, deformTerm P (α i)).eval t| ≤ L ^ d * τ ^ (K + 1) :=
    fun α hα ↦ by
      obtain ⟨hpi, hgt⟩ := Finset.mem_filter.mp hα
      rw [Polynomial.eval_prod, Finset.abs_prod]
      have h1 : ∏ i : Fin d, |(deformTerm P (α i)).eval t| ≤ ∏ i : Fin d, (L * τ ^ α i) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
          have hi_lt : α i < M := Finset.mem_range.mp (Fintype.mem_piFinset.mp hpi i)
          cases hαi : α i with
          | zero => simpa using (abs_le.mpr ht).trans hL
          | succ ν =>
            rw [deformTerm_succ]
            exact ((abs_eval_le_polyC1IccNorm ht).trans
              (hP (ν + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos ν, by omega⟩))).trans
              (mul_le_mul_of_nonneg_right (by linarith : C_P ≤ L) (pow_nonneg hτ0 _))
      refine h1.trans ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ0 hτ1 hgt) (by positivity)
  have hcard : (tail.card : ℝ) ≤ (M : ℝ) ^ d := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (by simp [Fintype.card_piFinset])
  have hsum : ∑ α ∈ tail, |(∏ i : Fin d, deformTerm P (α i)).eval t| ≤
      (tail.card : ℝ) * (L ^ d * τ ^ (K + 1)) :=
    (Finset.sum_le_sum hterm).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have hbound : (tail.card : ℝ) * (L ^ d * τ ^ (K + 1)) ≤ (M : ℝ) ^ d * (L ^ d * τ ^ (K + 1)) := by
    gcongr
  have h1 := (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans hbound)
  nlinarith [pow_nonneg hτ0 (K + 1)]

end PolynomialDeformations

/-! ### Bivariate Divided Differences and Expansion of `Δ₁` -/

section Delta1Expansion

/-- Evaluation of a bivariate polynomial `F : ℝ[X][X]` at `(t, s)` (`t` inner, `s` outer). -/
noncomputable def evalBivar (F : ℝ[X][X]) (t s : ℝ) : ℝ :=
  (F.map (Polynomial.evalRingHom t)).eval s
/-- Definitional formula for `evalBivar`. -/
theorem evalBivar_def (F : ℝ[X][X]) (t s : ℝ) :
    evalBivar F t s = (F.map (Polynomial.evalRingHom t)).eval s := by rfl
private noncomputable def evalBivarHom (t s : ℝ) : ℝ[X][X] →+* ℝ :=
  (Polynomial.evalRingHom s).comp (Polynomial.mapRingHom (Polynomial.evalRingHom t))
/-- Additivity of `evalBivar`. -/
@[simp] theorem evalBivar_add (F G : ℝ[X][X]) (t s : ℝ) :
    evalBivar (F + G) t s = evalBivar F t s + evalBivar G t s := (evalBivarHom t s).map_add F G
/-- Multiplicativity of `evalBivar`. -/
@[simp] theorem evalBivar_mul (F G : ℝ[X][X]) (t s : ℝ) :
    evalBivar (F * G) t s = evalBivar F t s * evalBivar G t s := (evalBivarHom t s).map_mul F G
/-- Evaluation of a monomial `Polynomial.monomial b p` under `evalBivar`. -/
@[simp] theorem evalBivar_monomial (b : ℕ) (p : ℝ[X]) (t s : ℝ) :
    evalBivar (Polynomial.monomial b p) t s = p.eval t * s ^ b := by
  rw [evalBivar_def, Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.coe_evalRingHom]
/-- Evaluation of a scalar constant `C (C c)` under `evalBivar`. -/
@[simp] theorem evalBivar_C_C (c t s : ℝ) :
    evalBivar (Polynomial.C (Polynomial.C c)) t s = c := by
  rw [evalBivar_def, Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom,
    Polynomial.eval_C]
private lemma evalBivar_finsetSum {ι : Type*} (S : Finset ι) (f : ι → ℝ[X][X]) (t s : ℝ) :
    evalBivar (∑ i ∈ S, f i) t s = ∑ i ∈ S, evalBivar (f i) t s := map_sum (evalBivarHom t s) f S
private lemma evalBivar_finsetProd {ι : Type*} (S : Finset ι) (f : ι → ℝ[X][X]) (t s : ℝ) :
    evalBivar (∏ i ∈ S, f i) t s = ∏ i ∈ S, evalBivar (f i) t s := map_prod (evalBivarHom t s) f S

/-- Bivariate divided-difference polynomial `D_P(t, s) = (P(t) - P(s)) / (t - s)`. -/
noncomputable def divDiffPoly (P : ℝ[X]) : ℝ[X][X] :=
  ∑ r ∈ Finset.Icc 1 P.natDegree, ∑ b ∈ Finset.range r,
    Polynomial.monomial b (Polynomial.C (P.coeff r) * Polynomial.X ^ (r - 1 - b))
/-- Definitional formula for `divDiffPoly`. -/
theorem divDiffPoly_def (P : ℝ[X]) :
    divDiffPoly P = ∑ r ∈ Finset.Icc 1 P.natDegree, ∑ b ∈ Finset.range r,
      Polynomial.monomial b (Polynomial.C (P.coeff r) * Polynomial.X ^ (r - 1 - b)) := by rfl
/-- Fundamental divided-difference identity `D_P(t, s) * (t - s) = P(t) - P(s)`. -/
theorem evalBivar_divDiffPoly_mul_sub (P : ℝ[X]) (t s : ℝ) :
    evalBivar (divDiffPoly P) t s * (t - s) = P.eval t - P.eval s := by
  rw [divDiffPoly_def, evalBivar_finsetSum, Finset.sum_mul]
  have hterm : ∀ r ∈ Finset.Icc 1 P.natDegree, evalBivar (∑ b ∈ Finset.range r,
      Polynomial.monomial b (Polynomial.C (P.coeff r) * Polynomial.X ^ (r - 1 - b))) t s *
      (t - s) = P.coeff r * (t ^ r - s ^ r) := fun r _ ↦ by
    rw [evalBivar_finsetSum]
    simp only [evalBivar_monomial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, mul_assoc, ← Finset.mul_sum]
    rw [show ∑ b ∈ Finset.range r, t ^ (r - 1 - b) * s ^ b =
        ∑ b ∈ Finset.range r, t ^ b * s ^ (r - 1 - b) by
      rw [← Finset.sum_range_reflect (fun b ↦ t ^ b * s ^ (r - 1 - b)) r]
      exact Finset.sum_congr rfl fun b hb ↦ by
        have := Finset.mem_range.mp hb; rw [show r - 1 - (r - 1 - b) = b by omega], geom_sum₂_mul]
  rw [Finset.sum_congr rfl hterm, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
    ← Finset.sum_sub_distrib, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos P.natDegree)]
  simp only [pow_zero, sub_self, zero_add]
  rw [show Finset.Ico 1 (P.natDegree + 1) = Finset.Icc 1 P.natDegree by
    ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Quotient identity `D_P(t, s) = (P(t) - P(s)) / (t - s)` for distinct `t ≠ s`. -/
theorem evalBivar_divDiffPoly_eq_div (P : ℝ[X]) {t s : ℝ} (hne : t ≠ s) :
    evalBivar (divDiffPoly P) t s = (P.eval t - P.eval s) / (t - s) :=
  (eq_div_iff (sub_ne_zero.mpr hne)).mpr (evalBivar_divDiffPoly_mul_sub P t s)
/-- Uniform bound `|D_P(t, s)| ≤ polyC1IccNorm P` for `t, s ∈ [-1, 1]`. -/
theorem abs_evalBivar_divDiffPoly_le (P : ℝ[X]) {t s : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    |evalBivar (divDiffPoly P) t s| ≤ polyC1IccNorm P := by
  have hmvt : ∀ {a b : ℝ}, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → a < b →
      |(P.eval b - P.eval a) / (b - a)| ≤ polyC1IccNorm P := fun {a b} ha hb hab ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun x ↦ P.eval x) hab
      P.differentiable.continuous.continuousOn P.differentiable.differentiableOn
    rw [← hslope, (P.hasDerivAt c).deriv]
    exact abs_deriv_eval_le_polyC1IccNorm ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩
  rcases lt_trichotomy t s with hts | rfl | hst
  · rw [evalBivar_divDiffPoly_eq_div P hts.ne, show (P.eval t - P.eval s) / (t - s) =
      (P.eval s - P.eval t) / (s - t) by
        field_simp [sub_ne_zero.mpr hts.ne, sub_ne_zero.mpr hts.ne']; ring]
    exact hmvt ht hs hts
  · have hdiag : evalBivar (divDiffPoly P) t t = P.derivative.eval t := by
      rw [divDiffPoly_def, evalBivar_finsetSum, Finset.sum_congr rfl fun r _ ↦ by
        rw [evalBivar_finsetSum, Finset.sum_congr rfl (g := fun _ ↦ P.coeff r * t ^ (r - 1))
          fun b hb ↦ by
            have := Finset.mem_range.mp hb
            simp only [evalBivar_monomial, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X, mul_assoc, ← pow_add,
              Nat.sub_add_cancel (by omega : b ≤ r - 1)],
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
      conv_rhs => rw [P.as_sum_range_C_mul_X_pow, map_sum, Polynomial.eval_finsetSum]
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos P.natDegree)]
      simp only [pow_zero, mul_one, Polynomial.derivative_C, Polynomial.eval_zero, zero_add]
      rw [show Finset.Ico 1 (P.natDegree + 1) = Finset.Icc 1 P.natDegree by
        ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [Polynomial.derivative_X_pow]; ring
    rw [hdiag]; exact abs_deriv_eval_le_polyC1IccNorm ht
  · rw [evalBivar_divDiffPoly_eq_div P hst.ne']; exact hmvt hs ht hst

private def totalDegLe (F : ℝ[X][X]) (D : ℕ) : Prop :=
  ∀ a b, (F.coeff b).coeff a ≠ 0 → a + b ≤ D
private lemma totalDegLe_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ[X][X]} {D : ℕ}
    (hf : ∀ i ∈ s, totalDegLe (f i) D) : totalDegLe (∑ i ∈ s, f i) D := fun a b h ↦ by
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff] at h
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h; exact hf i hi a b hne
private lemma totalDegLe_mul {F G : ℝ[X][X]} {D₁ D₂ : ℕ} (hF : totalDegLe F D₁)
    (hG : totalDegLe G D₂) : totalDegLe (F * G) (D₁ + D₂) := fun a b h ↦ by
  rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff] at h
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Polynomial.coeff_mul] at hne
  obtain ⟨y, hy, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have := Finset.mem_antidiagonal.mp hx; have := Finset.mem_antidiagonal.mp hy
  have := hF y.1 x.1 (left_ne_zero_of_mul hne')
  have := hG y.2 x.2 (right_ne_zero_of_mul hne'); omega
private lemma totalDegLe_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ[X][X]} {D : ι → ℕ}
    (hf : ∀ i ∈ s, totalDegLe (f i) (D i)) : totalDegLe (∏ i ∈ s, f i) (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a b h; rw [Finset.prod_empty, Polynomial.coeff_one] at h
    split_ifs at h with hb0
    · subst hb0; rw [Polynomial.coeff_one] at h; by_cases ha : a = 0 <;> simp [ha] at h ⊢
    · simp at h
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact totalDegLe_mul (hf x (Finset.mem_insert_self x s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma totalDegLe_divDiffPoly {P : ℝ[X]} {ν : ℕ} (hP : P.natDegree ≤ ν + 1) :
    totalDegLe (divDiffPoly P) ν := by
  rw [divDiffPoly_def]; refine totalDegLe_sum _ fun r hr ↦ totalDegLe_sum _ fun b hb a k h ↦ ?_
  rw [Polynomial.coeff_monomial, Finsupp.single_apply] at h; split_ifs at h with hbk
  · subst hbk; rw [Polynomial.coeff_C_mul_X_pow] at h; split_ifs at h with ha
    · have := (Finset.mem_Icc.mp hr).2; have := Finset.mem_range.mp hb; omega
    · exact absurd rfl h
  · simp at h

/-- Summing a bivariate polynomial `F(t, s)` over `s = chebNode N ℓ` for `ℓ ≠ k` via power sums. -/
noncomputable def sumChebSecond (N : ℕ) (F : ℝ[X][X]) : ℝ[X] :=
  ∑ b ∈ Finset.range (F.natDegree + 1),
    F.coeff b * (Polynomial.C (chebPowerSum N b) - Polynomial.X ^ b)
/-- Definitional formula for `sumChebSecond`. -/
theorem sumChebSecond_def (N : ℕ) (F : ℝ[X][X]) :
    sumChebSecond N F = ∑ b ∈ Finset.range (F.natDegree + 1),
      F.coeff b * (Polynomial.C (chebPowerSum N b) - Polynomial.X ^ b) := by rfl
private lemma eval_sumChebSecond_any (N : ℕ) (F : ℝ[X][X]) (t : ℝ) :
    (sumChebSecond N F).eval t =
      (∑ ℓ : Fin N, evalBivar F t (chebNode N ℓ)) - evalBivar F t t := by
  have hevalB : ∀ s : ℝ, evalBivar F t s =
      ∑ b ∈ Finset.range (F.natDegree + 1), (F.coeff b).eval t * s ^ b := fun s ↦ by
    conv_lhs => rw [F.as_sum_range]
    rw [evalBivar_finsetSum]
    exact Finset.sum_congr rfl fun b _ ↦ evalBivar_monomial b (F.coeff b) t s
  rw [sumChebSecond_def, Polynomial.eval_finsetSum, hevalB t]
  simp_rw [hevalB]; rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, chebPowerSum_def]; rw [mul_sub, Finset.mul_sum]
/-- Evaluation of `sumChebSecond N F` at `chebNode N k` sums `evalBivar F` over `ℓ ≠ k`. -/
theorem eval_sumChebSecond (N : ℕ) (F : ℝ[X][X]) (k : Fin N) :
    (sumChebSecond N F).eval (chebNode N k) =
      ∑ ℓ ∈ Finset.univ.erase k, evalBivar F (chebNode N k) (chebNode N ℓ) := by
  rw [eval_sumChebSecond_any, ← Finset.add_sum_erase Finset.univ
    (fun ℓ ↦ evalBivar F (chebNode N k) (chebNode N ℓ)) (Finset.mem_univ k), add_sub_cancel_left]
private lemma natDegree_sumChebSecond_le (N : ℕ) {F : ℝ[X][X]} {D : ℕ} (hF : totalDegLe F D) :
    (sumChebSecond N F).natDegree ≤ D := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun a ha ↦ ?_
  rw [sumChebSecond_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [mul_sub, Polynomial.coeff_sub, mul_comm (F.coeff b), Polynomial.coeff_C_mul,
    Polynomial.coeff_mul_X_pow']
  have h1 : (F.coeff b).coeff a = 0 := by by_contra hne; have := hF a b hne; omega
  have h2 : (if b ≤ a then (F.coeff b).coeff (a - b) else 0) = 0 := by
    split_ifs with hba
    · by_contra hne; have := hF (a - b) b hne; omega
    · rfl
  rw [h1, mul_zero, h2, sub_self]
/-- Agreement of `sumChebSecond N (divDiffPoly P)` with `chebCorrOp N P` at Chebyshev nodes. -/
theorem sumChebSecond_divDiffPoly {N : ℕ} (hN : 1 ≤ N) (P : ℝ[X]) (k : Fin N) :
    (sumChebSecond N (divDiffPoly P)).eval (chebNode N k) =
      (chebCorrOp N P).eval (chebNode N k) := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have hq0 : chebNode 1 k = 0 := by
      rw [Subsingleton.elim k 0, chebNode_def, chebAngle_def]; simp [Real.cos_pi_div_two]
    rw [eval_sumChebSecond,
      show (Finset.univ.erase k : Finset (Fin 1)) = ∅ by ext x; simp [Subsingleton.elim x k],
      Finset.sum_empty, hq0, chebCorrOp_def, Polynomial.eval_finsetSum]
    refine (Finset.sum_eq_zero fun d hd ↦ ?_).symm
    have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Nat.cast_one]
    rw [Finset.sum_eq_zero fun ν hν ↦ by
        rw [chebPowerSum_def, Finset.univ_unique, Finset.sum_singleton,
          show (default : Fin 1) = k from Subsingleton.elim _ _, hq0,
          zero_pow (by have := (Finset.mem_Ico.mp hν).1; omega), zero_mul], add_zero]
    rcases eq_or_lt_of_le hd1 with rfl | hd2
    · simp
    · rw [zero_pow (by omega), mul_zero, mul_zero]
  · rw [eval_sumChebSecond, eval_chebCorrOp_eq_sum hN2]
    exact Finset.sum_congr rfl fun ℓ hℓ ↦
      evalBivar_divDiffPoly_eq_div P ((chebNode_inj hN).ne (Finset.mem_erase.mp hℓ).1.symm)

/-- Bivariate nonlinear profile polynomial of order `m` appearing in the expansion of `Δ₁`. -/
noncomputable def delta1ProfileBivar (P : ℕ → ℝ[X]) (m : ℕ) : ℝ[X][X] :=
  ∑ j ∈ Finset.Icc 2 m, Polynomial.C (Polynomial.C ((-1 : ℝ) ^ (j + 1) / (j : ℝ))) *
    ∑ ν ∈ posCompositions j m, ∏ i : Fin j, divDiffPoly (P (ν i))
/-- Definitional formula for `delta1ProfileBivar`. -/
theorem delta1ProfileBivar_def (P : ℕ → ℝ[X]) (m : ℕ) :
    delta1ProfileBivar P m = ∑ j ∈ Finset.Icc 2 m,
      Polynomial.C (Polynomial.C ((-1 : ℝ) ^ (j + 1) / (j : ℝ))) *
        ∑ ν ∈ posCompositions j m, ∏ i : Fin j, divDiffPoly (P (ν i)) := by rfl
/-- Explicit polynomial profile `A_{m,p}` in the expansion of `Δ₁`. -/
noncomputable def delta1ProfilePoly (N : ℕ) (P : ℕ → ℝ[X]) (m : ℕ) : ℝ[X] :=
  sumChebSecond N (delta1ProfileBivar P m)
/-- Definitional formula for `delta1ProfilePoly`. -/
theorem delta1ProfilePoly_def (N : ℕ) (P : ℕ → ℝ[X]) (m : ℕ) :
    delta1ProfilePoly N P m = sumChebSecond N (delta1ProfileBivar P m) := by rfl
/-- At order `m = 1`, the nonlinear `Δ₁` profile vanishes identically. -/
@[simp] theorem delta1ProfilePoly_one (N : ℕ) (P : ℕ → ℝ[X]) : delta1ProfilePoly N P 1 = 0 := by
  simp [delta1ProfilePoly_def, delta1ProfileBivar_def, sumChebSecond_def]
/-- Triangular congruence: `delta1ProfilePoly N P m` depends only on `P 1, ..., P (m - 1)`. -/
theorem delta1ProfilePoly_congr (N : ℕ) {P P' : ℕ → ℝ[X]} {m : ℕ}
    (h : ∀ ν, 1 ≤ ν → ν < m → P ν = P' ν) :
    delta1ProfilePoly N P m = delta1ProfilePoly N P' m := by
  rw [delta1ProfilePoly_def, delta1ProfilePoly_def, delta1ProfileBivar_def,
    delta1ProfileBivar_def]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ congrArg _ (Finset.sum_congr rfl fun ν hν ↦
    Finset.prod_congr rfl fun i _ ↦ ?_)
  have hi := posCompositions_val_lt_of_two_le (Finset.mem_Icc.mp hj).1 hν i
  rw [h (ν i) hi.1 hi.2]
/-- Degree bound `(delta1ProfilePoly N P m).natDegree ≤ m`. -/
theorem natDegree_delta1ProfilePoly_le (N : ℕ) {P : ℕ → ℝ[X]} {m : ℕ}
    (hdeg : ∀ ν, 1 ≤ ν → ν < m → (P ν).natDegree ≤ ν + 1) :
    (delta1ProfilePoly N P m).natDegree ≤ m := by
  rw [delta1ProfilePoly_def]; refine natDegree_sumChebSecond_le N ?_
  rw [delta1ProfileBivar_def]; refine totalDegLe_sum _ fun j hj ↦ ?_
  have hc : totalDegLe (Polynomial.C (Polynomial.C ((-1 : ℝ) ^ (j + 1) / (j : ℝ)))) 0 := by
    intro a b h; rw [Polynomial.coeff_C] at h
    split_ifs at h with hb0
    · subst hb0; rw [Polynomial.coeff_C] at h; by_cases ha : a = 0 <;> simp [ha] at h ⊢
    · simp at h
  simpa only [zero_add] using totalDegLe_mul hc (totalDegLe_sum _ fun ν hν ↦ by
    rw [← (mem_posCompositions_iff.mp hν).2]
    exact totalDegLe_prod Finset.univ fun i _ ↦ totalDegLe_divDiffPoly (hdeg (ν i)
      (posCompositions_val_lt_of_two_le (Finset.mem_Icc.mp hj).1 hν i).1
      (posCompositions_val_lt_of_two_le (Finset.mem_Icc.mp hj).1 hν i).2))
/-- Per-order coefficient-norm bound for `delta1ProfilePoly N P m` using `B : ℕ → ℝ`. -/
theorem polyCoeffNorm_delta1ProfilePoly_le (m : ℕ) (B : ℕ → ℝ) (hB : ∀ ν, 0 ≤ B ν) :
    ∃ C > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {τ : ℝ}, 0 ≤ τ → ∀ P : ℕ → ℝ[X],
      (∀ ν, 1 ≤ ν → ν < m → (P ν).natDegree ≤ ν + 1 ∧ polyC1IccNorm (P ν) ≤ B ν * τ ^ ν) →
        polyCoeffNorm (delta1ProfilePoly N P m) ≤ C * (N : ℝ) * τ ^ m := by
  obtain ⟨C₀, hC₀, hEval⟩ := exists_coeff_bound_of_eval_Icc m
  let M_B : ℝ := ∑ j ∈ Finset.Icc 2 m, ∑ ν ∈ posCompositions j m, ∏ i : Fin j, B (ν i)
  have hMB : 0 ≤ M_B :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hB _
  refine ⟨2 * C₀ * M_B + 1, by positivity, fun {N} hN {τ} hτ P hP ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hdeg := natDegree_delta1ProfilePoly_le N fun ν h1 h2 ↦ (hP ν h1 h2).1
  have hbivar : ∀ {t s : ℝ}, t ∈ Set.Icc (-1 : ℝ) 1 → s ∈ Set.Icc (-1 : ℝ) 1 →
      |evalBivar (delta1ProfileBivar P m) t s| ≤ M_B * τ ^ m := fun {t s} ht hs ↦ by
    rw [delta1ProfileBivar_def, evalBivar_finsetSum, show M_B * τ ^ m =
      ∑ j ∈ Finset.Icc 2 m, (∑ ν ∈ posCompositions j m, ∏ i : Fin j, B (ν i)) * τ ^ m by
        rw [Finset.sum_mul]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [evalBivar_mul, evalBivar_C_C, abs_mul, evalBivar_finsetSum]
    refine ((mul_le_mul_of_nonneg_right (abs_neg_one_pow_div_nat_le (j + 1) (by omega))
      (abs_nonneg _)).trans_eq (one_mul _)).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν hν ↦ ?_)
    rw [evalBivar_finsetProd, Finset.abs_prod]
    have hprod : ∏ i : Fin j, |evalBivar (divDiffPoly (P (ν i))) t s| ≤
        ∏ i : Fin j, (B (ν i) * τ ^ ν i) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
        have hi := posCompositions_val_lt_of_two_le hj2 hν i
        exact (abs_evalBivar_divDiffPoly_le (P (ν i)) ht hs).trans (hP (ν i) hi.1 hi.2).2
    exact hprod.trans_eq (by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, (mem_posCompositions_iff.mp hν).2])
  have hpt : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |(delta1ProfilePoly N P m).eval t| ≤ (2 * M_B * (N : ℝ)) * τ ^ m := fun t ht ↦ by
    rw [delta1ProfilePoly_def, eval_sumChebSecond_any]
    have h1 : |∑ ℓ : Fin N, evalBivar (delta1ProfileBivar P m) t (chebNode N ℓ)| ≤
        (N : ℝ) * (M_B * τ ^ m) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
        (g := fun _ ↦ M_B * τ ^ m) fun ℓ _ ↦ hbivar ht (chebNode_mem_Icc ℓ)).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]))
    have h2 := hbivar ht ht
    have h3 := abs_sub (∑ ℓ : Fin N, evalBivar (delta1ProfileBivar P m) t (chebNode N ℓ))
      (evalBivar (delta1ProfileBivar P m) t t)
    nlinarith [mul_nonneg hMB (pow_nonneg hτ m)]
  nlinarith [hEval _ hdeg ((2 * M_B * (N : ℝ)) * τ ^ m) (by positivity) hpt,
    mul_nonneg hNpos.le (pow_nonneg hτ m)]

private lemma sum_Icc_C_P_tau_le {M : ℕ} {C_P τ : ℝ} (hCP : 0 ≤ C_P) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {f : ℕ → ℝ} (hf : ∀ ν ∈ Finset.Icc 1 (M - 1), f ν ≤ C_P * τ ^ ν) :
    ∑ ν ∈ Finset.Icc 1 (M - 1), f ν ≤ (M : ℝ) * C_P * τ := by
  calc ∑ ν ∈ Finset.Icc 1 (M - 1), f ν
      ≤ ∑ _ν ∈ Finset.Icc 1 (M - 1), C_P * τ := Finset.sum_le_sum fun ν hν ↦ (hf ν hν).trans
        (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hτ0 hτ1
          (Finset.mem_Icc.mp hν).1).trans_eq (pow_one _)) hCP)
    _ = ((M - 1 : ℕ) : ℝ) * (C_P * τ) := by simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    _ ≤ (M : ℝ) * C_P * τ := by
        have : ((M - 1 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr (Nat.sub_le M 1)
        nlinarith [mul_nonneg hCP hτ0]

private lemma log_sum_pair_error {M : ℕ} (hM : 2 ≤ M) {C_P τ : ℝ} (hCP : 0 < C_P)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (htau_small : (M : ℝ) * C_P * τ ≤ 1 / 2)
    {P : ℕ → ℝ[X]} {t s : ℝ}
    (hD : ∀ ν ∈ Finset.Icc 1 (M - 1), |evalBivar (divDiffPoly (P ν)) t s| ≤ C_P * τ ^ ν) :
    |Real.log |1 + ∑ ν ∈ Finset.Icc 1 (M - 1), evalBivar (divDiffPoly (P ν)) t s| -
      ∑ m ∈ Finset.Icc 1 (M - 1),
        (evalBivar (divDiffPoly (P m)) t s + evalBivar (delta1ProfileBivar P m) t s)| ≤
      (2 * ((M : ℝ) * C_P) ^ M + ∑ j ∈ Finset.Icc 1 (M - 1), ((M : ℝ) * C_P) ^ j) * τ ^ M := by
  let D : ℕ → ℝ := fun ν ↦ evalBivar (divDiffPoly (P ν)) t s
  let u : ℝ := ∑ ν ∈ Finset.Icc 1 (M - 1), D ν
  let c : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ (j + 1) / (j : ℝ)
  let tail : ∀ j : ℕ, Finset (Fin j → ℕ) := fun j ↦
    (Fintype.piFinset fun _ : Fin j ↦ Finset.Icc 1 (M - 1)).filter (fun ν ↦ M ≤ ∑ i : Fin j, ν i)
  have hu_le : |u| ≤ (M : ℝ) * C_P * τ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (sum_Icc_C_P_tau_le hCP.le hτ0 hτ1 hD)
  have hlog := abs_log_abs_one_add_sub_sum_le (K := M - 1) (hu_le.trans htau_small)
  rw [show M - 1 + 1 = M by omega] at hlog
  have hlog_le : 2 * |u| ^ M ≤ (2 * ((M : ℝ) * C_P) ^ M) * τ ^ M := by
    have := pow_le_pow_left₀ (abs_nonneg _) hu_le M; rw [mul_pow] at this; linarith
  have hexpand : ∀ j ∈ Finset.Icc 1 (M - 1), u ^ j =
      (∑ m ∈ Finset.Icc 1 (M - 1), ∑ ν ∈ posCompositions j m, ∏ i : Fin j, D (ν i)) +
        ∑ ν ∈ tail j, ∏ i : Fin j, D (ν i) := fun j hj ↦ by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    set Pj := Fintype.piFinset fun _ : Fin j ↦ Finset.Icc 1 (M - 1)
    rw [show u ^ j = ∑ ν ∈ Pj, ∏ i : Fin j, D (ν i) by dsimp only [u]; rw [Finset.sum_pow'],
      ← Finset.sum_filter_add_sum_filter_not Pj (fun ν ↦ ∑ i : Fin j, ν i < M)]
    congr 1
    · rw [← Finset.sum_fiberwise_of_maps_to (s := Pj.filter (fun ν ↦ ∑ i : Fin j, ν i < M))
        (t := Finset.Icc 1 (M - 1)) (g := fun ν : Fin j → ℕ ↦ ∑ i, ν i) (fun ν hν ↦ by
          obtain ⟨hpi, hlt⟩ := Finset.mem_filter.mp hν
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hpi
            ⟨0, by omega⟩)).1.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ _)), by omega⟩)]
      refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext ν; simp only [Finset.mem_filter, Pj, Fintype.mem_piFinset, Finset.mem_Icc,
        mem_posCompositions_iff]
      have hm2 := (Finset.mem_Icc.mp hm).2
      refine ⟨fun ⟨⟨h1, _⟩, hsum⟩ ↦ ⟨fun i ↦ (h1 i).1, hsum⟩,
        fun ⟨h1, hsum⟩ ↦ ⟨⟨fun i ↦ ⟨h1 i, ?_⟩, by omega⟩, hsum⟩⟩
      have := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext ν; simp [tail, Pj, not_lt]
  have hgroup : ∑ j ∈ Finset.Icc 1 (M - 1), c j *
        ∑ m ∈ Finset.Icc 1 (M - 1), ∑ ν ∈ posCompositions j m, ∏ i : Fin j, D (ν i) =
      ∑ m ∈ Finset.Icc 1 (M - 1), (D m + evalBivar (delta1ProfileBivar P m) t s) := by
    rw [Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have hcut : ∑ j ∈ Finset.Icc 1 (M - 1), c j * ∑ ν ∈ posCompositions j m, ∏ i : Fin j, D (ν i) =
        ∑ j ∈ Finset.Icc 1 m, c j * ∑ ν ∈ posCompositions j m, ∏ i : Fin j, D (ν i) := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hm2) fun j hj hjnot ↦ ?_).symm
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hgt : m < j := by rw [Finset.mem_Icc] at hjnot; omega
      rw [show posCompositions j m = ∅ by
        ext ν; simp only [mem_posCompositions_iff, Finset.notMem_empty, iff_false, not_and]
        intro hpos hsum
        have : j ≤ ∑ i : Fin j, ν i :=
          (show j = ∑ _i : Fin j, 1 by simp).trans_le (Finset.sum_le_sum fun i _ ↦ hpos i)
        omega, Finset.sum_empty, mul_zero]
    rw [hcut, show Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    congr 1
    · rw [show posCompositions 1 m = {fun _ : Fin 1 ↦ m} by
        ext ν; simp only [mem_posCompositions_iff, Finset.mem_singleton, Finset.univ_unique,
          Finset.sum_singleton, funext_iff, Fin.forall_fin_one]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩, Finset.sum_singleton]; dsimp [c]; norm_num
    · rw [delta1ProfileBivar_def, evalBivar_finsetSum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [evalBivar_mul, evalBivar_C_C, evalBivar_finsetSum]
      exact congrArg _ (Finset.sum_congr rfl fun ν _ ↦
        (evalBivar_finsetProd Finset.univ _ _ _).symm)
  have htail_le : |∑ j ∈ Finset.Icc 1 (M - 1), c j * ∑ ν ∈ tail j, ∏ i : Fin j, D (ν i)| ≤
      (∑ j ∈ Finset.Icc 1 (M - 1), ((M : ℝ) * C_P) ^ j) * τ ^ M := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [abs_mul]
    refine ((mul_le_mul_of_nonneg_right (abs_neg_one_pow_div_nat_le (j + 1)
      (Finset.mem_Icc.mp hj).1) (abs_nonneg _)).trans_eq (one_mul _)).trans ?_
    have hterm : ∀ ν ∈ tail j, |∏ i : Fin j, D (ν i)| ≤ C_P ^ j * τ ^ M := fun ν hν ↦ by
      obtain ⟨hpi, hge⟩ := Finset.mem_filter.mp hν
      rw [Finset.abs_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
        hD (ν i) (Fintype.mem_piFinset.mp hpi i)).trans ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ0 hτ1 hge) (by positivity)
    have hcard : ((tail j).card : ℝ) ≤ (M : ℝ) ^ j := by
      exact_mod_cast ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
        (by simp [Fintype.card_piFinset, Nat.card_Icc])).trans
        (Nat.pow_le_pow_left (Nat.sub_le M 1) j)
    have hsum : ∑ ν ∈ tail j, |∏ i : Fin j, D (ν i)| ≤ ((tail j).card : ℝ) * (C_P ^ j * τ ^ M) :=
      (Finset.sum_le_sum hterm).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans ?_)
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by rw [mul_pow]; ring)
  have hsplit : ∑ j ∈ Finset.Icc 1 (M - 1), c j * u ^ j =
      (∑ m ∈ Finset.Icc 1 (M - 1), (D m + evalBivar (delta1ProfileBivar P m) t s)) +
        ∑ j ∈ Finset.Icc 1 (M - 1), c j * ∑ ν ∈ tail j, ∏ i : Fin j, D (ν i) := by
    rw [← hgroup, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hexpand j hj, mul_add]
  change |Real.log |1 + u| - ∑ m ∈ Finset.Icc 1 (M - 1), _| ≤ _
  rw [show Real.log |1 + u| - ∑ m ∈ Finset.Icc 1 (M - 1),
        (D m + evalBivar (delta1ProfileBivar P m) t s) =
      (Real.log |1 + u| - ∑ j ∈ Finset.Icc 1 (M - 1), c j * u ^ j) +
        ∑ j ∈ Finset.Icc 1 (M - 1), c j * ∑ ν ∈ tail j, ∏ i : Fin j, D (ν i) by linarith]
  exact (abs_add_le _ _).trans ((add_le_add (hlog.trans hlog_le) htail_le).trans_eq (by ring))

/-- Polynomial profile expansion for the sibling interaction term `Δ₁`. -/
theorem lemma_delta1_profile {M : ℕ} (hM : 2 ≤ M) {C_P : ℝ} (hCP : 0 < C_P) :
    ∃ ε₀ > 0, ∃ C_A > 0, ∃ C_E > 0,
      ∀ {N : ℕ}, 2 ≤ N → ∀ {r : ℝ}, 0 < r → tauParam N r ≤ ε₀ →
        ∀ {n : ℕ} {a : ∀ k, (Fin k → Fin N) → ℝ} {Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ}
          {p : Fin n → Fin N} {P : ℕ → ℝ[X]},
          0 < treeScale r a n p →
          (∀ k : Fin N, Q n p (chebNode N k) = (polyDeform M P).eval (chebNode N k)) →
          (∀ ν ∈ Finset.Icc 1 (M - 1),
            (P ν).natDegree ≤ ν + 1 ∧ polyC1IccNorm (P ν) ≤ C_P * (tauParam N r) ^ ν) →
          (∀ m ∈ Finset.Icc 1 (M - 1),
            (delta1ProfilePoly N P m).natDegree ≤ m ∧
              polyCoeffNorm (delta1ProfilePoly N P m) ≤ C_A * (N : ℝ) * (tauParam N r) ^ m) ∧
          ∀ k : Fin N,
            |djjDelta1 r a Q n p k -
              (((N : ℝ) - 1) * Real.log (treeScale r a n p) + chebInteractionMax N +
                chebProfile N k +
                ∑ m ∈ Finset.Icc 1 (M - 1),
                  ((chebCorrOp N (P m)).eval (chebNode N k) +
                    (delta1ProfilePoly N P m).eval (chebNode N k)))| ≤
              C_E * (N : ℝ) * (tauParam N r) ^ M := by
  choose C_Am hCAm_pos hCAm using fun m : ℕ ↦
    polyCoeffNorm_delta1ProfilePoly_le m (fun _ ↦ C_P) (fun _ ↦ hCP.le)
  set C_A : ℝ := (∑ m ∈ Finset.Icc 1 (M - 1), C_Am m) + 1
  have hCA_pos : 0 < C_A := by
    linarith [Finset.sum_nonneg (s := Finset.Icc 1 (M - 1)) fun m _ ↦ (hCAm_pos m).le]
  set ε₀ : ℝ := min 1 (1 / (2 * (M : ℝ) * C_P))
  set C_E : ℝ := 2 * ((M : ℝ) * C_P) ^ M + ∑ j ∈ Finset.Icc 1 (M - 1), ((M : ℝ) * C_P) ^ j
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hCE : 0 < C_E := by
    have : 0 < 2 * ((M : ℝ) * C_P) ^ M := by positivity
    linarith [Finset.sum_nonneg (s := Finset.Icc 1 (M - 1)) fun j _ ↦
      pow_nonneg (mul_nonneg hMpos.le hCP.le) j]
  refine ⟨ε₀, lt_min one_pos (by positivity), C_A, hCA_pos, C_E, hCE,
    fun {N} hN {r} hr0 htau {n a Q p P} hρ hQ hP ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have htau0 : 0 ≤ tauParam N r := tauParam_nonneg N hr0.le
  have htau1 : tauParam N r ≤ 1 := htau.trans (min_le_left _ _)
  have htau_small : (M : ℝ) * C_P * tauParam N r ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (htau.trans (min_le_right _ _)) (by positivity)).trans_eq
      (by field_simp [hMpos.ne', hCP.ne'])
  refine ⟨fun m hm ↦ ⟨natDegree_delta1ProfilePoly_le N fun ν h1 h2 ↦
      (hP ν (Finset.mem_Icc.mpr ⟨h1, by have := (Finset.mem_Icc.mp hm).2; omega⟩)).1,
    (hCAm m hN1 htau0 P fun ν h1 h2 ↦
      hP ν (Finset.mem_Icc.mpr ⟨h1, by have := (Finset.mem_Icc.mp hm).2; omega⟩)).trans (by
        have hle : C_Am m ≤ C_A := by
          have := Finset.single_le_sum (fun j _ ↦ (hCAm_pos j).le) hm; dsimp only [C_A]; linarith
        gcongr)⟩, fun k ↦ ?_⟩
  let D : Fin N → ℕ → ℝ := fun ℓ ν ↦ evalBivar (divDiffPoly (P ν)) (chebNode N k) (chebNode N ℓ)
  let u : Fin N → ℝ := fun ℓ ↦ ∑ ν ∈ Finset.Icc 1 (M - 1), D ℓ ν
  have hD_le : ∀ ℓ ν, ν ∈ Finset.Icc 1 (M - 1) → |D ℓ ν| ≤ C_P * (tauParam N r) ^ ν :=
    fun ℓ ν hν ↦ (abs_evalBivar_divDiffPoly_le (P ν) (chebNode_mem_Icc k)
      (chebNode_mem_Icc ℓ)).trans (hP ν hν).2
  have hu_half : ∀ ℓ, |u ℓ| ≤ 1 / 2 := fun ℓ ↦
    ((Finset.abs_sum_le_sum_abs _ _).trans (sum_Icc_C_P_tau_le hCP.le htau0 htau1 (hD_le ℓ))).trans
      htau_small
  have hQdiff : ∀ ℓ, Q n p (chebNode N k) - Q n p (chebNode N ℓ) =
      (chebNode N k - chebNode N ℓ) * (1 + u ℓ) := fun ℓ ↦ by
    rw [hQ k, hQ ℓ, polyDeform_def, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_finsetSum]
    have : (∑ ν ∈ Finset.Icc 1 (M - 1), (P ν).eval (chebNode N k)) -
        (∑ ν ∈ Finset.Icc 1 (M - 1), (P ν).eval (chebNode N ℓ)) =
        (chebNode N k - chebNode N ℓ) * u ℓ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ ↦ by
        rw [← evalBivar_divDiffPoly_mul_sub (P ν) (chebNode N k) (chebNode N ℓ)]; ring
    linarith
  have hD1_eq : djjDelta1 r a Q n p k - (((N : ℝ) - 1) * Real.log (treeScale r a n p) +
        chebInteractionMax N + chebProfile N k) =
      ∑ ℓ ∈ Finset.univ.erase k, Real.log |1 + u ℓ| := by
    rw [djjDelta1_eq_log_scale_add hρ fun ℓ hℓ ↦ by
      rw [← sub_ne_zero, hQdiff ℓ]
      exact mul_ne_zero (sub_ne_zero.mpr ((chebNode_inj hN1).ne (Finset.mem_erase.mp hℓ).1.symm))
        (by linarith [neg_abs_le (u ℓ), hu_half ℓ])]
    have hlog : ∑ ℓ ∈ Finset.univ.erase k,
          Real.log |Q n p (chebNode N k) - Q n p (chebNode N ℓ)| =
        chebInteraction N k + ∑ ℓ ∈ Finset.univ.erase k, Real.log |1 + u ℓ| := by
      rw [chebInteraction_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ℓ hℓ ↦ by
        rw [hQdiff ℓ, abs_mul, Real.log_mul (abs_ne_zero.mpr (sub_ne_zero.mpr
            ((chebNode_inj hN1).ne (Finset.mem_erase.mp hℓ).1.symm)))
          (abs_ne_zero.mpr (by linarith [neg_abs_le (u ℓ), hu_half ℓ]))]
    rw [hlog, chebProfile_def]; ring
  have hmain_eq : ∑ m ∈ Finset.Icc 1 (M - 1), ((chebCorrOp N (P m)).eval (chebNode N k) +
        (delta1ProfilePoly N P m).eval (chebNode N k)) =
      ∑ ℓ ∈ Finset.univ.erase k, ∑ m ∈ Finset.Icc 1 (M - 1),
        (D ℓ m + evalBivar (delta1ProfileBivar P m) (chebNode N k) (chebNode N ℓ)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [← sumChebSecond_divDiffPoly hN1 (P m) k, eval_sumChebSecond, delta1ProfilePoly_def,
        eval_sumChebSecond, ← Finset.sum_add_distrib]
  rw [show djjDelta1 r a Q n p k - (((N : ℝ) - 1) * Real.log (treeScale r a n p) +
        chebInteractionMax N + chebProfile N k + ∑ m ∈ Finset.Icc 1 (M - 1),
        ((chebCorrOp N (P m)).eval (chebNode N k) +
          (delta1ProfilePoly N P m).eval (chebNode N k))) =
      ∑ ℓ ∈ Finset.univ.erase k, (Real.log |1 + u ℓ| - ∑ m ∈ Finset.Icc 1 (M - 1),
        (D ℓ m + evalBivar (delta1ProfileBivar P m) (chebNode N k) (chebNode N ℓ))) by
      rw [← sub_sub, hD1_eq, hmain_eq, ← Finset.sum_sub_distrib]]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ℓ _ ↦
    log_sum_pair_error hM hCP htau0 htau1 htau_small (hD_le ℓ)).trans ?_)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le N 1)
  nlinarith [mul_nonneg hCE.le (pow_nonneg htau0 M)]

end Delta1Expansion

/-! ### Expansion of Parent-Displacement Term `Δ₂` -/

section Delta2Expansion

/-- Explicit polynomial profile `B_{m,p}` in the expansion of `Δ₂`. -/
noncomputable def delta2ProfilePoly (Λ : ℕ → ℝ) (P : ℕ → ℝ[X]) (m : ℕ) : ℝ[X] :=
  ∑ d ∈ Finset.Icc 1 m,
    Polynomial.C (((-1 : ℝ) ^ (d - 1) / (d : ℝ)) * Λ d) * polyDeformPowOrder P d (m - d)
/-- Definitional formula for `delta2ProfilePoly`. -/
theorem delta2ProfilePoly_def (Λ : ℕ → ℝ) (P : ℕ → ℝ[X]) (m : ℕ) :
    delta2ProfilePoly Λ P m = ∑ d ∈ Finset.Icc 1 m,
      Polynomial.C (((-1 : ℝ) ^ (d - 1) / (d : ℝ)) * Λ d) *
        polyDeformPowOrder P d (m - d) := by rfl
/-- At order `m = 1`, `delta2ProfilePoly Λ P 1 = C (Λ 1) * X`. -/
@[simp] theorem delta2ProfilePoly_one (Λ : ℕ → ℝ) (P : ℕ → ℝ[X]) :
    delta2ProfilePoly Λ P 1 = Polynomial.C (Λ 1) * Polynomial.X := by
  simp [delta2ProfilePoly_def]
/-- Triangular congruence: `delta2ProfilePoly Λ P m` depends only on `P 1, ..., P (m - 1)`. -/
theorem delta2ProfilePoly_congr (Λ : ℕ → ℝ) {P P' : ℕ → ℝ[X]} {m : ℕ}
    (h : ∀ ν, 1 ≤ ν → ν < m → P ν = P' ν) :
    delta2ProfilePoly Λ P m = delta2ProfilePoly Λ P' m := by
  rw [delta2ProfilePoly_def, delta2ProfilePoly_def]
  exact Finset.sum_congr rfl fun d hd ↦ congrArg _ (polyDeformPowOrder_congr fun ν h1 h2 ↦
    h ν h1 (by have := (Finset.mem_Icc.mp hd).1; omega))
/-- Degree bound `(delta2ProfilePoly Λ P m).natDegree ≤ m`. -/
theorem natDegree_delta2ProfilePoly_le (Λ : ℕ → ℝ) {P : ℕ → ℝ[X]} {m : ℕ}
    (hdeg : ∀ ν, 1 ≤ ν → ν < m → (P ν).natDegree ≤ ν + 1) :
    (delta2ProfilePoly Λ P m).natDegree ≤ m := by
  rw [delta2ProfilePoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
  obtain ⟨hd1, hdm⟩ := Finset.mem_Icc.mp hd
  exact ((Polynomial.natDegree_C_mul_le _ _).trans
    (natDegree_polyDeformPowOrder_le fun ν h1 h2 ↦ hdeg ν h1 (by omega))).trans (by omega)
/-- Per-order coefficient-norm bound for `delta2ProfilePoly Λ P m` using `B : ℕ → ℝ`. -/
theorem polyCoeffNorm_delta2ProfilePoly_le (m : ℕ) (B : ℕ → ℝ) (hB : ∀ ν, 0 ≤ B ν)
    {C_Λ : ℝ} (hCΛ : 0 ≤ C_Λ) :
    ∃ C > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {τ : ℝ}, 0 ≤ τ → ∀ (Λ : ℕ → ℝ) (P : ℕ → ℝ[X]),
      (∀ d ∈ Finset.Icc 1 m, |Λ d| ≤ C_Λ * (N : ℝ) * τ ^ d) →
      (∀ ν, 1 ≤ ν → ν < m → (P ν).natDegree ≤ ν + 1 ∧ polyC1IccNorm (P ν) ≤ B ν * τ ^ ν) →
        polyCoeffNorm (delta2ProfilePoly Λ P m) ≤ C * (N : ℝ) * τ ^ m := by
  choose C_pow hCpow_pos hCpow using fun d : ℕ ↦ polyCoeffNorm_polyDeformPowOrder_le d (m - d) B hB
  refine ⟨(∑ d ∈ Finset.Icc 1 m, C_Λ * C_pow d) + 1,
    by linarith [Finset.sum_nonneg (s := Finset.Icc 1 m) fun d _ ↦ mul_nonneg hCΛ (hCpow_pos d).le],
    fun {N} hN {τ} hτ Λ P hΛ hP ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [delta2ProfilePoly_def]
  refine (polyCoeffNorm_sum_le _ _).trans (((Finset.sum_le_sum
    (g := fun d ↦ (C_Λ * C_pow d) * (N : ℝ) * τ ^ m) fun d hd ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, ← Finset.sum_mul])).trans
      (by nlinarith [mul_nonneg hNpos.le (pow_nonneg hτ m)]))
  obtain ⟨hd1, hdm⟩ := Finset.mem_Icc.mp hd
  rw [polyCoeffNorm_C_mul, abs_mul]
  have hΛ' := ((mul_le_mul_of_nonneg_right (abs_neg_one_pow_div_nat_le (d - 1) hd1)
    (abs_nonneg _)).trans_eq (one_mul _)).trans (hΛ d hd)
  exact (mul_le_mul hΛ' (hCpow d hτ P fun ν h1 h2 ↦ hP ν h1 (by omega))
    (polyCoeffNorm_nonneg _) (by positivity)).trans_eq
    (by rw [show C_Λ * (N : ℝ) * τ ^ d * (C_pow d * τ ^ (m - d)) =
      (C_Λ * C_pow d) * (N : ℝ) * (τ ^ d * τ ^ (m - d)) by ring, ← pow_add,
      Nat.add_sub_cancel' hdm])

private lemma sum_Icc_range_swap {M : ℕ} (f : ℕ → ℕ → ℝ) :
    ∑ d ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.range (M - d), f d k =
      ∑ m ∈ Finset.Icc 1 (M - 1), ∑ d ∈ Finset.Icc 1 m, f d (m - d) := by
  rw [Finset.sum_sigma' _ _ f, Finset.sum_sigma' _ _ (fun m d ↦ f d (m - d))]
  refine Finset.sum_nbij (fun x ↦ ⟨x.1 + x.2, x.1⟩)
    (fun ⟨d, k⟩ h ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at h ⊢; omega)
    (fun ⟨d₁, k₁⟩ _ ⟨d₂, k₂⟩ _ h ↦ by
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      obtain ⟨hsum, rfl⟩ := h; exact Sigma.ext rfl (heq_of_eq (show k₁ = k₂ by omega)))
    (fun ⟨m, d⟩ h ↦ by
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at h
      exact ⟨⟨d, m - d⟩, by
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]; omega,
        Sigma.ext (show d + (m - d) = m by omega) (heq_of_eq rfl)⟩)
    (fun ⟨d, k⟩ _ ↦ by simp)

/-- Polynomial profile expansion for the parent-displacement term `Δ₂`. -/
theorem lemma_delta2_profile {M : ℕ} (hM : 2 ≤ M) {s C₁ C_Λ C_P : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1 / 2) (hC₁ : 0 < C₁) (hCΛ : 0 < C_Λ) (hCP : 0 < C_P) :
    ∃ ε₀ > 0, ∃ C_B > 0, ∃ C_E > 0,
      ∀ {N : ℕ}, 2 ≤ N → ∀ {r : ℝ}, 0 < r → (N : ℝ) * r ^ s = 1 → tauParam N r ≤ ε₀ →
        ∀ {n : ℕ} {a : ∀ k, (Fin k → Fin N) → ℝ} {Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ}
          {p : Fin n → Fin N} {P : ℕ → ℝ[X]},
          (∀ w : Fin 0 → Fin N, a 0 w = 1) →
          (∀ k ≤ n, ∀ w : Fin k → Fin N, 1 ≤ a k w) →
          (∀ k, k + 1 ≤ n → ∀ w : Fin (k + 1) → Fin N,
            a (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k)))) →
          (∀ k < n, ∀ w : Fin k → Fin N, ∀ j : Fin N, |Q k w (chebNode N j)| ≤ 2) →
          (∀ k < n, ∀ w : Fin k → Fin N, ∀ j l : Fin N,
            |chebNode N j - chebNode N l| / 2 ≤ |Q k w (chebNode N j) - Q k w (chebNode N l)| ∧
              |Q k w (chebNode N j) - Q k w (chebNode N l)| ≤
                2 * |chebNode N j - chebNode N l|) →
          48 * max C₁ 1 * (N : ℝ) ^ 2 * r ≤ chebGapConst →
          (∀ k : Fin N, Q n p (chebNode N k) = (polyDeform M P).eval (chebNode N k)) →
          (∀ ν ∈ Finset.Icc 1 (M - 1),
            (P ν).natDegree ≤ ν + 1 ∧ polyC1IccNorm (P ν) ≤ C_P * (tauParam N r) ^ ν) →
          (∀ d ∈ Finset.Icc 1 M,
            |scaledDiscreteField r a Q n d p| ≤ C_Λ * (N : ℝ) * (tauParam N r) ^ d) →
          (∀ m ∈ Finset.Icc 1 (M - 1),
            (delta2ProfilePoly (fun d ↦ scaledDiscreteField r a Q n d p) P m).natDegree ≤ m ∧
              polyCoeffNorm (delta2ProfilePoly (fun d ↦ scaledDiscreteField r a Q n d p) P m) ≤
                C_B * (N : ℝ) * (tauParam N r) ^ m) ∧
          ∀ k : Fin N,
            |djjDelta2 r a Q n p k -
              ∑ m ∈ Finset.Icc 1 (M - 1),
                (delta2ProfilePoly (fun d ↦ scaledDiscreteField r a Q n d p) P m).eval
                  (chebNode N k)| ≤
              C_E * (N : ℝ) * (tauParam N r) ^ M := by
  obtain ⟨C_sum, hCsum_pos, hsum_est⟩ :=
    sum_treeScale_pow_div_abs_sub_pow_le (d := M + 1) (by omega) hC₁
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hcpos := chebGapConst_pos
  set C_rel : ℝ := 8 * C₁ / chebGapConst
  have hCrel : 0 < C_rel := by positivity
  choose C_Bm hCBm_pos hCBm using fun m : ℕ ↦
    polyCoeffNorm_delta2ProfilePoly_le m (fun _ ↦ C_P) (fun _ ↦ hCP.le) hCΛ.le
  set C_B : ℝ := (∑ m ∈ Finset.Icc 1 (M - 1), C_Bm m) + 1
  have hCB_pos : 0 < C_B := by
    linarith [Finset.sum_nonneg (s := Finset.Icc 1 (M - 1)) fun m _ ↦ (hCBm_pos m).le]
  have htail_ex : ∀ d : ℕ, ∃ C > 0, d ∈ Finset.Icc 1 (M - 1) →
      ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ 1 → ∀ P : ℕ → ℝ[X],
        (∀ ν ∈ Finset.Icc 1 (M - 1), polyC1IccNorm (P ν) ≤ C_P * τ ^ ν) →
        ∀ {t : ℝ}, t ∈ Set.Icc (-1 : ℝ) 1 →
          |((polyDeform M P) ^ d -
            ∑ k ∈ Finset.range (M - d), polyDeformPowOrder P d k).eval t| ≤ C * τ ^ (M - d) := by
    intro d; by_cases hd : d ∈ Finset.Icc 1 (M - 1)
    · obtain ⟨C, hCpos, hC⟩ := abs_eval_polyDeform_pow_tail_le hM1 d (M - 1 - d)
        (by have := (Finset.mem_Icc.mp hd).1; omega) hCP.le
      refine ⟨C, hCpos, fun _ {τ} hτ0 hτ1 P hP {t} ht ↦ ?_⟩
      rw [show M - d = (M - 1 - d) + 1 by have := Finset.mem_Icc.mp hd; omega]
      exact hC hτ0 hτ1 P hP ht
    · exact ⟨1, one_pos, fun h ↦ absurd h hd⟩
  choose C_t hCt_pos hCt using htail_ex
  set ε₀ : ℝ := min (min 1 (1 / ((M : ℝ) * C_P))) (1 / (4 * C_rel))
  set C_E : ℝ := 2 ^ (M + 2) * C_sum + C_Λ * (2 : ℝ) ^ M +
    ∑ d ∈ Finset.Icc 1 (M - 1), C_Λ * C_t d
  have hCE : 0 < C_E := by
    have : 0 < 2 ^ (M + 2) * C_sum + C_Λ * (2 : ℝ) ^ M := by positivity
    linarith [Finset.sum_nonneg (s := Finset.Icc 1 (M - 1)) fun d _ ↦
      mul_nonneg hCΛ.le (hCt_pos d).le]
  refine ⟨ε₀, lt_min (lt_min one_pos (by positivity)) (by positivity), C_B, hCB_pos, C_E, hCE,
    fun {N} hN {r} hr0 hr htau {n a Q p P} ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall hQ hP hΛ ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have htau0 : 0 ≤ tauParam N r := tauParam_nonneg N hr0.le
  have htau1 : tauParam N r ≤ 1 := htau.trans ((min_le_left _ _).trans (min_le_left _ _))
  let Λ : ℕ → ℝ := fun d ↦ scaledDiscreteField r a Q n d p
  refine ⟨fun m hm ↦ ⟨natDegree_delta2ProfilePoly_le Λ fun ν h1 h2 ↦
      (hP ν (Finset.mem_Icc.mpr ⟨h1, by have := (Finset.mem_Icc.mp hm).2; omega⟩)).1,
    (hCBm m hN1 htau0 Λ P (fun d hd ↦ hΛ d (Finset.Icc_subset_Icc_right
      (by have := (Finset.mem_Icc.mp hm).2; omega) hd)) (fun ν h1 h2 ↦
      hP ν (Finset.mem_Icc.mpr ⟨h1, by have := (Finset.mem_Icc.mp hm).2; omega⟩))).trans (by
        have hle : C_Bm m ≤ C_B := by
          have := Finset.single_le_sum (fun j _ ↦ (hCBm_pos j).le) hm; dsimp only [C_B]; linarith
        gcongr)⟩, fun k ↦ ?_⟩
  set Qk : ℝ := (polyDeform M P).eval (chebNode N k)
  let c : ℕ → ℝ := fun d ↦ (-1 : ℝ) ^ (d - 1) / (d : ℝ)
  have hQ_le2 : |Qk| ≤ 2 := by
    have hsum_le : ∑ ν ∈ Finset.Icc 1 (M - 1), polyC1IccNorm (P ν) ≤ 1 := calc
      ∑ ν ∈ Finset.Icc 1 (M - 1), polyC1IccNorm (P ν)
          ≤ (M : ℝ) * C_P * tauParam N r :=
            sum_Icc_C_P_tau_le hCP.le htau0 htau1 fun ν hν ↦ (hP ν hν).2
      _ ≤ (M : ℝ) * C_P * (1 / ((M : ℝ) * C_P)) :=
            mul_le_mul_of_nonneg_left
              (htau.trans ((min_le_left _ _).trans (min_le_right _ _))) (by positivity)
      _ = 1 := by field_simp [hMpos.ne', hCP.ne']
    linarith [abs_eval_polyDeform_le M P (chebNode_mem_Icc k)]
  set ρp : ℝ := treeScale r a n p
  have hρp_pos : 0 < ρp := treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo n le_rfl p))
  set hk : ℝ := ρp * Q n p (chebNode N k)
  have hhk_le : |hk| ≤ 2 * ρp := by
    dsimp only [hk]; rw [hQ k, abs_mul, abs_of_pos hρp_pos]; nlinarith
  let u : (Fin n → Fin N) → ℝ := fun y ↦ hk / (treePt r a Q n p - treePt r a Q n y)
  have hne_pt : ∀ y ∈ Finset.univ.erase p, treePt r a Q n p - treePt r a Q n y ≠ 0 := fun y hy ↦
    sub_ne_zero.mpr (fun heq ↦ (Finset.mem_erase.mp hy).1 (treePt_inj_prefix hN hs0 hs1 hC₁ hr0 hr
      ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall le_rfl heq).symm)
  have hu_half : ∀ y ∈ Finset.univ.erase p, |u y| ≤ 1 / 2 := fun y hy ↦ by
    have hrel := treeScale_add_div_abs_sub_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
      hQ_bilip hsmall (Finset.mem_erase.mp hy).1
    have hρy : 0 < treeScale r a n y :=
      treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo n le_rfl y))
    have hρ_le : ρp / |treePt r a Q n p - treePt r a Q n y| ≤ C_rel * tauParam N r :=
      (div_le_div_of_nonneg_right (by linarith) (abs_nonneg _)).trans hrel
    calc |u y| = |hk| / |treePt r a Q n p - treePt r a Q n y| := abs_div _ _
      _ ≤ (2 * ρp) / |treePt r a Q n p - treePt r a Q n y| :=
          div_le_div_of_nonneg_right hhk_le (abs_nonneg _)
      _ = 2 * (ρp / |treePt r a Q n p - treePt r a Q n y|) := by ring
      _ ≤ 2 * C_rel * tauParam N r := by nlinarith
      _ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (htau.trans (min_le_right _ _))
          (by positivity)).trans_eq (by field_simp [hCrel.ne']; ring)
  have hD2_log : djjDelta2 r a Q n p k =
      (N : ℝ) * ∑ y ∈ Finset.univ.erase p, Real.log |1 + u y| := by
    rw [djjDelta2_def]; refine congrArg _ (Finset.sum_congr rfl fun y hy ↦ ?_)
    have hdiff := hne_pt y hy
    rw [treePt_snoc_eq_add_treeScale,
      show treePt r a Q n p + ρp * Q n p (chebNode N k) - treePt r a Q n y =
        (treePt r a Q n p - treePt r a Q n y) * (1 + u y) by
        dsimp only [u, hk]; field_simp [hdiff]; ring,
      abs_mul, Real.log_mul (abs_ne_zero.mpr hdiff)
        (abs_ne_zero.mpr (by linarith [neg_abs_le (u y), hu_half y hy])), add_sub_cancel_left]
  set T : ℝ := ∑ d ∈ Finset.Icc 1 M, c d * Λ d * Qk ^ d
  have hT_eq : T = (N : ℝ) * ∑ y ∈ Finset.univ.erase p,
      ∑ d ∈ Finset.Icc 1 M, ((-1 : ℝ) ^ (d + 1) / (d : ℝ)) * (u y) ^ d := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hsign : (-1 : ℝ) ^ (d + 1) = (-1 : ℝ) ^ (d - 1) := by
      rw [show d + 1 = (d - 1) + 2 by omega, pow_add]; norm_num
    simp only [hsign, c, Λ, scaledDiscreteField_def, discreteField_def, u, hk, hQ k, Qk, mul_pow,
      div_eq_mul_inv, inv_pow, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrem_taylor : |djjDelta2 r a Q n p k - T| ≤
      2 ^ (M + 2) * C_sum * (N : ℝ) * (tauParam N r) ^ M := by
    rw [hD2_log, hT_eq, ← mul_sub, abs_mul, abs_of_pos hNpos, ← Finset.sum_sub_distrib]
    have hsum_le : |∑ y ∈ Finset.univ.erase p, (Real.log |1 + u y| -
          ∑ d ∈ Finset.Icc 1 M, ((-1 : ℝ) ^ (d + 1) / (d : ℝ)) * (u y) ^ d)| ≤
        2 ^ (M + 2) * ∑ y ∈ Finset.univ.erase p,
          ρp ^ (M + 1) / |treePt r a Q n p - treePt r a Q n y| ^ (M + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy ↦ (abs_log_abs_one_add_sub_sum_le (hu_half y hy)).trans ?_
      rw [show |u y| = |hk| / |treePt r a Q n p - treePt r a Q n y| from abs_div _ _, div_pow]
      have hpow := pow_le_pow_left₀ (abs_nonneg _) hhk_le (M + 1); rw [mul_pow] at hpow
      exact (show 2 * (|hk| ^ (M + 1) / |treePt r a Q n p - treePt r a Q n y| ^ (M + 1)) ≤
        2 * ((2 ^ (M + 1) * ρp ^ (M + 1)) / |treePt r a Q n p - treePt r a Q n y| ^ (M + 1)) by
        gcongr).trans_eq (by rw [pow_succ]; ring)
    have hgeo := hsum_est hN hs0 hs1 hr0 hr htau1 n ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall
      0 (Nat.zero_le _) p
    simp only [Nat.sub_zero, pow_zero, mul_one] at hgeo
    have htau_pow := pow_le_pow_of_le_one htau0 htau1 (Nat.le_succ M)
    exact (mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left hgeo
      (by positivity))) hNpos.le).trans ((by gcongr : _ ≤ (N : ℝ) * (2 ^ (M + 2) *
      (C_sum * (tauParam N r) ^ M))).trans_eq (by ring))
  have hmain_eq : ∑ m ∈ Finset.Icc 1 (M - 1), (delta2ProfilePoly Λ P m).eval (chebNode N k) =
      ∑ d ∈ Finset.Icc 1 (M - 1), c d * Λ d *
        (∑ j ∈ Finset.range (M - d), polyDeformPowOrder P d j).eval (chebNode N k) := by
    have h1 : ∀ m ∈ Finset.Icc 1 (M - 1), (delta2ProfilePoly Λ P m).eval (chebNode N k) =
        ∑ d ∈ Finset.Icc 1 m, c d * Λ d * (polyDeformPowOrder P d (m - d)).eval (chebNode N k) :=
      fun m _ ↦ by
        rw [delta2ProfilePoly_def, Polynomial.eval_finsetSum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [c]
    rw [Finset.sum_congr rfl h1, ← sum_Icc_range_swap
      (f := fun d j ↦ c d * Λ d * (polyDeformPowOrder P d j).eval (chebNode N k))]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Polynomial.eval_finsetSum, Finset.mul_sum]
  let R : ℕ → ℝ := fun d ↦
    ((polyDeform M P) ^ d - ∑ j ∈ Finset.range (M - d), polyDeformPowOrder P d j).eval
      (chebNode N k)
  have hT_sub : T - ∑ m ∈ Finset.Icc 1 (M - 1), (delta2ProfilePoly Λ P m).eval (chebNode N k) =
      c M * Λ M * Qk ^ M + ∑ d ∈ Finset.Icc 1 (M - 1), c d * Λ d * R d := by
    rw [hmain_eq, show T = c M * Λ M * Qk ^ M + ∑ d ∈ Finset.Icc 1 (M - 1), c d * Λ d * Qk ^ d by
      dsimp only [T]
      rw [show Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp; omega)], add_sub_assoc, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [R, Qk]; rw [Polynomial.eval_sub, Polynomial.eval_pow]; ring)
  have hM_term : |c M * Λ M * Qk ^ M| ≤ C_Λ * (2 : ℝ) ^ M * (N : ℝ) * (tauParam N r) ^ M := by
    rw [abs_mul, abs_mul, abs_pow]
    exact (mul_le_mul (mul_le_mul (abs_neg_one_pow_div_nat_le (M - 1) hM1)
      (hΛ M (Finset.mem_Icc.mpr ⟨hM1, le_rfl⟩)) (abs_nonneg _) zero_le_one)
      (pow_le_pow_left₀ (abs_nonneg _) hQ_le2 M) (by positivity) (by positivity)).trans_eq (by ring)
  have htail_sum : |∑ d ∈ Finset.Icc 1 (M - 1), c d * Λ d * R d| ≤
      (∑ d ∈ Finset.Icc 1 (M - 1), C_Λ * C_t d) * (N : ℝ) * (tauParam N r) ^ M := by
    simp_rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
    obtain ⟨hd1, hdm⟩ := Finset.mem_Icc.mp hd
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul (abs_neg_one_pow_div_nat_le (d - 1) hd1)
      (hΛ d (Finset.mem_Icc.mpr ⟨hd1, by omega⟩)) (abs_nonneg _) zero_le_one)
      (hCt d hd htau0 htau1 P (fun ν hν ↦ (hP ν hν).2) (chebNode_mem_Icc k))
      (abs_nonneg _) (by positivity)).trans_eq (by
        rw [show 1 * (C_Λ * (N : ℝ) * (tauParam N r) ^ d) * (C_t d * (tauParam N r) ^ (M - d)) =
          C_Λ * C_t d * (N : ℝ) * ((tauParam N r) ^ d * (tauParam N r) ^ (M - d)) by ring,
          ← pow_add, Nat.add_sub_cancel' (by omega)])
  have hrest : |T - ∑ m ∈ Finset.Icc 1 (M - 1), (delta2ProfilePoly Λ P m).eval (chebNode N k)| ≤
      C_Λ * (2 : ℝ) ^ M * (N : ℝ) * (tauParam N r) ^ M +
        (∑ d ∈ Finset.Icc 1 (M - 1), C_Λ * C_t d) * (N : ℝ) * (tauParam N r) ^ M := by
    rw [hT_sub]; exact (abs_add_le _ _).trans (add_le_add hM_term htail_sum)
  rw [show djjDelta2 r a Q n p k - ∑ m ∈ Finset.Icc 1 (M - 1),
        (delta2ProfilePoly Λ P m).eval (chebNode N k) =
      (djjDelta2 r a Q n p k - T) +
        (T - ∑ m ∈ Finset.Icc 1 (M - 1), (delta2ProfilePoly Λ P m).eval (chebNode N k)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hrem_taylor hrest).trans_eq (by dsimp only [C_E]; ring))

end Delta2Expansion

end Papers.arxiv_2610_15805
